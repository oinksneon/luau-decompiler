"""Small hosted checks for the manual workflow helpers."""
import argparse
from contextlib import chdir, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

sys.dont_write_bytecode = True

import fuzz_r4
import fuzz_r5
import fuzz_r6
import fuzz_r7
import fuzz_r8
import fuzz_r8b
import harness_r3 as H
import hunt_r1
import scale_r3
from check_robust_lanes import check_shard
from hunt_r1 import collect, partition
from reduce_ci import optional_seed, oracle, reduce_case, repo_file, source_for
from robust_inputs import expected_inputs, lane_flips
from scale_r3 import FAMILIES, backward_chain, Chunk, series, verdict
from suite_files import suite_text
from suite_stats import ledger_counts

TESTS = Path(__file__).resolve().parent
BUILD = TESTS.parent / "builds/LuauDecompiler_v17_wip.luau"


class BundleAudit(unittest.TestCase):
    def run_tool(self, tool, *args):
        return subprocess.check_output(
            [sys.executable, TESTS.parent / "bundle" / (tool + ".py"), *args], text=True)

    def compare(self, tool, base, new, *args):
        with TemporaryDirectory() as tmp:
            before, after = Path(tmp) / "before.luau", Path(tmp) / "after.luau"
            before.write_text(base)
            after.write_text(new)
            return self.run_tool(tool, "--diff", before, after, "--markdown", *args)

    def test_nested_sizes(self):
        base = """do (function(...) --------------------
-- Opcodes
local function grow(x)
    return x
end
do (function(...) --------------------
-- Instruction classification
local function split(x)
    x += 1
    x += 2
    return x
end
print(split(grow(1)))
end)(...) end end)(...) end
"""
        new = base.replace("local function grow(x)", "local y = 2\nlocal function grow(x)\n    x += y")
        new = new.replace("    x += 1\n    x += 2\n    return x",
                          "    local function helper()\n        return x + 3\n    end\n    return helper()")
        output = self.compare("fn_sizes", base, new, "--min", "1")
        self.assertIn("| bytecode:grow | 2 -> 3 (+1) | 2 -> 3 (+1) |", output)
        self.assertIn("| analysis:split | 4 -> 5 (+1) | 4 -> 3 (-1) |", output)
        self.assertIn("| analysis:split > helper | 0 -> 2 (+2) | 0 -> 2 (+2) | added |", output)
        self.assertIn("| bytecode | 1 -> 2 (+1) |", output)

    def test_callback_sharing(self):
        base = """local function fmtString(x)
    local function callback() return 1 end
    return callback
end
return fmtString
"""
        new = base.replace("return 1", "x += 1 return x")
        output = self.compare("closure_audit", base, new)
        optimized = output.split("Closure sharing (O0g2)")[0]
        self.assertIn("Closure sharing (O2g1)", optimized)
        self.assertIn("Potential DUPCLOSURE -> NEWCLOSURE: callback", optimized)
        self.assertIn("callback nups=1 CAPTURE REF", optimized)
        self.assertIn("cached callback counts changed", optimized)
        hoisted = "local function callback() return 1 end\nlocal function fmtString(x) return callback end\nreturn fmtString"
        output = self.compare("closure_audit", new, hoisted)
        self.assertIn("NEWCLOSURE decrease", output)
        self.assertNotIn("Potential", output)

    def test_capture_only_change(self):
        base = """local function outer(x)
    local function callback() return x end
    return callback
end
return outer
"""
        output = self.compare("closure_audit", base, base.replace("return x", "x += 1 return x"))
        for config in ("O2g1", "O0g2"):
            self.assertIn(f"Net non-wrapper delta ({config}): DUP +0, NEW +0.", output)
        self.assertEqual(output.count("closure captures or target changed | callback nups=1 CAPTURE REF"), 2)

    def test_callback_cache_removed(self):
        base = """local runsShared
local function lateCopyHazard()
    local runs = runsShared
    if not runs then
        function runs() return 1 end
        runsShared = runs
    end
    return runs
end
return lateCopyHazard
"""
        new = """local function lateCopyHazard()
    local function runs() return 1 end
    return runs
end
return lateCopyHazard
"""
        output = self.compare("closure_audit", base, new)
        unoptimized = output.split("Closure sharing (O0g2)")[1]
        self.assertIn("| main:lateCopyHazard | 0 -> 0 (+0) | 1 -> 1 (+0) | callback cache removed: runsShared |",
                      unoptimized)

    def test_extracted_callback(self):
        base = """local function outer(x)
    local function callback() return 1 end
    return callback
end
return outer
"""
        new = """local function helper(x)
    local function callback() x += 1 return x end
    return callback
end
local function outer(x, make) return make(x) end
return outer, helper
"""
        output = self.compare("closure_audit", base, new)
        self.assertEqual(output.count("| main:helper | 0 -> 0 (+0) | 0 -> 1 (+1) | added function with NEWCLOSURE"), 2)
        optimized, unoptimized = output.split("Net non-wrapper delta (O0g2):")
        self.assertIn("Potential module-level DUPCLOSURE -> NEWCLOSURE: callback", optimized)
        self.assertIn("Net non-wrapper delta (O2g1): DUP -1, NEW +1.", optimized)
        # O0 already uses NEWCLOSURE in outer, so the move is neutral.
        self.assertIn("DUP +0, NEW +0.", unoptimized)
        self.assertNotIn("Potential", unoptimized)
        reverse = self.compare("closure_audit", new, base)
        self.assertIn("1 -> 0 (-1) | removed function with NEWCLOSURE", reverse)
        self.assertNotIn("Potential", reverse)

    def test_bundle_self_diff(self):
        for tool, expected in (("fn_sizes", "No function-size or wrapper-budget changes."),
                               ("closure_audit", "No closure-sharing changes at O2g1 or O0g2.")):
            self.assertEqual(self.run_tool(tool, "--diff", BUILD, BUILD).strip(), expected)
        output = self.run_tool("fn_sizes", BUILD, "--markdown")
        budgets = output.split("Wrapper budgets (O0g2)")[1]
        self.assertCountEqual(re.findall(r"^\| (.+?) \| \d+ ", budgets, re.M),
                              ["(bundle main chunk)", "bytecode", "analysis", "expr", "lifter", "evalorder",
                               "boolsimp", "valueregions", "deinline", "blocks", "structurer", "naming",
                               "funcctx", "printer", "driver", "dispatch"])


class WorkflowTools(unittest.TestCase):
    def test_pr_gate_groups(self):
        common = [f"suite_{i}" for i in range(8)] + ["seeds", "style", "style_forced", "modules", "fbcount"]
        robust = [f"robust_{i}" for i in range(4)]
        for draft, count, lanes in ((False, 8, 1), (True, 2, 1), (False, 8, 8)):
            with self.subTest(draft=draft, lanes=lanes):
                env = dict(os.environ, BUILD="builds/LuauDecompiler_v17_wip.luau", TAG="pr",
                           FROZEN="", KNOWN="tests/known/v17_wip.txt", SUITE_SHARDS="8",
                           ROBUST_SHARDS="24", ROBUST_SUBSET="4", ROBUST="false" if draft else "true",
                           FUZZ1="0" if draft else "5000:200", FUZZ2="0" if draft else "350:100",
                           FUZZ3B="0", FUZZ3A2="0", SKIP="stress" if draft else "")
                env.pop("ROBUST_LANES", None)
                if lanes > 1:
                    env["ROBUST_LANES"] = str(lanes)
                plan = json.loads(subprocess.check_output(
                    ["bash", ".github/gate.sh", "--list-parts", "--groups", str(count)],
                    cwd=Path(__file__).resolve().parents[1], env=env))
                groups = [group["parts"].split(",") for group in plan["groups"]]
                workers = robust if lanes == 1 else [f"{s}_lane_{i}" for s in robust for i in range(lanes)]
                expected = common if draft else common + workers + ["stress", "fuzz_r1_5000", "fuzz_r1_5100", "fuzz_r2_350"]
                self.assertEqual(len(groups), count)
                self.assertCountEqual([part["name"] for part in plan["parts"]], expected)
                self.assertCountEqual([part for group in groups for part in group], expected)
                if lanes > 1:
                    for i, group in enumerate(groups):
                        self.assertEqual(group[:4], [f"{s}_lane_{i}" for s in robust])
                elif not draft:
                    for shard in robust:
                        self.assertIn([shard], groups)

    def test_robust_lane_offsets(self):
        with TemporaryDirectory() as tmp:
            suite = Path(tmp) / "small.luau"
            suite.write_text('--== both\nreturn 1\n--== plain\n--@ modes: forced\nreturn "hello"\n'
                             '--== encoded\n--@ modes: roblox\nreturn "' + "a" * 50000 + '"\n')
            variants, points = check_shard(BUILD, suite, "0/1")
            expected, _ = expected_inputs(H.load_cases(suite), 8)
            self.assertEqual(variants, 12)
            self.assertEqual(points, expected[1])

    def test_robust_lane_mutations(self):
        original = random.Random(1234)
        streams = [random.Random(1234) for _ in range(8)]
        for source in (bytes(range(70)), bytes(range(201)), b"short"):
            expected = []
            for _ in range(30):
                b = bytearray(source)
                for _ in range(original.randint(1, 4)):
                    b[original.randrange(1, len(b))] = original.randrange(256)
                expected.append(bytes(b))
            for lane, rng in enumerate(streams):
                self.assertEqual(list(lane_flips(rng, source, 300, lane, 8)), expected[lane::8])
                self.assertEqual(rng.getstate(), original.getstate())

    def test_r7_reference(self):
        seeds = range(20 * len(fuzz_r7.FAMILIES))
        for seed in seeds:
            src = source_for("", "", "fuzz_r7", seed)
            self.assertEqual(src, fuzz_r7.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\nmain\ttrue\n=> RET 0: "), trace[-200:])
                    self.assertNotRegex(trace, r"(?:table|function): 0x[0-9a-fA-F]+")
        print(f"fuzz_r7 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r6_reference(self):
        seeds = range(20 * len(fuzz_r6.FAMILIES))
        for seed in seeds:
            src = source_for("", "", "fuzz_r6", seed)
            self.assertEqual(src, fuzz_r6.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\n=> RET 0: "), trace[-200:])
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r6 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")

    def test_scaling_final_rounds(self):
        for screen, initial in ((True, 0.5), (False, 2), (False, 1.5)):
            with self.subTest(screen=screen, initial=initial):
                order = []

                def runner(index):
                    times = iter([0, 0.25, 0.25, 0.25, 0, 0.5, 0.5, 0.5, 0] +
                                 [initial] * 3 + [1] * 5 + [0.375 + index / 8])

                    def run(bc):
                        order.append(index)
                        return next(times), b"output"

                    return Mock(run=run)

                points = series("straight", 2, 0, [runner(0), runner(1)], screen)["points"]
                self.assertEqual([p["n"] for p in points], [256, 512, 1024])
                short = [0, 1, 0, 1, 1, 0, 0, 1]
                self.assertEqual(order, short * 3 + [1, 0, 0, 1] * 3)
                for i, build in enumerate(points[-1]["builds"]):
                    self.assertEqual(build["samples"], [initial] * 3 + [1] * 5 + [0.375 + i / 8])
                    self.assertEqual(build["cpu_ratio"], (0.75, 1)[i])

    def test_scaling_family_configs(self):
        args = ["scale_r3.py", "--base", "base", "--candidates", "copy", "--families", "straight,deinline_methods"]
        build = {"spec": "test", "commit": "test", "sha256": "same"}
        with (TemporaryDirectory() as tmp, chdir(tmp), patch("sys.argv", args),
              patch("scale_r3.resolve", return_value=(build, b"")), patch("scale_r3.Runner") as runner):
            runner.return_value.run.return_value = (2, b"output")
            scale_r3.main()
            shard = Path("scale-0.json")
            rows = json.loads(shard.read_text())["rows"]
            self.assertEqual([(r["family"], r["config"]) for r in rows],
                             [("straight", "O2g0"), ("straight", "O1g2"),
                              ("deinline_methods", "O2g1"), ("deinline_methods", "O2g2")])
            self.assertEqual(scale_r3.report([shard]), 0)

    def test_scaling_verdict(self):
        def check(times, sizes=(1, 2, 4), name="straight", base_sizes=(1, 2, 4), source=(1, 2, 4)):
            points = [{"source": text, "builds": [{"cpu": base, "bytes": ref},
                                                  {"cpu": cpu, "bytes": size, "equal": size == ref}]}
                      for base, cpu, size, ref, text in zip((1, 2, 4), times, sizes, base_sizes, source)]
            return verdict(points, 1, FAMILIES[name])[:2]

        self.assertEqual(check((1, 2, 4.4)), ("PASS", []))
        self.assertEqual(check((1.2, 2.4, 4.8)), ("FAIL", ["time"]))
        self.assertEqual(check((0.75, 2, 4)), ("PASS", []))
        self.assertEqual(check((0.75, 2, 4.3)), ("FAIL", ["slope"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn"), ("FAIL", ["bytes-slope", "bytes"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn", (1, 4, 16)), ("XFAIL", ["bytes"]))
        self.assertEqual(check((1, 2, 4), name="dn"), ("XPASS", []))
        self.assertEqual(check((1, 4, 16), name="dn"), ("FAIL", ["slope", "time", "class"]))
        # A quadratic source (p 2.0) raises the output-byte limit to 2.05: p 2.04 passes, p 2.06 fails.
        for size, reasons in ((1690, []), (1740, ["bytes"])):
            sizes = (100, 400, size)
            self.assertEqual(check((1, 2, 4), sizes, base_sizes=sizes, source=(100, 400, 1600)),
                             ("FAIL" if reasons else "PASS", reasons))

        for base, candidate, reasons in (
            ((300, 612, 1272), (204, 486, 1110), []),
            ((300, 600, 1200), (200, 500, 1130), []),
            ((300, 600, 1200), (200, 500, 1131), ["bytes-slope"]),
            ((10000, 20000, 40000), (100, 400, 1600), ["bytes-slope", "bytes"]),
            ((1000, 2000, 4000), (1000, 2600, 6760), ["bytes-slope", "bytes"]),
            ((100, 100, 100), (50, 60, 80), ["bytes-slope"]),
            ((120, 110, 100), (100, 110, 120), ["bytes-slope"]),
        ):
            with self.subTest(base=base, candidate=candidate):
                self.assertEqual(check((1, 2, 4), candidate, base_sizes=base),
                                 ("FAIL" if reasons else "PASS", reasons))

    def test_scaling_backward_children(self):
        for config in ((2, 0), (1, 2)):
            seed = H.compile_src(FAMILIES["du"].source(128), *config)
            chunk = Chunk(backward_chain(seed, 128))
            self.assertEqual(chunk.main, 129)
            self.assertEqual([p.children for p in chunk.protos], [[]] + [[i] for i in range(129)])
            for kind, value in chunk.protos[-1].k:
                if kind == "closure":
                    self.assertEqual(value, 128)

    def test_scaling_many_captured(self):
        from bundle.luaubc import OP

        family = FAMILIES["many_captured"]
        for config in H.CONFIGS:
            with self.subTest(config=config):
                chunk = Chunk(H.compile_src(family.source(family.cap), *config))
                refs = [b for _, op, a, b, *_ in chunk.protos[chunk.main].code if op == OP["CAPTURE"] and a == 1]
                self.assertEqual(len(set(refs)), family.cap)

    def test_suite_stats(self):
        report = subprocess.check_output([sys.executable, TESTS / "suite_stats.py"], text=True)
        lines = report.splitlines()
        for path in [TESTS / "open_bugs.luau", *TESTS.glob("regress.d/*.luau")]:
            self.assertIn(f"{len(H.load_cases(path)):5,}  {path.relative_to(TESTS)}", lines)

    def test_ledger_counts(self):
        case = dict(merge="", k_step="", producer_task="ledger", file="tests/open_bugs.luau")
        self.assertEqual(ledger_counts([
            case, dict(case, file="tests/style.luau"), dict(case, file="tests/regress.d/example.luau"),
            dict(case, producer_task="fuzz_r3b"), dict(case, producer_task="fuzz_r5"),
            dict(case, producer_task="promo_open_bugs"),
            dict(case, merge="base", k_step="base"),
        ]), (2, 1))

    def test_suite_assembly(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = ("hand_r1.luau", "hand_r2.luau", "regress.luau")
            for name in files:
                (root / name).write_bytes((Path(__file__).parent / name).read_bytes())
            legacy = b"".join((root / name).read_bytes() for name in files)
            self.assertEqual(suite_text(root).encode(), legacy)
            extra = root / "regress.d"
            extra.mkdir()
            self.assertEqual(suite_text(root).encode(), legacy)
            (extra / "002.luau").write_text("--== second_extra\nreturn 2\n")
            (extra / "001.luau").write_text("--== first_extra\nreturn 1")
            suffix = "--== first_extra\nreturn 1\n--== second_extra\nreturn 2\n"
            self.assertEqual(suite_text(root), legacy.decode() + suffix)
            self.assertEqual(suite_text(root, regress_only=True), (root / files[-1]).read_text() + suffix)
            (extra / "003.luau").write_text("--== basic_arith  \nreturn 3\n")
            with self.assertRaisesRegex(ValueError, "basic_arith.*hand_r1.*003"):
                suite_text(root)

    def test_r4_reference(self):
        start = fuzz_r4.EXTENDED_START
        seeds = [*range(60), *range(start, start + 10 * len(fuzz_r4.FAMILIES))]
        for seed in seeds:
            src = source_for("", "", "fuzz_r4", seed)
            self.assertEqual(src, fuzz_r4.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r4 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")

    def test_r5_reference(self):
        tuned = fuzz_r5.TUNED_START
        seeds = [*range(5 * len(fuzz_r5.FAMILIES)), *range(tuned, tuned + 8 * len(fuzz_r5.TUNED)),
                 *range(fuzz_r5.ROUND2_START, fuzz_r5.ROUND2_START + 8 * len(fuzz_r5.ROUND2))]
        for seed in seeds:
            src = source_for("", "", "fuzz_r5", seed)
            self.assertEqual(src, fuzz_r5.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r5 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")
        for shape, count in fuzz_r5.PARAM_LIMITS.items():
            src = "\n".join(fuzz_r5.pressure_params(random.Random(count), shape, count)) + "\n"
            for o, g in H.CONFIGS:
                with self.subTest(shape=shape, count=count, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)

    def test_r8_reference(self):
        self.check_reference(fuzz_r8)

    def test_r8b_reference(self):
        self.check_reference(fuzz_r8b)

    def check_reference(self, generator):
        seeds = range(6 * len(generator.FAMILIES))
        for seed in seeds:
            src = source_for("", "", generator.__name__, seed)
            self.assertEqual(src, generator.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
                    self.assertNotRegex(trace, r"(?:table|function|thread): 0x[0-9a-fA-F]+")
        print(f"{generator.__name__} reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r4_detects_wrong_addition(self):
        build = Path("builds/LuauDecompiler_v17_wip.luau")
        changed = Path(".scratch/r4-wrong-addition.luau")
        changed.parent.mkdir(exist_ok=True)
        text = build.read_text()
        for op in ("ADD", "ADDK"):
            text = text.replace(f'[OP.{op}] = "+"', f'[OP.{op}] = "-"', 1)
        changed.write_text(text)
        original = H.Decompiler(build)
        control = H.Decompiler(changed)
        for seed in (500001, 500002, 500003):
            src = fuzz_r4.gen(seed)
            with self.subTest(seed=seed):
                status, detail, _ = H.check(original, src, 0, 2)
                self.assertEqual(status, "pass", detail)
                status, detail, _ = H.check(control, src, 0, 2)
                self.assertEqual(status, "mismatch", detail)
                print(f"fuzz_r4 {seed} {fuzz_r4.family_for(seed).__name__} O0g2: pass -> {status}")

    def test_hunt_ranges_and_findings(self):
        groups = partition("5000:5", 2)
        self.assertEqual([n for item in groups for n in range(item["start"], item["start"] + item["count"])],
                         list(range(5000, 5005)))
        with self.assertRaises(ValueError):
            partition("5000:5", 9)
        directory = Path(".scratch/hunt")
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "hunt-0.txt").write_text(
            "FAIL [forced] seed=5000 O1g1 mismatch: details\n"
            "FAIL [normal] seed=5001 O0g0 badtest: TIMEOUT\n# COMPLETE\n")
        (directory / "hunt-1.txt").write_text("FAIL [normal] seed=5004 O2g0 timeout: details\n# COMPLETE\n")
        known = {"fuzz_r1 [forced] 5000 O1g1 mismatch"}
        self.assertEqual(collect(directory, "fuzz_r1", groups, known), (["fuzz_r1 [normal] 5004 O2g0 timeout"], []))
        (directory / "hunt-1.txt").unlink()
        self.assertTrue(collect(directory, "fuzz_r1", groups, known)[1])

    def test_reduce_inputs(self):
        self.assertIsNone(optional_seed(""))
        self.assertEqual(optional_seed("0"), 0)
        for seed in ("-1", "1_000", " 2"):
            with self.assertRaises(argparse.ArgumentTypeError):
                optional_seed(seed)
        self.assertEqual(repo_file("tests/hand_r1.luau"), Path("tests/hand_r1.luau").resolve())
        for path in ("tests", "../outside.luau", str(Path("tests/hand_r1.luau").resolve())):
            with self.assertRaises(argparse.ArgumentTypeError):
                repo_file(path)
        with self.assertRaises(ValueError):
            source_for("tests/hand_r1.luau", "basic_arith", "fuzz_r1", 0)

    def test_cross_hunt_and_collection(self):
        build = "builds/LuauDecompiler_v17_wip.luau"
        args = ["hunt_r1.py", "run-cross", "--generator", "fuzz_r1", "--build", build,
                "--seeds", "7:1", "--shards", "1", "--modes", "normal,forced,roblox"]
        with (patch("sys.argv", args), patch("fuzz_r1.gen", return_value="return 7"),
              patch.object(H, "Decompiler") as dec, redirect_stdout(StringIO()) as log):
            dec.return_value.decompile.return_value = (True, 'print("different")', 0)
            hunt_r1.main()
        configs = ["O0g2->O1g2", "O0g2->O2g2"] + [
            f"O{o}g{g}->O{3-o}g{g}" for o in (1, 2) for g in range(3)]
        keys = sorted(f"cross:fuzz_r1 [{mode}] 7 {cfg} mismatch"
                      for mode in ("normal", "roblox") for cfg in configs)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "hunt-0.txt").write_text(log.getvalue())
            groups = partition("7:1", 1)
            self.assertEqual(collect(directory, "fuzz_r1", groups, set(keys), cross=True), (keys, []))
            self.assertTrue(collect(directory, "fuzz_r1", groups, set())[1])

    def test_cross_reduction_requires_one_whole_endpoint(self):
        tail = "\n" + "x" * 250
        with patch.object(H, "Decompiler") as dec, patch.object(H, "run_program") as run:
            dec.return_value.decompile.return_value = (True, "output", 0)
            status = oracle(None, "o1g1->o2g1", "normal", "mismatch")
            left, right = "A\nB", "C\n0x123"

            def check(got):
                run.side_effect = [(True, trace + tail, b"bc") for trace in (left, right, got)]
                return status("source")

            self.assertEqual(check(left), "pass")
            self.assertEqual(check(right), "pass")
            self.assertEqual(check("C\n0xabc"), "address_only")
            self.assertEqual(check("A\n0x123"), "mismatch")
            self.assertEqual(check("C\nB"), "different_mismatch")
            with self.assertRaises(ValueError):
                oracle(None, "O0g1->O2g1", "normal", "mismatch")
            with self.assertRaises(ValueError):
                oracle(None, "O1g1->O2g1", "forced", "mismatch")

    def test_reduce_preserves_first_non_address_difference(self):
        with patch.object(H, "Decompiler") as decompiler:
            status = oracle(None, "O1g0", "normal", "mismatch")
        tail = 'print(string.rep("x", 250))\n'
        decompiler.return_value.decompile.return_value = (True, 'print("table: 0xAbC")\n' + tail, 0)
        addresses = 'print("table: 0x123")\n' + tail
        with self.assertRaisesRegex(ValueError, "got address_only"):
            reduce_case(addresses, status, "mismatch")
        self.assertEqual(status('print("before")\n' + addresses), "mismatch")
        self.assertEqual(status('print("other")\n' + addresses), "different_mismatch")
        self.assertEqual(status(addresses), "address_only")

    def test_reduce_reproduces_requested_kind(self):
        build = Path(".scratch/mutant.luau")
        build.parent.mkdir(exist_ok=True)
        original = Path("builds/LuauDecompiler_v16j_verified.luau").read_text()
        build.write_text(original.replace('[OP.MUL] = "*"', '[OP.MUL] = "+"', 1))
        src = source_for("tests/hand_r1.luau", "basic_arith", "", None)
        status = oracle(build, "O0g0", "normal", "mismatch")
        reduced = reduce_case(src, status, "mismatch")
        self.assertLess(len(reduced), len(src))
        self.assertEqual(status(reduced), "mismatch")
        with self.assertRaises(ValueError):
            reduce_case(src, status, "recompile")
        self.assertTrue(source_for("", "", "fuzz_r1", 0))


class RobustLaneVerdict(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=TESTS, prefix="gate_")
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        tag = root.name.removeprefix("gate_")
        self.addCleanup((TESTS / f"log_gate_{tag}.txt").unlink, missing_ok=True)
        (root / "hand_r1.luau").write_text("--== small\nreturn 1\n")
        (root / "hand_r2.luau").write_text("")
        (root / "regress.luau").write_text("")
        known = root / "known.txt"
        known.write_text("robust small O0g0 trunc 99999 # example\n")
        self.cmd = [sys.executable, TESTS / "gate_r1.py", BUILD, tag, "--frozen", root, "--known", known,
                    "--fuzz1", "0", "--fuzz2", "0", "--skip", "suite,seeds,stress,fbcount",
                    "--robust-shards", "1", "--robust-lanes", "2"]
        subprocess.run([*self.cmd, "--only", "robust_0_lane_0,robust_0_lane_1", "--fixed", "--jobs", "4"], check=True)
        self.log = root / "robust_0_lane_1.txt"
        self.meta = root / "robust_0_lane_1.meta.json"

    def verdict(self, success=False):
        proc = subprocess.run([*self.cmd, "--summarize"], text=True, stdout=subprocess.PIPE)
        self.assertEqual(proc.returncode, 0 if success else 1, proc.stdout)
        self.assertIn("VERDICT PASS" if success else "VERDICT FAIL", proc.stdout)
        self.assertIn("1 xpass" if success else "0 xpass", proc.stdout)
        return proc.stdout

    def test_complete_lanes(self):
        for lane in range(2):
            name = f"robust_0_lane_{lane}"
            cmd = json.loads((self.log.parent / f"{name}.meta.json").read_text())["cmd"]
            self.assertEqual(cmd[1:3], ["memwatch_r1.py", "2500"])
            self.assertEqual(cmd[-4:], ["--shard", "0/1", "--lane", f"{lane}/2"])
            samples = (self.log.parent / f"{name}.rss.tsv").read_text()
            self.assertRegex(samples, r"^\d+\t\d+\n")
        out = self.verdict(success=True)
        rollup = next(line for line in out.splitlines() if line.startswith("OK  robust_0 lanes=2 "))
        original = subprocess.check_output([sys.executable, TESTS / "robust_r2.py", BUILD,
                                            self.log.parent / "all.luau"], text=True)
        counters = re.findall(r"(\w+)=(\d+)", original)
        self.assertEqual(len(counters), 8)
        self.assertEqual(re.findall(r"(\w+)=(\d+)", rollup.partition("lanes=2 ")[2]), counters)

    def test_missing_lane(self):
        self.log.unlink()
        self.assertIn("BAD robust_0 failed or incomplete lanes: robust_0_lane_1", self.verdict())

    def test_failed_lane(self):
        meta = json.loads(self.meta.read_text())
        meta["rc"] = 1
        self.meta.write_text(json.dumps(meta))
        self.assertIn("BAD robust_0_lane_1", self.verdict())

    def test_stale_lane(self):
        meta = json.loads((self.log.parent / "robust_0_lane_0.meta.json").read_text())
        self.meta.write_text(json.dumps(meta))
        self.assertIn("FAIL stale robust_0_lane_1", self.verdict())

    def test_mismatched_lane(self):
        text = self.log.read_text()
        for field in ("chunks", "truncations", "corruptions", "decompiled", "nonstring_errors"):
            with self.subTest(field=field):
                self.log.write_text(re.sub(rf"\b{field}=\d+", f"{field}=99999", text))
                self.assertIn("BAD robust_0_lane_1", self.verdict())

    def test_lane_failure_attribution(self):
        text = self.log.read_text().replace("accepted_truncations=0", "accepted_truncations=1")
        self.log.write_text("TRUNC ACCEPTED small O0g0 2 / 40\n" + text)
        out = self.verdict()
        self.assertRegex(out, r"BAD robust_0_lane_1 .*\n +TRUNC ACCEPTED small O0g0 2 / 40")
        (self.log.parent / "known.txt").write_text("robust small O0g0 trunc 2 # tracked\n"
                                                 "robust small O0g0 trunc 99999 # example\n")
        self.assertIn("XFAIL robust_0_lane_1: robust small O0g0 trunc 2", self.verdict(success=True))


if __name__ == "__main__":
    unittest.main()
