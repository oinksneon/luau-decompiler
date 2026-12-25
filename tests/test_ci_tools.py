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
import fuzz_r9
import harness_r3 as H
import hunt_r1
import readability_r1
import scale_r3
from check_robust_lanes import check_shard
from class2_remeasure import classify, cmd_measure, cmd_report, functions, gap_diff, source_functions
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
        # Skip the six extra refinement rounds when a build's three-round minimum already exceeds 10 s.
        slow = [Mock(run=Mock(side_effect=[(0, b"a"), (11, b"a"), (12, b"a"), (13, b"a")])),
                Mock(run=Mock(side_effect=[(0, b"a"), (0.5, b"a"), (0.5, b"a"), (0.5, b"a")]))]
        builds, final = scale_r3.measure(slow, b"", True, None)
        self.assertTrue(final)
        self.assertEqual([len(b["samples"]) for b in builds], [3, 3])
        self.assertEqual([b["cpu"] for b in builds], [11, 0.5])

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
        def check(times, sizes=(1, 2, 4), name="straight", base_sizes=(1, 2, 4), source=(1, 2, 4),
                  bytecode=(1, 2, 4)):
            points = [{"source": text, "bytecode": bc,
                       "builds": [{"cpu": base, "bytes": ref},
                                  {"cpu": cpu, "bytes": size, "equal": size == ref}]}
                      for base, cpu, size, ref, text, bc in zip((1, 2, 4), times, sizes, base_sizes, source, bytecode)]
            return verdict(points, 1, FAMILIES[name])[:2]

        self.assertEqual(check((1, 2, 4.4)), ("PASS", []))
        self.assertEqual(check((1.2, 2.4, 4.8)), ("FAIL", ["time"]))
        self.assertEqual(check((0.75, 2, 4)), ("PASS", []))
        self.assertEqual(check((0.75, 2, 4.3)), ("FAIL", ["slope"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn"), ("FAIL", ["bytes-slope", "bytes"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn", (1, 4, 16)), ("XFAIL", ["bytes"]))
        self.assertEqual(check((1, 2, 4), name="dn"), ("XPASS", []))
        self.assertEqual(check((1, 4, 16), name="dn"), ("FAIL", ["slope", "time", "class"]))
        # Crossing JUMPX raises bytecode p to ~1.30, raising the CPU limit to bc_p + 0.15 (~1.45).
        bc_jumpx = (100, 200, 605)
        for last_cpu, reasons in ((7.3, []), (7.6, ["class"])):
            times = (1, 2.4, last_cpu)
            points = [{"source": s, "bytecode": bc,
                       "builds": [{"cpu": t, "bytes": s}, {"cpu": t, "bytes": s, "equal": True}]}
                      for t, s, bc in zip(times, (1, 2, 4), bc_jumpx)]
            self.assertEqual(verdict(points, 1, FAMILIES["guards"], identical=True)[:2],
                             ("FAIL" if reasons else "PASS", reasons))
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

    def test_scaling_guards_jumpx(self):
        from bundle.luaubc import OP

        family = FAMILIES["guards"]
        for config in family.configs:
            with self.subTest(config=config):
                chunk = Chunk(H.compile_src(family.source(family.cap), *config))
                self.assertIn(OP["JUMPX"], {op for proto in chunk.protos for _, op, *_ in proto.code})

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

    def test_r9_reference(self):
        self.check_reference(fuzz_r9)

    def test_r9_jumpx(self):
        probe, offsets = H.code_offsets(BUILD.read_text())
        jumpx = probe.load_chunk("return PROBE.OP.JUMPX")()[0]
        src = fuzz_r9.gen(fuzz_r9.FAMILIES.index(fuzz_r9.giant_jump))
        for o, g in H.CONFIGS:
            with self.subTest(O=o, g=g):
                bc = H.compile_src(src, o, g)
                self.assertNotEqual(bc[:1], b"\0", bc[:200])
                self.assertTrue(any(bc[k] == jumpx for k in offsets(bc)))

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

    def test_class2_classify(self):
        src = ("local function mirror(v)\n\treturn v * 2 + 1\nend\nlocal function twice(v)\n\treturn v + v\nend\n"
               "print(mirror(1), mirror(2), twice(3))\n")
        ref = ("local function mirror(arg1)\n\treturn arg1 * 2 + 1\nend\nlocal function twice(arg1)\n\treturn arg1 + arg1\n"
               "end\nprint(mirror(1), mirror(2), twice(3))\n")
        inline = "local function twice(arg1)\n\treturn arg1 + arg1\nend\nprint(3, 5, twice(3))\n"
        self.assertEqual(classify(src, ref, ref)[0], "recovered")
        self.assertEqual(classify(src, ref, inline)[:4],
                         ("real gap", "fewer calls to a function, some printed inline only", 2, ["mirror"]))
        # Extra calls to one function never offset the calls another one lost.
        offset = ref.replace("print(mirror(1), mirror(2), twice(3))", "print(3, mirror(2), twice(3), twice(twice(1)))")
        self.assertEqual(classify(src, ref, offset)[:3], ("real gap", "fewer calls to a function", 1))
        # `function f(` defines a local declared earlier by `local f`; it is matched to `local function f` by name.
        declared = ref.replace("local function mirror(arg1)", "local mirror\nfunction mirror(arg1)")
        self.assertEqual(classify(src, declared, ref)[0], "recovered")
        self.assertEqual(classify(src, declared, inline)[2], 2)
        self.assertEqual(readability_r1.measure(src, declared)["local_function_calls"], 3)
        # At g0 the names are generated: functions are matched by their normalised bodies.
        g0_ref = ref.replace("mirror", "fn1").replace("twice", "fn2")
        g0_cand = ref.replace("mirror", "fn7").replace("twice", "fn3").replace("print(fn7(1), ", "print(3, ")
        self.assertEqual(classify(src, g0_ref, g0_cand)[:3], ("real gap", "fewer calls to a function", 1))
        # REF calls beyond the source's own calls are not counted as missing.
        self.assertEqual(classify(src.replace("mirror(2)", "2"), ref, ref.replace("mirror(2)", "5"))[0], "recovered")

    def test_class2_source_identities(self):
        h6 = "local function h6(x) return x * 2 + 1 end\nprint(h6(1))\n"
        h7 = h6.replace("h6", "h7")
        self.assertEqual(classify(h6 + h7, h6, h7)[2:], (1, ["h6"]))
        anon = h6.replace("h6", "fn1")
        self.assertEqual(classify(h7, anon, h7.replace("+", "-"))[2:], (1, ["fn1"]))
        self.assertEqual(classify(h7, anon, h7.replace("x", "y"))[0], "recovered")
        # A unique g1 body identifies the g0 function; duplicate g1 bodies are ambiguous.
        self.assertEqual(classify(h6 + h7, anon, h7, (h6, h7))[2:], (1, ["fn1"]))
        self.assertEqual(classify(h6 + h7, anon, h7, (h6 + h7, h7))[0], "recovered")

    def test_class2_called_twins_take_priority(self):
        unused = "local function fn1(x) return x * 2 + 1 end\n"
        called = unused.replace("fn1", "fn2") + "print(fn2(1))\n"
        for cand in (called, called.replace("+", "-")):
            with self.subTest(cand=cand):
                self.assertEqual(classify("", unused + called, cand)[0], "recovered")
                twin = cand.splitlines()[0].replace("fn2", "fn3") + "\n"
                self.assertEqual(classify("", called, twin + cand)[0], "recovered")

    def test_class2_duplicate_definition_budgets(self):
        inc = "local function inc(k)\n\tif k <= 0 then return 1 end\n\treturn inc(k - 1)\nend\nprint(inc(1))\n"
        twice = inc + inc
        self.assertEqual([f.calls for f in functions(twice)], [2, 2])
        self.assertEqual(source_functions(twice), {"inc": [2, 2]})
        self.assertEqual(classify(twice, twice, inc)[2:], (2, ["inc"]))
        self.assertEqual(classify(inc, twice, inc)[0], "recovered")
        self.assertEqual(classify(inc, twice, "")[2], 2)
        self.assertEqual(classify(twice, twice, inc + inc.replace("inc", "fn4"))[0], "recovered")
        h = "local function h() return 1 end\n"
        src = (h + "h()\n") * 2
        ref = h + "h() h() h()\n" + h + "h()\n"
        self.assertEqual(classify(src, ref, ref.removesuffix("h()\n"))[2:], (1, ["h"]))
        self.assertEqual(classify(h + h + "h()\n", ref, "")[2:], (1, ["h"]))

    def test_class2_varargs_and_operators(self):
        text = ("local function P(t, flag) return t end\nlocal a, b = ...\nP(b, false)\n"
                "local a, b = ...\nlocal function nextCall() return P(a, true) end\nnextCall()")
        self.assertEqual(source_functions(text), {"P": [2], "nextCall": [1]})
        assigned = "local f\nlocal a, b = ...\nf = function() return b end\nf()"
        self.assertEqual(source_functions(assigned), {"f": [1]})
        ops = ("local function f(cb: (number) -> number, ...)\n"
               "local x = ...; x += 1; x -= 1; x *= 2; x /= 2; x //= 2; x %= 2; x ^= 2\n"
               "local s = ''; s ..= 'x'; return x ~= 1 and x <= 2 and x >= cb(x // 2) :: number end")
        body = functions(ops)[0].body
        for op in ("...", "~=", "<=", ">=", "+=", "-=", "*=", "/=", "//=", "%=", "^=", "..=", "//", "::", "->"):
            self.assertIn(op, body)

    def test_class2_scopes_and_forward_declarations(self):
        text = ("local function f(x) return x end\nif ok then\n\tlocal function f(x) return x + 1 end\n"
                "\tf(1)\nelseif other then\n\tlocal f = other\n\tf(2)\nelse\n\tf(3)\nend\n"
                "do\n\tlocal f\n\tfunction f(x)\n\t\treturn f(x - 1)\n\tend\n\tf(4)\nend\n"
                "f(5)\nlocal f = other\nf(6)\n")
        self.assertEqual([f.calls for f in functions(text)], [2, 1, 2])
        self.assertEqual(classify(text, text, text.replace("f(1)", "2"))[2:], (1, ["f"]))
        self.assertEqual(source_functions("local f; f = function(x) return x end; f(1)"), {"f": [1]})
        self.assertEqual(source_functions("local f; function f(x) return x end; f(1)"), {"f": [1]})
        self.assertEqual(source_functions("local f; do f = function() end end; f()"), {"f": [1]})
        self.assertEqual(source_functions("do local f end; function f() end; f()"), {})
        loop = "local function f() end\nfor f = 1, 3 do f() end\nfor _, f in pairs(t) do f() end\nf()"
        self.assertEqual(source_functions(loop), {"f": [1]})

    def test_class2_forward_calls_and_mutual_recursion(self):
        for decl, definition in (("local helper", "function helper()"), ("local helper = nil", "helper = function()")):
            with self.subTest(decl=decl):
                ref = f"{decl}; local function run() return helper() end; {definition} return 1 end; run()"
                cand = ref.replace("return helper()", "return 1")
                self.assertEqual(source_functions(ref), {"run": [1], "helper": [1]})
                self.assertEqual(classify(ref, ref, cand)[2:], (1, ["helper"]))
                alias = ref.replace("return helper()", "local b = helper; return b()")
                self.assertEqual(source_functions(alias)["helper"], [1])
        mutual = "local a, b; function a() b() end; function b() a() end"
        self.assertEqual(source_functions(mutual), {"a": [1], "b": [1]})
        self.assertEqual(source_functions("local f; f(); f = print; function f() end; f()"), {"f": [1]})
        self.assertEqual(source_functions("local f; f(); function f() end; f = function() end; f(); f()"),
                         {"f": [1, 2]})

    def test_class2_repeat_bindings_cover_condition_only(self):
        for cond in ("f()", "helper()", "(helper() and\n f())"):
            with self.subTest(cond=cond):
                src = ("local function f() return false end\nrepeat\n\tlocal function f() return true end\n"
                       f"\tlocal helper = f\nuntil {cond}\nf()\nhelper()")
                self.assertEqual(source_functions(src), {"f": [1, cond.count("()")]})

    def test_class2_typed_parameters(self):
        src = ("local function x() end\nlocal function number() end\n"
               "local function applyOnce(fn: (number) -> number, x: number): number\n"
               "\tx()\n\treturn number()\nend")
        self.assertEqual(source_functions(src), {"x": [0], "number": [1], "applyOnce": [0]})

    def test_class2_type_boundaries(self):
        for alias in ("type L = Array<number>", "export type L<T> = { [string]: Array<T> }"):
            self.assertEqual(source_functions(alias + "\nlocal cb = function() end\ncb()"), {"cb": [1]})
        src = "local f\nlocal t = x :: Foo<T>\nf = function() end\nf()"
        self.assertEqual(source_functions(src), {"f": [1]})
        fn = "local function f() end\n"
        self.assertEqual(source_functions(fn + "local y = x :: Foo<T>\nlocal y = f\ny()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f = x :: Foo<T>\nf()"), {"f": [0]})
        self.assertEqual(source_functions(fn + "repeat local function f() return true end until x :: Foo<T>\nf()"),
                         {"f": [1, 0]})

    def test_class2_typed_locals(self):
        fn = "local function f() end\n"
        self.assertEqual(source_functions(fn + "local g: Fn = f; g()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f: number = f(1); f()"), {"f": [1]})
        self.assertEqual(source_functions("local f: any = function() end; f()"), {"f": [1]})
        typed = "local g: (number, string) -> Map<K, V>?, t: {[string]: Foo<T>} = f, {}; g()"
        self.assertEqual(source_functions(fn + typed), {"f": [1]})

    def test_class2_recursive_reassignment(self):
        assign = "f = function(n) if n > 0 then f(n - 1) end end\nf(2)"
        self.assertEqual(source_functions("local f = print\n" + assign), {"f": [2]})
        self.assertEqual(source_functions("local function f() end\n" + assign), {"f": [0, 2]})
        arms = "local f\nif x then f = function() f() end else f = function() f() end end\nf()"
        self.assertEqual(source_functions(arms), {"f": [1, 2]})
        for decl in ("local f", "local f: Fn"):
            src = f"local function f() end\n{decl} = function() return f() end"
            self.assertEqual(source_functions(src), {"f": [1, 0]})

    def test_class2_table_fields_and_assignment_boundaries(self):
        fn = "local function f() return 1 end\n"
        for value in ("function() end", "g"):
            self.assertEqual(source_functions(fn + "local t = { a = 1; f = " + value + " }\nf()"), {"f": [1]})
        nested = fn + "local t = { a = 1; f = function() local g = f return g() end }\nf()"
        self.assertEqual(source_functions(nested), {"f": [2]})
        self.assertEqual(source_functions(fn + "local helper = f return helper(1)"), {"f": [1]})
        self.assertEqual(source_functions(fn + "b = f b(1)"), {"f": [1]})
        for suffix in ("+ 1", "and g", ":: any", ".field", "[1]", "// 2"):
            with self.subTest(suffix=suffix):
                self.assertEqual(source_functions(fn + f"local b = f\n{suffix}\nb(1)"), {"f": [0]})

    def test_class2_simultaneous_bindings(self):
        fn = "local function f() return 1 end\n"
        self.assertEqual(source_functions(fn + "local f = f(1)\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f, b = f(), 1\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local a, f = 1, f()\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local g = f; local x = f; g, x = print, 1; g(); x()"), {"f": [0]})
        for targets in ("g, t.x", "g, t[key]", "t.x, g", "t.a[b].c, g"):
            with self.subTest(targets=targets):
                self.assertEqual(source_functions(fn + f"local g = f; {targets} = print, 1; g()"), {"f": [0]})
        self.assertEqual(source_functions(fn + "local g = f; g, t[g()] = print, 1; g()"), {"f": [1]})

    def test_class2_alias_calls(self):
        fn = "local function self(v) return {v, v + 1} end\n"
        alias = fn + "local helper = self\nfunction obj:Get(y)\n\treturn helper(y)\nend\n"
        direct = fn + "self(1)\n"
        self.assertEqual(source_functions(alias), {"self": [1]})
        self.assertEqual(classify(alias, direct, "")[2:], (1, ["self"]))
        self.assertEqual(classify(direct, alias, "")[2:], (1, ["self"]))
        self.assertEqual(classify(alias, direct, alias)[0], "recovered")
        self.assertIn("-\treturn helper(y)", gap_diff(alias, alias.replace("helper(y)", "{y, y + 1}")))
        chain = fn + ("local b; b = self; local c = b\nb = other\nb(1)\n"
                      "do local c = other; c(2) end\nc(3)\nc = self.x\nc(4)\n")
        self.assertEqual(source_functions(chain), {"self": [1]})
        self.assertEqual(source_functions(fn + "local b = self(1)\nb(2)\nlocal c = self.x\nc(3)"), {"self": [1]})
        value = fn + "local t = {self}\nconsume(self)\n"
        self.assertEqual(source_functions(value), {"self": [0]})
        self.assertEqual(classify(value, direct, "")[0], "recovered")

    def test_class2_main_error_does_not_hide_unlisted_gap(self):
        src = "local function f() return 1 end\nprint(f())"
        cases = [("suite", "a", src, ["normal"], [])]
        with (TemporaryDirectory() as tmp, chdir(tmp), redirect_stdout(StringIO()),
              patch("coverage_r1.corpora", return_value=cases), patch.object(H, "CONFIGS", [(2, 1)]),
              patch.object(H, "compile_src", return_value=b"bc"), patch.object(H, "Decompiler") as ref,
              patch("class2_remeasure.counted", side_effect=[Mock(return_value=(False, "error", None)),
                                                            Mock(return_value=(True, "print(1)", None))])):
            ref.return_value.decompile.return_value = (True, src, 0)
            Path("a.tsv").write_text("header\n")
            Path("b.tsv").write_text("header\nsuite\ta\tO2g1\t1\n")
            cmd_measure(["ref", "main", "cand", "--rows", "a.tsv", "b.tsv", "--out", "data.json"])
            for label in ("a", "b"):
                cmd_report(["data.json", "--rows", f"{label}.tsv", "--out", f"{label}.md", "--tsv", "rows.tsv"])
            self.assertIn("1 program-configs, 1 programs, of 1 measured. Unlisted decompile errors: 0.",
                          Path("a.md").read_text())
            self.assertIn("1 with a MAIN-only decompile error", Path("b.md").read_text())
            self.assertIn("MAIN reproduces the listed missing calls in 0 of 1", Path("b.md").read_text())
            self.assertIn("\treal gap\t", Path("rows.tsv").read_text())

    def test_class2_report_per_list_and_unknown_probes(self):
        with TemporaryDirectory() as tmp, chdir(tmp), redirect_stdout(StringIO()):
            Path("list.tsv").write_text("header\nsuite\ta\tO2g1\t1\n")
            hit = [2, 1, "", 0]
            rows = [["suite", name, "O2g1", "real gap", "fewer calls", 1, ["f"], main, None, hit]
                    for name, main in (("a", 1), ("b", 1), ("c", None))]
            shard = {"rows": rows, "stats": {}, "seen": [r[:3] for r in rows[:2]], "details": [],
                     "attempts": {"O2g1 main unknown": 3}, "retries": [["suite", "a", "O2g1", None, hit]]}
            Path("data.json").write_text(json.dumps(shard))
            cmd_report(["data.json", "--rows", "list.tsv", "--out", "report.md", "--tsv", "rows.tsv"])
            report = Path("report.md").read_text()
            self.assertIn("2 program-configs, 2 programs, of 2 measured", report)
            self.assertIn("0 where main has none, 1 where main is unknown", report)
            self.assertIn("main 0 known (3 unknown)", report)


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
