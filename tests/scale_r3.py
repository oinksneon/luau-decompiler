"""Compare doubling series on the same runner. See docs/TESTING.md, Scaling."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import random
import re
import subprocess
import sys
import time
from typing import Callable

import pluau
import stress_r1 as stress
from harness_r3 import compile_src, load_cases

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bundle.luaubc import Chunk


def cb(n):
    body = "".join(f"if x == {i} then r = r + {i} end\n" for i in range(n))
    return ("local function f(x, y)\nlocal r = 0\n" + body +
            "return r\nend\nprint(f(3, true), f(77, false), f(-1, nil))")


def folded(n, block):
    body = "".join(("acc = acc + T." if i % 7 else "acc = acc * 1.0000001 - T.")
                   + "abc"[i % 3] + "\n" for i in range(n))
    return ("local T = {a = 1, b = 2, c = 3}\nlocal function f(c)\nlocal acc = 0\n"
            + block + "\n" + body + "end\nreturn acc\nend\nprint(f(true), f(false))")


def de(n):
    return "local s = 0\n" + "".join(
        f"do local j = 0 while j < {i % 3 + 1} do j = j + 1 s = s + j end end\n"
        for i in range(n)) + "print(s)"


def dn(n):
    lines = [f"local function step{i}(value)" for i in range(1, n + 1)]
    lines.append("value = (value + 1) % 100003\nreturn value\nend")
    lines.extend(f"return step{i+1}(value + {i}) * 1\nend" for i in reversed(range(1, n)))
    return "\n".join(lines + ["print(step1(7), step1(11))"])


def dv(n):
    names = [f"g{i}" for i in range(n)]
    return "".join(f"{g} = {i}\n" for i, g in enumerate(names)) + "local x = " + " and ".join(names) + "\nprint(x)"


def nested_captures(n):
    # Keep CY's folded initializer but remove its final store: each break
    # must exhaust the same tail. Separate guards to avoid one long or-chain.
    path = Path(__file__).parent / "regress.d/0026-capture-lifetime.luau"
    [(_, source)] = load_cases(path, "CY_loop_capture_after_folded_initializer")
    marker = "\nend\nacc = {3, 2, 1}\n"
    assert source.count(marker) == 1, "Expected one final store in CY_loop_capture_after_folded_initializer"
    loop, suffix = source.split(marker)
    guards = "G.n += 1\nif G.stop then break end\n" * n
    tail = "G.n += 1\n" * n
    return loop + "\n" + guards + "end\n" + tail + suffix


def many_captured(n):
    # Each later write forces a distinct by-reference capture in the same loop.
    body = "".join(f"local x{i} = values[{i}]\nout[{i}] = function() return x{i} end\nx{i} += step\n"
                   for i in range(1, n + 1))
    return "local values, count, step = ...\nlocal out = {}\nfor i = 1, count do\n" + body + "end\nreturn out"


def deinline_methods(n):
    # Each method's table store shares its header line; only the two mirror calls are inlined.
    lines = ["local M = {}", "local function mirror(v)", "\tlocal w = v * 2", "\treturn w + 1", "end"]
    for i in range(n):
        lines += [f"function M.f{i}(t, a)", "\tlocal s = 0", "\tfor k = 1, #t do",
                  f"\t\tif t[k] > a then s += t[k] * {i + 1} else s -= k end",
                  "\tend", f"\treturn s, t.name{i}", "end"]
    lines += ["local function useMirror(a)", "\tlocal x = mirror(a)", "\tlocal y = mirror(x)",
              "\treturn x, y", "end", "return useMirror, M"]
    return "\n".join(lines) + "\n"


def inline(n, seed=0):
    # Preserve scale2's template weights and PRNG order.
    templates = [
        "return a * {c} + b", "return a * {c} + b", "local t = a + {c} return t * b",
        "if a > {c} then return a - b end return b", "return (a + b) % {c2}",
        "local s = 0 for j = 1, a do s += j * {c} end return s + b",
        "return math.max(a, {c}) + b", "return a .. '' == '{c}' and b or a",
    ]
    rng = random.Random(seed * 7919 + n)
    lines = []
    for i in range(n):
        template = rng.choice(templates)
        c = rng.choice([1, 2, 3, i % 7 + 1])
        lines.append(f"local function f{i}(a, b)\n\t" + template.format(c=c, c2=c+2) + "\nend")
    for j in range(n // 2):
        calls = [f"f{rng.randrange(n)}({rng.choice(['x, y', 'y, x', 'x + y, x', 'x, x * y'])})"
                 for _ in range(rng.randint(1, 4))]
        body = ("local r = 0\n" + "".join(f"\tr += {call}\n" for call in calls) + "\treturn r"
                if rng.random() < 0.3 else "return " + " + ".join(calls))
        lines.append(f"local function g{j}(x, y)\n\t{body}\nend")
    lines.append("local total = 0")
    lines.extend(f"do local ok, r = pcall(g{j}, {j % 5}, {j % 3 + 1}) "
                 "if ok and type(r) == 'number' then total += r end end" for j in range(n // 2))
    return "\n".join(lines + ["print(total)", "return total"])


def varint(n):
    return bytes([n]) if n < 128 else bytes([128 | (n & 127)]) + varint(n >> 7)


def backward_chain(bc, depth):
    # R6: source nesting cannot reach these depths. Insert unused leaf copies
    # before the original leaf, shifting both child and DUPCLOSURE references.
    chunk = Chunk(bc)
    leaf, main = chunk.protos
    assert chunk.main == 1 and not leaf.children and main.children == [0]
    assert not leaf.closure_offsets and all(bc[pos] == 0 for pos in main.closure_offsets)

    def link(p, child):
        prefix = bc[p.start:p.child_offset]
        for pos in reversed(p.closure_offsets):
            offset = pos - p.start
            prefix = prefix[:offset] + varint(child) + prefix[offset+1:]
        return prefix + b"\x01" + varint(child) + bc[p.child_end:p.end]

    return (bc[:chunk.count_offset] + varint(depth + 2) + bc[leaf.start:leaf.end]
            + b"".join(link(leaf, i) for i in range(depth)) + link(main, depth) + varint(depth + 1))


def table(n, kind):
    items = [f"k{i}=x" if kind == "hash" or (kind == "mixed" and i % 2) else "x"
             for i in range(n)]
    return "local x = ...\nreturn {" + ",".join(items) + "}"


def split_setlist(n):
    # Four hash slots guarantee only three fields. The fourth store from a lower
    # register cuts markConstructors before SETLIST. Keep each rejoin list short.
    return "local x, sink, c = ...\n" + "if c then sink({a=x, b=x, c=x, d=x, 1, 2, 3}) end\n" * n


def split_setlist_tail(n):
    return "return {if flag then 1 else {id = 1}," + ",".join(map(str, range(2, n + 1))) + "}"


def upvalues(n):
    names = [f"x{i}" for i in range(n)]
    return ("local " + ", ".join(names) + " = ...\nreturn function()\nreturn "
            + " + ".join(names) + "\nend")


def elseif_locals(n):
    arms = [f"x == {i} then local y = f(x) r = y + y" for i in range(n)]
    return "local x, f = ...\nlocal r = 0\nif " + "\nelseif ".join(arms) + "\nend\nreturn r"


@dataclass(frozen=True)
class Family:
    source: Callable[[int], str]
    start: int
    cap: int
    issue: int | None = None
    expected: str = "linear"
    configs: tuple[tuple[int, int], ...] = ((2, 0), (1, 2))


# Size limits, not timeouts. Some compiler limits are much lower than the
# size needed for seconds of CPU (registers, active locals, parser depth).
FAMILIES = {
    "cb": Family(cb, 250, 4000, 11),
    "db": Family(lambda n: folded(n, "if c then"), 250, 8000, 29),
    "de": Family(de, 125, 2000, 32),
    "du": Family(lambda n: "print(#{function() end})", 2048, 32768),
    "dn": Family(dn, 4, 32, 41),
    "dq": Family(lambda n: 'local s = "' + "ab" * (n // 2) + '"\nprint(#s, string.sub(s, 1, 3))', 4000, 64000),
    "ds": Family(lambda n: folded(n, "do"), 250, 32000),
    "dv": Family(dv, 32, 512),
    "straight": Family(lambda n: "local function f(t)\n" + "t.x += 1\n" * n + "end\nreturn f", 256, 32768),
    "locals": Family(stress.do_blocks, 128, 4096, 108),
    "nested_if": Family(stress.source_nesting_locals, 12, 192),
    "elseif": Family(stress.elseif_chain, 50, 800),
    "logic": Family(stress.and_chain, 32, 512),
    "concat": Family(lambda n: "local x = ...\nreturn " + " .. ".join(["x"] * n), 15, 240),
    "closures": Family(stress.many_closures, 64, 2048),
    "nested_functions": Family(lambda n: "return function()\n" * n + "return 1\n" + "end\n" * n, 8, 128, 95),
    # Crosses the 16-bit jump range at the cap, so the compiler inserts JUMPX trampolines (#58).
    "guards": Family(lambda n: stress.guards_plain("while", n), 125, 16000),
    "line": Family(lambda n: "local x = ...; return x" + " + x" * n, 25, 200),
    "functions": Family(lambda n: "local t = {}\n" + "".join(
        f"function t.f{i}(x) return x + {i} end\n" for i in range(n)) + "return t", 128, 4096),
    "constants": Family(lambda n: "".join(f"print('constant{i}')\n" for i in range(n)), 256, 65536),
    "expression": Family(lambda n: "return " + "f(" * n + "x" + ")" * n, 12, 192),
    **{kind: Family(lambda n, k=kind: table(n, k), 256, 65536, 97 if kind == "mixed" else None)
       for kind in ("array", "hash", "mixed")},
    **{f"inline{seed}": Family(lambda n, s=seed: inline(n, s), 16, 128, 64) for seed in range(5)},
    "concat_calls": Family(lambda n: "local f = ...\nreturn " + " .. ".join(f"f({i})" for i in range(n)), 12, 192),
    "upvalues": Family(upvalues, 12, 192),
    "fields": Family(lambda n: "local t = ...\nreturn t" + ".child" * n, 12, 192),
    "methods": Family(lambda n: "local t = ...\nreturn t" + ":next()" * n, 6, 96),
    "comparisons": Family(lambda n: "local x = ...\nreturn " + " and ".join(
        f"x ~= {i}" for i in range(n)), 32, 512),
    "repeat_break": Family(lambda n: "local x, f = ...\n" +
        "repeat x = f(x) if x < 0 then break end until x == 0\n" * n + "return x", 32, 512),
    "interpolation": Family(lambda n: "local x = ...\nreturn `" + "a{x}" * n + "`", 12, 192),
    # Stable takes over 25 seconds at depth 32, before adaptive stopping can react.
    "nested_tables": Family(lambda n: "local x = ...\nreturn " + "{child=" * n + "x" + "}" * n, 6, 24),
    "selects": Family(lambda n: "local s = 0\n" + "s += select(1, ...)\n" * n + "return s", 64, 1024),
    "elseif_locals": Family(elseif_locals, 32, 512),
    "returns": Family(lambda n: "local x = ...\n" + "".join(
        f"if x == {i} then return {i} end\n" for i in range(n)) + "return -1", 64, 1024),
    "nested_captures": Family(nested_captures, 64, 1024),
    "many_captured": Family(many_captured, 12, 192),
    "deinline_methods": Family(deinline_methods, 32, 512, 192, configs=((2, 1), (2, 2))),
    "split_setlist": Family(split_setlist, 250, 1000, configs=((1, 1), (2, 1))),
    "split_setlist_tail": Family(split_setlist_tail, 5000, 20000, configs=((1, 1), (2, 1))),
}
SCREEN = {"cb": 1000, "db": 1000, "de": 500, "du": 8192, "dn": 16, "dv": 128, "straight": 1024, "guards": 16000}
LIMIT = {"linear": 1.3}


def git(*args):
    return subprocess.check_output(["git", *args])


def resolve(spec):
    ref, _, path = spec.rpartition(":")
    pattern = r"[a-zA-Z0-9_][a-zA-Z0-9_.-]*(?:/[a-zA-Z0-9_][a-zA-Z0-9_.-]*)*"
    if not re.fullmatch(pattern, path) or (":" in spec and not re.fullmatch(pattern, ref)):
        raise ValueError("Expected a repository PATH or REF:PATH")
    if ref:
        git("check-ref-format", "--allow-onelevel", ref)
        git("fetch", "--no-tags", "origin", ref)
    sha = git("rev-parse", "--verify", ("FETCH_HEAD" if ref else "HEAD") + "^{commit}").decode().strip()
    source = git("cat-file", "blob", f"{sha}:{path}")
    return {"spec": spec, "commit": sha, "sha256": hashlib.sha256(source).hexdigest()}, source


class Runner:
    def __init__(self, source):
        self.vm = pluau.Lua()
        self.vm.globals().set("DEC", self.vm.load_chunk(source.decode(), name="=dec")()[0])
        self.collect = self.vm.load_chunk('collectgarbage("collect")')
        self.call = self.vm.load_chunk("""
            local bc = ...
            local text = DEC.decompile(bc, {header=false})
            return text, DEC.lastErrorCount
        """)

    def run(self, bc):
        chunk = self.vm.create_string(bc)
        self.collect()
        start = time.process_time()
        text, errors = self.call(chunk)
        cpu = time.process_time() - start
        output = text.as_bytes()
        if errors or not output or cpu <= 0:
            raise ValueError(f"Invalid decompilation: errors={errors}, bytes={len(output)}, cpu={cpu}")
        return cpu, output


def measure(runners, bc, at_cap, previous_cpu):
    order = list(range(len(runners)))
    samples = [[] for _ in runners]
    outputs = [runner.run(bc)[1] for runner in runners]  # Warm-up, excluded from minima.

    def run_round():
        for i in order:
            cpu, output = runners[i].run(bc)
            samples[i].append(cpu)
            if outputs[i] != output:
                raise ValueError("Unstable decompiler output")
        order.append(order.pop(0))

    for _ in range(3):
        run_round()
    # Freeze the stopping decision before refining the final minima.
    cpu = min(samples[0])
    final = at_cap or (previous_cpu is not None and (cpu >= 2 or cpu * (cpu / previous_cpu) > 4))
    if final and max(min(times) for times in samples) <= 10:
        for _ in range(6):
            run_round()
    builds = [{"cpu": min(times), "samples": times, "bytes": len(text), "equal": text == outputs[0],
               "sha256": hashlib.sha256(text).hexdigest()} for times, text in zip(samples, outputs)]
    return builds, final


def series(name, opt, debug, runners, screen):
    family = FAMILIES[name]
    n = family.start
    points = []
    cap = SCREEN[name] if screen else family.cap
    while n <= cap:
        print(f"{name} O{opt}g{debug} n={n}", flush=True)
        source = family.source(n)
        bc = compile_src(source, opt, debug)
        if not bc or not bc[0]:
            raise ValueError(f"Compilation failed: {bc[1:160]!r}")
        if name == "du":
            bc = backward_chain(bc, n)
        previous_cpu = points[-1]["builds"][0]["cpu"] if len(points) >= 2 else None
        builds, final = measure(runners, bc, n * 2 > cap, previous_cpu)
        if points:
            for current, previous in zip(builds, points[-1]["builds"]):
                for key in ("cpu", "bytes"):
                    current[key + "_ratio"] = current[key] / previous[key]
        points.append({"n": n, "bytecode": len(bc), "source": len(source.encode()), "builds": builds})
        if final:
            break
        n *= 2
    return {"family": name, "config": f"O{opt}g{debug}", "points": points}


def verdict(points, index, family, identical=False):
    def exponent(i, key):
        return math.log2(points[-1]["builds"][i][key] / points[-3]["builds"][i][key]) / 2

    last = points[-1]["builds"]
    ratio = last[index]["cpu"] / last[0]["cpu"]
    base, candidate = (exponent(i, "cpu") for i in (0, index))
    base_output, output = (exponent(i, "bytes") for i in (0, index))
    failures = []
    if not identical and ratio > 1.05 and candidate - base > 0.15:
        failures.append("slope")
    if not identical and ratio > 1.10:
        failures.append("time")
    previous = points[-2]["builds"]
    base_inc, inc = (last[i]["bytes"] - previous[i]["bytes"] for i in (0, index))
    delta = output - base_output
    if not last[index]["equal"] and delta > 0.15 and (inc > 1.05 * base_inc or delta > 0.5):
        failures.append("bytes-slope")
    relative = bool(failures)
    # CPU may grow like the compiled bytecode itself (crossing Luau's JUMPX threshold adds trampolines to each guard).
    bytecode = math.log2(points[-1]["bytecode"] / points[-3]["bytecode"]) / 2
    if candidate > max(LIMIT[family.expected], bytecode + 0.15):
        failures.append("class")
    # Output may grow like the source text itself (nested_if indents one tab per level, so its source is quadratic).
    source = math.log2(points[-1]["source"] / points[-3]["source"]) / 2
    if output > max(LIMIT["linear"], source + 0.05):
        failures.append("bytes")
    status = "FAIL" if failures else "PASS"
    if family.issue and not relative:
        status = "X" + status
    return status, failures, base, candidate, base_output, output, ratio


def report(files):
    shards = [json.loads(path.read_text()) for path in files]
    builds = shards[0]["builds"]
    rows = [row for shard in shards for row in shard["rows"]]
    expected = {(name, f"O{opt}g{debug}") for name in shards[0]["names"]
                for opt, debug in FAMILIES[name].configs}
    if (any(s["builds"] != builds or s["names"] != shards[0]["names"] for s in shards)
            or len(rows) != len(expected) or {(r["family"], r["config"]) for r in rows} != expected):
        raise ValueError("Missing, duplicate or incompatible scaling results")
    failed = False
    lines = []
    for index in range(1, len(builds)):
        identical = builds[0]["sha256"] == builds[index]["sha256"]
        if identical:
            lines.append("A/A: identical build bytes; relative timing differences are noise.")
        for role, build in (("Base", builds[0]), ("Candidate", builds[index])):
            lines.append(f"- {role}: `{build['spec']}` @ `{build['commit']}` (sha256 `{build['sha256'][:12]}`)")
        lines += ["", "| Family | Config | Max n | CPU p base | CPU p cand | CPU q | Bytes p base | Bytes p cand | Output | Verdict |",
                  "|---|---|---:|---:|---:|---:|---:|---:|---|---|"]
        details = []
        for row in sorted(rows, key=lambda r: (r["family"], r["config"])):
            name, cfg, points = row["family"], row["config"], row["points"]
            status, reasons, b, c, ob, oc, q = verdict(points, index, FAMILIES[name], identical)
            failed |= status == "FAIL"
            last = points[-1]
            equal = "same" if last["builds"][index]["equal"] else "DIFF"
            issue = FAMILIES[name].issue
            label = f"{name} #{issue}" if issue else name
            lines.append(f"| {label} | {cfg} | {last['n']} | {b:.3f} | {c:.3f} | {q:.3f} | "
                         f"{ob:.3f} | {oc:.3f} | {equal} | {status} {', '.join(reasons)} |")
            for point in points[1:]:
                base, cand = point["builds"][0], point["builds"][index]
                details.append(f"| {name} | {cfg} | {point['n']} | {base['cpu_ratio']:.3f} | "
                               f"{cand['cpu_ratio']:.3f} | {base['bytes_ratio']:.3f} | {cand['bytes_ratio']:.3f} |")
        lines += ["", "<details><summary>Per-doubling ratios</summary>", "",
                  "| Family | Config | n | CPU base | CPU cand | Bytes base | Bytes cand |",
                  "|---|---|---:|---:|---:|---:|---:|", *details, "", "</details>", ""]
    Path("scaling.md").write_text("\n".join(lines))
    return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", nargs="+", type=Path)
    parser.add_argument("--base")
    parser.add_argument("--candidates")
    parser.add_argument("--families", default="all")
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    args = parser.parse_args()
    if args.report:
        return report(args.report)
    if not args.base or not args.candidates or not args.candidates.split() or not 0 <= args.shard < args.shards <= 4:
        parser.error("Expected base, candidates and a valid shard")
    screen = args.families == "screen"
    names = list(SCREEN) if screen else list(FAMILIES) if args.families == "all" else args.families.replace(",", " ").split()
    if not names or len(set(names)) != len(names) or set(names) - FAMILIES.keys():
        parser.error("Expected all, screen or unique names from: " + ", ".join(FAMILIES))
    builds, runners = [], []
    for spec in [args.base, *args.candidates.split()]:
        info, source = resolve(spec)
        builds.append(info)
        runners.append(Runner(source))
    rows = [series(name, opt, debug, runners, screen) for name in names[args.shard::args.shards]
            for opt, debug in FAMILIES[name].configs]
    Path(f"scale-{args.shard}.json").write_text(json.dumps({"builds": builds, "names": names, "rows": rows}))


if __name__ == "__main__":
    sys.exit(main())
