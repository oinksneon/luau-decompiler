"""gate_r1.py BUILD TAG [--fuzz1 S0:N] [--fuzz2 S0:N] [--fuzz3b S0:N] [--fuzz3a2 S0:N] [--fuzz4 S0:N] [--chunk N] [--jobs N] [--no-robust] [--fb]
Full correctness gate, parts run in parallel (correctness only -- never benchmark while this runs):
  suite   harness_r3 BUILD all.luau normal forced roblox       (all.luau rebuilt from hand_r1+hand_r2+regress)
  seeds   seeds_r1 BUILD <38 historical fuzz_r1 seeds> --modes normal,forced
  fuzz1   fuzz_r1 BUILD in chunks, modes normal forced roblox
  fuzz2   fuzz_r2 BUILD in chunks, modes normal forced roblox
  fuzz4   fuzz_r4 BUILD in chunks, modes normal forced roblox (opt-in)
  robust  memwatch_r1 2500 MB + robust_r2 BUILD all.luau, split into --robust-shards N parallel parts (default 6)
  --robust-lanes N  stripe each selected robustness shard over N workers (default 1)
  style   style_r1 BUILD style.luau (readability assertions + behaviour, normal mode)
  style_forced  style_dispatch BUILD style_forced.luau (forced mode)
  modules  modules/harness_ck harness BUILD modules/regress_modules.luau normal forced roblox
  stress  stress_r1 BUILD --modes normal,roblox (programs near Luau's local / nesting limits)
  fbcount fallback count over all.luau (no new fallbacks) [+ the fuzz1 range with --fb] (normal mode)
  --known FILE  allow exact failure keys with bug references (see docs/TESTING.md)
  --speed REF1,REF2  after everything else: speedtest_r1 REF1 REF2 BUILD (interleaved timing; log_speed_<TAG>.txt)
Raw logs: gate_<TAG>/<part>.txt (pluau's 'Lua VM is being closed' noise removed). Summary: log_gate_<TAG>.txt.
Verdict PASS only if every part printed '# COMPLETE' and there is no new failure other than 'badtest' (the original
program itself fails to run, e.g. a non-terminating generated program); badtests are listed separately."""
import argparse, json, sys, os, re, shutil, subprocess, time, hashlib, concurrent.futures as cf
from collections import Counter
from pathlib import Path
from failure_keys import differential_key, read_known
import suite_files

SEEDS = "5 26 62 65 67 74 78 93 96 125 142 147 162 194 200 203 208 226 234 297 300 329 422 425 436 469 486 496 597 " \
        "832 1045 1215 1242 1427 1462 1529 1566 2361".split()

def positive(value):
    if int(value) < 1:
        raise argparse.ArgumentTypeError("must be positive")
    return int(value)


parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("build")
parser.add_argument("tag")
for name, default in (("fuzz1", "5000:300"), ("fuzz2", "350:200"), ("fuzz3b", "0"), ("fuzz3a2", "0"), ("fuzz4", "0")):
    parser.add_argument("--" + name, default=default, metavar="S0:N")
for name, default in (("chunk", 100), ("jobs", 9), ("suite-shards", 1), ("robust-shards", 6),
                      ("robust-lanes", 1), ("groups", 1)):
    parser.add_argument("--" + name, type=positive, default=default)
parser.add_argument("--robust-subset", type=int)
parser.add_argument("--no-robust", action="store_true")
parser.add_argument("--fb", action="store_true")
parser.add_argument("--speed", default="")
parser.add_argument("--frozen", type=Path)
parser.add_argument("--known", type=Path)
parser.add_argument("--skip", default="")
parser.add_argument("--fixed", action="store_true")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--list-parts", action="store_true")
mode.add_argument("--only")
mode.add_argument("--summarize", action="store_true")
args = parser.parse_args()
if not re.fullmatch(r"[A-Za-z0-9_.-]+", args.tag):
    parser.error("tag must contain only letters, digits, dots, underscores or hyphens")
if args.robust_subset is not None and not 0 <= args.robust_subset <= args.robust_shards:
    parser.error("--robust-subset must be between 0 and --robust-shards")
f1, f2, f3b, f3a2 = args.fuzz1, args.fuzz2, args.fuzz3b, args.fuzz3a2
build, tag = os.path.abspath(args.build), args.tag
source = args.frozen.resolve() if args.frozen else Path(".")
try:
    known = read_known(args.known)
except (OSError, ValueError) as e:
    parser.error(str(e))
os.chdir(Path(__file__).resolve().parent)
py = sys.executable
logdir = Path(f"gate_{tag}")
suite = logdir / "all.luau" if args.frozen else Path("all.luau")
parts = {}
weights = {}
skip = {name.strip() for name in args.skip.split(",") if name.strip()}


def add(name, weight, *cmd):
    if name in skip:
        skip.remove(name)
        return
    parts[name] = [py, *map(str, cmd)]
    weights[name] = weight


def seed_range(spec):
    if spec == "0":
        return 0, 0
    if not re.fullmatch(r"\d+:\d+", spec):
        parser.error(f"expected S0:N or 0, got {spec!r}")
    return tuple(map(int, spec.split(":")))


nsh = args.robust_shards
lanes = args.robust_lanes
lane_groups = {}
no_robust = args.no_robust or args.robust_subset == 0
# Scheduling estimates in seconds, scaled from 24 robustness and 8 suite shards.
if not no_robust:
    for k in range(args.robust_subset or nsh):
        shard = f"robust_{k}"
        cmd = ("memwatch_r1.py", "2500", py, "robust_r2.py", build, suite, "--shard", f"{k}/{nsh}")
        if shard in skip:
            skip.remove(shard)
            continue
        if lanes == 1:
            add(shard, 60000 / nsh, *cmd)
            continue
        lane_groups[k] = [f"{shard}_lane_{i}" for i in range(lanes)]
        for i, name in enumerate(lane_groups[k]):
            if name in skip:
                parser.error(f"cannot skip individual lane {name}; skip {shard} instead")
            add(name, 60000 / nsh / lanes, *cmd, "--lane", f"{i}/{lanes}")
for k in range(args.suite_shards):
    shard = ["--shard", f"{k}/{args.suite_shards}"] if args.suite_shards > 1 else []
    add(f"suite_{k}" if shard else "suite", 1100 / args.suite_shards, "harness_r3.py", build, suite,
        "normal", "forced", "roblox", *shard)
add("seeds", 20, "seeds_r1.py", build, *SEEDS, "--modes", "normal,forced")
for gen, spec, cost in (("fuzz_r1", f1, 115), ("fuzz_r2", f2, 185), ("fuzz_r3b", f3b, 650),
                        ("fuzz_r3a2", f3a2, 360), ("fuzz_r4", args.fuzz4, 80)):
    start, count = seed_range(spec)
    for a in range(start, start + count, args.chunk):
        size = min(args.chunk, start + count - a)
        add(f"{gen}_{a}", cost * size / 100, f"{gen}.py", build, a, size, "normal", "forced", "roblox")
if (source / "style.luau").exists():
    add("style", 1, "style_r1.py", build, source / "style.luau")
if not args.frozen or (source / "style_forced.luau").exists():
    add("style_forced", 0.25, "style_dispatch.py", build, source / "style_forced.luau")
if not args.frozen or (source / "modules/regress_modules.luau").exists():
    add("modules", 1.3, "modules/harness_ck.py", "harness", build, source / "modules/regress_modules.luau",
        "normal", "forced", "roblox")
if not args.frozen or (source / "frames_f0b.luau").exists():
    add("frames_f0b", 3, "frames_f0b_gate.py", build, source / "frames_f0b.luau")
add("stress", 40, "stress_r1.py", build, "--modes", "normal,roblox")
s0, n = seed_range(f1) if args.fb else (0, 0)
add("fbcount", 180 + 170 * n / 100, "fbcount_r2.py", build, s0, n, "--tests", suite)
if skip:
    print(f"warning: --skip names not defined: {', '.join(sorted(skip))}", file=sys.stderr)
if not parts:
    parser.error("no parts selected")
if args.list_parts:
    groups = [[] for _ in range(min(args.groups, len(parts)))]
    loads = [0] * len(groups)
    for name in sorted(parts, key=weights.get, reverse=True):
        i = loads.index(min(loads))
        groups[i].append(name)
        loads[i] += weights[name]
    print(json.dumps({"parts": [{"name": name, "weight": weights[name]} for name in parts],
                      "groups": [{"id": i, "parts": ",".join(group)} for i, group in enumerate(groups)]}))
    sys.exit(0)

selected = list(parts) if args.only is None else list(dict.fromkeys(args.only.split(",")))
for name in selected:
    if name not in parts:
        parser.error(f"unknown part: {name!r}")
if not args.summarize:
    if not args.only and logdir.exists():
        shutil.rmtree(logdir)
    logdir.mkdir(exist_ok=True)
    if args.only:
        for name in selected:
            for suffix in (".txt", ".meta.json"):
                (logdir / (name + suffix)).unlink(missing_ok=True)
            if "--lane" in parts[name]:
                (logdir / f"{name}.rss.tsv").unlink(missing_ok=True)

build_sha = hashlib.sha256(Path(build).read_bytes()).hexdigest()
suite_text = suite_files.suite_text(source)
ncases = len(re.findall(r"^--== ", suite_text, flags=re.M))
if not args.summarize:
    # Other gates may be reading the live suite.
    tmp = suite.with_suffix(f".luau.tmp{os.getpid()}")
    tmp.write_text(suite_text)
    tmp.replace(suite)


# Different runners can check out identical inputs in different directories.
normalized = {py: "<python>", build: "<build>",
              str(suite): "suite:" + hashlib.sha256(suite_text.encode()).hexdigest()}
extra_suites = {}
for name in ("style", "style_forced", "frames_f0b"):
    if name in parts:
        style = source / f"{name}.luau"
        extra_suites[name] = style
        normalized[str(style)] = name + ":" + hashlib.sha256(style.read_bytes()).hexdigest()
if "modules" in parts:
    modules = source / "modules/regress_modules.luau"
    extra_suites["modules"] = modules
    digest = hashlib.sha256(modules.read_bytes())
    for fixture in sorted(modules.with_suffix(".modules").glob("*.luau")):
        digest.update(fixture.name.encode() + b"\0" + hashlib.sha256(fixture.read_bytes()).digest())
    normalized[str(modules)] = "modules:" + digest.hexdigest()


def fingerprint(cmd):
    canonical = [normalized.get(arg, arg) for arg in cmd]
    return hashlib.sha256(json.dumps(canonical).encode()).hexdigest()


def run(name):
    cmd = parts[name]
    t0 = time.time()
    env = None
    if "--lane" in cmd:
        env = dict(os.environ, GATE_LANE_RSS=str(logdir / f"{name}.rss.tsv"))
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace", env=env)
    text = "\n".join(l for l in (p.stdout + p.stderr).splitlines() if l.strip() != "Lua VM is being closed")
    (logdir / f"{name}.txt").write_text(text + "\n")
    seconds = time.time() - t0
    if args.only:
        meta = {"rc": p.returncode, "seconds": seconds, "cmd": cmd,
                "build_sha256": build_sha, "fingerprint": fingerprint(cmd)}
        (logdir / f"{name}.meta.json").write_text(json.dumps(meta))
        print(f"{name} rc={p.returncode} {seconds:.1f}s", flush=True)
    return name, p.returncode, seconds, text


def read_result(name):
    try:
        text = (logdir / f"{name}.txt").read_text()
        meta = json.loads((logdir / f"{name}.meta.json").read_text())
        if not isinstance(meta, dict) or meta.get("build_sha256") != build_sha:
            return name, 1, 0, f"FAIL stale {name}: build sha256 differs"
        if meta.get("fingerprint") != fingerprint(parts[name]):
            return name, 1, 0, f"FAIL stale {name}: command or suite differs"
        return name, int(meta["rc"]), float(meta["seconds"]), text
    except FileNotFoundError as e:
        return name, 1, 0, f"FAIL missing {e.filename}"
    except (OSError, ValueError, KeyError, TypeError) as e:
        return name, 1, 0, f"FAIL invalid result: {e}"


t0 = time.time()
if args.summarize:
    results = [read_result(name) for name in parts]
else:
    if args.fixed:
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run, selected))
        peak = min(args.jobs, len(selected))
    else:
        import resources_r1
        log = None if args.only else lambda m: print("# " + m, flush=True)
        results = resources_r1.run_adaptive(selected, run, max_jobs=args.jobs, log=log)
        peak = resources_r1.run_adaptive.peak
    if args.only:
        sys.exit(0 if len(results) == len(selected) else 1)
    print(f"# peak parallel parts: {peak}", flush=True)
    by_name = {result[0]: result for result in results}
    results = [by_name.get(name, (name, 1, 0, "FAIL missing worker result")) for name in parts]
summary = [f"# gate_r1 build={os.path.basename(build)} sha256={build_sha} "
           f"tag={tag} cases={ncases} fuzz1={f1} fuzz2={f2} fuzz3b={f3b} fuzz3a2={f3a2} "
           f"fuzz4={args.fuzz4} robust={not no_robust} python={sys.version.split()[0]}"]
ok = True
badtests = []
xfail = set()
completed = set()
expected_shards = {}
expected_lanes = {}
lane_counts = {}
if lane_groups:
    import harness_r3 as H
    from robust_inputs import expected_inputs

    recount_start = time.perf_counter()
    cases = H.parse_cases(suite_text)
    for k, names in lane_groups.items():
        expected_shards[k], striped = expected_inputs(cases[k::nsh], lanes)
        for i, name in enumerate(names):
            expected_lanes[name] = i, striped[i]
    summary.append(f"# robust input recount: {time.perf_counter() - recount_start:.3f}s")


def failure_key(name, line):
    if name == "modules" or name.startswith(("suite", "fuzz_")):
        family = "suite" if name.startswith("suite") else name.rsplit("_", 1)[0]
        return differential_key(family, line)
    elif name in ("style", "style_forced"):
        m = re.match(r"FAIL (.+? O\dg\d) ", line)
        if m:
            return name + " " + m[1]
    elif name == "seeds":
        m = re.match(r"FAIL seed=(\d+) ", line)
        if m:
            return "seeds " + m[1]
    elif name == "stress":
        m = re.match(r"FAIL \[(\w+)\] (\S+) n=(\d+) (O\dg\d) ", line)
        if m:
            return f"stress {m[2]} {m[3]} {m[4]} {m[1]}"
    elif name.startswith("robust_"):
        m = re.match(r"TRUNC ACCEPTED (.+?) (O\dg\d) (\d+) /", line)
        if m:
            return f"robust {m[1]} {m[2]} trunc {m[3]}"
        m = re.match(r"NONSTRING ERROR flip (\S+)", line)
        if m:
            return f"robust {m[1]} flip"
        m = re.match(r"NONSTRING ERROR (\S+) (\d+)", line)
        if m:
            return f"robust {m[1]} nonstring {m[2]}"
    return None


def covered(key):
    """Only report XPASS for keys in completed shards and selected seed ranges."""
    family, _, rest = key.partition(" ")
    if family in extra_cases:
        if family == "modules":
            rest = rest.partition(" ")[2]
        return family in completed and rest.split(" O", 1)[0] in extra_cases[family]
    if family.startswith("fuzz_"):
        m = re.match(r"\[\w+\] (\d+) ", rest)
        if not m:
            return False
        for name in completed:
            if name.startswith(family + "_"):
                start, count = map(int, parts[name][3:5])
                if start <= int(m[1]) < start + count:
                    return True
        return False
    if family in ("suite", "robust", "fbcount"):
        if family == "suite":
            rest = rest.partition(" ")[2]
        case = rest.split(" O", 1)[0] if family != "robust" else rest.partition(" ")[0]
        if case not in case_numbers:
            return False
        if family == "suite" and args.suite_shards > 1:
            return f"suite_{case_numbers[case] % args.suite_shards}" in completed
        if family == "robust":
            return f"robust_{case_numbers[case] % nsh}" in completed
    if family == "seeds" and rest not in SEEDS:
        return False
    return family in completed


def lane_summary(text, lane, expected):
    rows = [line for line in text.splitlines() if line.startswith(("chunks=", "corruptions="))]
    if len(rows) != 2 or not re.fullmatch(
            r"chunks=\d+ truncations=\d+ accepted_truncations=\d+ ambiguous_autodetect=\d+\n"
            r"corruptions=\d+ decompiled=\d+ clean_errors=\d+ nonstring_errors=\d+ +\d+s", "\n".join(rows)):
        raise ValueError("missing or invalid lane summary")
    counts = Counter({key: int(value) for key, value in re.findall(r"(\w+)=(\d+)", " ".join(rows))})
    inputs = counts["chunks"], counts["truncations"], counts["corruptions"]
    if inputs != expected:
        raise ValueError(f"lane chunks/truncations/corruptions={inputs}, expected {expected}")
    for field, prefix in (("accepted_truncations", "TRUNC ACCEPTED "), ("nonstring_errors", "NONSTRING ERROR "),
                          ("ambiguous_autodetect", "AMBIGUOUS ")):
        if counts[field] != sum(line.startswith(prefix) for line in text.splitlines()):
            raise ValueError(f"{field} differs from lane log")
    if lane and counts["ambiguous_autodetect"]:
        raise ValueError("ambiguity checks belong to lane 0")
    flip_errors = len(re.findall(r"^NONSTRING ERROR flip ", text, re.M))
    if counts["decompiled"] + counts["clean_errors"] + flip_errors != counts["corruptions"]:
        raise ValueError("inconsistent lane corruption outcomes")
    if counts["accepted_truncations"] + counts["nonstring_errors"] - flip_errors > counts["truncations"]:
        raise ValueError("too many lane truncation failures")
    return counts


def judge(name, rc, dt, text):
    complete = "# COMPLETE" in text
    if name in expected_lanes:
        complete = text.splitlines().count("# COMPLETE") == 1
    elif complete and rc == 0:
        completed.add(name)
    real = []
    tracked = []

    def record(key, line):
        if key in known:
            xfail.add(key)
            if name in expected_lanes:
                tracked.append(f"XFAIL {name}: {key}")
        else:
            real.append(line)

    for line in text.splitlines():
        if line.startswith("BADTEST") or re.match(r"FAIL .*? O\dg\d (?:behaviour )?badtest\b", line):
            badtests.append(line)
        elif line.startswith(("FAIL", "TRUNC ACCEPTED", "NONSTRING")) or "MEMWATCH: killed" in line:
            record(failure_key(name, line), line)
    keep = [l for l in text.splitlines() if l.startswith(("SUMMARY", "still failing", "chunks=", "corruptions=", "#  MEM",
                                                           "# MEMWATCH")) or "decompilations use the state machine" in l]
    if name == "modules" and not all(f"SUMMARY [{mode}]" in text for mode in ("normal", "forced", "roblox")):
        real.append("modules: missing mode summary")
    if name == "style_forced" and "SUMMARY " not in text:
        real.append("style_forced: missing summary")
    if name == "frames_f0b" and "SUMMARY frames_f0b " not in text:
        real.append("frames_f0b: missing summary")
    if name == "seeds":
        m = re.search(r"^still failing: \[((?:\d+(?:, \d+)*)?)\]$", text, re.M)
        if not m:
            real.append("seeds: missing or invalid summary")
        elif m[1]:
            for seed in m[1].split(", "):
                record("seeds " + seed, "seeds still failing: " + seed)
    if name == "fbcount":
        m = re.search(r"^tests: (\d+) of", text, re.M)
        hits = re.findall(r"^[ \t]+tests:(.+)/(O\dg\d)$", text, re.M)
        if not m or int(m[1]) != len(hits):
            real.append("fbcount: missing summary or incomplete suite fallback list")
        for case, config in hits:
            key = f"fbcount {case} {config}"
            record(key, key + ": suite test uses the state machine")
    if name in expected_lanes:
        try:
            lane_counts[name] = lane_summary(text, *expected_lanes[name])
        except ValueError as e:
            real.append(f"{name}: {e}")
    elif name.startswith("robust"):
        m = re.search(r"accepted_truncations=(\d+).*\n.*nonstring_errors=(\d+)", text)
        counts = (len(re.findall(r"^TRUNC ACCEPTED ", text, re.M)), len(re.findall(r"^NONSTRING ERROR ", text, re.M)))
        if not m or tuple(map(int, m.groups())) != counts:
            real.append("robust: missing summary or incomplete failure list")
    status = "OK " if complete and not real and rc == 0 else "BAD"
    if name in expected_lanes and status == "OK ":
        completed.add(name)
    summary.append(f"{status} {name:14s} rc={rc} {dt:6.0f}s complete={complete} real_fails={len(real)} | " + " | ".join(keep))
    summary.extend("      " + l[:220] for l in real[:30])
    summary.extend("      " + line for line in tracked[:30])
    return status == "OK "


for result in results:
    ok = judge(*result) and ok
for k, names in lane_groups.items():
    shard = f"robust_{k}"
    failed = [name for name in names if name not in completed]
    if failed:
        summary.append(f"BAD {shard} failed or incomplete lanes: {', '.join(failed)}")
        ok = False
        continue
    counts = Counter()
    for name in names:
        counts.update(lane_counts[name])
    # Every lane compiled the same chunks; only the checks are partitioned.
    counts["chunks"] = lane_counts[names[0]]["chunks"]
    inputs = counts["chunks"], counts["truncations"], counts["corruptions"]
    if inputs != expected_shards[k]:
        summary.append(f"BAD {shard} chunks/truncations/corruptions={inputs}, expected {expected_shards[k]}")
        ok = False
        continue
    completed.add(shard)
    summary.append(f"OK  {shard} lanes={lanes} " + " ".join(f"{key}={value}" for key, value in counts.items()))
if args.known:
    case_numbers = {case.strip(): i for i, case in enumerate(re.findall(r"^--== (.+)$", suite_text, re.M))}
    extra_cases = {name: set(re.findall(r"^--== (.+?)\s*$", path.read_text(), re.M))
                   for name, path in extra_suites.items()}
    xpass = {key for key in known.keys() - xfail if covered(key)}
    summary.append(f"known failures: {len(xfail)} xfail, {len(xpass)} xpass")
    for label, keys in (("XFAIL", xfail), ("XPASS", xpass)):
        summary.extend(f"  {label} {key} # {known[key]}" for key in sorted(keys)[:30])
if badtests:
    summary.append(f"badtests (original program does not run; not decompiler failures): {len(badtests)}")
    summary += ["      " + l[:160] for l in sorted(set(badtests))[:20]]
summary.append(f"VERDICT {'PASS' if ok else 'FAIL'}  wall {time.time() - t0:.0f}s")
if args.speed and not args.summarize:
    refs = [os.path.abspath(b) for b in args.speed.split(",") if b]
    sp = subprocess.run([py, "speedtest_r1.py"] + refs + [build, "--rounds", "5", "--tests", str(suite)], capture_output=True, text=True, errors="replace")
    stext = "\n".join(l for l in (sp.stdout + sp.stderr).splitlines() if l.strip() != "Lua VM is being closed")
    open(f"log_speed_{tag}.txt", "w").write(stext + "\n")
    summary += [l for l in stext.splitlines() if l.startswith(("SPEED", "# speedtest"))]
summary.append("# COMPLETE")
open(f"log_gate_{tag}.txt", "w").write("\n".join(summary) + "\n")
print("\n".join(summary))
sys.exit(0 if ok else 1)
