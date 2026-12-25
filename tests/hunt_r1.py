"""Plan generator ranges, run cross-level checks and collect completed shard logs."""
import argparse
from collections import Counter
import importlib
import json
from pathlib import Path
import re

from failure_keys import differential_key, read_known


GENERATORS = ("fuzz_r1", "fuzz_r2", "fuzz_r3b", "fuzz_r3a2", "fuzz_r4", "fuzz_r5", "fuzz_r6", "fuzz_r7", "fuzz_r8", "fuzz_r8b", "fuzz_r9")
CROSS_CONFIGS = {f"O{o}g{g}->O{target}g{g}": (o, g, target)
                 for o, target in ((1, 2), (2, 1), (0, 1), (0, 2))
                 for g in ((2,) if o == 0 else (0, 1, 2))}
CROSS_MODES = ("normal", "roblox")


def cross_runner(build, modes, configs):
    # Only workers and the reducer need the VM, not plan or collect.
    import harness_r3 as H
    from triage_cases import cross_check

    dec = H.Decompiler(build)
    if "roblox" in modes:
        keep, offsets = H.code_offsets(Path(build).read_text())

    def results(src):
        originals = {}
        texts = {}
        for config in configs:
            o, g, target = CROSS_CONFIGS[config]
            for cfg in ((o, g), (target, g)):
                if cfg not in originals:
                    originals[cfg] = H.run_program(src, *cfg)
            ok, expected, bc = originals[o, g]
            valid, alternate, _ = originals[target, g]
            for mode in modes:
                if not ok or not valid:
                    status, got = "badtest", expected if not ok else alternate
                else:
                    if (mode, o, g) not in texts:
                        data = H.roblox_encode(bc, offsets(bc)) if mode == "roblox" else bc
                        texts[mode, o, g] = dec.decompile(data)
                    success, text, _ = texts[mode, o, g]
                    if success:
                        status, got = cross_check(text, target, g, expected, alternate)
                    else:
                        status, got = "decomp_error", text
                yield mode, config, status, (expected, alternate), got

    return results


def run_cross(build, generator, start, count, modes):
    gen = importlib.import_module(generator).gen
    results = cross_runner(build, modes, CROSS_CONFIGS)
    tally = Counter()
    print(f"# cross:{generator} build={build} seeds={start}..{start + count - 1} modes={modes}")
    for seed in range(start, start + count):
        for mode, config, status, endpoints, got in results(gen(seed)):
            tally[status] += 1
            if status != "pass":
                detail = f"{endpoints[0][:100]!r} or {endpoints[1][:100]!r}, got " if status == "mismatch" else ""
                print(f"FAIL [{mode}] seed={seed} {config} {status}: {detail}{got[:200]!r}", flush=True)
    print(f"SUMMARY {dict(sorted(tally.items()))}")
    print("# COMPLETE")


def cross_key(generator, line):
    match = re.match(r"FAIL \[(normal|roblox)\] seed=(\d+) (\S+) (\w+):", line)
    if not match or match[3] not in CROSS_CONFIGS:
        return None
    mode, seed, config, status = match.groups()
    return f"cross:{generator} [{mode}] {seed} {config} {status}"


def partition(spec, shards):
    if not re.fullmatch(r"\d+:[1-9]\d*", spec) or not 1 <= shards <= 8:
        raise ValueError("expected START:COUNT with positive count and 1–8 shards")
    start, count = map(int, spec.split(":"))
    shards = min(count, shards)
    return [{"id": k, "start": start + count * k // shards,
             "count": count * (k + 1) // shards - count * k // shards} for k in range(shards)]


def collect(directory, generator, groups, known, cross=False):
    findings = set()
    errors = []
    for group in groups:
        path = directory / f"hunt-{group['id']}.txt"
        if not path.is_file():
            errors.append(f"Missing {path.name}")
            continue
        lines = path.read_text(errors="replace").splitlines()
        if lines.count("# COMPLETE") != 1:
            errors.append(f"Incomplete {path.name}")
        for line in lines:
            if not line.startswith("FAIL "):
                continue
            key = cross_key(generator, line) if cross else differential_key(generator, line)
            if not key:
                errors.append(f"Unknown failure format in {path.name}")
            elif not key.endswith(" badtest") and (cross or key not in known):
                findings.add(key)
    return sorted(findings), errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "run-cross", "collect"))
    parser.add_argument("--build")
    parser.add_argument("--cross", choices=("true", "false"), default="false")
    parser.add_argument("--generator", choices=GENERATORS, required=True)
    parser.add_argument("--seeds", required=True)
    parser.add_argument("--shards", type=int, required=True)
    parser.add_argument("--modes", required=True)
    parser.add_argument("--known", default="")
    args = parser.parse_args()
    if not re.fullmatch(r"(normal|forced|roblox)(,(normal|forced|roblox))*", args.modes):
        parser.error("expected comma-separated modes: normal,forced,roblox")
    groups = partition(args.seeds, args.shards)
    cross = args.cross == "true" or args.action == "run-cross"
    modes = [mode for mode in CROSS_MODES if mode in args.modes.split(",")]
    if cross and not modes:
        parser.error("cross requires normal or roblox mode")
    if args.action == "run-cross":
        if not args.build or args.shards != 1:
            parser.error("run-cross requires --build and one shard")
        run_cross(args.build, args.generator, groups[0]["start"], groups[0]["count"], modes)
        return
    known = read_known(Path(args.known) if args.known and not cross else None)
    if args.action == "plan":
        print(json.dumps(groups))
        return
    keys, errors = collect(Path("logs"), args.generator, groups, known, cross)
    Path("failures.txt").write_text("".join(key + "\n" for key in keys))
    family = f"cross:{args.generator}" if cross else args.generator
    print(f"### {len(keys)} new failure keys: {family} {args.seeds}")
    print("```text")
    for key in keys[:500]:
        print(key)
    print("```")
    if len(keys) > 500:
        print("Showing the first 500 keys. Download failures.txt for the complete list.")
    if errors:
        print("\n".join(errors))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
