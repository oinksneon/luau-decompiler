"""Gate runner for tests/frames_f0b.luau (F0 / F0b frame-identity cases, Opus C10).

Reuses harness_r3.py directly (same compilation, execution, Roblox opcode encoding,
and plain/encoded output parity check):
- All 250 non-exception cells (normal & roblox at all 8 non-O2g0 configs + forced at
  all 9 configs across the 10 cases) MUST pass.
- All 20 O2g0 normal/roblox cells (owner-accepted interim O2g0 exception) MUST fail
  strictly with status 'mismatch':
  - Any other failure (decomp_error, recompile, timeout, harness, badtest, roblox_diff)
    fails the gate.
  - Any O2g0 cell that passes fails the gate with 'promote to regress.d'.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

MODES = ("normal", "forced", "roblox")
O2G0_EXCEPTION_MODES = {"normal", "roblox"}
EXPECTED_CASE_COUNT = 10
FAIL_RE = re.compile(r"^FAIL \[(\w+)\] (\S+) O(\d)g(\d) (\w+): (.*)$")
SUMMARY_RE = re.compile(r"^SUMMARY \[(\w+)\] pass (\d+)/(\d+) ")
TESTS_DIR = Path(__file__).resolve().parent


def evaluate_harness_output(output, case_names, expected_cases=None):
    """Validate harness_r3 output against the C10 gating contract; return list of error strings."""
    errors = []
    if not case_names:
        errors.append("no cases provided")
        return errors
    seen_names = set()
    dup_names = []
    for name in case_names:
        if name in seen_names:
            dup_names.append(name)
        else:
            seen_names.add(name)
    if dup_names:
        errors.append(f"duplicate case names: {', '.join(sorted(set(dup_names)))}")
    if expected_cases is not None and len(seen_names) != expected_cases:
        errors.append(f"expected {expected_cases} distinct cases, got {len(seen_names)}")

    lines = output.splitlines()
    if not any(ln.startswith("# COMPLETE") for ln in lines):
        errors.append("harness_r3 did not emit # COMPLETE")

    expected_o2g0 = {(m, name) for m in O2G0_EXCEPTION_MODES for name in seen_names}
    o2g0_counts = {}
    summaries = {}
    summary_counts = {}

    for ln in lines:
        sm = SUMMARY_RE.match(ln)
        if sm:
            mode = sm.group(1)
            summary_counts[mode] = summary_counts.get(mode, 0) + 1
            if mode not in MODES:
                errors.append(f"unexpected SUMMARY mode {mode}")
            elif summary_counts[mode] > 1:
                errors.append(f"duplicate SUMMARY line for mode {mode}")
            else:
                summaries[mode] = (int(sm.group(2)), int(sm.group(3)))
            continue
        fm = FAIL_RE.match(ln)
        if not fm:
            continue
        mode, name, o_lvl, g_lvl, status, detail = (
            fm.group(1), fm.group(2), int(fm.group(3)), int(fm.group(4)), fm.group(5), fm.group(6)
        )
        if mode in O2G0_EXCEPTION_MODES and o_lvl == 2 and g_lvl == 0:
            if name not in seen_names:
                errors.append(f"unexpected O2g0 failure case [{mode}] {name}: {status}")
            elif status != "mismatch":
                errors.append(
                    f"FAIL [{mode}] {name} O2g0 non-mismatch ({status}): {detail}"
                )
            else:
                key = (mode, name)
                o2g0_counts[key] = o2g0_counts.get(key, 0) + 1
                if o2g0_counts[key] > 1:
                    errors.append(f"duplicate O2g0 mismatch [{mode}] {name}")
        else:
            errors.append(f"FAIL [{mode}] {name} O{o_lvl}g{g_lvl} {status}: {detail}")

    for mode, name in sorted(expected_o2g0 - set(o2g0_counts)):
        # Did it fail with non-mismatch (already recorded above) or actually pass?
        already_failed = any(f"FAIL [{mode}] {name} O2g0 " in e for e in errors)
        if not already_failed:
            errors.append(f"FAIL [{mode}] {name} O2g0 passed: promote to regress.d")

    for mode in MODES:
        if mode not in summaries:
            errors.append(f"missing SUMMARY line for mode {mode}")
        else:
            passed, total = summaries[mode]
            want_total = len(case_names) * 9
            if total != want_total:
                errors.append(f"mode {mode}: expected {want_total} cells, got {total}")
            want_pass = len(case_names) * (8 if mode in O2G0_EXCEPTION_MODES else 9)
            if passed != want_pass:
                errors.append(f"mode {mode}: expected {want_pass}/{want_total} pass, got {passed}/{total}")

    return errors


def run_gate(build, suite_path, expected_cases=EXPECTED_CASE_COUNT):
    sys.path.insert(0, str(TESTS_DIR))
    import harness_r3 as H

    cases = H.load_cases(suite_path)
    case_names = [name for name, _ in cases]
    if not case_names:
        return 1, ["no cases found in " + str(suite_path)], ""

    cmd = [sys.executable, str(TESTS_DIR / "harness_r3.py"), str(build), str(suite_path), *MODES]
    proc = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    raw = "\n".join(
        ln for ln in (proc.stdout + proc.stderr).splitlines()
        if ln.strip() != "Lua VM is being closed"
    )
    errors = evaluate_harness_output(raw, case_names, expected_cases=expected_cases)
    if proc.returncode != 0:
        errors.append(f"harness_r3 exited with rc={proc.returncode}")
    return (0 if not errors else 1), errors, raw


def main():
    if len(sys.argv) != 3:
        print("Usage: frames_f0b_gate.py BUILD TESTS_FILE", file=sys.stderr)
        return 2
    build, suite_path = sys.argv[1], sys.argv[2]
    rc, errors, raw = run_gate(build, suite_path)
    sys.path.insert(0, str(TESTS_DIR))
    import harness_r3 as H
    ncases = len(H.load_cases(suite_path))
    gated = ncases * (8 + 9 + 8)
    xfail_o2g0 = ncases * 2
    print(f"# frames_f0b_gate build={os.path.basename(build)} tests={os.path.basename(suite_path)} "
          f"cases={ncases} gated={gated} o2g0_expected_mismatch={xfail_o2g0}")
    if errors:
        for err in errors:
            print(err)
        return 1
    print(f"SUMMARY frames_f0b pass {gated}/{gated} (expected O2g0 mismatch: {xfail_o2g0}/{xfail_o2g0})")
    print("# COMPLETE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
