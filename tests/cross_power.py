"""Cross-optimization regressions: the whole trace must match one original endpoint."""
from collections import Counter
from pathlib import Path
import re
import sys

from harness_r3 import CONFIGS, Decompiler, code_offsets, load_cases, roblox_encode, run_program

# #192: restored calls a false BQ4.1 gap used to discard (case -> (call text, count at O2g1/g2, normal and roblox)).
BQ192_CALLS = {
    "BQ192_TRAILING_GETTER": ("mirror(", 2),
    "BQ192_SPLIT_INDEX_DISJOINT": ("mirror(", 2),
    "BQ192_ISSUE_MIRROR_METHOD": ("mirror(", 2), "BQ192_ISSUE_MIRROR_LOCAL": ("mirror(", 2),
    "BQ192_ISSUE_PREDICATE": ("mirror(", 1), "BQ192_ASSIGNED_FIELD_FUNCTION": ("scale(", 2),
    "BQ192_TABLE_OF_CLOSURES": ("triple(", 2), "BQ192_IIFE": ("bump(", 2),
    "BQ192_PLAIN_PREDICATE_TAIL": ("weight(", 2), "BQ192_COMPARISON_TAIL": ("weight(", 2),
    "BQ192_REVERSED_COMPARISON": ("weight(", 2),
}


def attempt_counter(build):
    """A decompiler that counts decompileOnce calls per decompile (test-only build text probe)."""
    src = Path(build).read_text()
    anchor = "local function decompileOnce(bytecode, options, outerSkip, clock0, ctorSkip, forceRefusals)\n"
    probe = src.replace(anchor, anchor + "\tDecompiler.attempts = (Decompiler.attempts or 0) + 1\n", 1)
    assert probe != src, "decompileOnce anchor not found in build"
    consumer = "local function bqConsumes(F, j, held)\n"
    assert consumer in probe
    probe = probe.replace(consumer, consumer + """
    if j.op == OP.CALL then
        if held[j.a] and held[j.a + 1] and j.b == 2 then Decompiler.heldCall = true end
        if not held[j.a] and held[j.a + 1] and j.b == 2 and j.c == 0 then Decompiler.openCall = true end
    end
""", 1)
    probe_path = Path(".scratch") / "cross_power_attempts.luau"
    probe_path.parent.mkdir(exist_ok=True)
    probe_path.write_text(probe)
    dec = Decompiler(str(probe_path))
    reset = dec.L.load_chunk("DEC.attempts, DEC.heldCall, DEC.openCall = 0, false, false")
    count = dec.L.load_chunk("return DEC.attempts, DEC.heldCall, DEC.openCall")

    def decompile(bc):
        reset()
        ok, text, errors = dec.decompile(bc)
        attempts, held, opened = count()
        return ok, text, errors, int(attempts), held, opened
    return decompile


def compare(build):
    cases = (load_cases("tests/regress.d/0021-power-saved-reads.luau")
             + load_cases("tests/regress.d/0152-cr-cross-level-power.luau"))
    assert cases
    cases.extend(load_cases("tests/regress.d/0008-cross-level-table-sizing.luau"))
    tables = load_cases("tests/regress.d/0034-dg-unsized-tables.luau")
    cases.extend(case for case in tables if case[0].startswith(("DG_CG1C_MV_", "DG_R19_")))
    cases.extend(load_cases("tests/regress.d/0068-cross-level-constructor.luau"))
    cases.extend(load_cases("tests/regress.d/0069-stripped-table-order.luau"))
    cases.extend(load_cases("tests/regress.d/0126-buffered-table-stores.luau"))
    cases.extend(load_cases("tests/regress.d/0194-saved-receivers.luau"))
    cases.extend(load_cases("tests/regress.d/0193-unsized-grouping.luau"))
    cases.extend(load_cases("tests/regress.d/0192-bq41-line-attribution.luau"))
    fastcalls = load_cases("tests/regress.d/0005-fastcall-captured-argument.luau")
    cases.extend(case for case in fastcalls if case[0] != "AO_S384_LOCAL_LIMIT")
    keep, offsets = code_offsets(Path(build).read_text())
    plain = Decompiler(build)
    forced = Decompiler(build, ", forceDispatch=true")
    counted = attempt_counter(build)
    failures = Counter()
    comparisons = 0
    for name, src in cases:
        before = failures.total()
        originals = {cfg: run_program(src, *cfg) for cfg in CONFIGS}
        assert all(ok for ok, _, _ in originals.values()), name
        if name.startswith("AO_S384_"):
            assert all("=> RET " in trace for _, trace, _ in originals.values()), name
            if name.endswith("_WRITER"):
                assert originals[0, 0][1] != originals[2, 0][1], name
        for source, (_, expected, bc) in originals.items():
            for mode, dec, data in (("normal", plain, bc), ("forced", forced, bc),
                                    ("roblox", plain, roblox_encode(bc, offsets(bc)))):
                ok, text, errors = dec.decompile(data)
                assert ok and not errors, (name, mode, source, text)
                if name.startswith("AO_S384_") and source[0] == 2 and mode != "forced":
                    inline = re.search(r"math\.max\(\w+, \(\w+\(4\)\)\)", text)
                    assert bool(inline) == (not name.endswith("_WRITER")), (name, mode, source, text)
                if name in BQ192_CALLS and source[0] == 2 and source[1] > 0 and mode != "forced":
                    call, count = BQ192_CALLS[name]
                    assert text.count(call) == count + 1, (name, mode, source, text)  # + the definition
                    if mode == "normal":
                        _, again, _, attempts, _, _ = counted(data)
                        assert again == text and attempts == 1, (name, source, attempts)
                # A negative keeps at least one restorable call, so the coverage check runs and refuses: an exemption
                # or gate that wrongly lets the chunk through takes one attempt.
                if name.startswith("BQ192_NEG_") and source[0] == 2 and source[1] > 0 and mode == "normal":
                    attempts, held, opened = counted(data)[3:]
                    assert attempts == 2, (name, source, attempts)
                    if name == "BQ192_NEG_CALL_FRAME":
                        assert held, (name, source, text)
                    if name == "BQ192_NEG_OPEN_ARGUMENTS":
                        assert opened, (name, source, text)
                if name == "DG_BUFFERED_OTHER_RECEIVER" and source[0] == 2 and mode != "forced":
                    assert " = {}" in text, (name, mode, source, text)
                # Either trace alone would also allow pinning the empty local to O0.
                if name == "R19_VARIABLE_KEY_OPEN_LIST" and source in ((0, 0), (0, 1)) and mode != "forced":
                    assert " = {}" in text, (name, mode, source, text)
                for target, (_, alternate, _) in originals.items():
                    # Forced O0 register stores do not follow target prediction (#14).
                    if (mode == "forced" and source[0] == 0 and target[0] != 0
                            and name in ("DG_R19_UNKNOWN_MIX", "R19_SINGLE_ARRAY_KEY")):
                        continue
                    comparisons += 1
                    ok, got, _ = run_program(text, *target)
                    if not ok or got not in (expected, alternate):
                        key = name, mode
                        if not failures[key]:
                            print(key, source, "->", target, "expected", repr(expected),
                                  "or", repr(alternate), "got", repr(got))
                        failures[key] += 1
        print(name, "mismatches:", failures.total() - before, flush=True)
    print(build, comparisons, "comparisons; mismatches:", dict(failures))
    return failures


if __name__ == "__main__":
    sys.exit(bool(compare(sys.argv[1])))
