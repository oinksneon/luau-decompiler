# k55 test suites

These tests track the k55 development snapshot (`071df2f4`), not a claim that the stable, WIP or development build passes them. `SUITE_PROVENANCE.tsv` has one row per supplied section. Hashes identify the entire original file before splitting, annotation and comment cleanup. `base` means a frozen input; a blank merge/step marks the separate backlog. The hand suites are not duplicated in the import ledger.

Run `python tests/suite_stats.py` from the repository root for live counts by
file, including new controls, and the original ledger split (blank merge and
step, excluding later `fuzz_r3b`, `fuzz_r5` and `promo_open_bugs` imports). The command writes nothing.
When moving an imported case, update its `file` field in place in
`SUITE_PROVENANCE.tsv`. Don't add a table row or edit totals here or in the
suite header. For old count conflicts, keep main's count-free text, preserve
both branches' case moves and provenance edits by case name, then rerun the command.

| File under `tests/` | Use |
|---|---|
| `hand_r1.luau`, `hand_r2.luau`, `regress.luau`, `regress.d/*.luau` | Ordinary behavior suite with mode and option directives |
| `style.luau` | Normal readability and behavior |
| `style_forced.luau` | S019 forced readability, regex/count assertions and behavior |
| `modules/regress_modules.luau` | CK, CL and CLG behavior with module fixtures |
| `frames_f0b.luau` | F0 / F0b frame-identity cases; gated except O2g0 normal/roblox, owner interim O2g0 exception (`frames_f0b_gate.py`) |
| `regress_r19n2.luau` | Separate exposure test; see below |
| `open_bugs.luau` | Non-gating ledger reproducers, multiline BT case, `fuzz_r5` reductions and promotion probes for #236 and #237 |
| `style_pending_decision.luau` | Paired expectations; not gated |
| `held_guards.luau` | Deferred cases; not gated |

All 13 `fuzz_r5` table reductions had same-level mismatches in the R5 ledger
triage (pre-migration run 50701835922). On `6955605` (run 51576997104), eight
passed and five still failed. Seed 181039 became the ninth gated case after
sorting its printed entries to exclude unstable `pairs` order (runs 51676232146
and 51676262517). Seeds 1660, 2389 and 126436 became gated with the split
SETLIST growth and leading array padding fixes for #8; seed 131026 remains open.
The same fixes gate the fresh-seed forced-mode reductions 2102841 and 2103121 (#254), and
2101161 guards the split prefix's array padding they rely on.
The `s<seed>.luau` provenance entries hash the
raw reductions before restoring the guarded `show` function where noted.

## Ledger history

Six cases moved to `regress.d/` after [v17 triage](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50634762174).
Four more moved after [the k56–62 comparison](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50637182015).
Another 26 moved after the constructor, loop and vararg triage (pre-migration run 50684183071).
Three more moved after the [8c7fd64 refresh](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50661985011).
Eight more moved with the fixes for [local and register pressure](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50656929857).
Another three moved with the cross-level table-order fix for #69.
BT_NEW5 moved with the single-line split constructor fix for #8.
Six long-loop cases moved after k64–70 triage (pre-migration run 50682240176).
CZ04 and CZ05 moved once every long-jump trampoline was threaded, because they no longer use the state machine (#58).
The DA comparison-chain reproducer for #28 moved to `style.luau` to gate its no-state-machine directive.
DF_RDCF2 moved to `style.luau` because it checks the absence of `if if`, not just behavior.
SV10 moved to `style.luau` to check that a folded choice leaves no empty local test (#229).
SV19 moved to `style.luau` to check that a value nil guard keeps its `~=` polarity (#232).
Three parameter-limit cases moved after [AO triage](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50653106723).
Three DH and two DL cases moved after k71–75 triage (pre-migration run 50690880991).
One CR case moved with the #152 fix, alongside a new regression case.
Seven moved after the wide register-window comparison (pre-migration run 50680896945).
The RD11 inlined early return moved after the #58 diagnostic (pre-migration run 50684798026).
DX_R5B_NEW9 moved with the single-use inlined debug local change for #51.
The 32b99c7 refresh (pre-migration run 50690835061)
moved 38 cases from closed issues. Twelve names have a `_LEDGER` suffix
to distinguish them from existing focused regressions.
The live `regress.luau` also retains
the two DP cases added on main after the snapshot.
`regress.d/0074-mixed-declarations-local-limit.luau` adds five new cases for
nested multiple assignments near the 200-local limit (#74). They are not
ledger imports.

## Adding regression cases

For each new fix, add a new file under `tests/regress.d/`, for example
`0094-two-result-local-limit.luau`. Start each case with `--== NAME`.
Names must be unique across the two hand suites, `regress.luau` and all
new files because they identify failures. `tests/suite_files.py` reads the
hand suites first, then `regress.luau`, then `regress.d/*.luau` in filename
order. Existing cases stay in place. Frozen snapshots do not read live files.

The CI bundle job runs `tests/cross_power.py` across optimization and debug
levels for saved reads and selected table-order cases. The entire trace must
match one original endpoint. Forced O0-to-optimized R19 comparisons remain
in non-gating triage while #14 is open.

## Non-gating behaviour triage

Dispatch `equiv.yml` with `triage=true`, `new=builds/LuauDecompiler_v17_wip.luau`
and `tests=tests/open_bugs.luau` or `tests=tests/triage/issues.luau` (#68 and #69).
This replaces equivalence checking with two fixed shards. Read both `triage-*`
artifacts through `# TRIAGE COMPLETE`: success means the run finished, not that
all cases passed. `CASE` names with no `FAIL` passed the applicable checks;
`badtest` indicates an unusable original, not a decompiler failure. Readability,
scaling and module fixtures are reported as `not-applicable`. In addition to
the same-config harness, selected ledger families in `tests/triage_cases.py`
compare across optimization levels at fixed debug level, accepting either
complete original trace.

## Running the extra gates

From the repository root, using the same Python environment as the other tests:

```sh
BUILD=builds/LuauDecompiler_v16k_wip.luau
python tests/modules/harness_ck.py harness "$BUILD" tests/modules/regress_modules.luau normal forced roblox
python tests/style_dispatch.py "$BUILD" tests/style_forced.luau
```

The gate registers `modules` and `style_forced` on live suites. Frozen inputs only opt in if the corresponding file exists. Each runner must exit successfully, print its summaries and `# COMPLETE`, and pass the gate's failure checks. `--only` runs parts for later summarization; by itself it is not a verdict.

Do not concatenate module tests into the ordinary suite. The wrapper compiles fixtures at O1g1, creates a fresh module cache and environment for each original and recompiled program, and runs `_init` before the main chunk. The single `regress_modules.modules/` directory combines the three source folders; four repeated files were byte-identical. All 22 O1g1 original traces matched the separate source environments. The wrapper supports the repository harness, not the historical standalone cross-optimization tool.

## Per-case comments

Place these in leading single-line comments below a `--== NAME` header,
before any code or block comment:

```luau
--@ modes: normal roblox
--@ opts: vectorCtor="self.create", deinline=false
```

Both are optional and independently applicable. Modes are whitespace-separated `normal`, `forced`, `roblox`. Each omitted case/mode contributes one `skipped` to the harness summary, outside the pass denominator. Styles use their runner's mode and still honor `--@ configs:`. A constructor must be a double-quoted ASCII identifier or dotted path; `deinline` accepts only `true` or `false`. No other options, expressions, escapes or duplicate keys are accepted. Options are passed as data, not evaluated. The Roblox plain comparison uses the same options, including when no normal pass was requested.

- R075_RR1O_01–02: custom constructor; 03–07: disable de-inlining.
- R077/R100 spilled-frame cases: 16 forced only. R092: 19 normal/Roblox only.
- `fbcount_r2` and `same_output_r1` filter by their selected mode. `equiv_r2` treats strict as a normal-output variant; forced encoded comparisons require both forced and Roblox. `robust_r2` keeps ordinary malformed-input checks for undirected tests, uses forced dispatch for forced-only plain cases and omits disallowed encoded/plain test variants. `seeds_r1` takes generator seed numbers rather than suite files; no change required.

## Held guards (ungated)

`tests/held_guards.luau` preserves cases from after the k55 snapshot:
five RV_AOD register-pressure cases (k62), twelve large control-flow cases
G04–G15 (k67), fifteen DL and R4A_NEW23 cases (k74), and thirteen repeated-
creation closure-identity counterparts (`DL_IDENT_*`, `DLR_IDENT_*`,
`DLP_IDENT_*`, v17.1 PR F) verifying `rawequal` identity across `normal`,
`forced`, and `roblox`.
The two R4A_NEW23 programs also have gated ledger copies under their `DL_` names.
The other thirteen DL, DLR and DLP fixtures remain deferred.
Unlike these ungated held guards, `tests/frames_f0b.luau` is actively gated in
both PR CI (`ci.yml` `lint`) and `gate.yml` (`frames_f0b_gate.py`): all 250
non-exception cells (240 non-`O2g0` plus 10 `forced` `O2g0`) must pass and all
20 `O2g0` `normal`/`roblox` cells must fail strictly with `mismatch` (an
unexpected pass fails the gate to trigger promotion into `regress.d`).
Since #58 threads every long-jump trampoline, G04–G07, G11, G14 and G15 are
structured instead of printed as a state machine. They stay held rather than
gated: each compiles to 130–166 KB of bytecode per configuration, so gating all
seven would add roughly a fifth to the suite run and an eighth to the robustness
checks. CZ04 and CZ05 in `regress.d/0058-trampolined-generic-loops.luau` gate a
`continue` and an `if` whose trampolines used to be left in place.
`regress.d/0058-fornum-trampoline-body.luau` gates numeric loops with a leading
long conditional, break, continue or repeat jump, including nested loops. It
also checks that a `while` break before a long `else` still targets the jump
after the padding. Run `style_r1.py` on this file to check for state machines.
`RD11_long_and_or` in `style.luau` guards against synthetic condition flags.
Run `python tests/style_r1.py builds/LuauDecompiler_v17_wip.luau tests/regress.d/0058-trampolined-generic-loops.luau`
to check the return and loop variants' readability directives as well.

[`HELD_GUARDS.tsv`](HELD_GUARDS.tsv) maps each of the 32 original pre-PR-F held
cases to its step, merge, producer filename and SHA-256 of the entire original
producer file (the 13 `*_IDENT_*` counterparts were authored directly in PR #53).

Like `open_bugs.luau`, this file runs only on request. It adds no gate
exceptions. The `held-guards` artifact from the [k55 comparison](https://github.com/oinkskibidi/luau-decompiler/actions/runs/50614168325)
records failures for a subset of the cases.

```sh
python tests/harness_r3.py builds/LuauDecompiler_v17_wip.luau tests/held_guards.luau normal forced roblox
```

## Separate R19N2 checks

These programs need different **builds**, not just options. Run the unmodified build in forced mode:

```sh
python tests/harness_r3.py "$BUILD" tests/regress_r19n2.luau forced
```

For the historical normal/Roblox exposure test only, use a disposable build copy in which the **single** retry assignment `retry.tailExitRecovery, retry.valueTailStaging = true, true` is changed to `retry.tailExitRecovery, retry.valueTailStaging = true, false`. This disables value-tail staging to exercise the structuring fallback. Do not use the copy as a release build or silently substitute an unmodified build if the anchor differs.

```sh
python tests/harness_r3.py "$INJECTED_BUILD" tests/regress_r19n2.luau normal roblox
```

## Pending styles and original-only validation

S020_SR1_17 has an archived replacement. For S015_SR1_02, four S018 cases and S021_SY04, `__new_proposed` reproduces observed k54 text on the affected configurations only. These six proposals are not approved archival expectations; their provenance identifies the source program, not the proposed directive text.

All 2,288 supplied sections parsed, compiled at O0–2 × g0–2 (20,592 compiles) and completed the original O1g1 run under the five-second CPU limit. There were no compile errors or timeouts. Nine original error traces are retained: R064m/R064p deliberately exercise a throwing discarded argument or invalid key; three R100 iterator cases deliberately fail on the third step after environment changes. R035 (mixed-type sort), R041 and S003 (empty arguments), and R110 (number/table multiplication) were not explicitly marked intentional. These traces are inputs to the differential oracle, not suite pass results. All 13 supporting module files also compiled at every configuration.
