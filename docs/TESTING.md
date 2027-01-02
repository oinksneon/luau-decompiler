# Testing the decompiler

Run every check on GitHub Actions, including actionlint, Python compilation,
bundle tests, gates, hunts, reductions and benchmarks. Locally, use only Git,
`gh`, file editing and the read-only capacity helpers. Push a
branch, open a PR and inspect `gh pr checks` and `gh run view --log-failed`.
The Python examples below describe commands on a runner, not local validation.
Runners use Python 3.12 and `python -m pip install -r requirements.txt` from
the repository root. Unless marked **root**, run Python examples from `tests/`.

## Modular build and identity checks (root)

Edit `src/`, run `python build.py` and commit `src/` changes together with
`builds/LuauDecompiler_v17_wip.luau`. Never hand-edit the generated build.
For a patch against an unsplit base, use `python bundle/port.py fix.diff
--base BASE.luau --out modules.diff`, then `git apply --check modules.diff`
and `git apply modules.diff` before rebuilding. See [module rules](MODULES.md).

`python bundle/tests/run_tests.py` exercises the bundler and review fixtures.
`python bundle/check.py builds/LuauDecompiler_v16k55.luau builds/LuauDecompiler_v17_wip.luau outputs bundle/tests/review_tests.luau --modes normal,forced,roblox`
runs the independent decompiler cases. The CI bundle job compares a clean
rebuild byte for byte, reports module budgets and checks all nine configurations
against the source-loaded development build. `global-names` rejects new global
reads or writes relative to the PR base or previous push (K55 if no base build
is available). Moving code does not change this check. Use the stricter
line-sensitive `globals` check only for a line-preserving split.

For a switch proof or an optimization PR, dispatch **Output equivalence**
(`equiv.yml`) on the candidate branch. Each build can be a path in that
checkout or `REF:PATH` using a branch, tag or commit SHA. For example,
`-f ref=b4b55c5:builds/LuauDecompiler_v17_wip.luau` pins the reference.
The plan job resolves both inputs once, records commits and SHA-256 hashes
in its summary and shares the same files with all shards. Defaults compare
the candidate checkout with `main`:

```text
ref=origin/main:builds/LuauDecompiler_v17_wip.luau
new=builds/LuauDecompiler_v17_wip.luau
tests=tests/all.luau
fuzz=300
fuzz2=100
fuzz3=100
malformed=30
shards=8
```

`tests/all.luau` combines both hand suites and live regressions. Other
paths select a single sectioned file. Counts start at seed zero for
`fuzz_r1`, `fuzz_r2` and `fuzz_r3b`; malformed adds that many truncations
and corruptions each per non-fuzz case. `equiv_r2.py` compares normal,
forced and strict results for plain and client encoding, including status
and metadata. It removes elapsed time and normalizes internal error line
numbers. The verdict requires complete logs, nonzero total comparisons and
no differences. Up to eight shards run concurrently; allow for them when
planning CI capacity. This is an identity check, not a speed qualification.

## Running a gate

```sh
cd tests
python gate_r1.py ../builds/LuauDecompiler_v17_wip.luau local --jobs 2
```

The general form is `python gate_r1.py ../builds/X.luau TAG`. The live gate
assembles `all.luau` from `hand_r1.luau`, `hand_r2.luau`, `regress.luau`
and `regress.d/*.luau` in filename order. All parts contribute to the gate
fingerprint. Duplicate case names stop assembly.
For a standalone tool, create it with `python suite_files.py > all.luau`.
`--frozen frozen/v16j3_suite` instead assembles `gate_TAG/all.luau` and uses
that directory's source snapshot for style, leaving the live suite untouched.
See [the historical v16j command](../builds/BUILDS.md) for all four seed ranges.

The default standalone gate runs up to nine parts adaptively (`--jobs N` sets
the ceiling). `--fixed` uses a fixed pool instead. The suite runs as one part
unless split with `--suite-shards N`. Robustness runs in six shards by default.
`--robust-shards N --robust-subset K` runs only shards 0 through K−1 of N;
`--no-robust` omits them. `--skip stress,style` omits named parts. Use
`--chunk N` for fuzz chunk size (default 100) and `--fb` to count fuzz_r1
fallbacks as well as suite fallbacks. Reduced runs do not qualify for promotion.

`--robust-lanes N` splits each selected shard into `robust_K_lane_0` through
`robust_K_lane_<N-1>`. The default `1` keeps the original `robust_K` command
and log format. Skip whole shards, not individual lanes. Every lane compiles
the same cases and takes every Nth offset starting at its lane index, restarting
at zero for each variant. Each lane also generates the full seeded mutation
sequence, checking only its share of each chunk's flips. Only lane zero checks
encoding ambiguity and prints `TRUNC SAMPLE` diagnostics.

For distributed runs, choose a fresh tag. A normal run **deletes** the
matching `gate_TAG/` directory before rebuilding the suite. Each `--only`
invocation first removes the logs and metadata of its selected parts.
Keep the build, suite and part
options identical throughout:

1. `--list-parts --groups G` prints JSON names, estimated seconds and up to
   G comma-separated groups. The heaviest remaining part goes to the lightest
   group. Estimates are for scheduling, not benchmark results.
2. Run `--only PARTS --fixed --jobs 4` once per group on separate runners.
   Collect `gate_TAG/*.txt` and `gate_TAG/*.meta.json` in one directory.
   Workers report completion, not the verdict. A completed child with a
   nonzero exit is judged by the verdict. A worker launch or gate error fails
   the job; an unknown name exits 2.
3. Run `--summarize` to judge the collected files without repeating the checks.
   The normal gate and this command both write `log_gate_TAG.txt` and return
   0 for PASS or 1 for FAIL. Missing files, stale build hashes or normalized
   command fingerprints, nonzero part exits, incomplete logs
   and real failures fail the gate. Original programs that cannot run
   (`badtest`) are reported separately. Historical seeds must have no remaining
   failures, the suite must have zero fallbacks and robustness must have no
   accepted truncations or non-string errors unless explicitly tracked below.

With lanes enabled, the verdict recompiles the selected cases to count expected
inputs without decompiling. It lists every lane, checks its counts, failure
lines and corruption outcomes, then reports each original shard. `chunks` must
match in every lane and is reported once; the remaining counters are summed.
The shard must have all lanes passing and the original input totals before
it can report XPASS. Failure keys stay unchanged. For offline memory analysis,
lane artifacts also include `robust_K_lane_I.rss.tsv`: monotonic nanoseconds
and child RSS in KiB, tab-separated without a header, from the existing
memwatch samples. Compare timestamps only within a single runner.

## Known failures on development builds

By default, the gate is strict. For a development build, pass `--known FILE`
to the normal gate or to all distributed invocations. For example, from
`tests/`, use `python gate_r1.py ../builds/LuauDecompiler_v17_wip.luau dev --known known/v17_wip.txt`.
The file is relative to the invoking directory. Each nonblank, non-comment
line must contain an exact key followed by ` # ` and a **required bug
reference**. There are no wildcards. Example entries (illustrative only):

```text
# Link each exception to the bug that will remove it.
suite [normal] basic_arith O0g0 mismatch # BUG-101
style S001_tail_if_in_loops_not_continue O2g0 # BUG-102
fbcount multret_basic O1g0 # BUG-103
fuzz_r1 [forced] 5012 O1g1 mismatch # BUG-104
seeds 26 # BUG-105
stress guards_plain_for 1000 O2g2 roblox # BUG-106
robust basic_arith O2g2 trunc 123 # BUG-107
robust basic_arith nonstring 123 # BUG-108
robust basic_arith flip # BUG-109
```

`modules` uses the same key format as `suite`, and `style_forced` uses the
same format as `style`, with the respective part name as the first word.
See [k55 suites](SUITES.md) for case directives, fixture setup and ungated files.

Suite, module and fuzz keys use the failure kind before the colon, not the diagnostic
text. Use the generator name (`fuzz_r1`, `fuzz_r2`, `fuzz_r3b`, `fuzz_r3a2`, `fuzz_r4`, `fuzz_r5`, `fuzz_r6`, `fuzz_r7`, `fuzz_r8`, `fuzz_r8b`, `fuzz_r9`, `fuzz_r10`),
not its chunk name. Style and fallback keys identify one case/configuration.
Historical seeds are tracked by seed number. Robustness uses the truncation
offset for accepted truncations and non-string errors, or `flip` for a
corruption that returned a non-string error. Keys never include shard numbers.

The summary counts distinct keys and lists up to 30 per category. An observed
exception is **XFAIL**. An exception absent from a completed, applicable part
is **XPASS**: informational, and a reason to check whether the entry can be
removed. Unlisted failures, including new suite fallbacks, still fail the gate.
Missing or stale results, crashes, incomplete summaries and infrastructure
failures cannot be excused. A passing development run with exceptions is not
a substitute for a strict promotion gate.

## GitHub Actions

Run **Correctness gate** (`gate.yml`) manually or call it as a reusable
workflow. All paths here are relative to the repository root.

| Input | Default | Meaning |
| --- | --- | --- |
| `build` | `builds/LuauDecompiler_v16k_wip.luau` | Single module to test |
| `tag` | `ci` | Log and artifact identifier |
| `frozen` | empty | Live suite, or a directory such as `tests/frozen/v16j3_suite` |
| `known` | empty | Optional repository-relative failure file, also available when dispatching `ci.yml` |
| `fuzz1`, `fuzz2` | `5000:300`, `350:200` | Start seed and count; `0` disables a generator |
| `fuzz3b`, `fuzz3a2` | `0`, `0` | Same syntax for the harder generators |
| `suite_shards`, `robust_shards` | `8`, `24` | Total partitions for each suite |
| `robust_subset` | empty | How many initial robustness shards to include; empty means all |
| `robust_lanes` | `1` | Number of workers per selected robustness shard |
| `robust` | `true` | Boolean; all other inputs are strings |
| `skip` | empty | Comma-separated part names to omit |
| `groups` | `8` | Maximum number of groups |
| `max_parallel` | `8` | Concurrent matrix jobs, from 1 to 8 |

Each group uses four workers and uploads `gate-<tag>-g<id>`. The verdict
job merges groups, publishes the summary and uploads the log even on failure.
`ci.yml` cancels superseded PR runs. On `main`, the active run finishes
and only the newest pending run is kept. Automatic runs use v17_wip and
`tests/known/v17_wip.txt`; manual
CI dispatch is strict unless `known` is supplied. The full `pr` profile
uses eight groups, eight suite shards, fuzz
`5000:200` and `350:100`, and the first four of 24 robustness shards.
Only non-draft pull requests opt into eight lanes per shard automatically.
The planner gives each of the eight groups one lane from each shard first,
then distributes the remaining parts. Pushes and manual CI keep the original
four unsplit shards, each in its own group, and distribute other parts over
the remaining four groups.
Draft PRs use two groups with all eight suite shards, seeds, style and
fallback counts against the same known file. They skip fuzz, robustness,
stress and the speed screen. Marking a draft ready for review triggers
the full PR profile, including the 15-round screen for changed builds.
Pushes to `main` and manual CI runs retain the full gate without the screen.
Before the gate, lint checks the workflows, tracked Python, Bash syntax
and ShellCheck findings in `.github/gate.sh`,
changed lines, workflow helpers and bundle tests. The bundle job verifies
the generated file, globals and loading in all nine configurations.

On non-draft PRs changing robustness input selection or the proof helper,
lint also runs `python tests/check_robust_lanes.py BUILD TESTFILE` on the
assembled live suite. For every variant in all 24 shards it sorts the eight
lanes' raw offsets together (preserving duplicates) and compares the count
and SHA-256 with the unlaned `--list-points` row. This dry check never
decompiles or uploads raw lists. The small hosted tests also compare exact
mutation bytes and the RNG state across successive chunks.

## CI capacity

The Free plan allows 20 concurrent jobs per account, but in practice only
about 8-10 jobs run at once. Both capacity tools default to 20 slots;
we recommend `export CI_SLOTS=10` to plan against observed capacity.
**Always reserve at least three slots for speed jobs.** A PR profile
(including pushes to `main`) uses up to eight jobs, so the waiter requires
at least eleven slots for that profile. With ten slots, limit a manually
dispatched correctness gate to `max_parallel=7` and request seven slots
from the waiter. Postpone additional runs and allow for other repositories.

From a checkout with authenticated `gh`, run `python tools/ci_jobs.py` to
see running and queued jobs and estimated free slots. The script only reads
this repository. Queued jobs do not yet occupy slots. Matrix caps apply per
run; they cannot enforce the account-wide reserve across independent runs.

### Waiting before dispatch

From the repository root, run `python3 tools/ci_jobs.py` and then
`python3 tools/ci_wait.py N --timeout 3600` before starting CI. Use the
maximum simultaneous job count for N: 2 for drafts, 8 for ready PRs,
7–8 for a full gate (7 when `CI_SLOTS=10`), up to 8 for a hunt, or 1
for a reduction. The waiter polls `gh` every 60 seconds
until at least N + 3 slots are free. Timeout is in seconds (default 3600);
zero checks once. A timeout or API error exits nonzero: do not dispatch.
This is a snapshot, not a reservation; coordinate concurrent launches.

## Hunting new failures (`hunt.yml`)

Provide a repository-relative `build`, `generator` (`fuzz_r1`, `fuzz_r2`,
`fuzz_r3b`, `fuzz_r3a2`, `fuzz_r4`, `fuzz_r5`, `fuzz_r6`, `fuzz_r7`, `fuzz_r8`, `fuzz_r8b`, `fuzz_r9` or `fuzz_r10`), `seeds` as `start:count`, 1–8 `shards`,
comma-separated `modes`, and optionally a `known` file. For example:

```sh
python3 tools/ci_wait.py 4 && gh workflow run hunt.yml \
  -f generator=fuzz_r1 -f seeds=80000:100 -f shards=4 \
  -f modes=normal,forced,roblox -f known=tests/known/v16k_wip.txt
```

Shards cover contiguous, non-overlapping ranges. Download `new-failures`
for all keys (`generator [mode] seed config kind`); the step summary shows
up to 500. Raw shard logs are separate artifacts. Known keys and `badtest`
results are excluded. Finding a bug does not fail a hunt; invalid inputs,
failed workers and missing or incomplete logs do.

Set `cross=true` to run cross-level comparisons **instead** of the default
same-level checks. Use `normal`, `roblox` or both; `forced` is ignored and
cannot be the only mode. At each debug level, check O1 to O2 and O2 to O1.
At g2 only, also check O0 to O1 and O0 to O2. The original must run at both
levels. Decompile the first level's bytecode and compile the result at the
second level. Its whole trace must match one of the two original traces.
Cross runs ignore `known` and report keys like
`cross:fuzz_r1 [normal] 80001 O1g1->O2g1 mismatch`.

**Cross-level limits.** Don't report these cross-level differences as decompiler bugs:

- O1/O2 can erase `x = x` or a write inside `if false then ... end` or
  `if DEBUG then ... end` with `local DEBUG = false`. Without that write,
  recompiling at another level can fold constants or inline local functions
  differently, changing builtin lookups or call frames. Do report same-level
  failures (#237) and dropped self-moves present in O0 bytecode (#236).
- In separate checks from O0g0 or O0g1 (no local lifetimes) to O1/O2,
  a constructor with a numeric or variable key can appear alongside
  `local t = ({})` or `local z, u = 0, {}`.
  The latter and `local z = 0; local u = {}` can produce identical stripped
  bytecode, so the input cannot always tell which iteration order to preserve.
  See #69 and [`DG_STRIPPED_TWINS`](../tests/regress.d/0069-stripped-table-order.luau).
- For forced-mode O0-to-optimized R19 constructors, see the
  [non-gating exception in SUITES.md](SUITES.md#adding-regression-cases) (#14).

**Call-site no-inline guard `(nil or f)(args)` & O2g0 interim exception.**
Where bytecode keeps a real `CALL` to an immutable local function (or immutable
alias) either on an owner-attributed inlined line at g1/g2 (optimized input) or
as an external call to a self-recursive local function at g0–g2, the printer
emits `(nil or f)(args)` (wrapped in `do ... end` at statement start by
`guardLine`) so recompiling at O2 preserves the call frame without breaking
`DUPCLOSURE` closure identity (`rawequal`).
- **O2g0 non-recursive interim exception (owner decision pending on measured
  breadth; fix planned in a follow-up g0 trigger or v17.2):** At O2g0 (no line
  information), non-recursive higher-order inlined call sites remain unguarded
  (unchanged vs `main`):
  - Focused cases (`tests/frames_f0b.luau`): 2/18 (`F0`) + 8/72 (`F0b`),
    frame-depth only (owner-accepted scope);
  - Measured generator breadth (O2g0 fails; pending explicit owner decision
    before v17.1 promotion): `inline_hunt 1–500`: `v16j = 17`, `main = 452`,
    PR F = `452` (~87% higher-order O2g0 frame loss vs `v16j`, unchanged by
    PR #53); `inline_hunt_alias 1–300`: `v16j = 9`, `main = 268`, PR F = `268`;
    `inline_hunt_p4 1–300`: `v16j = 10`, `main = 268`, PR F = `268`.
- **Minified (one-line) readability residual (open promotion item):**
  - On normal multi-line suite inputs (`tests/regress.luau`, `tests/style.luau`,
    `tests/regress.d/*.luau`), non-self-recursive O1 calls have 0 extra guards
    vs `main` (in `tests/frames_f0b.luau`, four dynamically self-passed `f(f)`
    `DF_call_1L__*` cases also emit an O1 guard on the shared single-line
    helper).
  - On one-line (minified) inputs, removing the Step 4 body-copy heuristic
    eliminates the helper-count cliff (`N=20` O1g1 = `0`, `N=160` O2g1 = `0`,
    `R029_deep_call_accumulator` one-line = `0`), dynamic-callee tracking is
    scoped to concrete proto IDs (`dynTrie`), live `CAPTURE REF` cells are
    scoped to `[CAPTURE REF, CLOSEUPVALS]` (`S40`), and path-1 alias detection
    uses `aliasDynPcs` (Variant C, `V10-1`) so dead `do`/`for` register reuse
    and unrelated helpers stay unwrapped. On 150 `fuzz_r2` seeds
    (`3600000..3600149`, classifying `(nil or NAME)` as self-recursive iff
    `NAME` matches generator recursion names `rec<N>`):
    - one-line `O1g1`: `0/150` programs (`0` non-recursive guards; `0`
      behaviour fails);
    - one-line `O2g1`: `0/150` programs (`0` non-recursive guards; `0`
      behaviour fails);
    - original multi-line `O1g1`: `0/150` non-recursive (`0` behaviour fails);
    - original multi-line `O2g1`: `2/150` programs (`4` non-recursive guards on
      seeds `3600022` `find4` and `3600098` `find7`, non-recursive helpers in a
      multret argument position; `0` behaviour fails).
- **Other documented limits (not regressions vs `v16j` or `main`):**
  - Second-generation round-tripping of a *non-recursive* guarded own-line call
    (`(nil or f)(x)` recompiled at O2 produces bytecode byte-identical to plain
    `f(x)` compiled at O1, so no bytecode witness distinguishes it on a second
    decompile; self-recursive guards remain idempotent across round trips).
  - Fully single-line inline-depth-5 chains fail O2g0–g2 identically on `v16j`
    and `main` and are tracked for F2 / v17.2. Five exact repros are committed
    in `tests/open_bugs.luau` (`PRF_OPEN_B5_1LINE_CHAIN`,
    `PRF_OPEN_SONNET_V5_B1`, `PRF_OPEN_ASTRA_V6_B9_LEN`,
    `PRF_OPEN_ASTRA_V6_B9_UNM`, `PRF_OPEN_ASTRA_V6_B10_PREFIX28`); additional
    Sonnet v6 `B3` variants (`H1`/`H2`/`H4`/`H11`/`H12`) share the same limit
    (`B9`, `B10`, and `H1`/`H2`/`H4` are moot because the Step 4 body-copy
    heuristic was removed).
  - Additional documented non-regression limits tracked for F2 / v17.2 (0
    regressions, 0 contract losses, and 0 `READ-WORSE` across the 12,488-case
    external ratchet vs `v16j`/`main`/`v8–v15h`; **Opus-approved Option (b1)
    C39 architecture (`v15i`):** built cleanly on `v14b`/`v15b` without the
    `v15c–v15h` `STORE_V` whole-body verifier, using a compact `V15I` helper
    table (`printer` peak locals 178/200, 0 closure-sharing changes, 18,006/0
    suite `textcmp` identical vs both `v14b` and `v15b`): G1 `p0`/`p1`
    parameter distinction + `capConstAt`/`regSingleConst`, G2 extra-return
    exact line/op matching (including O2-fused `AND`/`OR`), `outerMuts`/
    `callMuts`/`outerLogicMuts`/`outerMoveMuts` with guarding-branch and
    preceding-store verification (Opus F2/B5), `msEnds` empty-callee CONTRACT
    handling, `destLifetimeClean` foreign-line temp-`MOVE` fix (`OC38_VW3_*_wcall`),
    and closed-world ordered contiguous event-sequence verification (`bigWin`)
    for promoted 33..80-word branchy non-`CALL` producers covering stores,
    outer-local write values/diamonds/tables (Opus F1/F4/F4b), early returns,
    atomic all-or-nothing `p1`-branch blocks (Opus F6a/F6b), and computed-temp
    wildcard binding `> dest` (Opus F8), all O(1)-indexed by rarest key/token):
    - **Pure GAPs (347 cells across 169 distinct programs in the 12,488-case
      external ratchet; fail on `v16j`, `main`, and all PR #53 heads):** 3
      legacy cells (`PRF_OPEN_INFO_DYN_ONLY_REASSIGN` O2g1 in
      `tests/open_bugs.luau` and `OV11_sibling_producer_upval_ml` O2g1/O2g2),
      36 `PM_*` and 72 `PX_*` multi-line bare/sibling matrix cells, 6 O2 cells
      across `OC31_B45CAP_{dup_inner_loop,top_dup_mkcap}_IDENT_`, 5 cells of
      `OC31_B45V16_print_later_capture_IDENT_`, 9 C32 GAP cells
      (`OC32_F1_move_alias_cap` ×6 and `OC32_F1_noloop_cap` ×3), 208 C38 GAP cells (`OC38_*`/`OC38b_*`), and 8 C39b
      GAP cells (`OC39b_{B4_mov,B4_ifw,F2mov,F3kf}_nl_ident`). Separately,
      Astra `B46` (forced-mode `DUPCLOSURE` sharing of a recursive closure with
      an additional stable VAL capture) is a pre-existing forced-mode GAP on
      all builds including `v16j` (normal mode passes on PR #53 via
      `B36`/`B45`).
    - **Soft-ref `HEAD-LOSS` (365 cells across 162 distinct programs in the
      12,488-case external ratchet; fail on `main` and all HARD refs
      `v8–v15h`, passing only on rejected soft-ref builds or `v16j` alone):**
      112 external matrix cells (`PM_*`/`PX_*`), 15 non-matrix soft-ref cells
      (`PRF_OPEN_SV10_V1_CAVEAT_REAL_REASSIGN`, `B26`, `B24`, `OV11_*`,
      `AV12E_R3a`), 20 `v4`-only `OC34_KL_*` cells, 25 pre-existing `v16j`-only
      `OC31_B45V16_*` cells, 47 C32 `SOFT_FOR {v16j}` `OC32_F1_*` cells, 10
      C36 `SOFT_FOR {v16j}` oversized `OC36_BW_*` (`> 80` words) cells, 30
      C37 `v4`-only `OC37_{VJ,FL,PG}_*` cells, 100 C38 `OC38_*`/`OC38b_*`
      soft-ref cells (including `OC38_D2M` 28 cells, reduced from 52 on `v15h`),
      and 6 C39b `v4`-only `OC39b_{B4_mov,B4_ifw,F2mov}_1l_ident` cells. All
      117 historical v11 `CONTRACT` cells, all `B31–B45`/`R1–R6`/`S57–S71`
      fixes, all C31–C39 identity fixes (`OC35_BIG`, `OC38`, `OC38b`, `OC39`,
      `OC39b`, `OC39c *_LIVE`), and all 14 censuses (`9,800` producers, `9,643`
      full-pass, `0` regressions vs any head `v14b..v15h`) pass cleanly, with
      representative pins committed in `tests/test_ci_tools.py`.
    - **Accepted O1/O2 readability ceilings (C13–C39; 9,412 `READ-ACCEPTED`
      cells across the 12,488-case ratchet; distinct from soft-ref `HEAD-LOSS`
      above):**
      - **Opus-approved Option (b1) C39 readability bend (explicitly disclosed
        loss):** `CEILG_C39` accepts 6,848 synthetic one-line twin cells across
        2,169 names (57 families, `6,732` at 20, `100` at 40, `16` at 60;
        `5,792` pre-existing on `v14b` vs `v13`) at `min(v14b, v15b)` ceilings,
        reversing C32 G3 / C33 H2 / C34 OM/NB / C35 NB4/RB2 / C36 P1O / C37 CC
        / C38 twin ceilings in exchange for removing the ~3,800-line `STORE_V`
        whole-body verifier, recovering 1,113+ identity cells and 363 census
        producers, and eliminating 63 O(N^2) timing regressions (up to 26× on
        `v15h`) with zero behavioural impact; `CEILG_C39B` (230 names / 856
        cells) adds only code-identical (RAW/OPS) twins and pre-existing
        `min(v14b, v15b)` ceilings while keeping all new `v15i` F1/F2/F3/F4/
        F4b/F6a/F6b/F8/B4/B5/B6 non-identical twins strictly at 0.
      - Earlier accepted ceilings: exact callee-scoped O1 ceilings (`C13`–`C37`
        `CEILG`), O2 frame-preservation guards (`SV10_V1_for_loop` = 1,
        `OV11_for_loop_empty_x20` = 20, C15), byte-/code-identical O1/O2 and
        g1/g2 producer-alias twins (`C16`/`C16b`/`C17`/`C18`/`C18O2`/`C18G1`/
        `C18G2`/`C28`/`C30`–`C38`), C36 `C18U` upvalue-order ceiling (4 O2
        cells), and C37 `SW` swap-equivalence acceptance (21 names).
      - **Timing verification (Opus C39 bar):** across all 156 `time_sweep`
        families at `n = 1024 -> 2048` (`REPS = 3`), worst `v15i / v14b` is
        `1.11×` (`0` rows `> 1.25×`, `0` growth deltas `> +0.3`, `tblk.*`
        `0.98–1.00× v14b`, `and.g` `1.03×`, `or.g` `1.05×`, `andor.g` `1.05×`);
        across all 36 `time38` specs at `n = 2048`, worst `v15i / v14b` is
        `1.13×` (`vdm_qd = 728 ms` vs `643 ms`; `S67`/`S68`/`S70` are
        `0.48–0.65× v14b`, `extra_qd2 = 1.08×`).
      - Multi-line, header-line, closing-`end`-line, pre-producer PC-order,
        non-returned-capture, two-producer disjoint-capture, `ANDK`/`ORK` and
        `AND`/`OR` left-operand return controls, and all F1–F8 / `VW3_wcall`
        non-identical twin controls stay `0`.
  - Short unrolled creation loops that duplicate a `DUPCLOSURE` at two distinct
    lexical sites (`S5`) remain a pre-existing O2 limitation tracked separately
    from single-site R23 closure sharing.

Below seed 500000, `fuzz_r4` cycles through the original six families: compound proxy writes with protected
errors, coroutine resume/yield with nil-bearing tuples, interpolation with
effectful conversions, overlapping moves in sparse arrays, more than 256
constants and wide vararg calls. From 500000 onward the cycle also covers
nested breaks with captured locals, numeric edge values and fractional loop
steps, and 195–200 locals with escaping closures. Use `--dump SEED` to
reproduce the source. The CI helper tests run seeds 0–59 and 500000–500089
on the reference VM at all nine configs.
`gate_r1.py --fuzz4 START:COUNT` opts in; no gate profile enables it.

`fuzz_r5` cycles through nine families (`seed % 9`) aimed at behaviour the
earlier generators rarely reach. Four observe call frames after O2 inlining
(`debug.info` levels with `f`, `a`, `n`, `s`, stack depth, traceback line
counts): small constant-range loops that O2 unrolls around an observer call,
factories returning closures, recursion inlined one level, and helpers whose
flag-guarded head folds away. Two observe table layout through `#t` with
holes, `ipairs`, `next` and `pairs` order: constructors mixing array items,
holes, explicit integer keys, records, computed keys and multret tails, then
indexed stores; and empty or metatable-backed tables filled by constant-key
stores, including `local z, t = 0, {}`. `pairs` order is printed on purpose:
it is deterministic for a given layout, so a layout change is a mismatch.
One family replaces builtins through `getfenv`/`setfenv`, calls them on
constants and inlined results, and updates captured locals after their
declaration, sometimes beside 150–196 extra locals. Two stress the 200-local
and 255-register limits with inlined callees, parameter copies and 190–199
parameters. Below seed 1000000 this cycle is unchanged. From 1000000 onward,
eight tuned families (`seed % 8`) replace it. They cover folded helper heads
with hand-written copies, long, reassigned, nested and multi-local constructors,
`rawlen` and loop-filled stores, and builtins replaced through stores, `rawset` or
`setfenv`. They also add new observers: `select("#", ...)` and `table.pack(...).n`
through inlined calls, `getmetatable`/`rawequal`/`rawlen` identity,
`coroutine.running`/`isyieldable` inside inlined helpers, and `xpcall` handlers
that read `debug.info` frames. From 2000000 onward, the five tuned families
that found nothing on main are replaced. The new ones call small inlinable
helpers that report their caller and stack depth from varied expression contexts,
call multret helpers in truncating and expanding positions, compare closures with
`rawequal` (shared versus fresh closures), and observe frames from inside coroutines
and `xpcall` handlers. From 3000000 onward, `closure_sharing_r23` replaces that
`rawequal` family (`seed % 8 == 5`). It passes self-recursive local functions to
registration helpers that O2 inlines, so at `-g2` the helper's parameter names
their register, and creates them repeatedly in loops or non-inlined factories to
check that `DUPCLOSURE` identity (`rawequal`) survives decompiling. Some seeds
also observe frames of an O2-inlined recursive call; others are non-sharing
controls (assigned binding, or a captured reassigned local or loop index). Use
`--dump SEED` to reproduce one. The CI helper tests run seeds 0–44,
1000000–1000063, 2000000–2000063 and 3000000–3000031 on the reference VM at all
nine configs.

`fuzz_r6` selects by `seed % 5`: byte strings and long brackets, adjacent
floats and constant folding, compound proxy updates, iterator mutation and
fractional loops, then overlapping assignments. Byte observations include
length and two sums so replacement characters in a decoded trace cannot
hide a single changed byte. Iteration updates existing entries only; numeric
loops stop after at most 12 steps even when the next value rounds back to
the current one. CI runs seeds 0–99 at all nine reference configurations.

`fuzz_r7` selects by `seed % 4`: proxy operator logs, NaN and signed-zero
branches and bounds, nested interpolation with logged calls, then fractional
loops near 2^53. Small local helpers exercise inlining at O2. Numeric loops
stop after at most 16 iterations even if the counter value stops advancing.
Use `--dump SEED` to inspect a program. CI checks seeds 0–79 for successful
reference execution at all nine configurations.

`fuzz_r8` targets code that the first coverage map
(`docs/COVERAGE_R1.md`) found unexecuted, selecting by `seed % 5`:
- `repeat ... until` and `while` loops whose `continue` is the last back edge, with outer locals written after a
  `continue` and captured.
- Exponents of 2, 0.5 or 3 written as `k - x` or `k / x`.
- Multiple results and varargs kept across calls, including nesting beyond the inline depth bound.
- Functions with enough definitions and reads of one local to switch def-use analysis to its lazy mode.
- Method calls on copied receivers inside value expressions.

Every loop has an iteration cap. CI runs seeds 0–29 at all nine configs.

`fuzz_r8b` selects by `seed % 8`: copied and shared `else` arms, inlined early
returns, sibling and one-shot tails, staged conditions, threaded tests and
ordered reads in a large block. Use `--dump SEED`
to inspect a program. CI runs six seeds per family at all nine configurations.

`fuzz_r9` generates control-flow transform tests. In `seed % 8` order, the
families cover bounded state dispatch, mixed constant tables, strings built
from bytes, arithmetic identities, runtime predicates with known outcomes,
local and upvalue pressure, long jumps and deeply nested closures. Use
`--dump SEED` to inspect a program. CI runs seeds 0–47 at all nine reference
configurations (O0–O2 × g0–g2).

- `opaque_pred` mixes always-true and always-false runtime predicates so the
  seeds exercise all three statement arms, both `if`-expression outcomes and
  both short-circuit paths. The `repeat` body runs at least twice and stops
  by `i == 8`. CI checks each predicate for every integer `x` from 1 to 80.
- `limit_pressure` captures 160–180 upvalues, mutates two of them before and
  after the outer function returns, and sums them in batches of at most 12.
  CI also compiles the widest case and checks its capture and register counts.
- `giant_jump` cycles through `if`, `while`, `repeat`, numeric `for`, `ipairs`
  and `pairs`. Empty and two-item inputs exercise both `if` arms or run the
  long loop body zero and two times. The trace includes the iteration count,
  accumulated index or value, and hit counter. `test_r9_jumpx` checks that
  seeds 6, 14, 22, 30, 38 and 46 emit `JUMPX` in all nine configurations.

`fuzz_r10` tests captured-table shapes. It builds `local t = {}` tables, mostly
with key sets whose `pairs` order changes under a wrong size reservation
(`DISC`). It stores into them directly, through nested functions and closures,
through an optional helper that the compiler can inline (`mk`) and after
reassigning the local (`t = {}`). The wrapper is `none`, `make`, `make2`,
`for`, `repeat` or `do`. The program prints `pairs` order, `#t` and `rawlen`
before and after calling the captured closures. Use `--dump SEED` to inspect a
program.

Seeds below 1000000 keep their Round 1 programs unchanged. Starting at seed
1000000, Round 2 adds up to three `t = {}` reassignments with optional
read-only closures (`function() return t end`) and extra suffix keys outside
the initial key set. The `sibling` shape puts `do local t = {} ... end`
before `local u = {}` so the two locals can share a register. Its closures
store into `u`. CI runs seeds 1–48, 4434, 1000001–1000048, 1000058 and
1001524 at all nine reference configurations.

## Reducing a failure (`reduce.yml`)

Select exactly one source: `case_file` with an exact `case_name`, or
`generator` with `seed`. Supply `config` (O0g0 through O2g2), `mode` and
`kind`. Both workflows default to the v16k WIP build. For example:

```sh
python3 tools/ci_wait.py 1 && gh workflow run reduce.yml \
  -f case_file=tests/regress.luau \
  -f case_name=R082_R4A_NEW7_one_shot_loop_exit_past_if_merge_tail_dropped \
  -f config=O1g0 -f mode=normal -f kind=fbcount
```

For a hunt finding, replace the case arguments with `-f generator=fuzz_r1
-f seed=80001` and use the finding's actual config, mode and kind. The
reducer checks reproduction, deletes progressively smaller line ranges, then
verifies the result again. For `mismatch`, it ignores hexadecimal addresses
(`0x[0-9a-fA-F]+`) and preserves the first differing pair of trace lines,
even if earlier lines are removed. A non-reproducing input, including an
`address_only` difference, fails the job. Copy the
Luau source from the summary or download `reduced-case/reduced.luau`.

For the example cross key, use the same build and `-f generator=fuzz_r1
-f seed=80001 -f 'config=O1g1->O2g1' -f mode=normal -f kind=mismatch`.
The reducer checks the full trace against both endpoints, rejects address-only
differences from either and preserves the first differing line pair for each.

## Coverage map (`equiv.yml`, `coverage=true`)

`tests/coverage_r1.py` shows which decompiler code the suites and generators
never execute. It inserts counter statements into a copy of the build on the
same lines, so build line numbers do not change. Counters go at function
entries, statement-level `then`/`elseif`/`else` arms, loop, `repeat` and `do`
bodies, and the missing `else` of an if statement. If-expressions are left
unchanged. Each of 4 shards decompiles its inputs with both the plain and the
instrumented build, in normal and forced mode at all nine configs. Any
difference between the two outputs fails the run. Inputs are the live suite
(hand, regress, regress.d), `style`, `style_forced`, the module cases and
fixtures, and about 300 seeds per generator except `fuzz_r9`, which uses 64
to limit the number of long-jump cases. `fuzz` scales the generator
seed counts in percent (100 = the defaults in `GENERATOR_SEEDS`). The
`coverage-report` artifact maps every counter to `src/` module and line. It
lists uncovered functions and uncovered branches inside functions that ran,
and the code only generators reach. Short `error(`/`assert(` bodies are
skipped. `new` must be a repository path generated from the current `src/`.

```sh
ci_dispatch.sh equiv.yml BRANCH -f coverage=true -f new=builds/LuauDecompiler_v17_wip.luau -f fuzz=100
```

## Readability comparison (`equiv.yml`, `readability=true`)

`tests/readability_r1.py compare` decompiles every coverage-map input
(suites, style, modules and the same generator ranges) with `ref` and
`new`, in normal mode at all nine configs. It measures both outputs with the
script's text metrics: state machines, copies, a parenthesized `({})` (not
a call `f({})`), a `local a = b` copy followed by a field store, named local functions (including
`function f(` for a declared `local f`) and their calls, and the older
symptoms. Each of 4 shards writes the program-configs whose metrics differ.
The `readability-report` artifact ranks the metrics by the number of
program-configs where `new` reads worse, with examples. It also lists inputs
where only `new` falls back to a state machine. `ref` and `new` must be
repository paths; `fuzz` scales the generator seed counts in percent.
`triage` takes precedence over `readability`, which takes precedence over
`coverage`. `lines` is reported for context only.

```sh
ci_dispatch.sh equiv.yml BRANCH -f readability=true -f ref=builds/LuauDecompiler_v16j_verified.luau \
  -f new=builds/LuauDecompiler_v17_wip.luau -f fuzz=100
```

### Class-2 re-measure (`equiv.yml`, `class2=true`)

`tests/class2_remeasure.py` compares de-inlining one function at a time.
In a decompiled output, a function is a named local function: `local function
f(`, `local f = function(`, or `f = function(` / `function f(` for an `f`
declared by an earlier `local f` or `local f = nil`. Each definition is separate. Plain calls
(`f(`, `f"..."` and `f{`) count against the visible definition, including
recursive calls and calls from closures that precede a forward-declared
function's definition. A local starts shadowing after its initializer
(`local function` is recursive); `repeat` locals remain visible through the
`until` condition. Parameter names shadow outer bindings, but type names
and table field names do not. Source and output both count calls through
simple aliases (`local b = f`, `c = b`) until reassignment. Storing a function
in a table or passing it as an argument does not count as a call.

- **Identity.** A function's identity is its source name when the output uses
  one (debug names at g1/g2). At g0 a source name can also be inferred when
  **exactly one** function in the same build's O2g1 output has the same
  normalised body and that function has a source name. Otherwise the
  normalised body is the identity (names, numbers and strings replaced).
- **Matching.** Match called reference functions one-to-one by identity
  first, then by body similarity (at least 0.8), preferring called candidates.
  Two different source names never match. A reference function without a
  source name can match a source-named candidate only on an identical
  normalised body.
- **Shortfall.** A function of v16j_verified has a shortfall when its match is
  called less often (or it has no match). When v16j and the source have
  the same number of definitions for a source name, cap each v16j definition
  by the corresponding source definition's calls, in definition order.
  Only when those counts differ (for example, O2 duplicated a helper) do
  the v16j definitions share the total call budget for that source name.

Extra calls to one function never offset calls lost by another. This is a
readability comparison, not a behaviour oracle: on some listed rows
de-inlining in v16j_verified changes behaviour.

Row lists:

- `tests/class2_O2_rows.tsv` lists the O2 program-configs where some function
  has a shortfall in main's v17_wip (class 2, lost de-inlining), generated on
  main 4c0350c (run 51786711217): 3,969 rows, 1,416 programs.
- `tests/class2_O2_rows_ddd5deb.tsv` is the same list on main ddd5deb (run
  51786713862): 3,859 rows, 1,366 programs. Readability run 51499210058 first
  found class 2 on ddd5deb.
- `class2_remeasure.py list` and `list-merge` regenerate a list. Each row
  carries main's missing calls and the functions concerned.

The mode measures both lists in one pass and writes a report for each.
It runs v16j_verified at O2 only (g0, g1 and g2). The workflow ref's v17_wip
(main) and the candidate run at all nine configs for attempt probing.
Each listed row compares v16j with the candidate:

- **recovered**: no function of v16j has a shortfall in the candidate;
- **real gap**: some function has one; missing calls are the sum of the
  shortfalls. A real gap at O2g0 is "g0 only" when its input has no real gap at
  O2g1 or O2g2.
- **other**: a compile error or a v16j or candidate decompile error.

The same pass reports:

- unlisted O2 program-configs where the candidate has a shortfall against v16j
  (new rows), and decompile errors outside the list;
- rows where main no longer gives the listed missing calls, including
  main-only decompile errors. These errors do not discard the candidate
  comparison or count as unlisted errors in the other report;
- `decompileOnce` attempts. Main and the candidate also decompile every input
  at all nine configs through a test-only probe that counts attempts and tags
  the cause at every site that discards one.
  - A BQ discard is the coverage check after lifting, or a printer
    `retryOuter` from a site refusal or an out-of-scope outer binding.
  - Other causes are recorded independently: runtime helper (`rtRef`),
    constructor, tail guards, btTargetOnly, buOff, noRt and forced refusals.
  - Builds without the probe anchors are reported as unknown.
  - Rows show `attempts/BQ discards (other causes)`. The report lists, for
    main and the candidate, the program-configs with each kind of discard.

The candidate:

- `new` is the candidate's branch name or full commit SHA in
  this repository. It is resolved to one commit before the shards
  start.
- Its `builds/LuauDecompiler_v17_wip.luau` is measured.
- The summary records whether that bundle equals this checkout's bundler run
  on the candidate's `src/`.

`class2-report` holds, per list:

- the class tables per config and per corpus;
- the top 20 real gaps as diffs;
- per-row TSVs (`class2-rows.tsv`, `class2-rows_ddd5deb.tsv`).

The reports themselves are `class2-report.md` and `class2-report_ddd5deb.md`.
Each shard's artifact keeps the source and both texts of its top real gaps per
list.

```sh
ci_dispatch.sh equiv.yml main -f class2=true -f new=CANDIDATE_BRANCH_OR_SHA
```

## Relative speed

Use **Speed comparison** (`speed.yml`) for decisions. Inputs are `base`
(`builds/LuauDecompiler_v16j_verified.luau`), `candidates` (space-separated,
default `builds/LuauDecompiler_v16k_wip.luau`), `rounds` (45), `aa` (true),
`frozen` (`tests/frozen/v16j3_suite`) and `fuzz` (40). The job runs `lscpu`,
then a single, single-threaded Python process alone on its VM. It publishes
the table in the summary and the text, JSON and build provenance (`builds.tsv`)
in the `speed` artifact. The benchmark job has read-only access. A separate
publish job downloads successful results and writes one row per run in the public
[speed ledger](https://github.com/oinkskibidi/luau-decompiler/blob/speed-results/SPEED.md)
and raw output in `runs/<run_id>.txt` on `speed-results`, never on `main`.

For the base and each candidate, use a repository path at the dispatched
commit or `REF:PATH` to fetch a branch, tag or full commit SHA from `origin`.
Use slash-separated components beginning with a letter, digit or underscore
and containing only ASCII letters, digits, underscores, dots and hyphens.
The summary maps each input to its resolved commit and file SHA-256.

```sh
gh workflow run speed.yml --ref main \
  -f base=main:builds/LuauDecompiler_v16j_verified.luau \
  -f candidates='builds/LuauDecompiler_v16k_wip.luau modsplit:builds/LuauDecompiler_v17_wip.luau'
```

Equivalent command from `tests/` on the dedicated runner:

```sh
python cpugate_r1.py ../builds/LuauDecompiler_v16j_verified.luau \
  ../builds/LuauDecompiler_v16k_wip.luau --rounds 45 --aa --json speed.json
```

The corpus contains two scale programs (k=32 at O2g0 and O1g2), the frozen
behaviour suite at O2g2 and O0g0, then fuzz_r1 seeds starting at zero at
O2g0. Each bytecode is prefixed with its eight-byte big-endian length for
the corpus SHA-256. Check the hash before comparing results. CPU model,
core count, load averages, Python and pluau versions and build hashes are
recorded. **Never compare absolute times between jobs or machines.**

Each build, including the optional A/A copy of the base, gets a separate
Luau VM in the same process. After one warm-up, each round rotates the VM
order and reverses it on odd rounds. A full collection precedes every timed
loop. In-loop collection counts toward the VM's `os.clock()` measurement.

Read the median of paired round ratios, not a ratio of medians. With A/A,
divide candidate time by the geometric mean of the two base times; otherwise
divide by base time. A ratio above 1 means slower. The 95% bootstrap interval
uses 10,000 fixed-seed resamples of round ratios. The copy/base interval
must include 1; otherwise extend the run before drawing conclusions.
An interval wholly above 1 indicates a regression; one including 1 or below
it means no measurable regression.

After a successful PR gate, the informational speed job compares the PR
head's v17_wip file with that file at the PR base SHA, skipping identical
hashes or a base without v17_wip. Its 15-round A/A screen never blocks the PR. Use 45 rounds for a
decision, extending the run if A/A is invalid.

### Diagnosing regressions

Run **Profile decompiler** (`profile.yml`) with `base` and `candidate`
(default v16j verified and v17_wip). It also runs on PRs changing the profiler
or its workflow. One job uses the same corpus builder and defaults as the
speed gate. Check the corpus hash in the summary or `profile` artifact.
Each pass counts failed decompiles and reports the first failing chunk instead
of ranking an incomplete sample. A new run on the same ref cancels the previous one.

Six interleaved rounds compare the candidate with the mean of two base VMs.
Rows rank median paired changes as a percentage of the entire base profile,
not the individual row. The second column shows copy-minus-base noise.
Passes use the built-in phase timers; `print+rest` includes parsing and all
other untimed work. The separate function run wraps column-zero definitions,
subtracts wrapped children and reports median calls. Unwrapped work stays
with its caller, and wrapper overhead can distort ranks. A missing function
counts as zero, so check renames and moved code. Never add the two tables
together or use instrumented results for a speed decision.

## Scaling

The fixed speed corpus measures overall cost, not growth. Before promotion,
run **Scaling gate** (`scale.yml`) against current stable, in addition to
the strict correctness and relative speed gates:

```sh
gh workflow run scale.yml -f base=builds/LuauDecompiler_v16j_verified.luau \
  -f candidates=builds/LuauDecompiler_v17_wip.luau -f families=all
```

Use repository paths or `REF:PATH` for the base and space-separated candidates.
`families` accepts `all` (four shards), comma-separated names from `FAMILIES`
in `tests/scale_r3.py`, or `screen` (one measurement job, reduced caps).
For example, `gh workflow run scale.yml -f families=screen` runs a quick
check, not a promotion gate. Non-draft PRs changing `src/` also run this
informational screen against the PR base in `ci.yml`, with a five-minute
job limit. It waits for the gate to finish to keep the PR within eight
concurrent jobs, but still runs if the gate fails after lint succeeds.
Changes to the benchmark or its workflow run a full PR comparison
of the base revision's v17 against the merge build, without publishing.
This isolates new regressions from existing v17 vs stable differences.
If both builds have identical hashes, relative timing differences are A/A
noise, not code changes. Dispatches append the report
to `SCALING.md` on `speed-results`, including failing comparisons.

Each family doubles its size parameter in O2g0 and O1g2 by default. The base determines
the last size (target 2–4 seconds, stopping before a projected overshoot or
at a family cap). Compiler limits can make this much shorter. DU grows the
backward child list chain of a compiled seed rather than source nesting.
The five inline seeds are separate series. To isolate expression growth,
use `concat_calls`, `fields`, `methods`, `comparisons`, `interpolation` or
`nested_tables`. `upvalues` grows the captures of one closure, `selects`
repeats vararg selection, and `repeat_break`, `elseif_locals` and `returns`
grow loops with exits, arms with scoped locals and early returns respectively.
`nested_captures` grows the number of conditional breaks after a loop capture
and the length of their shared tail together, keeping nesting depth fixed.
`many_captured` grows the number of distinct loop locals captured by reference,
one closure per local, up to 192 to stay within the compiler's local limit.
`deinline_methods` grows the number of module methods around two inlined
`mirror` calls to expose whole-chunk retries (#192). It uses O2g1 and O2g2
because O2 inlines the calls and de-inlining requires line information.
At O1g1 and O2g1, `split_setlist` grows the number of separate split constructors
in one function and `split_setlist_tail` grows the positional tail of one split
constructor. These isolate repeated whole-function and prefix scans respectively.
`guards` grows the number of `continue` guards in one `while` loop. At its
cap of 16000, also used by the screen, the guards take about 48K instruction
words at O2g0, past Luau's 16-bit jump range, so the compiler inserts JUMPX
trampolines (#58). With v16j as the base, its quadratic guard cost (#100)
ends the series at n=2000, before JUMPX is reached; with v17_verified
(pre-#220) as the base, adaptive stopping reaches n=16000 where v17_verified
falls back to a slow state machine (~10–15 min for `guards` with the 10 s
extra-round cap below).
Each runner uses a separate VM
in one process, warming each build once per size, then alternating builds
for three rounds. At the last size (including screen caps and adaptive
stops), every build whose three-round minimum is at most 10 seconds
continues for six more rounds without another warm-up, while any build
already above 10 seconds stops at three rounds (bounding cliff inputs
such as pre-#220 `guards` at n=16000 without starving a fast candidate of
its nine refinement samples). The first
three rounds determine when to stop; the minimum across all final
samples determines the reported CPU time and ratios. Collection stays
outside the timer. Never compare times across jobs.

In the summary and `scaling` artifact, **p** is half the base-2 logarithm of
the last value divided by the value two doublings earlier (1 linear, 2
quadratic); **q** is candidate/base CPU at the largest size. Expand the
ratios for each doubling. JSON includes samples, byte counts and digests.
`DIFF` reports nonidentical final output, not a correctness verdict.
CPU p increasing by more than 0.15 with q above 1.05, or q above 1.10
alone, is a regression. The 1.05 guard limits noise on fast inputs.
When final output differs, a bytes p increase above 0.15 fails if the
candidate adds more than 1.05 times as many bytes as the base over the
last doubling (final size minus previous size). An increase in bytes p
above 0.5 fails for differing output regardless of that increment. This
avoids flagging constant savings as steeper growth while still catching
quadratic growth from a small starting size. Linear
families also require CPU and output-byte exponents at most 1.3. If the
compiled instruction stream's own word-count exponent (`code_words`) plus
0.15 is higher, that becomes the CPU limit: crossing Luau's 16-bit jump
range in `guards` at n=16000 inserts JUMPX trampolines for long jumps,
tripling the instruction stream over the last doubling
(`code_words_p ≈ 1.30`) even for strictly linear-in-bytecode work, while
excluding g2 debug tables keeps every non-JUMPX family at 1.30 at its full
cap (early stops can still rise when small-n instruction growth exceeds
1.15, such as `dn` O2g0 at the screen cap n=16 where
`code_words_p ≈ 1.20`). If the
source text's own byte exponent plus 0.05 is higher, that becomes the
output-byte limit: `nested_if` indents its source one tab per level, as the
output does, so faithful output grows quadratically. The margin is small
because byte counts are deterministic. Known class or byte exceptions are
marked XFAIL with an issue (#41, #64, #95, #192 and #273), each with an
explanatory comment immediately above its entry in `tests/scale_r3.py`.
Scaling XFAIL tags must name an open issue; the only exception is #95
(accepted limitation, closed not planned). They do
not excuse new relative regressions. XPASS means the limits now hold. Check
both configurations before closing the issue and removing the exception. A
relative regression doesn't block promotion automatically. The lead weighs it
against what the build fixes (see the [promotion checklist](../builds/BUILDS.md#promotion-checklist)).
Worse growth class than stable blocks promotion unless the build entry lists it as an exception
with an open issue. Hard limits apply regardless: at most 5% slower than stable on the speed corpus,
and at most 1.5× stable's CPU time on any scaling family at its largest size.

## Permanent cases

Reduce a failing program, then add a new file under `tests/regress.d/`
per fix, for example `0094-two-result-local-limit.luau`. Give each
independently runnable section a unique name and a comment explaining the bug. Use
deterministic prints or returns to expose the difference. For example:

```luau
--== RNNN_capture_after_store
-- A closure must see the later store, not a copy of the original value.
local x = 1
local function read() return x end
x = 2
return read()
```

Run `python harness_r3.py BUILD regress.d/0094-two-result-local-limit.luau normal forced roblox --filter RNNN`.
The harness compares printed output, returns and normalized errors in fresh
VMs for each O0–2 × g0–2 pair. Forced mode uses `forceDispatch`; Roblox mode
re-encodes opcodes and adds 24 trailing bytes, checking the listing against
plain output as well as behaviour. Use separate `style.luau` sections with
`--@ present:` or `--@ absent:` assertions for source-shape requirements.

`harness_r3.py` runs each chunk directly in a fresh VM's `_G` without
`setfenv`, so `rawequal` observes Luau's `DUPCLOSURE` sharing just as in
standalone execution. The runner captures its builtins as upvalues before
the chunk can replace them. `tests/modules/harness_ck.py` keeps a per-chunk
`setfenv` environment so modules can use `getfenv(2)` to change the
requiring chunk's globals without changing `_G`.

## Tool reference

Prefix each invocation with `python`. `BUILD`, `A`, `B`, `REF` are build
paths, `TESTS` is a sectioned suite and `SRC` is one standalone source file.
`S N` means first seed and count; `MODES` means space-separated mode names.

| Invocation | Purpose |
| --- | --- |
| `decompile_r1.py BUILD INPUT [OUTPUT] [--opts 'header=false']` | Decompile one binary and check compilation. |
| `gate_r1.py BUILD TAG [--jobs N]` | Run and judge the correctness gate. |
| `hunt_r1.py plan` / `collect` | Workflow range planning and failure collection; see `hunt.yml` for arguments. |
| `reduce_ci.py --build BUILD --case-file TESTS --case-name NAME --config O1g0 --mode normal --kind fbcount` | Reproduce and minimize one failure. |
| `failure_keys.py` | Shared parser for gate and hunt keys; imported, not a CLI. |
| `tests/test_ci_tools.py` (**root**) | Hosted smoke checks for workflow helpers. |
| `tier_r1.py BUILD TIER [--ref REF]` | Escalate through smoke, quick, merge and gate; compare optimizations with a reference. |
| `harness_r3.py BUILD TESTS MODES [--shard K/N]` | Differential execution oracle. |
| `fuzz_r1.py BUILD S N MODES` | Closures, loops, sparse tables and multiple returns. |
| `fuzz_r2.py BUILD S N MODES` | Metatables, swaps, coroutines, protected calls and iterators. |
| `fuzz_r3a.py BUILD S N MODES` | Control flow, joins, lifetime and register pressure. |
| `fuzz_r3a2.py BUILD S N MODES` | Harder deterministic control-flow and lifetime cases. |
| `fuzz_r3b.py BUILD S N MODES` | Inlining, expression order, constants and data. |
| `fuzz_r4.py BUILD S N MODES` | Interacting effects, sparse moves, constant and register boundaries. |
| `coverage_r1.py run BUILD --shard K/N --out F.json` | Statement coverage of a build over suites and generators; `report` maps it to `src/`. |
| `fuzz_r5.py BUILD S N MODES` | Call frames after inlining, table layout, folding with a replaced environment, local and register limits. |
| `fuzz_r6.py BUILD S N MODES` | Literal round trips, assignment order and iteration. |
| `fuzz_r7.py BUILD S N MODES` | Proxy operators, floating-point conditions, interpolation and fractional loops. |
| `fuzz_r8.py BUILD S N MODES` | Coverage-guided: repeat/continue, reverse constants, kept multret, lazy def-use, method order. |
| `fuzz_r8b.py BUILD S N MODES` | Retry stages for folded conditions, early exits and shared tails. |
| `fuzz_r9.py BUILD S N MODES` | Control-flow transform tests, including long jumps, register pressure and nested closures. |
| `fuzz_r10.py BUILD S N MODES` | Captured-table shapes: key order and length after direct, closure and inlined stores. |
| `seeds_r1.py BUILD 5 26 62 --modes normal,forced` | Replay selected fuzz_r1 seeds. |
| `robust_r1.py BUILD TESTS [nflip]` | Check truncations and random corruptions; run under memwatch. |
| `robust_r2.py BUILD TESTS [nflip] [--shard K/N] [--lane I/L]` | Shardable malformed-input checks. `--list-points` lists truncation counts and hashes without decompiling; `--raw-offsets` appends the comma-separated offsets. |
| `memwatch_r1.py 2500 python robust_r2.py BUILD TESTS` | Monitor child RSS in MB and stop over-limit runs. |
| `resources_r1.py [MAX_JOBS]` | Show adaptive parallelism from CPU, memory and thermal data; `DECOMPILER_QUIET_FILE` overrides `tests/.quiet`. |
| `style_r1.py BUILD style.luau [--show NAME]` | Check text assertions and behaviour in normal mode. |
| `stress_r1.py BUILD --modes normal,roblox` | Exercise local-variable and nesting limits. |
| `readability_r1.py A B --gen fuzz_r2 --seeds 0:10` | Compare readability symptoms on generated programs; `compare`/`report` rank regressions over all inputs. |
| `equiv_r2.py REF BUILD TESTS --fuzz N --malformed N` | Require identical output across an optimization, including malformed cases. |
| `same_output_r1.py A B TESTS [--forced]` | Compare decompiled text for nine configurations. |
| `fbcount_r2.py BUILD S N --tests TESTS --gen fuzz_r1` | Count state-machine fallbacks separately for suite and generator. |
| `tests/fbcount.py BUILD S N` (**root**) | Legacy combined count using `tests/all.luau` and fuzz_r1. |
| `tests/fbwhy.py BUILD S N` (**root**) | Group fallback reasons for `tests/all.luau` and fuzz_r1. |
| `fbwhy2.py BUILD S N` | Group fallback reasons for fuzz_r2. |
| `reduce_r2.py BUILD SRC O g [mode]` | Minimize a behaviour failure by deleting lines and simplifying blocks. |
| `reduce_r3.py BUILD SRC O g MODE N` | Minimize while preserving the first N prelude lines. |
| `reduce_fb.py BUILD SRC O g` | Minimize a runnable fallback case. |
| `reduce_fb2.py BUILD SRC O g` | Alternative fallback reducer. |
| `cpugate_r1.py BASE CAND [CAND ...] --aa --rounds 45` | Paired relative timing, A/A noise check and bootstrap intervals. |
| `speedtest_r1.py A B --rounds 9 --tests TESTS` | Legacy interleaved timing; use only within-run ratios. |
| `bench_r2.py A B 5 TESTS` | Alternating warmed-up A/B timing. Specify TESTS explicitly. |
| `speed_r1.py BUILD [--reps N]` | Time growing program families and check recompilation. |
| `scale_r2.py BUILD [kmax]` | Measure scaling on a growing synthetic program. |
| `tests/prof_r3.py BUILD [CANDIDATE] [--reps N]` (**root**) | Phase and exclusive hotspot profiler on the speed corpus; optional `--frozen` and `--fuzz` overrides. |
