# Build history

Each file is a standalone Luau module. Status here refers to the exact bytes below.

| Build | Status | SHA-256 |
| --- | --- | --- |
| [LuauDecompiler_v17_verified.luau](LuauDecompiler_v17_verified.luau) | **STABLE** | `b621914aca766bbf46afa11a82de03cfea3281cf240d842e6355b40eb56ce562` |
| [LuauDecompiler_v17_wip.luau](LuauDecompiler_v17_wip.luau) | **Development**, generated from [src/](../src/) by `python build.py` | `b621914aca766bbf46afa11a82de03cfea3281cf240d842e6355b40eb56ce562` |
| [LuauDecompiler_v16j_verified.luau](LuauDecompiler_v16j_verified.luau) | Previous stable; speed and scaling reference | `9f81ae725d84d196fd302d01f187f8ab13675ec63fc59cd3fa4a8dc8bb78296b` |
| [LuauDecompiler_v16k55.luau](LuauDecompiler_v16k55.luau) | Immutable reference for the module split | `071df2f4433404b696b8d8ceaaf0b0b6118e5f782a7d4a4adba0122aaa014bf6` |
| [LuauDecompiler_v16k_wip.luau](LuauDecompiler_v16k_wip.luau) | Previous development build | `ab49921aa7336cde9d42d9a3afac5fb5df2d7f4eca2f215c940c37bcdeba86ad` |
| [LuauDecompiler_v15d_verified.luau](LuauDecompiler_v15d_verified.luau) | Earlier stable; historical speed reference | `8b13a475279f6e5b49aa5abe34b9a8a1ebfe7c0c0ff3d5f5b34c59103cc3d817` |

## Promotion checklist

- Full strict correctness gate passes without exceptions.
- Relative speed gate against current stable, on the speed corpus.
- [Scaling gate](../docs/TESTING.md#scaling) against current stable.

Correctness is the hard requirement. Speed and scaling are weighed against what a build fixes,
because the priority order is behaviour, then readability, then speed:

- **Speed.** A build that fixes real behaviour or readability bugs may be promoted even if it is
  somewhat slower than stable on the speed corpus. Any slowdown is stated in its build entry with an
  open performance issue to win it back. A slowdown with nothing to show for it is a regression to
  fix before promotion.
- **Hard limits, whatever the build fixes:** nothing unreasonably slower is promoted. On the speed
  corpus, the build may be at most 5% slower than stable (q ≤ 1.05). On any scaling family at its
  largest size, it may be at most 1.5× stable's CPU time. Beyond that, the slowdown must be fixed first.
- **Scaling.** Constant-factor differences on a scaling family are judged like speed. Worse
  *growth* than stable (for example linear becoming quadratic) blocks promotion, unless the family
  is an unusual input shape, the gap is small at realistic sizes, and an open issue tracks it. Such
  a build entry lists each exception.
- The lead orchestrator makes and records these calls in the build entry. A known wrong-value bug
  doesn't count as fixed just because the gate passes, so the open behaviour bugs are reviewed
  before every promotion.

## v17 · Full gate PASS, 2026-12-25

Modular build generated from [src/](../src/) by `python build.py` at commit `56e6986b6b9819051d9e6e3270c6d6eea5fd1d01`,
SHA-256 `b621914aca766bbf46afa11a82de03cfea3281cf240d842e6355b40eb56ce562` (byte-identical to
`LuauDecompiler_v17_wip.luau` at `56e6986`; the generated header retains the legacy
`Version v16j (work in progress)` string from `src/header.luau` so the verified snapshot matches
the tested bytes verbatim).

### Correctness gate

Strict gate `promo-56e6986` (run `51826122979`, conclusion `success`) passed on the live suite
(2,529 cases: 22,617/22,617 checks in normal, 22,527/22,527 in forced, and 22,617/22,617 in roblox)
with no known-failure exceptions supplied (`KNOWN` empty; `tests/known/v17_wip.txt` is also empty).
All 38 historical seeds passed, as did all four promotion fuzz ranges:

| Generator | Seeds (inclusive) | Checks |
| --- | --- | ---: |
| fuzz_r1 | 12000–12599 | 16,200 |
| fuzz_r2 | 4000–4399 | 10,800 |
| fuzz_r3b | 1000–1149 | 4,050 |
| fuzz_r3a2 | 2000–2199 | 5,400 |

No truncations were accepted in 17,147,193 trials across all 24 robustness shards;
227,610 corruptions caused zero non-string errors. Style passed 1,172/1,172,
style_forced 69/69, modules 198/198 per mode, and stress 420/420. Suite state-machine
fallback (`fbcount_r2.py` on the live suite): **0 of 22,617** decompilations (0.00%).
To reproduce from commit `56e6986` (using `builds/LuauDecompiler_v17_wip.luau`, or
`builds/LuauDecompiler_v17_verified.luau` on the promotion commit and later; or via Actions `gate.yml`
with `known=''`, `robust=true`, and the same four fuzz ranges):

```sh
python tests/gate_r1.py builds/LuauDecompiler_v17_wip.luau promo-56e6986 \
  --suite-shards 8 --robust-shards 24 \
  --fuzz1 12000:600 --fuzz2 4000:400 --fuzz3b 1000:150 --fuzz3a2 2000:200
```

### Pre-promotion regression sweeps and open behaviour bugs

Promotion-blocking regressions against stable v16j resolved before promotion:
- seed 111891 self-capturing local function join (upstream #250, merged upstream #256);
- staged-forward split debug local reads at O2g2 (upstream #257, fork PR #1, `cc4c040`);
- forced-mode nested `fuzz_r5` constructor layout regressions and linear split-SETLIST replay analysis (upstream #254/#8, fork PR #9, `b4932b8`);
- whole-chunk de-inlining retry on closure boundary lines (upstream #192 speed bar, fork PR #7, `bec5b6f`);
- single-use inlined debug local folding at g2 (upstream #51 Part A, fork PR #4, `2df1194`);
- normal-mode `fuzz_r5` pairs-order regression (upstream #272, fork PR #11, `e06b24f`);
- residual split-constructor size reservation and empty-literal local-declaration prediction (`fuzz_r5` seeds 2107969/2109105 and `fuzz_r3b` reassigned-table seeds, fork PR #13, `56e6986`).

Fresh pre-promotion fuzz sweeps on the promoted bytes (`b621914aca76`):
- `fuzz_r5` 2100000–2111111 (runs `51820891744` and `51820119449`, 300,024 checks): 18 total mismatch keys
  vs 17,806 on v16j (6,246 in fork run `51807729949` for 2107408–2111111, plus 11,560 for 2100000–2107407
  recorded in PR #11/#13), **0 v17-only keys**;
- `fuzz_r3b` 707408–711111 (run `51820894316`, 100,008 checks): **0 failures**;
- `fuzz_r8b` 3704–7407 (run `51831218273`, 100,008 checks): **0 failures**, 0 normal-mode fallbacks.

Open behaviour bugs reviewed prior to promotion (`tests/open_bugs.luau`):
- One documented non-gating split-constructor residual — `R254_OPEN_dynamic_key_before_positionals`
  (recorded in `tests/open_bugs.luau` and fork PR #13, `56e6986`, failing normal/roblox in the recorded
  non-gating witness where neither trailing-nil padding nor keyed-positional staging is sound for an
  unknown dynamic key placed before positional items) — is accepted as a documented non-gating edge case
  for post-refactor follow-up (not asserted to be shared with stable v16j across all levels).
- Remaining open behaviour items in `tests/open_bugs.luau` (other multiline/reassigned split-constructor
  cases under upstream #8, unrolled-loop re-inlining under upstream #10, and pre-existing upstream
  #14/#30/#53/#236/#237) are shared with stable v16j or non-gating; upstream #51 Part B is deferred to the
  post-v17 refactor phase.

### Speed and scaling vs stable v16j

- **Speed corpus (90 rounds, A/A valid):** median ratio **`q = 0.9399 [0.9384, 0.9417]`** vs stable v16j
  (run `51826125894`, conclusion `success`, Intel Xeon Platinum 8370C, corpus `a5063022...`, 536 chunks;
  A/A `copy/base = 0.9997 [0.9986, 1.0018]`, valid) — roughly **6.0% faster** than stable v16j, well under
  the 1.05 hard limit.
- **Scaling gate (`families=all`, 90 family/config rows, run `51826128768`, workflow conclusion `failure`
  due solely to the two `deinline_methods` `FAIL time` rows below):**
  **64 PASS, 21 XPASS, 2 FAIL time, 1 XFAIL class, 2 XFAIL bytes.**
  - **Hard limits and growth class:** **0 rows exceed 1.5× stable** (max `q = 1.233`) and **0 rows have
    worse growth class than stable**.
  - **Tag history:** twelve scaling tags were removed in v17 by upstream #218 (`dv`, `logic`, `comparisons`)
    and #243 (`dq`, `ds`, `elseif`, `closures`, `guards`, `expression`, `nested_tables`, `upvalues`,
    `many_captured`), and `nested_if` was separately untagged by upstream #247 (O1g2 output bytes now
    `PASS` against its own indented source, `max(1.3, source_p + 0.05)`). Families `cb`, `db`, `de`, and
    `mixed` remain tagged (upstream #11/#29/#32/#97) and measure `XPASS`.
  - **Selected timing and output-growth improvements vs v16j:** `nested_tables` (q 0.005–0.006, superlinear
    to linear), `logic` (q 0.010, quadratic to linear), `db` (q 0.031–0.033, XPASS), `comparisons`
    (q 0.039–0.040, output growth `p` 2.32 → 1.03), `guards` (q 0.055), `dv` (q 0.058–0.062, quadratic to
    linear), `cb` (q 0.092, XPASS), `de` (q 0.164–0.167, XPASS), `mixed` (q 0.239–0.256, XPASS),
    `nested_if` (q 0.276–0.278), and `many_captured` (q 0.868–0.877, already linear on v16j).
  - `split_setlist` and `split_setlist_tail` (added with fork PR #9) all **PASS** vs v16j
    (`split_setlist`: q = 1.067 O1g1, 1.042 O2g1; `split_setlist_tail`: q = 0.959 O1g1, 0.967 O2g1;
    linear growth, byte-identical output).
  - `returns`, `elseif_locals` (upstream #208), and `nested_captures` all **PASS** both configs on the
    final promotion build:
    `returns` (n = 1024) q = **1.066** (O2g0, p 1.141 → 1.162) and **1.070** (O1g2, p 1.141 → 1.170);
    `elseif_locals` (n = 512) q = **1.057** (O2g0, p 1.005 → 0.988) and **0.868** (O1g2, p 1.134 → 0.993);
    `nested_captures` (n = 1024) q = **1.089** (O2g0, p 1.073 → 1.085) and **1.068** (O1g2, p 1.049 → 1.019).
    Upstream #208 remains open for remaining printer/lifter (upstream #198) win-back after the post-v17 refactor.
  - `locals` (upstream #108, O1g2, n = 4096): `XFAIL class`, faster and lower-exponent than stable
    (p 2.030 → 1.913, q = **0.575**, byte-identical).
  - `nested_functions` (upstream #95, closed not planned): `XFAIL bytes`, output byte-identical to stable at every
    size (bytes exponent 1.734 in both builds; CPU q = 1.031 O1g2 / 0.757 O2g0); growth is shared with
    stable, tag kept.

#### Accepted constant-factor scaling exception (≤ 1.5× stable, same growth class)

- **`deinline_methods` constant factor (post-v17 performance follow-up, overlapping upstream #192/#208/#198).**
  With fork PR #7 (`bec5b6f`, upstream #192 boundary-line exemption; avoiding the whole-chunk retry that
  previously pushed `deinline_methods` to ~2.2–2.4× vs v16j), `deinline_methods` at n = 512 produces output
  byte-identical to stable v16j at every size (n = 32..512) with linear growth matching stable
  (`p` 1.076 → 1.098 at O2g1, 1.074 → 1.120 at O2g2; bytes `p` 1.004 in both).
  Final promotion figures (run `51826128768`): **q = 1.233** (O2g1, 0.2883 s → 0.3554 s) and **q = 1.195**
  (O2g2, 0.3503 s → 0.4185 s) — the only two `FAIL time` rows across all 90 scaling rows. Well under the
  1.5× promotion limit and accepted for promotion; tracked for post-v17 constant-factor win-back alongside
  upstream #208/#198 (GitHub Issues are disabled on this fork, so no separate fork issue is opened).

### Readability notes vs stable v16j

- **Full readability comparison vs v16j (run `51826131948`, 54,738 program-configs, normal mode):**
  candidate has **0 decompile errors** (vs 54 on v16j).
  - **Metrics improved:** `state_machine` (1,443 better / 18 worse), `local_functions` (24,132 / 4,682),
    `local_function_calls` (10,317 / 6,415), `argN_params` (12,920 / 2,883), `nil_padding` (703 / 7),
    `continue_surplus` (235 / 65), and `single_use_copy` (3,257 / 2,892).
  - **Metrics worse:** `invented_vN` (6,187 worse / 4,859 better), `paren_empty_table` (3,317 / 0),
    `double_negation` (347 / 0), `self_assignment` (31 / 11), and `copy_field_store` (24 / 0);
    output lines (context) were longer in 28,434 configs vs shorter in 8,463.
- **De-inlining at O2g0 (by design, soundness fix).** Without line information (g0), v17 does not restore
  inlined calls. Without source lines, the matcher cannot distinguish an inlined copy from hand-written code
  that is instruction-for-instruction identical to a local function's body; restoring such code adds a stack
  frame observable via `debug.info`, stack depth, and tracebacks after recompiling. v16j lacked this guard
  and produced wrong-value outputs on coincidental matches (`R092_CF01`, `R092_CF03`, `R092_BQ_COINCIDENTAL_*`).
- **Class-2 O2 call-count shortfalls (run `51826134693`, `tests/class2_O2_rows.tsv`, `bundle == rebuild of src: yes`):**
  of 3,969 listed O2 shortfalls against v16j (0 errors on listed rows), **2,555** are at O2g1/O2g2
  (1,282 O2g1 + 1,273 O2g2) and **1,414** are at O2g0 (133 g0-only rows plus 1,281 rows on inputs that also
  have g1/g2 shortfalls; the report's `3,836` figure excludes only the 133 g0-only rows). The report also
  flags list drift (11 of 3,969 listed rows differ in missing-call count vs the saved list, 331 unlisted O2
  shortfalls on newer tests/generators, and 27 unlisted decompile errors; the separate nine-configuration
  readability run at `fuzz=100` — 300 seeds per generator — recorded 54 reference errors and zero candidate
  errors, consistent with reference failures). Genuine BQ4.1
  coverage gaps still trigger a conservative whole-chunk retry for soundness; per-site gap confinement
  (upstream #192/#239, Step A and Step B planner) is deferred to the post-v17 refactor phase.

## v16j · Full gate PASS, 2026-11-02

Gate `v16j3` used the [247-case snapshot](../tests/frozen/v16j3_suite).
The suite passed 2,223/2,223 checks in **each** of normal, forced and roblox.
All 38 historical seeds passed, as did all four fuzz ranges:

| Generator | Seeds (inclusive) | Checks |
| --- | --- | ---: |
| fuzz_r1 | 12000–12599 | 16,200 |
| fuzz_r2 | 4000–4399 | 10,800 |
| fuzz_r3b | 1000–1149 | 4,050 |
| fuzz_r3a2 | 2000–2199 | 5,400 |

No truncations were accepted in 1,008,928 trials; 22,230 corruptions caused no crashes.
Style passed 196/196 and stress 370/370. State-machine fallback: zero on the suite,
0.37% of fuzz_r1 decompilations. Newer regressions cover bugs discovered **after**
this gate, so v16j is expected to fail parts of the live suite. To reproduce from the repository root:

```sh
python tests/gate_r1.py builds/LuauDecompiler_v16j_verified.luau v16j3 \
  --frozen tests/frozen/v16j3_suite --fuzz1 12000:600 --fuzz2 4000:400 \
  --fuzz3b 1000:150 --fuzz3a2 2000:200 --fb
```

## v16k · Installed 2026-11-04

v16j plus fixes merged since that gate (regressions R069 onward and style
cases S014 onward). Superseded by the modular v17 development build.
