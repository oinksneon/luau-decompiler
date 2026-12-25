# v17 WIP differential test batches

Seed ranges are inclusive. Same-level batches run all nine compiler configurations in
`normal`, `forced` and `roblox` modes. New keys exclude `badtest` and
`tests/known/v17_wip.txt` entries. They count failing combinations of seed,
configuration, mode and failure kind, not distinct bugs.
For earlier `fuzz_r4` coverage, see [the initial test runs](HUNTS_R4.md).
Run IDs below the `05f600b` sweep refer to the pre-migration history.

## Promotion sweeps on v17 (`56e6986`)

These sweeps ran on the promoted v17 bundle (`b621914aca76`), on `56e6986` or on
PR #13 head `854401a`, which has a byte-identical bundle. The two same-level
batches made 200,016 checks: **all passed and no new keys appeared**.

| Generator | Seeds | Build SHA-256 prefix | Run ID | Checks passed | New keys |
|---|---|---|---|---:|---:|
| `fuzz_r8b` | 3704–7407 | `b621914aca76` | `51831218273` | 100,008 | 0 |
| `fuzz_r3b` | 707408–711111 | `b621914aca76` | `51820894316` | 100,008 | 0 |

There were no normal-mode state-machine fallbacks in `fuzz_r8b`. All 616 in
`fuzz_r3b` passed.

The `fuzz_r5` regression sweeps against v16j cover 11,112 seeds on v17
(2100000–2111111). Of 300,024 checks, **300,006 passed**, with no fallbacks.
There were 18 keys on v17 and 17,806 on v16j, with no v17-only keys.

| Generator | Seeds | Main run | v16j runs | SHA-256 prefixes (main/v16j) | Main keys | v16j keys | v17-only keys | Issues |
|---|---|---|---|---|---:|---:|---:|---|
| `fuzz_r5` | 2100000–2107407 | `51820891744` | `51697196553` + `51723173919` | `b621914aca76/9f81ae725d84` | 12 | 11,560 | 0 | — |
| `fuzz_r5` | 2107408–2111111 | `51820119449` | `51807729949` | `b621914aca76/9f81ae725d84` | 6 | 6,246 | 0 | — |

The rows passed 200,004 of 200,016 and 100,002 of 100,008 v17 checks. The v16j
runs in the first row cover 2100000–2103703 and 2103737–2107049, not seeds
2103704–2103736 or 2107050–2107407. All v17 keys in that row are within the
covered ranges. Run IDs `51697196553` and `51723173919` refer to the
pre-migration history.

## Same-level sweeps on `2a7d552` and later

Of ten batches, six ran on `2a7d552`, one (`fuzz_r3b` 110504–114207) on
`4817949`, and three (`fuzz_r4`, `fuzz_r7` and `fuzz_r8` 39040–42743) on
`4e0972a`. Across 1,000,080 checks, **999,918 passed and no new keys appeared**.

| Generator | Seeds | Build SHA-256 prefix | Run ID | Checks passed | New keys |
|---|---|---|---|---:|---:|
| `fuzz_r4` | 163408–167111 | `fea2eb66cee5` | `51725231867` | 100,008 | 0 |
| `fuzz_r8` | 39040–42743 | `fea2eb66cee5` | `51724029360` | 100,008 | 0 |
| `fuzz_r7` | 9408–13111 | `fea2eb66cee5` | `51723207363` | 100,008 | 0 |
| `fuzz_r3a2` | 135808–139511 | `ac6b3189e07c` | `51719798493` | 100,008 | 0 |
| `fuzz_r3b` | 110504–114207 | `df384c365531` | `51719268538` | 100,008 | 0 |
| `fuzz_r6` | 9408–13111 | `ac6b3189e07c` | `51718185716` | 100,008 | 0 |
| `fuzz_r2` | 136608–140311 | `ac6b3189e07c` | `51716663345` | 99,846 | 0 |
| `fuzz_r3b` | 703704–707407 | `ac6b3189e07c` | `51711609846` | 100,008 | 0 |
| `fuzz_r3b` | 114208–117911 | `ac6b3189e07c` | `51710693172` | 100,008 | 0 |
| `fuzz_r8` | 31632–35335 | `ac6b3189e07c` | `51710690024` | 100,008 | 0 |

The 162 excluded checks came from timeouts in the original `fuzz_r2` programs
for seeds 136881, 137118, 138049, 138132, 139007 and 139201.
All normal-mode state-machine fallbacks passed: 593, 607 and 665 in the
`fuzz_r3b` batches starting at 110504, 114208 and 703704, respectively, and
1,038 in `fuzz_r3a2` (693 `large-short-circuit` and 345 `long-mixture`).

## Regression hunts against v16j on `1079230`

A v17-only key fails on `main` but passes on v16j for the same seed,
configuration and mode. Both builds timed out on the original programs for
`fuzz_r2` seeds 700173, 701832 and 702756 and `fuzz_r3b` seed 702659, so
those checks are excluded as `badtest`. The larger v16j counts reflect
failures in the stable build that do not reproduce on `main`.

| Generator | Seeds | Main run | v16j run | SHA-256 prefixes (main/v16j) | Main keys | v16j keys | v17-only keys | Issues |
|---|---|---|---|---|---:|---:|---:|---|
| `fuzz_r1` | 700000–703703 | `51704412057` | `51704426626` | `2ef3ab732617/9f81ae725d84` | 0 | 3 | 0 | — |
| `fuzz_r2` | 700000–703703 | `51701840588` | `51703151770` | `2ef3ab732617/9f81ae725d84` | 0 | 0 | 0 | — |
| `fuzz_r3b` | 700000–703703 | `51696540875` | `51699931591` | `2ef3ab732617/9f81ae725d84` | 4 | 10 | 4 | [#257](https://github.com/oinkskibidi/luau-decompiler/issues/257) |
| `fuzz_r3a2` | 700000–703703 | `51696555979` | `51697940172` | `2ef3ab732617/9f81ae725d84` | 0 | 0 | 0 | — |
| `fuzz_r4` | 700000–703703 | `51696541425` | `51696556914` | `2ef3ab732617/9f81ae725d84` | 0 | 3,591 | 0 | — |
| `fuzz_r5` | 2100000–2103703 | `51697181062` | `51697196553` | `2ef3ab732617/9f81ae725d84` | 131 | 5,870 | 5 | [#254](https://github.com/oinkskibidi/luau-decompiler/issues/254) |
| `fuzz_r6` | 700000–703703 | `51698105613` | `51698118991` | `2ef3ab732617/9f81ae725d84` | 0 | 5,067 | 0 | — |
| `fuzz_r7` | 700000–703703 | `51699131079` | `51699146541` | `2ef3ab732617/9f81ae725d84` | 0 | 0 | 0 | — |
| `fuzz_r8` | 700000–703703 | `51699778585` | `51699794355` | `2ef3ab732617/9f81ae725d84` | 0 | 0 | 0 | — |

## Same-level regression sweep on `1079230`

| Generator | Seeds | Build SHA-256 prefix | Run ID | Checks passed | New keys |
|---|---|---|---|---:|---:|
| `fuzz_r3a2` | 132104–135807 | `2ef3ab732617` | `51695165939` | 100,008 | 0 |
| `fuzz_r1` | 118000–121703 | `2ef3ab732617` | `51696727394` | 100,008 | 0 |

All 200,016 checks passed, including 1,044 normal-mode state-machine
fallbacks in `fuzz_r3a2` (696 `large-short-circuit`, 348 `long-mixture`).

## Same-level regression sweep on `05f600b`

Across 18,520 seeds, **499,901 checks passed**. Four mismatch keys came
from one `fuzz_r3b` seed. The remaining 135 checks were excluded because
five original `fuzz_r2` programs timed out (134070, 134112, 134695, 136084
and 136515).

| Generator | Seeds | Build SHA-256 prefix | Run ID | Checks passed | New keys |
|---|---|---|---|---:|---:|
| `fuzz_r6` | 5704–9407 | `82fadeb6acb7` | `51676236632` | 100,008 | 0 |
| `fuzz_r7` | 5704–9407 | `82fadeb6acb7` | `51677374787` | 100,008 | 0 |
| `fuzz_r3b` | 110504–114207 | `82fadeb6acb7` | `51679297911` | 100,004 | 4 |
| `fuzz_r2` | 132904–136607 | `82fadeb6acb7` | `51684908507` | 99,873 | 0 |
| `fuzz_r4` | 159704–163407 | `82fadeb6acb7` | `51686828468` | 100,008 | 0 |

Seed `111891` exposed a v17 regression relative to stable `v16j` under
default settings ([#250](https://github.com/oinkskibidi/luau-decompiler/issues/250)).
It failed in normal and roblox modes at O2g0 and O2g1. In the 90-line
reduction (run 51687524234), `joinMultiAssign` put `rec23` in a multiple
declaration where its self-call resolved to an earlier numeric binding.
The [underlying bug predates v17](https://github.com/oinkskibidi/luau-decompiler/issues/250#issuecomment-8052811662):
`v16j` and `v16k_wip` also fail the reduction with de-inlining disabled.

## Regression sweep

Across three builds of `main`, **599,994 checks passed and no new keys appeared**.
The remaining 54 of 600,048 checks were invalid `fuzz_r2` checks. Each batch
covered 3,704 seeds. All 2,631 normal-mode state-machine fallbacks passed:
1,044 in `fuzz_r3a2` and 1,587 in `fuzz_r3b`.

| Generator | Seeds | Build SHA-256 prefix | Actions run | Checks passed | New keys |
|---|---|---|---|---:|---:|
| `fuzz_r4` | 156000–159703 | `812f06053ee4` | `50698429172` | 100,008 | 0 |
| `fuzz_r3a2` | 128400–132103 | `812f06053ee4` | `50699646059` | 100,008 | 0 |
| `fuzz_r2` | 129200–132903 | `812f06053ee4` | `50700847038` | 99,954 | 0 |
| `fuzz_r3b` | 106800–110503 | `3249a7e33c06` | `50702073372` | 100,008 | 0 |
| `fuzz_r6` | 2000–5703 | `7607710a6b49` | `50706948348` | 100,008 | 0 |
| `fuzz_r7` | 2000–5703 | `7607710a6b49` | `50708165904` | 100,008 | 0 |

## Cross-level comparisons

[The cross-level workflow](https://github.com/oinkskibidi/luau-decompiler/pull/184)
ran seeds 0–999 for each generator in `normal` and `roblox`. Each recompiled
trace had to match one complete original trace at either optimization level.
Of 128,000 checks, 127,780 passed, 32 were invalid and 188 reproduced known
recompile failures. **No new cross-level classes appeared.**

| Generator | Revision | Actions run | Checks passed | Other observations |
|---|---|---|---:|---|
| `fuzz_r1` | `240d1ab` | `50696665689` | 16,000 | None |
| `fuzz_r2` | `240d1ab` | `50696404662` | 15,968 | Original seeds 391 and 863 timed out |
| `fuzz_r3a2` | `240d1ab` | `50697020142` | 16,000 | None |
| `fuzz_r3b` | `240d1ab` | `50697273243` | 16,000 | None |
| `fuzz_r4` | `240d1ab` | `50696195841` | 16,000 | None |
| `fuzz_r5` | `240d1ab` | `50695670635` | 15,812 | 188 keys on 20 same-level failing seeds (`50663060710`) |
| `fuzz_r6` | `240d1ab` | `50695924225` | 16,000 | None |
| `fuzz_r7` | `8b3a902` | `50705724644` | 16,000 | None |

## Earlier same-level batches

| Generator | Seeds | Build SHA-256 prefix | Actions run | Checks passed | New keys | Issues filed |
|---|---|---|---|---:|---:|---|
| `fuzz_r1` | 100000–107999 | `39edde0a642a` | `50579101726` | 216,000 | 0 | None |
| `fuzz_r2` | 100000–103599 | `5dcf52c46672` | `50584420768` | 97,065 | 0 | None |
| `fuzz_r3b` | 100000–103999 | `de09d6b2bc6f` | `50585742464` | 107,973 | 0 | None |
| `fuzz_r3a2` | 100000–102799 | `b4ec9725ab8f` | `50598193467` | 75,600 | 0 | None |
| `fuzz_r4` | 100000–115999 | `b4ec9725ab8f` | `50599144606` | 432,000 | 0 | None |
| `fuzz_r2` | 103600–116399 | `e93a58e40a6b` | `50604263560` | 345,330 | 0 | None |
| `fuzz_r3b` | 104000–106799 | `e93a58e40a6b` | `50613815382` | 75,600 | 0 | None |
| `fuzz_r3a2` | 102800–117199 | `a27700f47b1f` | `50616977442` | 388,800 | 0 | None |
| `fuzz_r4` | 116000–155999 | `9ffef76cc6de` | `50630146278` | 1,080,000 | 0 | None |
| `fuzz_r2` | 116400–129199 | `fd611a7512a0` | `50646373794` | 345,249 | 0 | None |
| `fuzz_r4` | 530000–544399 | `14e62d0590c7` | `50652591855` | 388,800 | 0 | None |
| `fuzz_r3a2` | 117200–128399 | `1304493bad6f` | `50660514312` | 302,400 | 0 | None |
| `fuzz_r6` | 0–1999 | `09f9625e9c76` | `50666830265` | 54,000 | 0 | None |
| `fuzz_r6` | 0–1999 | `f064e536afa0` | `50668435444` | 54,000 | 0 | None |
| `fuzz_r7` | 0–1999 | `f15a56f95156` | `50690316910` | 54,000 | 0 | None |
| `fuzz_r1` | 108000–117999 | `beafddb0bbae` | `50665202919` | 269,988 | 12 | None |

All 12 `fuzz_r1` mismatches came from seed `117576` in `normal` and
`roblox` at O0, O1 and O2 with g0 or g1. Forced mode and g2 passed.
The normal O0g0 recheck (`50669573159`)
passed on `bdc8b31` after [#87](https://github.com/oinkskibidi/luau-decompiler/pull/87).
That recheck did not cover the other 11 keys.

The second `fuzz_r6` run reused the seed range after extending all five
families, including literal boundaries and delayed iterator captures.

The third `fuzz_r2` batch counted 3 normal-mode state-machine fallbacks.
The first two `fuzz_r3b` batches counted 3,212 and 2,408, respectively.
The first three `fuzz_r3a2` batches reported 525, 2,700 and 2,100 fallbacks in
`large-short-circuit` and 258, 1,425 and 1,056 in `long-mixture`, respectively.
All passed the behavioral checks.

## `fuzz_r5` on main

Five completed batches covered 144,000 seeds. Of 3,888,000 checks, 3,814,609
passed and 73,391 produced failure keys. The keys match the
[known families](https://github.com/oinkskibidi/luau-decompiler/pull/139):
call frames (DC, DZ, CA), table layout (BT, CG, CJ, DT), vararg scope (CX)
and local or register limits (AO, DX). The cancelled duplicate adds no coverage.

| Generator | Seeds | Build SHA-256 prefix | Actions run | Checks passed | New keys | Issues filed |
|---|---|---|---|---:|---:|---|
| `fuzz_r5` | 100000–131999 | `0625c6698a8a` | `50669781166` | 847,630 | 16,370 | None |
| `fuzz_r5` | 132000–159999 | `82ac4271431e` | `50675603305` | 741,805 | 14,195 | None |
| `fuzz_r5` | 160000–187999 | `83110663d955` | `50679000573` | 741,169 | 14,831 | None |
| `fuzz_r5` | 188000–215999 | `812f06053ee4` | `50688346346` (cancelled) | — | — | None |
| `fuzz_r5` | 188000–215999 | `812f06053ee4` | `50691792875` | 742,085 | 13,915 | None |
| `fuzz_r5` | 216000–243999 | `812f06053ee4` | `50695149320` | 741,920 | 14,080 | None |

The final `fuzz_r5` batch had 9,936 mismatches and 4,144 recompile failures
across 2,091 seeds. No additional failure class was identified.

Seed `193063` changed the table length from 0 to 2 before subsequent stores
in all three modes at O2g0 through O2g2.
The full-seed comparison (`50695381150`)
matches [#8](https://github.com/oinkskibidi/luau-decompiler/issues/8):
recompiling the constructor allocates an array part for a hash-only table.

The third `fuzz_r5` batch had 10,234 mismatches and 4,597 recompile failures
across 2,147 seeds. Constructor seed `181039` changed iteration order at
O0 through O2 with g0 or g1 in all modes except forced O0g0.
An address-normalized recheck (`50682972774`)
against `0927863` still showed the order change in normal and roblox at
O0g1 and O1g1, and in forced at O0g0, O0g1, O1g1 and O2g1.
The earlier reduction dropped the type check and is not a valid reproducer.

The second `fuzz_r5` batch had 9,775 mismatches and 4,420 recompile failures
across 2,071 seeds. Table lengths changed in normal and roblox but not forced
mode for constructor seeds 150520 (`50679033180`),
145822 (`50679182169`)
and store seed 141791 (`50679044933`).
All three reductions overlap the table sizing work below.

The first `fuzz_r5` batch produced 11,236 mismatches and 5,134 recompile
failures across 2,394 seeds. Most match [the reference classes](https://github.com/oinkskibidi/luau-decompiler/pull/139).
Five table cases reproduced on `f354d0c` and overlap the work in
[#127](https://github.com/oinkskibidi/luau-decompiler/pull/127) and
[#143](https://github.com/oinkskibidi/luau-decompiler/pull/143):
structured stores 112667 (`50675680990`)
and 126284 (`50675836906`),
constructor order 131026 (`50675849115`),
and changed array contents 117859 (`50675692429`)
and 126436 (`50676726260`).

### Separate tuned-family run

Seed `1004179` came from the tuned `fuzz_r5` run (`50667584859`)
on `020103f` (seeds 1004000–1007999), not the main batches above.
The reduction (`50669432536`)
showed that recompiling `math.floor(c / 2)` at O2 could skip a replaced
`math.floor`. [#176](https://github.com/oinkskibidi/luau-decompiler/pull/176)
fixed [#175](https://github.com/oinkskibidi/luau-decompiler/issues/175).
