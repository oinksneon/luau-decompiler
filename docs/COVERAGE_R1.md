# Coverage map: v17_wip at main 3f52eb2

Source: `equiv.yml` with `coverage=true` (pre-migration run 50690806039), artifact `coverage-report`
(full per-branch list). Inputs were:
- suite: 2,066 cases
- style: 102 cases; style_forced: 10 cases
- modules: 35 cases and fixtures
- 300 seeds each of fuzz_r1, r2, r3a, r3a2, r3b, r4, r5 and r6

That made 82,719 decompiles in normal and forced mode at nine configs. Instrumented and plain output were identical in
all of them.

Counter coverage: 6,576/7,657 (85.9%). That is 556/593 functions and 6,020/7,064 branches. Of the counters never
reached in functions that did run, 398 are `then` arms and 225 are ifs whose condition was never false.

The report treats short bodies that only raise an error as defensive and leaves them out of the lists: 37 such
branches, mostly bytecode-reader bounds checks and dispatch limits. The list below was checked against the report
after that filter. All its entries remain.

## Ten uncovered areas most likely to hide wrong-output bugs

Ranked by how directly the code decides printed behaviour, and by how plausibly ordinary programs reach it. Each entry
gives the `src/` location, what never ran, and a source shape that should reach it.

1. **`repeat ... until` closed by a conditional back jump**: `structurer.luau:1792`, 40 lines of
   `Structurer:loop`, never ran.
   - The `until` chain search, the continue target and `checkRepeatContinue` for this form have no input.
   - Shape: a `repeat` body ending in a compound `until a and b or f(x)`, with `continue` inside the body and locals
     captured in the body and read by the condition. Vary it at O0 and O1/O2, where the compiler may fold the
     condition into the back edge.
2. **Writes after `continue` to captured locals in `repeat` bodies**: `structurer.luau:259-270` (12 lines). The
   conflict checks never fired. This is a known class of scope bugs (an until-condition reading a local declared in
   the body).
   - Shape: `repeat local v = ...; if c then continue end; v = ...; fs[#fs+1] = function() return v end until v > n`.
3. **Constant reverse arithmetic (`SUBRK`/`DIVRK`)**: `lifter.luau:220, 237, 1241, 1416, 1539`. Five chains never
   ran: the constant-number walk, `constValue` and `constExprOf` for `k - x` and `k / x`. Their `ADDK` and `SUBK`
   counterparts are covered, so `1 - x` and `2 / x` inside folded or captured-constant expressions are untested.
   - Shape: `local x = 3; local y = 10 - x; local z = 1 / (2 - y)`, with captured constants and `^` exponents fed by
     `k - x` (the CR family), at O2.
4. **Constructor template values (`NEWTABLE` with a constant table template whose values are known)**:
   `lifter.luau:2028`, 7 lines, never ran. Luau 0.6xx emits table constants with values in bytecode version 6+.
   `bytecode.luau:322` and `:333` (`K_TABLECONST` and `K_CLASSSHAPE`) also never ran.
   - Shape: record-only literals with constant values (`{a = 1, b = "x", c = true}`), compiled by a compiler version
     that emits them. If pluau 0.1.2 never emits them, this needs a newer compiler, or hand-assembled bytecode via the
     robust tests.
5. **Dispatch-mode constructor moves near the local budget**: `dispatch.luau:759-897`.
   - `moveDispatchCtors` undoes moves over budget (17 lines) and has a fill-at budget path (10 lines).
   - `splitNeed` (70 lines) and `dispatchUsedCount` (50 lines) never ran at all.
   - Forced mode never hit the case where a constructor move does not fit without spilling.
   - Shape: forced mode, a function with 150–190 live locals and a multi-item table constructor whose items are
     split by calls, with the table used after a branch.
6. **The generic-for iterator helper in dispatch output**: `dispatch.luau:1865`, 78 lines, plus `:2136-2153`.
   - The `_iter` helper (`__iter`, `pairs`/`next` normalization) and the packed (>100 variables) form never ran.
   - It is only emitted for multi-entry generic loops, which none of the inputs produced.
   - Shape: a forced-mode `for k, v in t do` whose body is entered from two places, e.g. the loop inside a
     `goto`-like structure produced by `break` out of a nested loop plus a `continue` into the outer generic loop,
     with tables carrying `__iter`.
7. **Multret values stored before use and read back**: `lifter.luau:107` and `:732` (`__rt.pack`), `:359`
   (`__rt.unpack`) and `:100` (grouped pending assignment).
   - The pack/unpack round trip for a multret call or `...` that the lifter must keep in a register never ran.
   - Shape: `local t = f(...)` where `f` returns several values and the register is then passed to a multret
     position after an intervening side effect, e.g. `local a = g() ; h(a, ...)` patterns at O2 that keep a vararg
     alive across a call. A wrong round trip would drop or add values.
8. **Captured-local liveness in the lazy def-use mode**: `analysis.luau:1047-1112` and `driver.luau:639-690`.
   - The lazy mode never ran (budget > 8 × instructions + 4096 uses), so neither did `defUsesOf`, `reachingDefs`,
     `webs` and the other functions at `analysis.luau:1112-1590`, about 500 lines.
   - That path replaces the eager def-use lists for large functions, and every later analysis reads it.
   - Shape: one function with 300+ instructions that is straight-line or nearly so (single-successor blocks) and has
     many reads, e.g. 400 `x = x + t[i]` statements with a few captured locals and a loop at the end. Use O0 and O2.
9. **Value regions and evaluation order around method calls**:
   - `valueregions.luau:149` (7 lines): a method call on a copied object whose arguments run code. Never ran.
   - `evalorder.luau:248` (8 lines): a table constructor inside an expression whose call content decides the order.
     Only one generator (r3b) reaches the neighbouring branches.
   - Shape: `local o = obj; local v = if c then o:m(f()) else {g(), k = h()}`, with a later write to `obj` between,
     so order matters.
10. **Self/receiver naming and shadowing in the printer**: `printer.luau:538-548` (12 lines), `1121-1130` (10),
    `3719-3726` (7), `947`, and `598` (11, `rawcall`).
    - The checks that a later declaration hides an outer variable of the same name never ran.
    - So did the outer-local `self` detection and the `self2` rename for closures that de-inlined calls reach.
    - These choose printed names, so a miss changes which variable an expression reads.
    - Shape: methods (`function T:m()`) that create closures capturing `self`, an outer local named `self` in a
      non-method function, and the same name redeclared in nested scopes after a closure captures the first one, at
      O2 with g2 debug names.

## Not ranked (likely unreachable with pluau 0.1.2 output, or diagnostics)

- `bytecode.luau` `disassembleProto`, `fmtConst`, `Decompiler.disassemble` and `readVar64`. These are debugging
  helpers, and 64-bit integer constants are never emitted by this compiler (`expr.luau:35`, `printer.luau:469`,
  `int64`).
- `driver.luau` `parseAuto` branches (opcode-key detection with explicit options), `Decompiler._profile` and
  `lap` with `PROFILE`. The harness always passes the same options.
- `deinline.luau:1772` (error rebuild after a failure inside the de-inline loop) and `blocks.luau:1174`/`1245`
  (retry after an ordering violation in batch mode). These are recovery paths.

## Results after fuzz_r8 (round 1)

Coverage run on the fuzz_r8 branch, at main 9185ca5 plus fuzz_r8, 300 seeds per generator (pre-migration run
50703284632). Covered: 6,924/7,822 counters.
fuzz_r8 is the only input reaching 194 counters:
- the lazy def-use mode (gap 8);
- two SUBRK/DIVRK constant sites (gap 3, now 4/7);
- the multret register pack and unpack in `Lifter:set` and `Lifter:get` (gap 7).

Gaps 1 and 2 stayed at zero. Gap 9 is at 24/31.

## Round 2 (no gain)

Three more families ran one coverage check, at main 5112077 plus the families, 300 seeds of fuzz_r8: O0 powers built
from `k - x` and `k / x` chains, copies of by-reference locals next to calls that change them, and shared upvalues in
builtin calls. They added no counters. They were dropped, and these sites stay open:
- the SUBRK/DIVRK arms of `bindNonConst`'s chain, `crSourceConst` and `constExprOf` (gap 3, still 4/7);
- the method and constructor arms of `lateCopyHazard` and `Lifter.hasCall` (gap 9).

Reaching them likely needs a closer reading of the preconditions before more generator work:
- gap 3: a register read by POW whose single definition is a SUBRK or DIVRK with a constant chain, at O0, outside a
  value region;
- gap 9: a value region whose tree holds a copied by-reference register as a method receiver or constructor key.

## Retry stages (`fuzz_r8b`)

On `a6dccd2`, coverage run `51721119802` compared the initial families with
the suites and earlier generators. A follow-up on just the revised families
(`51723755601`, seeds 0–299) reached copied and shared `else` arms, inlined
early exits, sibling and one-shot tails, forward staging and test unthreading.
Ordered reads reached the batch lift, not the final `strictOrder` fallback.
The one-shot cases reached both tail layouts but not the `relocatedJoin`
check's unexpected-exit branch.

## Control-flow transform tests (`fuzz_r9`)

The default coverage and readability range is seeds 0–63, eight per family.
Each long-jump case uses at least 11,000 global calls in one flat block,
just above the 10,923-call threshold in the [long-loop cases](../tests/regress.d/0027-ledger-long-loops.luau).

## Judged unreachable from Luau source with this compiler

Later coverage work can skip these counters. Each needs bytecode that the Luau compiler used here (pluau 0.1.2)
does not emit for any source, or a harness option the tests never pass.

- **Conditional back jumps that close a loop.** This is the `COND_JUMPS` arm of `Structurer:loop` (the
  `repeat ... until` chain search, `okT` and the node walk) and the capture checks in
  `Structurer:checkRepeatContinue` that only run on that path.
  - Luau ends every `while` and `repeat` with an unconditional `JUMPBACK`. The `until` test is a forward
    conditional jump over it.
  - A conditional `continue` is compiled as a forward jump to the continue label. That label sits before the loop's
    own `JUMPBACK`, so the last back edge is never conditional.
  - fuzz_r8 generated loops whose last statement is a conditional `continue`, inside `repeat` and `while`. None
    reached the arm.
- **64-bit integer constants** (`expr.luau` `k.type == "integer"`, `printer.luau` `kind == "integer"`, the
  `int64` comment) and **`readVar64`**. The compiler emits no integer constants.
- **Constant table templates** (`bytecode.luau` `K_TABLECONST` and `K_CLASSSHAPE`, `lifter.luau` `tk.values`). These
  need bytecode version 6+ table constants with values, or class shapes, which this compiler does not produce.
- **`LOADKX`** (`lifter.luau`, `analysis.luau`). It is only emitted past 32,767 constants in one function. A test
  could reach it with a generated function of over 32,767 distinct constants, but that is a size stress test, not a
  shape a generator family should aim at.
- **Diagnostics and options the harness never passes.** These are the disassembler (`disassembleProto`, `fmtConst`,
  `Decompiler.disassemble`), `Decompiler._profile` and `lap` under `PROFILE`, and `parseAuto` with an explicit
  `opcodeKey` or `strict`. They are reachable from a caller, but not through decompiling source-compiled bytecode
  with the default options.
