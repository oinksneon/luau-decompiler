-- Non-gating reproducers; see docs/SUITES.md for live counts.

--== BT_MULTILINE_SPLIT_CTOR_WITHOUT_LOCAL_LIFETIMES
-- #8: unlike BT_NEW5 this literal spans lines. At O1/O2 g1 there are no
-- local lifetimes to distinguish it from {} followed by separate stores.
-- Replaying the stores at O0 swaps `on` and `hp` in pairs order. At g2
-- the debug local starts after the stores and the literal can be padded.
local t = {
	on = 7,
	e = function() return 1 end,
	hp = 59,
	c = 2,
	name = 0,
	[true] = 1,
}
local r = {}
for k in pairs(t) do
	r[#r + 1] = tostring(k)
end
print(table.concat(r, ","))

--== BT_NEW5B_SAMECONFIG_REASSIGNED_CTOR_LOCAL_NOT_SHAPE_PREDICTED
-- Variant of BT (NEW5): same decision, same-config manifestation. Generator: rev_read2's fuzz_ctor via
-- work/campaign4.py (ctor seed 39; job gen_r5d-k11camp on WIP k11, triage tri7 UNKNOWN); reduced with work/reduce2.py
-- --same-config (address-guarded; read2 ebeb658c, O1g1 -> O1g1, normal) and by hand.
-- Oa/ga: O1 or O2 with g1 or g2; Ob/gb: O1 or O2, any g; normal and roblox: these 24 pairs fail, including the
-- 4 same-config ones (g0 sources pass). Status mismatch: expected `1 x b kind h off` = original@O1/O2 (every g),
-- observed `1 off b kind x h`. The original itself is O-level dependent (rev_find_o R12; results/rev_find_o-session6-ctor/
-- originals.txt): original@O0 prints `1 off b kind x h`, so the output's order at O0 destinations equals original@O0
-- and those 12 pairs per mode are contract-11 quirks (accepted, not counted; k15 normal/roblox: 24 quirk pairs per mode
-- in all, the other 12 from O1/O2 g0 sources -> O0 and O0g0 -> O1/O2); the cross-O part of this entry is
-- quirk-qualified, the same-config failures at O1/O2 g1/g2 are genuine. Forced mode also fails 36/81 same-config at
-- O1/O2 g1/g2 on builds without read2's AU fix (passes on ebeb658c); not part of this entry.
-- Builds: all 20 builds tested fail the 24 pairs per mode (v16j through integ k22, read2 ebeb658c, exp_meta3, ...;
-- logs/new5b/n3-<sha8>.txt).
-- Root cause: t1 shares its register-local with t0's if-expression temporary, so the printer emits `v1 = {}` (a
-- re-assignment, not a declaration), and the named closure `h` (g1/g2) splits the constructor into `v1.x = 0`,
-- `v1[1] = 7`, ..., `function v1.h()` stores. Printer:functionBody computes predHash/predArr for every single-register
-- table assignment, but Luau's table-shape prediction sizes only `local t = {}` declarations (and only at O1+):
-- `v = {}` + stores compiles to NEWTABLE B=0 aux=0 at every level (logs/ctor39/pred2-O1g1.asm), the original t1 is
-- NEWTABLE B=4 aux=1 (logs/ctor39/n3-read2y-O1g1/), so the stores rehash the table and pairs order changes. Causal:
-- read2 ebeb658c with predHash and predArr forced to 0 (diagnostic e9c0dcd9) passes 243/243; with only predHash forced
-- to 0 it still fails (logs/new5b/n3-read2y+nopred*.txt).
local LOG = {}
local function f0(flag, ...)
	local t0 = {d = "s", pos = (if flag then select('#', ...) else {x = nil})}
	local t1 = {x = 0, [1] = 7, off = {hp = select('#', ...)}, h = function(u) return "h" .. tostring(u) end, kind = 1, b = 4}
	for k in pairs(t1) do LOG[#LOG + 1] = tostring(k) end
end
f0(true, 1, nil, 3)
print(table.concat(LOG, " "))

--== CA_R16A_unrolled_loop_callee_inlined_after_recompile
-- R16 (rev_deinline2, 2026-11-03; found in fuzz_r3b seed 10351 O2g1 via work/lckind.py): REVERSE of BQ -- a call the
-- original keeps as a real call at O2 is inlined after recompiling the decompiled text (one frame fewer).
-- Config/mode: O2g1 and O2g2, normal and roblox (forced: dispatch frames differ anyway).
-- Expected (original O2): GT reports its caller frame "h6" (`2 h6`, `1 h6`); actual: `2 caller`, `1 caller`.
-- Root cause: Luau unrolls h6's constant-trip loop `for i = 1, 3` inside h6's own proto at O2 but does NOT inline h6
-- into caller (cost model: loop body x trip count + per-iteration cost); the decompiler prints the unrolled body
-- (`if arg1 * 1 > 10 then GT(1) return 1 end` x3), whose cost is below the inline threshold, so the recompiler inlines
-- h6 into caller. Printer/lifter decision: printing the unrolled straight-line form of a proto whose source had a loop.
-- Fails: v16j 9f81ae72 (stable), k12 4709b18e, b2e4b910, dac2108d (pre-existing; not caused by de-inlining).
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	for i = 1, 3 do
		if a * i > 10 then
			GT(i)
			return i
		end
	end
	return a + 100
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_R16B_depth_observer_all_debug_levels
-- R16 variant observable without debug names (O2g0 too): the traceback taken in GT counts one frame fewer when h6 is
-- inlined into caller. Expected (original O2): depth with the h6 frame; actual: one less.
local D = {3, -2, 7, 20}
function GT(tag)
	local n = 0
	for _ in string.gmatch(debug.traceback("", 1), "\n") do
		n += 1
	end
	print(tag, n)
end
local function h6(a)
	for i = 1, 3 do
		if a * i > 10 then
			GT(i)
			return i
		end
	end
	return a + 100
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA01_unrolled_loop_name_observer
-- CA (= R16A, out/found_R16.luau): h6 keeps a real call at O2 (loop cost); the unrolled printed body is inlined after
-- recompiling -> GT names caller instead of h6 (O2g1/g2)
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	for i = 1, 3 do
		if a * i > 10 then
			GT(i)
			return i
		end
	end
	return a + 100
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA02_unrolled_loop_depth_observer
-- CA (= R16B): traceback depth, observable at g0 too
local D = {3, -2, 7, 20}
function GT(tag)
	local n = 0
	for _ in string.gmatch(debug.traceback("", 1), "\n") do
		n += 1
	end
	print(tag, n)
end
local function h6(a)
	for i = 1, 3 do
		if a * i > 10 then
			GT(i)
			return i
		end
	end
	return a + 100
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA03_break_in_unrolled_body
-- CA guard (re-roller correctness; does not trigger CA on k12): break inside the unrolled body
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local r = 0
	for i = 1, 3 do
		GT(i)
		if a * i > 10 then
			r = i
			break
		end
	end
	return r + a
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA04_continue_in_unrolled_body
-- CA guard: continue inside the unrolled body (copies jump to the next copy)
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local r = 0
	for i = 1, 4 do
		if a * i < 0 then
			continue
		end
		GT(i)
		r += i
	end
	return r
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA05_folded_loop_var_expressions
-- CA guard: the loop variable inside folded expressions (i * 2, i + 1 as a table index) -> per-copy constants
-- that are not the loop value itself
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local t = {}
	for i = 1, 3 do
		t[i + 1] = a * (i * 2)
		GT(i * 2)
	end
	return t[2] + t[4]
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA06_step_two_and_negative
-- CA guard: step 2 and step -1 loops
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local r = 0
	for i = 1, 5, 2 do
		r += a * i
		GT(i)
	end
	for j = 3, 1, -1 do
		r -= j
		GT(-j)
	end
	return r
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA07_nested_unrolled_loops
-- CA guard: nested constant loops (2 x 2 copies)
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local r = 0
	for i = 1, 2 do
		for j = 1, 2 do
			r += a * i + j
			GT(i * 10 + j)
		end
	end
	return r
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA08_loop_var_captured
-- CA guard: the loop variable captured by a closure created in the body
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local fs = {}
	for i = 1, 3 do
		fs[i] = function()
			return i * a
		end
		GT(i)
	end
	return fs[1]() + fs[2]() + fs[3]()
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA09_structural_difference
-- CA variant: `if i == 2` folds differently per copy (copies are not one template after folding); tuned (one padding
-- statement) so that the original keeps the h6 call while the unrolled print is inlined
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	a = a * 2 + 1
	local r = a
	for i = 1, 3 do
		if i == 2 then
			GT(i)
		end
		r = r * 2 + i
	end
	return r
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA10_trip_count_one
-- CA guard: trip count 1 (a single copy; h6 is inlined in the original)
local D = {3, -2, 7, 20}
function GT(tag)
	print(tag, debug.info(2, "n"))
end
local function h6(a)
	local r = a
	for i = 1, 1 do
		r = r * 3 + i
		GT(i)
		r = r * 3 - i
		GT(-i)
		r = r * 3 + i
	end
	return r
end
local function caller(v)
	return h6(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA11_twin_handwritten_copies_lines
-- CA TWIN: hand-written copies on separate lines; W is inlined at O2 (its loop form would NOT be: tuned with the
-- compiler) -> a re-roller that turns these copies into a loop adds a W frame (GT names W instead of caller)
local D = {3, -2, 7}
function GT(t)
	print(t, debug.info(2, "n"))
end
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	GT(1)
	GT(2)
	GT(3)
	return x
end
local function caller(v)
	return W(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA12_twin_handwritten_copies_one_line
-- CA TWIN: the same copies on ONE line (same line info as an unrolled one-line loop at g1/g2)
local D = {3, -2, 7}
function GT(t)
	print(t, debug.info(2, "n"))
end
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	GT(1) GT(2) GT(3)
	return x
end
local function caller(v)
	return W(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA13_twin_loop_control
-- CA control for CA11/12: the same W written as a loop is NOT inlined at O2 (W frame expected)
local D = {3, -2, 7}
function GT(t)
	print(t, debug.info(2, "n"))
end
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	for i = 1, 3 do
		GT(i)
	end
	return x
end
local function caller(v)
	return W(v) + 1
end
for _, v in D do
	print(pcall(caller, v))
end

--== CA_CA14_loop_callee_real_call_sites
-- CA: W's source has a loop (unrolled in W's proto); W stays a real call at both the fixed-result site A and the
-- multret site B (`return W(v)`; W returns two values, so B is never inlined); the unrolled print is inlined at A after recompiling (frame lost) unless re-rolled
local D = {3, -2, 7}
local function gt_impl(t)
	print(t, debug.info(2, "n"), debug.info(3, "n"))
end
GT = gt_impl
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	for i = 1, 3 do
		GT(i)
	end
	return x, 0
end
local function siteA(v)
	local r = W(v)
	return r + 1
end
local function siteB(v)
	return W(v)
end
for _, v in D do
	print(pcall(siteA, v))
	print(pcall(siteB, v))
end

--== CA_CA15_twin_copies_inlined_A_multret_B
-- CA TWIN for a real-CALL constraint: W = hand-written copies (separate lines), INLINED at site A (cost under the
-- threshold) and a real call only at the multret site B (W returns two values: B is never inlined, whatever the cost). Re-rolling W because of
-- the real call at B makes W too expensive to inline at A (a restored A call or the A trace gains a W frame)
local D = {3, -2, 7}
local function gt_impl(t)
	print(t, debug.info(2, "n"), debug.info(3, "n"))
end
GT = gt_impl
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	GT(1)
	GT(2)
	GT(3)
	return x, 0
end
local function siteA(v)
	local r = W(v)
	return r + 1
end
local function siteB(v)
	return W(v)
end
for _, v in D do
	print(pcall(siteA, v))
	print(pcall(siteB, v))
end

--== CA_CA16_twin_copies_one_line_inlined_A_multret_B
-- CA TWIN as CA15 with the copies on one line (same line repetition as an unrolled one-line loop)
local D = {3, -2, 7}
local function gt_impl(t)
	print(t, debug.info(2, "n"), debug.info(3, "n"))
end
GT = gt_impl
local function W(x)
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	x = x * 2 + 1
	GT(1) GT(2) GT(3)
	return x, 0
end
local function siteA(v)
	local r = W(v)
	return r + 1
end
local function siteB(v)
	return W(v)
end
for _, v in D do
	print(pcall(siteA, v))
	print(pcall(siteB, v))
end

--== CB_R5C_NEW7_quadratic_if_plain_1000
-- NEW7 = ledger CB (owner perf_c1; letter assigned by the lead 2026-11-03 ~22:19 UTC) (gen_r5c, PERFORMANCE -- not a harness failure: harness_r3 has no decompile time limit, so these cases PASS, only
-- slowly). Decompile time is QUADRATIC in the number of conditional updates of one local in a function. Shape: N
-- statements `if x == i then r = r + i end` (if WITHOUT else). Every then-branch redefines r, the false path skips the
-- redefinition, so the reaching-definition list (useDefs) of the read of r in statement i holds i definitions: the
-- lists sum to O(N^2). computeDefUse's walkDef and the v16 variable-web loops in analyzeProto (find / key / span over
-- every j.useDefs list, k15 lines 10619-10691) visit all of them (each about half of the `defuse` phase, both x4.3 per
-- doubling). Measured with the decompiler's own phase profiler (Decompiler._profile; work/phase.py BUILD SHAPES SIZES,
-- O2g0, one decompile, wall): k15 8d31dd76 N=500 0.27 s, 1000 1.03 s, 2000 4.09 s (defuse 0.22 / 0.90 / 3.78 s);
-- v16j 0.26 / 0.99 / 4.66 s; v15d 0.14 / 0.49 / 2.03 s. Linear controls: the same with `else r = r - 1` (every path
-- rewrites r) 1000 -> 0.15 s; speed_r1's `branches` family always has such an else, so speed tracking never saw this.
-- This entry: N=1000 (work/perfscale2.py shape if_plain).
local function f(x, y)
local r = 0
if x == 0 then r = r + 0 end
if x == 1 then r = r + 1 end
if x == 2 then r = r + 2 end
if x == 3 then r = r + 3 end
if x == 4 then r = r + 4 end
if x == 5 then r = r + 5 end
if x == 6 then r = r + 6 end
if x == 7 then r = r + 7 end
if x == 8 then r = r + 8 end
if x == 9 then r = r + 9 end
if x == 10 then r = r + 10 end
if x == 11 then r = r + 11 end
if x == 12 then r = r + 12 end
if x == 13 then r = r + 13 end
if x == 14 then r = r + 14 end
if x == 15 then r = r + 15 end
if x == 16 then r = r + 16 end
if x == 17 then r = r + 17 end
if x == 18 then r = r + 18 end
if x == 19 then r = r + 19 end
if x == 20 then r = r + 20 end
if x == 21 then r = r + 21 end
if x == 22 then r = r + 22 end
if x == 23 then r = r + 23 end
if x == 24 then r = r + 24 end
if x == 25 then r = r + 25 end
if x == 26 then r = r + 26 end
if x == 27 then r = r + 27 end
if x == 28 then r = r + 28 end
if x == 29 then r = r + 29 end
if x == 30 then r = r + 30 end
if x == 31 then r = r + 31 end
if x == 32 then r = r + 32 end
if x == 33 then r = r + 33 end
if x == 34 then r = r + 34 end
if x == 35 then r = r + 35 end
if x == 36 then r = r + 36 end
if x == 37 then r = r + 37 end
if x == 38 then r = r + 38 end
if x == 39 then r = r + 39 end
if x == 40 then r = r + 40 end
if x == 41 then r = r + 41 end
if x == 42 then r = r + 42 end
if x == 43 then r = r + 43 end
if x == 44 then r = r + 44 end
if x == 45 then r = r + 45 end
if x == 46 then r = r + 46 end
if x == 47 then r = r + 47 end
if x == 48 then r = r + 48 end
if x == 49 then r = r + 49 end
if x == 50 then r = r + 50 end
if x == 51 then r = r + 51 end
if x == 52 then r = r + 52 end
if x == 53 then r = r + 53 end
if x == 54 then r = r + 54 end
if x == 55 then r = r + 55 end
if x == 56 then r = r + 56 end
if x == 57 then r = r + 57 end
if x == 58 then r = r + 58 end
if x == 59 then r = r + 59 end
if x == 60 then r = r + 60 end
if x == 61 then r = r + 61 end
if x == 62 then r = r + 62 end
if x == 63 then r = r + 63 end
if x == 64 then r = r + 64 end
if x == 65 then r = r + 65 end
if x == 66 then r = r + 66 end
if x == 67 then r = r + 67 end
if x == 68 then r = r + 68 end
if x == 69 then r = r + 69 end
if x == 70 then r = r + 70 end
if x == 71 then r = r + 71 end
if x == 72 then r = r + 72 end
if x == 73 then r = r + 73 end
if x == 74 then r = r + 74 end
if x == 75 then r = r + 75 end
if x == 76 then r = r + 76 end
if x == 77 then r = r + 77 end
if x == 78 then r = r + 78 end
if x == 79 then r = r + 79 end
if x == 80 then r = r + 80 end
if x == 81 then r = r + 81 end
if x == 82 then r = r + 82 end
if x == 83 then r = r + 83 end
if x == 84 then r = r + 84 end
if x == 85 then r = r + 85 end
if x == 86 then r = r + 86 end
if x == 87 then r = r + 87 end
if x == 88 then r = r + 88 end
if x == 89 then r = r + 89 end
if x == 90 then r = r + 90 end
if x == 91 then r = r + 91 end
if x == 92 then r = r + 92 end
if x == 93 then r = r + 93 end
if x == 94 then r = r + 94 end
if x == 95 then r = r + 95 end
if x == 96 then r = r + 96 end
if x == 97 then r = r + 97 end
if x == 98 then r = r + 98 end
if x == 99 then r = r + 99 end
if x == 100 then r = r + 100 end
if x == 101 then r = r + 101 end
if x == 102 then r = r + 102 end
if x == 103 then r = r + 103 end
if x == 104 then r = r + 104 end
if x == 105 then r = r + 105 end
if x == 106 then r = r + 106 end
if x == 107 then r = r + 107 end
if x == 108 then r = r + 108 end
if x == 109 then r = r + 109 end
if x == 110 then r = r + 110 end
if x == 111 then r = r + 111 end
if x == 112 then r = r + 112 end
if x == 113 then r = r + 113 end
if x == 114 then r = r + 114 end
if x == 115 then r = r + 115 end
if x == 116 then r = r + 116 end
if x == 117 then r = r + 117 end
if x == 118 then r = r + 118 end
if x == 119 then r = r + 119 end
if x == 120 then r = r + 120 end
if x == 121 then r = r + 121 end
if x == 122 then r = r + 122 end
if x == 123 then r = r + 123 end
if x == 124 then r = r + 124 end
if x == 125 then r = r + 125 end
if x == 126 then r = r + 126 end
if x == 127 then r = r + 127 end
if x == 128 then r = r + 128 end
if x == 129 then r = r + 129 end
if x == 130 then r = r + 130 end
if x == 131 then r = r + 131 end
if x == 132 then r = r + 132 end
if x == 133 then r = r + 133 end
if x == 134 then r = r + 134 end
if x == 135 then r = r + 135 end
if x == 136 then r = r + 136 end
if x == 137 then r = r + 137 end
if x == 138 then r = r + 138 end
if x == 139 then r = r + 139 end
if x == 140 then r = r + 140 end
if x == 141 then r = r + 141 end
if x == 142 then r = r + 142 end
if x == 143 then r = r + 143 end
if x == 144 then r = r + 144 end
if x == 145 then r = r + 145 end
if x == 146 then r = r + 146 end
if x == 147 then r = r + 147 end
if x == 148 then r = r + 148 end
if x == 149 then r = r + 149 end
if x == 150 then r = r + 150 end
if x == 151 then r = r + 151 end
if x == 152 then r = r + 152 end
if x == 153 then r = r + 153 end
if x == 154 then r = r + 154 end
if x == 155 then r = r + 155 end
if x == 156 then r = r + 156 end
if x == 157 then r = r + 157 end
if x == 158 then r = r + 158 end
if x == 159 then r = r + 159 end
if x == 160 then r = r + 160 end
if x == 161 then r = r + 161 end
if x == 162 then r = r + 162 end
if x == 163 then r = r + 163 end
if x == 164 then r = r + 164 end
if x == 165 then r = r + 165 end
if x == 166 then r = r + 166 end
if x == 167 then r = r + 167 end
if x == 168 then r = r + 168 end
if x == 169 then r = r + 169 end
if x == 170 then r = r + 170 end
if x == 171 then r = r + 171 end
if x == 172 then r = r + 172 end
if x == 173 then r = r + 173 end
if x == 174 then r = r + 174 end
if x == 175 then r = r + 175 end
if x == 176 then r = r + 176 end
if x == 177 then r = r + 177 end
if x == 178 then r = r + 178 end
if x == 179 then r = r + 179 end
if x == 180 then r = r + 180 end
if x == 181 then r = r + 181 end
if x == 182 then r = r + 182 end
if x == 183 then r = r + 183 end
if x == 184 then r = r + 184 end
if x == 185 then r = r + 185 end
if x == 186 then r = r + 186 end
if x == 187 then r = r + 187 end
if x == 188 then r = r + 188 end
if x == 189 then r = r + 189 end
if x == 190 then r = r + 190 end
if x == 191 then r = r + 191 end
if x == 192 then r = r + 192 end
if x == 193 then r = r + 193 end
if x == 194 then r = r + 194 end
if x == 195 then r = r + 195 end
if x == 196 then r = r + 196 end
if x == 197 then r = r + 197 end
if x == 198 then r = r + 198 end
if x == 199 then r = r + 199 end
if x == 200 then r = r + 200 end
if x == 201 then r = r + 201 end
if x == 202 then r = r + 202 end
if x == 203 then r = r + 203 end
if x == 204 then r = r + 204 end
if x == 205 then r = r + 205 end
if x == 206 then r = r + 206 end
if x == 207 then r = r + 207 end
if x == 208 then r = r + 208 end
if x == 209 then r = r + 209 end
if x == 210 then r = r + 210 end
if x == 211 then r = r + 211 end
if x == 212 then r = r + 212 end
if x == 213 then r = r + 213 end
if x == 214 then r = r + 214 end
if x == 215 then r = r + 215 end
if x == 216 then r = r + 216 end
if x == 217 then r = r + 217 end
if x == 218 then r = r + 218 end
if x == 219 then r = r + 219 end
if x == 220 then r = r + 220 end
if x == 221 then r = r + 221 end
if x == 222 then r = r + 222 end
if x == 223 then r = r + 223 end
if x == 224 then r = r + 224 end
if x == 225 then r = r + 225 end
if x == 226 then r = r + 226 end
if x == 227 then r = r + 227 end
if x == 228 then r = r + 228 end
if x == 229 then r = r + 229 end
if x == 230 then r = r + 230 end
if x == 231 then r = r + 231 end
if x == 232 then r = r + 232 end
if x == 233 then r = r + 233 end
if x == 234 then r = r + 234 end
if x == 235 then r = r + 235 end
if x == 236 then r = r + 236 end
if x == 237 then r = r + 237 end
if x == 238 then r = r + 238 end
if x == 239 then r = r + 239 end
if x == 240 then r = r + 240 end
if x == 241 then r = r + 241 end
if x == 242 then r = r + 242 end
if x == 243 then r = r + 243 end
if x == 244 then r = r + 244 end
if x == 245 then r = r + 245 end
if x == 246 then r = r + 246 end
if x == 247 then r = r + 247 end
if x == 248 then r = r + 248 end
if x == 249 then r = r + 249 end
if x == 250 then r = r + 250 end
if x == 251 then r = r + 251 end
if x == 252 then r = r + 252 end
if x == 253 then r = r + 253 end
if x == 254 then r = r + 254 end
if x == 255 then r = r + 255 end
if x == 256 then r = r + 256 end
if x == 257 then r = r + 257 end
if x == 258 then r = r + 258 end
if x == 259 then r = r + 259 end
if x == 260 then r = r + 260 end
if x == 261 then r = r + 261 end
if x == 262 then r = r + 262 end
if x == 263 then r = r + 263 end
if x == 264 then r = r + 264 end
if x == 265 then r = r + 265 end
if x == 266 then r = r + 266 end
if x == 267 then r = r + 267 end
if x == 268 then r = r + 268 end
if x == 269 then r = r + 269 end
if x == 270 then r = r + 270 end
if x == 271 then r = r + 271 end
if x == 272 then r = r + 272 end
if x == 273 then r = r + 273 end
if x == 274 then r = r + 274 end
if x == 275 then r = r + 275 end
if x == 276 then r = r + 276 end
if x == 277 then r = r + 277 end
if x == 278 then r = r + 278 end
if x == 279 then r = r + 279 end
if x == 280 then r = r + 280 end
if x == 281 then r = r + 281 end
if x == 282 then r = r + 282 end
if x == 283 then r = r + 283 end
if x == 284 then r = r + 284 end
if x == 285 then r = r + 285 end
if x == 286 then r = r + 286 end
if x == 287 then r = r + 287 end
if x == 288 then r = r + 288 end
if x == 289 then r = r + 289 end
if x == 290 then r = r + 290 end
if x == 291 then r = r + 291 end
if x == 292 then r = r + 292 end
if x == 293 then r = r + 293 end
if x == 294 then r = r + 294 end
if x == 295 then r = r + 295 end
if x == 296 then r = r + 296 end
if x == 297 then r = r + 297 end
if x == 298 then r = r + 298 end
if x == 299 then r = r + 299 end
if x == 300 then r = r + 300 end
if x == 301 then r = r + 301 end
if x == 302 then r = r + 302 end
if x == 303 then r = r + 303 end
if x == 304 then r = r + 304 end
if x == 305 then r = r + 305 end
if x == 306 then r = r + 306 end
if x == 307 then r = r + 307 end
if x == 308 then r = r + 308 end
if x == 309 then r = r + 309 end
if x == 310 then r = r + 310 end
if x == 311 then r = r + 311 end
if x == 312 then r = r + 312 end
if x == 313 then r = r + 313 end
if x == 314 then r = r + 314 end
if x == 315 then r = r + 315 end
if x == 316 then r = r + 316 end
if x == 317 then r = r + 317 end
if x == 318 then r = r + 318 end
if x == 319 then r = r + 319 end
if x == 320 then r = r + 320 end
if x == 321 then r = r + 321 end
if x == 322 then r = r + 322 end
if x == 323 then r = r + 323 end
if x == 324 then r = r + 324 end
if x == 325 then r = r + 325 end
if x == 326 then r = r + 326 end
if x == 327 then r = r + 327 end
if x == 328 then r = r + 328 end
if x == 329 then r = r + 329 end
if x == 330 then r = r + 330 end
if x == 331 then r = r + 331 end
if x == 332 then r = r + 332 end
if x == 333 then r = r + 333 end
if x == 334 then r = r + 334 end
if x == 335 then r = r + 335 end
if x == 336 then r = r + 336 end
if x == 337 then r = r + 337 end
if x == 338 then r = r + 338 end
if x == 339 then r = r + 339 end
if x == 340 then r = r + 340 end
if x == 341 then r = r + 341 end
if x == 342 then r = r + 342 end
if x == 343 then r = r + 343 end
if x == 344 then r = r + 344 end
if x == 345 then r = r + 345 end
if x == 346 then r = r + 346 end
if x == 347 then r = r + 347 end
if x == 348 then r = r + 348 end
if x == 349 then r = r + 349 end
if x == 350 then r = r + 350 end
if x == 351 then r = r + 351 end
if x == 352 then r = r + 352 end
if x == 353 then r = r + 353 end
if x == 354 then r = r + 354 end
if x == 355 then r = r + 355 end
if x == 356 then r = r + 356 end
if x == 357 then r = r + 357 end
if x == 358 then r = r + 358 end
if x == 359 then r = r + 359 end
if x == 360 then r = r + 360 end
if x == 361 then r = r + 361 end
if x == 362 then r = r + 362 end
if x == 363 then r = r + 363 end
if x == 364 then r = r + 364 end
if x == 365 then r = r + 365 end
if x == 366 then r = r + 366 end
if x == 367 then r = r + 367 end
if x == 368 then r = r + 368 end
if x == 369 then r = r + 369 end
if x == 370 then r = r + 370 end
if x == 371 then r = r + 371 end
if x == 372 then r = r + 372 end
if x == 373 then r = r + 373 end
if x == 374 then r = r + 374 end
if x == 375 then r = r + 375 end
if x == 376 then r = r + 376 end
if x == 377 then r = r + 377 end
if x == 378 then r = r + 378 end
if x == 379 then r = r + 379 end
if x == 380 then r = r + 380 end
if x == 381 then r = r + 381 end
if x == 382 then r = r + 382 end
if x == 383 then r = r + 383 end
if x == 384 then r = r + 384 end
if x == 385 then r = r + 385 end
if x == 386 then r = r + 386 end
if x == 387 then r = r + 387 end
if x == 388 then r = r + 388 end
if x == 389 then r = r + 389 end
if x == 390 then r = r + 390 end
if x == 391 then r = r + 391 end
if x == 392 then r = r + 392 end
if x == 393 then r = r + 393 end
if x == 394 then r = r + 394 end
if x == 395 then r = r + 395 end
if x == 396 then r = r + 396 end
if x == 397 then r = r + 397 end
if x == 398 then r = r + 398 end
if x == 399 then r = r + 399 end
if x == 400 then r = r + 400 end
if x == 401 then r = r + 401 end
if x == 402 then r = r + 402 end
if x == 403 then r = r + 403 end
if x == 404 then r = r + 404 end
if x == 405 then r = r + 405 end
if x == 406 then r = r + 406 end
if x == 407 then r = r + 407 end
if x == 408 then r = r + 408 end
if x == 409 then r = r + 409 end
if x == 410 then r = r + 410 end
if x == 411 then r = r + 411 end
if x == 412 then r = r + 412 end
if x == 413 then r = r + 413 end
if x == 414 then r = r + 414 end
if x == 415 then r = r + 415 end
if x == 416 then r = r + 416 end
if x == 417 then r = r + 417 end
if x == 418 then r = r + 418 end
if x == 419 then r = r + 419 end
if x == 420 then r = r + 420 end
if x == 421 then r = r + 421 end
if x == 422 then r = r + 422 end
if x == 423 then r = r + 423 end
if x == 424 then r = r + 424 end
if x == 425 then r = r + 425 end
if x == 426 then r = r + 426 end
if x == 427 then r = r + 427 end
if x == 428 then r = r + 428 end
if x == 429 then r = r + 429 end
if x == 430 then r = r + 430 end
if x == 431 then r = r + 431 end
if x == 432 then r = r + 432 end
if x == 433 then r = r + 433 end
if x == 434 then r = r + 434 end
if x == 435 then r = r + 435 end
if x == 436 then r = r + 436 end
if x == 437 then r = r + 437 end
if x == 438 then r = r + 438 end
if x == 439 then r = r + 439 end
if x == 440 then r = r + 440 end
if x == 441 then r = r + 441 end
if x == 442 then r = r + 442 end
if x == 443 then r = r + 443 end
if x == 444 then r = r + 444 end
if x == 445 then r = r + 445 end
if x == 446 then r = r + 446 end
if x == 447 then r = r + 447 end
if x == 448 then r = r + 448 end
if x == 449 then r = r + 449 end
if x == 450 then r = r + 450 end
if x == 451 then r = r + 451 end
if x == 452 then r = r + 452 end
if x == 453 then r = r + 453 end
if x == 454 then r = r + 454 end
if x == 455 then r = r + 455 end
if x == 456 then r = r + 456 end
if x == 457 then r = r + 457 end
if x == 458 then r = r + 458 end
if x == 459 then r = r + 459 end
if x == 460 then r = r + 460 end
if x == 461 then r = r + 461 end
if x == 462 then r = r + 462 end
if x == 463 then r = r + 463 end
if x == 464 then r = r + 464 end
if x == 465 then r = r + 465 end
if x == 466 then r = r + 466 end
if x == 467 then r = r + 467 end
if x == 468 then r = r + 468 end
if x == 469 then r = r + 469 end
if x == 470 then r = r + 470 end
if x == 471 then r = r + 471 end
if x == 472 then r = r + 472 end
if x == 473 then r = r + 473 end
if x == 474 then r = r + 474 end
if x == 475 then r = r + 475 end
if x == 476 then r = r + 476 end
if x == 477 then r = r + 477 end
if x == 478 then r = r + 478 end
if x == 479 then r = r + 479 end
if x == 480 then r = r + 480 end
if x == 481 then r = r + 481 end
if x == 482 then r = r + 482 end
if x == 483 then r = r + 483 end
if x == 484 then r = r + 484 end
if x == 485 then r = r + 485 end
if x == 486 then r = r + 486 end
if x == 487 then r = r + 487 end
if x == 488 then r = r + 488 end
if x == 489 then r = r + 489 end
if x == 490 then r = r + 490 end
if x == 491 then r = r + 491 end
if x == 492 then r = r + 492 end
if x == 493 then r = r + 493 end
if x == 494 then r = r + 494 end
if x == 495 then r = r + 495 end
if x == 496 then r = r + 496 end
if x == 497 then r = r + 497 end
if x == 498 then r = r + 498 end
if x == 499 then r = r + 499 end
if x == 500 then r = r + 500 end
if x == 501 then r = r + 501 end
if x == 502 then r = r + 502 end
if x == 503 then r = r + 503 end
if x == 504 then r = r + 504 end
if x == 505 then r = r + 505 end
if x == 506 then r = r + 506 end
if x == 507 then r = r + 507 end
if x == 508 then r = r + 508 end
if x == 509 then r = r + 509 end
if x == 510 then r = r + 510 end
if x == 511 then r = r + 511 end
if x == 512 then r = r + 512 end
if x == 513 then r = r + 513 end
if x == 514 then r = r + 514 end
if x == 515 then r = r + 515 end
if x == 516 then r = r + 516 end
if x == 517 then r = r + 517 end
if x == 518 then r = r + 518 end
if x == 519 then r = r + 519 end
if x == 520 then r = r + 520 end
if x == 521 then r = r + 521 end
if x == 522 then r = r + 522 end
if x == 523 then r = r + 523 end
if x == 524 then r = r + 524 end
if x == 525 then r = r + 525 end
if x == 526 then r = r + 526 end
if x == 527 then r = r + 527 end
if x == 528 then r = r + 528 end
if x == 529 then r = r + 529 end
if x == 530 then r = r + 530 end
if x == 531 then r = r + 531 end
if x == 532 then r = r + 532 end
if x == 533 then r = r + 533 end
if x == 534 then r = r + 534 end
if x == 535 then r = r + 535 end
if x == 536 then r = r + 536 end
if x == 537 then r = r + 537 end
if x == 538 then r = r + 538 end
if x == 539 then r = r + 539 end
if x == 540 then r = r + 540 end
if x == 541 then r = r + 541 end
if x == 542 then r = r + 542 end
if x == 543 then r = r + 543 end
if x == 544 then r = r + 544 end
if x == 545 then r = r + 545 end
if x == 546 then r = r + 546 end
if x == 547 then r = r + 547 end
if x == 548 then r = r + 548 end
if x == 549 then r = r + 549 end
if x == 550 then r = r + 550 end
if x == 551 then r = r + 551 end
if x == 552 then r = r + 552 end
if x == 553 then r = r + 553 end
if x == 554 then r = r + 554 end
if x == 555 then r = r + 555 end
if x == 556 then r = r + 556 end
if x == 557 then r = r + 557 end
if x == 558 then r = r + 558 end
if x == 559 then r = r + 559 end
if x == 560 then r = r + 560 end
if x == 561 then r = r + 561 end
if x == 562 then r = r + 562 end
if x == 563 then r = r + 563 end
if x == 564 then r = r + 564 end
if x == 565 then r = r + 565 end
if x == 566 then r = r + 566 end
if x == 567 then r = r + 567 end
if x == 568 then r = r + 568 end
if x == 569 then r = r + 569 end
if x == 570 then r = r + 570 end
if x == 571 then r = r + 571 end
if x == 572 then r = r + 572 end
if x == 573 then r = r + 573 end
if x == 574 then r = r + 574 end
if x == 575 then r = r + 575 end
if x == 576 then r = r + 576 end
if x == 577 then r = r + 577 end
if x == 578 then r = r + 578 end
if x == 579 then r = r + 579 end
if x == 580 then r = r + 580 end
if x == 581 then r = r + 581 end
if x == 582 then r = r + 582 end
if x == 583 then r = r + 583 end
if x == 584 then r = r + 584 end
if x == 585 then r = r + 585 end
if x == 586 then r = r + 586 end
if x == 587 then r = r + 587 end
if x == 588 then r = r + 588 end
if x == 589 then r = r + 589 end
if x == 590 then r = r + 590 end
if x == 591 then r = r + 591 end
if x == 592 then r = r + 592 end
if x == 593 then r = r + 593 end
if x == 594 then r = r + 594 end
if x == 595 then r = r + 595 end
if x == 596 then r = r + 596 end
if x == 597 then r = r + 597 end
if x == 598 then r = r + 598 end
if x == 599 then r = r + 599 end
if x == 600 then r = r + 600 end
if x == 601 then r = r + 601 end
if x == 602 then r = r + 602 end
if x == 603 then r = r + 603 end
if x == 604 then r = r + 604 end
if x == 605 then r = r + 605 end
if x == 606 then r = r + 606 end
if x == 607 then r = r + 607 end
if x == 608 then r = r + 608 end
if x == 609 then r = r + 609 end
if x == 610 then r = r + 610 end
if x == 611 then r = r + 611 end
if x == 612 then r = r + 612 end
if x == 613 then r = r + 613 end
if x == 614 then r = r + 614 end
if x == 615 then r = r + 615 end
if x == 616 then r = r + 616 end
if x == 617 then r = r + 617 end
if x == 618 then r = r + 618 end
if x == 619 then r = r + 619 end
if x == 620 then r = r + 620 end
if x == 621 then r = r + 621 end
if x == 622 then r = r + 622 end
if x == 623 then r = r + 623 end
if x == 624 then r = r + 624 end
if x == 625 then r = r + 625 end
if x == 626 then r = r + 626 end
if x == 627 then r = r + 627 end
if x == 628 then r = r + 628 end
if x == 629 then r = r + 629 end
if x == 630 then r = r + 630 end
if x == 631 then r = r + 631 end
if x == 632 then r = r + 632 end
if x == 633 then r = r + 633 end
if x == 634 then r = r + 634 end
if x == 635 then r = r + 635 end
if x == 636 then r = r + 636 end
if x == 637 then r = r + 637 end
if x == 638 then r = r + 638 end
if x == 639 then r = r + 639 end
if x == 640 then r = r + 640 end
if x == 641 then r = r + 641 end
if x == 642 then r = r + 642 end
if x == 643 then r = r + 643 end
if x == 644 then r = r + 644 end
if x == 645 then r = r + 645 end
if x == 646 then r = r + 646 end
if x == 647 then r = r + 647 end
if x == 648 then r = r + 648 end
if x == 649 then r = r + 649 end
if x == 650 then r = r + 650 end
if x == 651 then r = r + 651 end
if x == 652 then r = r + 652 end
if x == 653 then r = r + 653 end
if x == 654 then r = r + 654 end
if x == 655 then r = r + 655 end
if x == 656 then r = r + 656 end
if x == 657 then r = r + 657 end
if x == 658 then r = r + 658 end
if x == 659 then r = r + 659 end
if x == 660 then r = r + 660 end
if x == 661 then r = r + 661 end
if x == 662 then r = r + 662 end
if x == 663 then r = r + 663 end
if x == 664 then r = r + 664 end
if x == 665 then r = r + 665 end
if x == 666 then r = r + 666 end
if x == 667 then r = r + 667 end
if x == 668 then r = r + 668 end
if x == 669 then r = r + 669 end
if x == 670 then r = r + 670 end
if x == 671 then r = r + 671 end
if x == 672 then r = r + 672 end
if x == 673 then r = r + 673 end
if x == 674 then r = r + 674 end
if x == 675 then r = r + 675 end
if x == 676 then r = r + 676 end
if x == 677 then r = r + 677 end
if x == 678 then r = r + 678 end
if x == 679 then r = r + 679 end
if x == 680 then r = r + 680 end
if x == 681 then r = r + 681 end
if x == 682 then r = r + 682 end
if x == 683 then r = r + 683 end
if x == 684 then r = r + 684 end
if x == 685 then r = r + 685 end
if x == 686 then r = r + 686 end
if x == 687 then r = r + 687 end
if x == 688 then r = r + 688 end
if x == 689 then r = r + 689 end
if x == 690 then r = r + 690 end
if x == 691 then r = r + 691 end
if x == 692 then r = r + 692 end
if x == 693 then r = r + 693 end
if x == 694 then r = r + 694 end
if x == 695 then r = r + 695 end
if x == 696 then r = r + 696 end
if x == 697 then r = r + 697 end
if x == 698 then r = r + 698 end
if x == 699 then r = r + 699 end
if x == 700 then r = r + 700 end
if x == 701 then r = r + 701 end
if x == 702 then r = r + 702 end
if x == 703 then r = r + 703 end
if x == 704 then r = r + 704 end
if x == 705 then r = r + 705 end
if x == 706 then r = r + 706 end
if x == 707 then r = r + 707 end
if x == 708 then r = r + 708 end
if x == 709 then r = r + 709 end
if x == 710 then r = r + 710 end
if x == 711 then r = r + 711 end
if x == 712 then r = r + 712 end
if x == 713 then r = r + 713 end
if x == 714 then r = r + 714 end
if x == 715 then r = r + 715 end
if x == 716 then r = r + 716 end
if x == 717 then r = r + 717 end
if x == 718 then r = r + 718 end
if x == 719 then r = r + 719 end
if x == 720 then r = r + 720 end
if x == 721 then r = r + 721 end
if x == 722 then r = r + 722 end
if x == 723 then r = r + 723 end
if x == 724 then r = r + 724 end
if x == 725 then r = r + 725 end
if x == 726 then r = r + 726 end
if x == 727 then r = r + 727 end
if x == 728 then r = r + 728 end
if x == 729 then r = r + 729 end
if x == 730 then r = r + 730 end
if x == 731 then r = r + 731 end
if x == 732 then r = r + 732 end
if x == 733 then r = r + 733 end
if x == 734 then r = r + 734 end
if x == 735 then r = r + 735 end
if x == 736 then r = r + 736 end
if x == 737 then r = r + 737 end
if x == 738 then r = r + 738 end
if x == 739 then r = r + 739 end
if x == 740 then r = r + 740 end
if x == 741 then r = r + 741 end
if x == 742 then r = r + 742 end
if x == 743 then r = r + 743 end
if x == 744 then r = r + 744 end
if x == 745 then r = r + 745 end
if x == 746 then r = r + 746 end
if x == 747 then r = r + 747 end
if x == 748 then r = r + 748 end
if x == 749 then r = r + 749 end
if x == 750 then r = r + 750 end
if x == 751 then r = r + 751 end
if x == 752 then r = r + 752 end
if x == 753 then r = r + 753 end
if x == 754 then r = r + 754 end
if x == 755 then r = r + 755 end
if x == 756 then r = r + 756 end
if x == 757 then r = r + 757 end
if x == 758 then r = r + 758 end
if x == 759 then r = r + 759 end
if x == 760 then r = r + 760 end
if x == 761 then r = r + 761 end
if x == 762 then r = r + 762 end
if x == 763 then r = r + 763 end
if x == 764 then r = r + 764 end
if x == 765 then r = r + 765 end
if x == 766 then r = r + 766 end
if x == 767 then r = r + 767 end
if x == 768 then r = r + 768 end
if x == 769 then r = r + 769 end
if x == 770 then r = r + 770 end
if x == 771 then r = r + 771 end
if x == 772 then r = r + 772 end
if x == 773 then r = r + 773 end
if x == 774 then r = r + 774 end
if x == 775 then r = r + 775 end
if x == 776 then r = r + 776 end
if x == 777 then r = r + 777 end
if x == 778 then r = r + 778 end
if x == 779 then r = r + 779 end
if x == 780 then r = r + 780 end
if x == 781 then r = r + 781 end
if x == 782 then r = r + 782 end
if x == 783 then r = r + 783 end
if x == 784 then r = r + 784 end
if x == 785 then r = r + 785 end
if x == 786 then r = r + 786 end
if x == 787 then r = r + 787 end
if x == 788 then r = r + 788 end
if x == 789 then r = r + 789 end
if x == 790 then r = r + 790 end
if x == 791 then r = r + 791 end
if x == 792 then r = r + 792 end
if x == 793 then r = r + 793 end
if x == 794 then r = r + 794 end
if x == 795 then r = r + 795 end
if x == 796 then r = r + 796 end
if x == 797 then r = r + 797 end
if x == 798 then r = r + 798 end
if x == 799 then r = r + 799 end
if x == 800 then r = r + 800 end
if x == 801 then r = r + 801 end
if x == 802 then r = r + 802 end
if x == 803 then r = r + 803 end
if x == 804 then r = r + 804 end
if x == 805 then r = r + 805 end
if x == 806 then r = r + 806 end
if x == 807 then r = r + 807 end
if x == 808 then r = r + 808 end
if x == 809 then r = r + 809 end
if x == 810 then r = r + 810 end
if x == 811 then r = r + 811 end
if x == 812 then r = r + 812 end
if x == 813 then r = r + 813 end
if x == 814 then r = r + 814 end
if x == 815 then r = r + 815 end
if x == 816 then r = r + 816 end
if x == 817 then r = r + 817 end
if x == 818 then r = r + 818 end
if x == 819 then r = r + 819 end
if x == 820 then r = r + 820 end
if x == 821 then r = r + 821 end
if x == 822 then r = r + 822 end
if x == 823 then r = r + 823 end
if x == 824 then r = r + 824 end
if x == 825 then r = r + 825 end
if x == 826 then r = r + 826 end
if x == 827 then r = r + 827 end
if x == 828 then r = r + 828 end
if x == 829 then r = r + 829 end
if x == 830 then r = r + 830 end
if x == 831 then r = r + 831 end
if x == 832 then r = r + 832 end
if x == 833 then r = r + 833 end
if x == 834 then r = r + 834 end
if x == 835 then r = r + 835 end
if x == 836 then r = r + 836 end
if x == 837 then r = r + 837 end
if x == 838 then r = r + 838 end
if x == 839 then r = r + 839 end
if x == 840 then r = r + 840 end
if x == 841 then r = r + 841 end
if x == 842 then r = r + 842 end
if x == 843 then r = r + 843 end
if x == 844 then r = r + 844 end
if x == 845 then r = r + 845 end
if x == 846 then r = r + 846 end
if x == 847 then r = r + 847 end
if x == 848 then r = r + 848 end
if x == 849 then r = r + 849 end
if x == 850 then r = r + 850 end
if x == 851 then r = r + 851 end
if x == 852 then r = r + 852 end
if x == 853 then r = r + 853 end
if x == 854 then r = r + 854 end
if x == 855 then r = r + 855 end
if x == 856 then r = r + 856 end
if x == 857 then r = r + 857 end
if x == 858 then r = r + 858 end
if x == 859 then r = r + 859 end
if x == 860 then r = r + 860 end
if x == 861 then r = r + 861 end
if x == 862 then r = r + 862 end
if x == 863 then r = r + 863 end
if x == 864 then r = r + 864 end
if x == 865 then r = r + 865 end
if x == 866 then r = r + 866 end
if x == 867 then r = r + 867 end
if x == 868 then r = r + 868 end
if x == 869 then r = r + 869 end
if x == 870 then r = r + 870 end
if x == 871 then r = r + 871 end
if x == 872 then r = r + 872 end
if x == 873 then r = r + 873 end
if x == 874 then r = r + 874 end
if x == 875 then r = r + 875 end
if x == 876 then r = r + 876 end
if x == 877 then r = r + 877 end
if x == 878 then r = r + 878 end
if x == 879 then r = r + 879 end
if x == 880 then r = r + 880 end
if x == 881 then r = r + 881 end
if x == 882 then r = r + 882 end
if x == 883 then r = r + 883 end
if x == 884 then r = r + 884 end
if x == 885 then r = r + 885 end
if x == 886 then r = r + 886 end
if x == 887 then r = r + 887 end
if x == 888 then r = r + 888 end
if x == 889 then r = r + 889 end
if x == 890 then r = r + 890 end
if x == 891 then r = r + 891 end
if x == 892 then r = r + 892 end
if x == 893 then r = r + 893 end
if x == 894 then r = r + 894 end
if x == 895 then r = r + 895 end
if x == 896 then r = r + 896 end
if x == 897 then r = r + 897 end
if x == 898 then r = r + 898 end
if x == 899 then r = r + 899 end
if x == 900 then r = r + 900 end
if x == 901 then r = r + 901 end
if x == 902 then r = r + 902 end
if x == 903 then r = r + 903 end
if x == 904 then r = r + 904 end
if x == 905 then r = r + 905 end
if x == 906 then r = r + 906 end
if x == 907 then r = r + 907 end
if x == 908 then r = r + 908 end
if x == 909 then r = r + 909 end
if x == 910 then r = r + 910 end
if x == 911 then r = r + 911 end
if x == 912 then r = r + 912 end
if x == 913 then r = r + 913 end
if x == 914 then r = r + 914 end
if x == 915 then r = r + 915 end
if x == 916 then r = r + 916 end
if x == 917 then r = r + 917 end
if x == 918 then r = r + 918 end
if x == 919 then r = r + 919 end
if x == 920 then r = r + 920 end
if x == 921 then r = r + 921 end
if x == 922 then r = r + 922 end
if x == 923 then r = r + 923 end
if x == 924 then r = r + 924 end
if x == 925 then r = r + 925 end
if x == 926 then r = r + 926 end
if x == 927 then r = r + 927 end
if x == 928 then r = r + 928 end
if x == 929 then r = r + 929 end
if x == 930 then r = r + 930 end
if x == 931 then r = r + 931 end
if x == 932 then r = r + 932 end
if x == 933 then r = r + 933 end
if x == 934 then r = r + 934 end
if x == 935 then r = r + 935 end
if x == 936 then r = r + 936 end
if x == 937 then r = r + 937 end
if x == 938 then r = r + 938 end
if x == 939 then r = r + 939 end
if x == 940 then r = r + 940 end
if x == 941 then r = r + 941 end
if x == 942 then r = r + 942 end
if x == 943 then r = r + 943 end
if x == 944 then r = r + 944 end
if x == 945 then r = r + 945 end
if x == 946 then r = r + 946 end
if x == 947 then r = r + 947 end
if x == 948 then r = r + 948 end
if x == 949 then r = r + 949 end
if x == 950 then r = r + 950 end
if x == 951 then r = r + 951 end
if x == 952 then r = r + 952 end
if x == 953 then r = r + 953 end
if x == 954 then r = r + 954 end
if x == 955 then r = r + 955 end
if x == 956 then r = r + 956 end
if x == 957 then r = r + 957 end
if x == 958 then r = r + 958 end
if x == 959 then r = r + 959 end
if x == 960 then r = r + 960 end
if x == 961 then r = r + 961 end
if x == 962 then r = r + 962 end
if x == 963 then r = r + 963 end
if x == 964 then r = r + 964 end
if x == 965 then r = r + 965 end
if x == 966 then r = r + 966 end
if x == 967 then r = r + 967 end
if x == 968 then r = r + 968 end
if x == 969 then r = r + 969 end
if x == 970 then r = r + 970 end
if x == 971 then r = r + 971 end
if x == 972 then r = r + 972 end
if x == 973 then r = r + 973 end
if x == 974 then r = r + 974 end
if x == 975 then r = r + 975 end
if x == 976 then r = r + 976 end
if x == 977 then r = r + 977 end
if x == 978 then r = r + 978 end
if x == 979 then r = r + 979 end
if x == 980 then r = r + 980 end
if x == 981 then r = r + 981 end
if x == 982 then r = r + 982 end
if x == 983 then r = r + 983 end
if x == 984 then r = r + 984 end
if x == 985 then r = r + 985 end
if x == 986 then r = r + 986 end
if x == 987 then r = r + 987 end
if x == 988 then r = r + 988 end
if x == 989 then r = r + 989 end
if x == 990 then r = r + 990 end
if x == 991 then r = r + 991 end
if x == 992 then r = r + 992 end
if x == 993 then r = r + 993 end
if x == 994 then r = r + 994 end
if x == 995 then r = r + 995 end
if x == 996 then r = r + 996 end
if x == 997 then r = r + 997 end
if x == 998 then r = r + 998 end
if x == 999 then r = r + 999 end
return r
end
print(f(3, true), f(77, false), f(-1, nil))

--== CB_R5C_NEW7_quadratic_if_elseif_1000
-- NEW7 = CB (see the first entry): `if x == i then r = r + i elseif x > i then r = r - 1 end` x N (two conditional
-- definitions per statement, no else). k15 O2g0: N=500 1.10 s, 1000 4.11 s, 2000 16.92 s (defuse 16.19 s); v16j
-- 1.25 / 4.37 / 17.67 s; v15d 0.55 / 2.11 / 8.68 s. This entry: N=1000 (shape if_elseif).
local function f(x, y)
local r = 0
if x == 0 then r = r + 0 elseif x > 0 then r = r - 1 end
if x == 1 then r = r + 1 elseif x > 1 then r = r - 1 end
if x == 2 then r = r + 2 elseif x > 2 then r = r - 1 end
if x == 3 then r = r + 3 elseif x > 3 then r = r - 1 end
if x == 4 then r = r + 4 elseif x > 4 then r = r - 1 end
if x == 5 then r = r + 5 elseif x > 5 then r = r - 1 end
if x == 6 then r = r + 6 elseif x > 6 then r = r - 1 end
if x == 7 then r = r + 7 elseif x > 7 then r = r - 1 end
if x == 8 then r = r + 8 elseif x > 8 then r = r - 1 end
if x == 9 then r = r + 9 elseif x > 9 then r = r - 1 end
if x == 10 then r = r + 10 elseif x > 10 then r = r - 1 end
if x == 11 then r = r + 11 elseif x > 11 then r = r - 1 end
if x == 12 then r = r + 12 elseif x > 12 then r = r - 1 end
if x == 13 then r = r + 13 elseif x > 13 then r = r - 1 end
if x == 14 then r = r + 14 elseif x > 14 then r = r - 1 end
if x == 15 then r = r + 15 elseif x > 15 then r = r - 1 end
if x == 16 then r = r + 16 elseif x > 16 then r = r - 1 end
if x == 17 then r = r + 17 elseif x > 17 then r = r - 1 end
if x == 18 then r = r + 18 elseif x > 18 then r = r - 1 end
if x == 19 then r = r + 19 elseif x > 19 then r = r - 1 end
if x == 20 then r = r + 20 elseif x > 20 then r = r - 1 end
if x == 21 then r = r + 21 elseif x > 21 then r = r - 1 end
if x == 22 then r = r + 22 elseif x > 22 then r = r - 1 end
if x == 23 then r = r + 23 elseif x > 23 then r = r - 1 end
if x == 24 then r = r + 24 elseif x > 24 then r = r - 1 end
if x == 25 then r = r + 25 elseif x > 25 then r = r - 1 end
if x == 26 then r = r + 26 elseif x > 26 then r = r - 1 end
if x == 27 then r = r + 27 elseif x > 27 then r = r - 1 end
if x == 28 then r = r + 28 elseif x > 28 then r = r - 1 end
if x == 29 then r = r + 29 elseif x > 29 then r = r - 1 end
if x == 30 then r = r + 30 elseif x > 30 then r = r - 1 end
if x == 31 then r = r + 31 elseif x > 31 then r = r - 1 end
if x == 32 then r = r + 32 elseif x > 32 then r = r - 1 end
if x == 33 then r = r + 33 elseif x > 33 then r = r - 1 end
if x == 34 then r = r + 34 elseif x > 34 then r = r - 1 end
if x == 35 then r = r + 35 elseif x > 35 then r = r - 1 end
if x == 36 then r = r + 36 elseif x > 36 then r = r - 1 end
if x == 37 then r = r + 37 elseif x > 37 then r = r - 1 end
if x == 38 then r = r + 38 elseif x > 38 then r = r - 1 end
if x == 39 then r = r + 39 elseif x > 39 then r = r - 1 end
if x == 40 then r = r + 40 elseif x > 40 then r = r - 1 end
if x == 41 then r = r + 41 elseif x > 41 then r = r - 1 end
if x == 42 then r = r + 42 elseif x > 42 then r = r - 1 end
if x == 43 then r = r + 43 elseif x > 43 then r = r - 1 end
if x == 44 then r = r + 44 elseif x > 44 then r = r - 1 end
if x == 45 then r = r + 45 elseif x > 45 then r = r - 1 end
if x == 46 then r = r + 46 elseif x > 46 then r = r - 1 end
if x == 47 then r = r + 47 elseif x > 47 then r = r - 1 end
if x == 48 then r = r + 48 elseif x > 48 then r = r - 1 end
if x == 49 then r = r + 49 elseif x > 49 then r = r - 1 end
if x == 50 then r = r + 50 elseif x > 50 then r = r - 1 end
if x == 51 then r = r + 51 elseif x > 51 then r = r - 1 end
if x == 52 then r = r + 52 elseif x > 52 then r = r - 1 end
if x == 53 then r = r + 53 elseif x > 53 then r = r - 1 end
if x == 54 then r = r + 54 elseif x > 54 then r = r - 1 end
if x == 55 then r = r + 55 elseif x > 55 then r = r - 1 end
if x == 56 then r = r + 56 elseif x > 56 then r = r - 1 end
if x == 57 then r = r + 57 elseif x > 57 then r = r - 1 end
if x == 58 then r = r + 58 elseif x > 58 then r = r - 1 end
if x == 59 then r = r + 59 elseif x > 59 then r = r - 1 end
if x == 60 then r = r + 60 elseif x > 60 then r = r - 1 end
if x == 61 then r = r + 61 elseif x > 61 then r = r - 1 end
if x == 62 then r = r + 62 elseif x > 62 then r = r - 1 end
if x == 63 then r = r + 63 elseif x > 63 then r = r - 1 end
if x == 64 then r = r + 64 elseif x > 64 then r = r - 1 end
if x == 65 then r = r + 65 elseif x > 65 then r = r - 1 end
if x == 66 then r = r + 66 elseif x > 66 then r = r - 1 end
if x == 67 then r = r + 67 elseif x > 67 then r = r - 1 end
if x == 68 then r = r + 68 elseif x > 68 then r = r - 1 end
if x == 69 then r = r + 69 elseif x > 69 then r = r - 1 end
if x == 70 then r = r + 70 elseif x > 70 then r = r - 1 end
if x == 71 then r = r + 71 elseif x > 71 then r = r - 1 end
if x == 72 then r = r + 72 elseif x > 72 then r = r - 1 end
if x == 73 then r = r + 73 elseif x > 73 then r = r - 1 end
if x == 74 then r = r + 74 elseif x > 74 then r = r - 1 end
if x == 75 then r = r + 75 elseif x > 75 then r = r - 1 end
if x == 76 then r = r + 76 elseif x > 76 then r = r - 1 end
if x == 77 then r = r + 77 elseif x > 77 then r = r - 1 end
if x == 78 then r = r + 78 elseif x > 78 then r = r - 1 end
if x == 79 then r = r + 79 elseif x > 79 then r = r - 1 end
if x == 80 then r = r + 80 elseif x > 80 then r = r - 1 end
if x == 81 then r = r + 81 elseif x > 81 then r = r - 1 end
if x == 82 then r = r + 82 elseif x > 82 then r = r - 1 end
if x == 83 then r = r + 83 elseif x > 83 then r = r - 1 end
if x == 84 then r = r + 84 elseif x > 84 then r = r - 1 end
if x == 85 then r = r + 85 elseif x > 85 then r = r - 1 end
if x == 86 then r = r + 86 elseif x > 86 then r = r - 1 end
if x == 87 then r = r + 87 elseif x > 87 then r = r - 1 end
if x == 88 then r = r + 88 elseif x > 88 then r = r - 1 end
if x == 89 then r = r + 89 elseif x > 89 then r = r - 1 end
if x == 90 then r = r + 90 elseif x > 90 then r = r - 1 end
if x == 91 then r = r + 91 elseif x > 91 then r = r - 1 end
if x == 92 then r = r + 92 elseif x > 92 then r = r - 1 end
if x == 93 then r = r + 93 elseif x > 93 then r = r - 1 end
if x == 94 then r = r + 94 elseif x > 94 then r = r - 1 end
if x == 95 then r = r + 95 elseif x > 95 then r = r - 1 end
if x == 96 then r = r + 96 elseif x > 96 then r = r - 1 end
if x == 97 then r = r + 97 elseif x > 97 then r = r - 1 end
if x == 98 then r = r + 98 elseif x > 98 then r = r - 1 end
if x == 99 then r = r + 99 elseif x > 99 then r = r - 1 end
if x == 100 then r = r + 100 elseif x > 100 then r = r - 1 end
if x == 101 then r = r + 101 elseif x > 101 then r = r - 1 end
if x == 102 then r = r + 102 elseif x > 102 then r = r - 1 end
if x == 103 then r = r + 103 elseif x > 103 then r = r - 1 end
if x == 104 then r = r + 104 elseif x > 104 then r = r - 1 end
if x == 105 then r = r + 105 elseif x > 105 then r = r - 1 end
if x == 106 then r = r + 106 elseif x > 106 then r = r - 1 end
if x == 107 then r = r + 107 elseif x > 107 then r = r - 1 end
if x == 108 then r = r + 108 elseif x > 108 then r = r - 1 end
if x == 109 then r = r + 109 elseif x > 109 then r = r - 1 end
if x == 110 then r = r + 110 elseif x > 110 then r = r - 1 end
if x == 111 then r = r + 111 elseif x > 111 then r = r - 1 end
if x == 112 then r = r + 112 elseif x > 112 then r = r - 1 end
if x == 113 then r = r + 113 elseif x > 113 then r = r - 1 end
if x == 114 then r = r + 114 elseif x > 114 then r = r - 1 end
if x == 115 then r = r + 115 elseif x > 115 then r = r - 1 end
if x == 116 then r = r + 116 elseif x > 116 then r = r - 1 end
if x == 117 then r = r + 117 elseif x > 117 then r = r - 1 end
if x == 118 then r = r + 118 elseif x > 118 then r = r - 1 end
if x == 119 then r = r + 119 elseif x > 119 then r = r - 1 end
if x == 120 then r = r + 120 elseif x > 120 then r = r - 1 end
if x == 121 then r = r + 121 elseif x > 121 then r = r - 1 end
if x == 122 then r = r + 122 elseif x > 122 then r = r - 1 end
if x == 123 then r = r + 123 elseif x > 123 then r = r - 1 end
if x == 124 then r = r + 124 elseif x > 124 then r = r - 1 end
if x == 125 then r = r + 125 elseif x > 125 then r = r - 1 end
if x == 126 then r = r + 126 elseif x > 126 then r = r - 1 end
if x == 127 then r = r + 127 elseif x > 127 then r = r - 1 end
if x == 128 then r = r + 128 elseif x > 128 then r = r - 1 end
if x == 129 then r = r + 129 elseif x > 129 then r = r - 1 end
if x == 130 then r = r + 130 elseif x > 130 then r = r - 1 end
if x == 131 then r = r + 131 elseif x > 131 then r = r - 1 end
if x == 132 then r = r + 132 elseif x > 132 then r = r - 1 end
if x == 133 then r = r + 133 elseif x > 133 then r = r - 1 end
if x == 134 then r = r + 134 elseif x > 134 then r = r - 1 end
if x == 135 then r = r + 135 elseif x > 135 then r = r - 1 end
if x == 136 then r = r + 136 elseif x > 136 then r = r - 1 end
if x == 137 then r = r + 137 elseif x > 137 then r = r - 1 end
if x == 138 then r = r + 138 elseif x > 138 then r = r - 1 end
if x == 139 then r = r + 139 elseif x > 139 then r = r - 1 end
if x == 140 then r = r + 140 elseif x > 140 then r = r - 1 end
if x == 141 then r = r + 141 elseif x > 141 then r = r - 1 end
if x == 142 then r = r + 142 elseif x > 142 then r = r - 1 end
if x == 143 then r = r + 143 elseif x > 143 then r = r - 1 end
if x == 144 then r = r + 144 elseif x > 144 then r = r - 1 end
if x == 145 then r = r + 145 elseif x > 145 then r = r - 1 end
if x == 146 then r = r + 146 elseif x > 146 then r = r - 1 end
if x == 147 then r = r + 147 elseif x > 147 then r = r - 1 end
if x == 148 then r = r + 148 elseif x > 148 then r = r - 1 end
if x == 149 then r = r + 149 elseif x > 149 then r = r - 1 end
if x == 150 then r = r + 150 elseif x > 150 then r = r - 1 end
if x == 151 then r = r + 151 elseif x > 151 then r = r - 1 end
if x == 152 then r = r + 152 elseif x > 152 then r = r - 1 end
if x == 153 then r = r + 153 elseif x > 153 then r = r - 1 end
if x == 154 then r = r + 154 elseif x > 154 then r = r - 1 end
if x == 155 then r = r + 155 elseif x > 155 then r = r - 1 end
if x == 156 then r = r + 156 elseif x > 156 then r = r - 1 end
if x == 157 then r = r + 157 elseif x > 157 then r = r - 1 end
if x == 158 then r = r + 158 elseif x > 158 then r = r - 1 end
if x == 159 then r = r + 159 elseif x > 159 then r = r - 1 end
if x == 160 then r = r + 160 elseif x > 160 then r = r - 1 end
if x == 161 then r = r + 161 elseif x > 161 then r = r - 1 end
if x == 162 then r = r + 162 elseif x > 162 then r = r - 1 end
if x == 163 then r = r + 163 elseif x > 163 then r = r - 1 end
if x == 164 then r = r + 164 elseif x > 164 then r = r - 1 end
if x == 165 then r = r + 165 elseif x > 165 then r = r - 1 end
if x == 166 then r = r + 166 elseif x > 166 then r = r - 1 end
if x == 167 then r = r + 167 elseif x > 167 then r = r - 1 end
if x == 168 then r = r + 168 elseif x > 168 then r = r - 1 end
if x == 169 then r = r + 169 elseif x > 169 then r = r - 1 end
if x == 170 then r = r + 170 elseif x > 170 then r = r - 1 end
if x == 171 then r = r + 171 elseif x > 171 then r = r - 1 end
if x == 172 then r = r + 172 elseif x > 172 then r = r - 1 end
if x == 173 then r = r + 173 elseif x > 173 then r = r - 1 end
if x == 174 then r = r + 174 elseif x > 174 then r = r - 1 end
if x == 175 then r = r + 175 elseif x > 175 then r = r - 1 end
if x == 176 then r = r + 176 elseif x > 176 then r = r - 1 end
if x == 177 then r = r + 177 elseif x > 177 then r = r - 1 end
if x == 178 then r = r + 178 elseif x > 178 then r = r - 1 end
if x == 179 then r = r + 179 elseif x > 179 then r = r - 1 end
if x == 180 then r = r + 180 elseif x > 180 then r = r - 1 end
if x == 181 then r = r + 181 elseif x > 181 then r = r - 1 end
if x == 182 then r = r + 182 elseif x > 182 then r = r - 1 end
if x == 183 then r = r + 183 elseif x > 183 then r = r - 1 end
if x == 184 then r = r + 184 elseif x > 184 then r = r - 1 end
if x == 185 then r = r + 185 elseif x > 185 then r = r - 1 end
if x == 186 then r = r + 186 elseif x > 186 then r = r - 1 end
if x == 187 then r = r + 187 elseif x > 187 then r = r - 1 end
if x == 188 then r = r + 188 elseif x > 188 then r = r - 1 end
if x == 189 then r = r + 189 elseif x > 189 then r = r - 1 end
if x == 190 then r = r + 190 elseif x > 190 then r = r - 1 end
if x == 191 then r = r + 191 elseif x > 191 then r = r - 1 end
if x == 192 then r = r + 192 elseif x > 192 then r = r - 1 end
if x == 193 then r = r + 193 elseif x > 193 then r = r - 1 end
if x == 194 then r = r + 194 elseif x > 194 then r = r - 1 end
if x == 195 then r = r + 195 elseif x > 195 then r = r - 1 end
if x == 196 then r = r + 196 elseif x > 196 then r = r - 1 end
if x == 197 then r = r + 197 elseif x > 197 then r = r - 1 end
if x == 198 then r = r + 198 elseif x > 198 then r = r - 1 end
if x == 199 then r = r + 199 elseif x > 199 then r = r - 1 end
if x == 200 then r = r + 200 elseif x > 200 then r = r - 1 end
if x == 201 then r = r + 201 elseif x > 201 then r = r - 1 end
if x == 202 then r = r + 202 elseif x > 202 then r = r - 1 end
if x == 203 then r = r + 203 elseif x > 203 then r = r - 1 end
if x == 204 then r = r + 204 elseif x > 204 then r = r - 1 end
if x == 205 then r = r + 205 elseif x > 205 then r = r - 1 end
if x == 206 then r = r + 206 elseif x > 206 then r = r - 1 end
if x == 207 then r = r + 207 elseif x > 207 then r = r - 1 end
if x == 208 then r = r + 208 elseif x > 208 then r = r - 1 end
if x == 209 then r = r + 209 elseif x > 209 then r = r - 1 end
if x == 210 then r = r + 210 elseif x > 210 then r = r - 1 end
if x == 211 then r = r + 211 elseif x > 211 then r = r - 1 end
if x == 212 then r = r + 212 elseif x > 212 then r = r - 1 end
if x == 213 then r = r + 213 elseif x > 213 then r = r - 1 end
if x == 214 then r = r + 214 elseif x > 214 then r = r - 1 end
if x == 215 then r = r + 215 elseif x > 215 then r = r - 1 end
if x == 216 then r = r + 216 elseif x > 216 then r = r - 1 end
if x == 217 then r = r + 217 elseif x > 217 then r = r - 1 end
if x == 218 then r = r + 218 elseif x > 218 then r = r - 1 end
if x == 219 then r = r + 219 elseif x > 219 then r = r - 1 end
if x == 220 then r = r + 220 elseif x > 220 then r = r - 1 end
if x == 221 then r = r + 221 elseif x > 221 then r = r - 1 end
if x == 222 then r = r + 222 elseif x > 222 then r = r - 1 end
if x == 223 then r = r + 223 elseif x > 223 then r = r - 1 end
if x == 224 then r = r + 224 elseif x > 224 then r = r - 1 end
if x == 225 then r = r + 225 elseif x > 225 then r = r - 1 end
if x == 226 then r = r + 226 elseif x > 226 then r = r - 1 end
if x == 227 then r = r + 227 elseif x > 227 then r = r - 1 end
if x == 228 then r = r + 228 elseif x > 228 then r = r - 1 end
if x == 229 then r = r + 229 elseif x > 229 then r = r - 1 end
if x == 230 then r = r + 230 elseif x > 230 then r = r - 1 end
if x == 231 then r = r + 231 elseif x > 231 then r = r - 1 end
if x == 232 then r = r + 232 elseif x > 232 then r = r - 1 end
if x == 233 then r = r + 233 elseif x > 233 then r = r - 1 end
if x == 234 then r = r + 234 elseif x > 234 then r = r - 1 end
if x == 235 then r = r + 235 elseif x > 235 then r = r - 1 end
if x == 236 then r = r + 236 elseif x > 236 then r = r - 1 end
if x == 237 then r = r + 237 elseif x > 237 then r = r - 1 end
if x == 238 then r = r + 238 elseif x > 238 then r = r - 1 end
if x == 239 then r = r + 239 elseif x > 239 then r = r - 1 end
if x == 240 then r = r + 240 elseif x > 240 then r = r - 1 end
if x == 241 then r = r + 241 elseif x > 241 then r = r - 1 end
if x == 242 then r = r + 242 elseif x > 242 then r = r - 1 end
if x == 243 then r = r + 243 elseif x > 243 then r = r - 1 end
if x == 244 then r = r + 244 elseif x > 244 then r = r - 1 end
if x == 245 then r = r + 245 elseif x > 245 then r = r - 1 end
if x == 246 then r = r + 246 elseif x > 246 then r = r - 1 end
if x == 247 then r = r + 247 elseif x > 247 then r = r - 1 end
if x == 248 then r = r + 248 elseif x > 248 then r = r - 1 end
if x == 249 then r = r + 249 elseif x > 249 then r = r - 1 end
if x == 250 then r = r + 250 elseif x > 250 then r = r - 1 end
if x == 251 then r = r + 251 elseif x > 251 then r = r - 1 end
if x == 252 then r = r + 252 elseif x > 252 then r = r - 1 end
if x == 253 then r = r + 253 elseif x > 253 then r = r - 1 end
if x == 254 then r = r + 254 elseif x > 254 then r = r - 1 end
if x == 255 then r = r + 255 elseif x > 255 then r = r - 1 end
if x == 256 then r = r + 256 elseif x > 256 then r = r - 1 end
if x == 257 then r = r + 257 elseif x > 257 then r = r - 1 end
if x == 258 then r = r + 258 elseif x > 258 then r = r - 1 end
if x == 259 then r = r + 259 elseif x > 259 then r = r - 1 end
if x == 260 then r = r + 260 elseif x > 260 then r = r - 1 end
if x == 261 then r = r + 261 elseif x > 261 then r = r - 1 end
if x == 262 then r = r + 262 elseif x > 262 then r = r - 1 end
if x == 263 then r = r + 263 elseif x > 263 then r = r - 1 end
if x == 264 then r = r + 264 elseif x > 264 then r = r - 1 end
if x == 265 then r = r + 265 elseif x > 265 then r = r - 1 end
if x == 266 then r = r + 266 elseif x > 266 then r = r - 1 end
if x == 267 then r = r + 267 elseif x > 267 then r = r - 1 end
if x == 268 then r = r + 268 elseif x > 268 then r = r - 1 end
if x == 269 then r = r + 269 elseif x > 269 then r = r - 1 end
if x == 270 then r = r + 270 elseif x > 270 then r = r - 1 end
if x == 271 then r = r + 271 elseif x > 271 then r = r - 1 end
if x == 272 then r = r + 272 elseif x > 272 then r = r - 1 end
if x == 273 then r = r + 273 elseif x > 273 then r = r - 1 end
if x == 274 then r = r + 274 elseif x > 274 then r = r - 1 end
if x == 275 then r = r + 275 elseif x > 275 then r = r - 1 end
if x == 276 then r = r + 276 elseif x > 276 then r = r - 1 end
if x == 277 then r = r + 277 elseif x > 277 then r = r - 1 end
if x == 278 then r = r + 278 elseif x > 278 then r = r - 1 end
if x == 279 then r = r + 279 elseif x > 279 then r = r - 1 end
if x == 280 then r = r + 280 elseif x > 280 then r = r - 1 end
if x == 281 then r = r + 281 elseif x > 281 then r = r - 1 end
if x == 282 then r = r + 282 elseif x > 282 then r = r - 1 end
if x == 283 then r = r + 283 elseif x > 283 then r = r - 1 end
if x == 284 then r = r + 284 elseif x > 284 then r = r - 1 end
if x == 285 then r = r + 285 elseif x > 285 then r = r - 1 end
if x == 286 then r = r + 286 elseif x > 286 then r = r - 1 end
if x == 287 then r = r + 287 elseif x > 287 then r = r - 1 end
if x == 288 then r = r + 288 elseif x > 288 then r = r - 1 end
if x == 289 then r = r + 289 elseif x > 289 then r = r - 1 end
if x == 290 then r = r + 290 elseif x > 290 then r = r - 1 end
if x == 291 then r = r + 291 elseif x > 291 then r = r - 1 end
if x == 292 then r = r + 292 elseif x > 292 then r = r - 1 end
if x == 293 then r = r + 293 elseif x > 293 then r = r - 1 end
if x == 294 then r = r + 294 elseif x > 294 then r = r - 1 end
if x == 295 then r = r + 295 elseif x > 295 then r = r - 1 end
if x == 296 then r = r + 296 elseif x > 296 then r = r - 1 end
if x == 297 then r = r + 297 elseif x > 297 then r = r - 1 end
if x == 298 then r = r + 298 elseif x > 298 then r = r - 1 end
if x == 299 then r = r + 299 elseif x > 299 then r = r - 1 end
if x == 300 then r = r + 300 elseif x > 300 then r = r - 1 end
if x == 301 then r = r + 301 elseif x > 301 then r = r - 1 end
if x == 302 then r = r + 302 elseif x > 302 then r = r - 1 end
if x == 303 then r = r + 303 elseif x > 303 then r = r - 1 end
if x == 304 then r = r + 304 elseif x > 304 then r = r - 1 end
if x == 305 then r = r + 305 elseif x > 305 then r = r - 1 end
if x == 306 then r = r + 306 elseif x > 306 then r = r - 1 end
if x == 307 then r = r + 307 elseif x > 307 then r = r - 1 end
if x == 308 then r = r + 308 elseif x > 308 then r = r - 1 end
if x == 309 then r = r + 309 elseif x > 309 then r = r - 1 end
if x == 310 then r = r + 310 elseif x > 310 then r = r - 1 end
if x == 311 then r = r + 311 elseif x > 311 then r = r - 1 end
if x == 312 then r = r + 312 elseif x > 312 then r = r - 1 end
if x == 313 then r = r + 313 elseif x > 313 then r = r - 1 end
if x == 314 then r = r + 314 elseif x > 314 then r = r - 1 end
if x == 315 then r = r + 315 elseif x > 315 then r = r - 1 end
if x == 316 then r = r + 316 elseif x > 316 then r = r - 1 end
if x == 317 then r = r + 317 elseif x > 317 then r = r - 1 end
if x == 318 then r = r + 318 elseif x > 318 then r = r - 1 end
if x == 319 then r = r + 319 elseif x > 319 then r = r - 1 end
if x == 320 then r = r + 320 elseif x > 320 then r = r - 1 end
if x == 321 then r = r + 321 elseif x > 321 then r = r - 1 end
if x == 322 then r = r + 322 elseif x > 322 then r = r - 1 end
if x == 323 then r = r + 323 elseif x > 323 then r = r - 1 end
if x == 324 then r = r + 324 elseif x > 324 then r = r - 1 end
if x == 325 then r = r + 325 elseif x > 325 then r = r - 1 end
if x == 326 then r = r + 326 elseif x > 326 then r = r - 1 end
if x == 327 then r = r + 327 elseif x > 327 then r = r - 1 end
if x == 328 then r = r + 328 elseif x > 328 then r = r - 1 end
if x == 329 then r = r + 329 elseif x > 329 then r = r - 1 end
if x == 330 then r = r + 330 elseif x > 330 then r = r - 1 end
if x == 331 then r = r + 331 elseif x > 331 then r = r - 1 end
if x == 332 then r = r + 332 elseif x > 332 then r = r - 1 end
if x == 333 then r = r + 333 elseif x > 333 then r = r - 1 end
if x == 334 then r = r + 334 elseif x > 334 then r = r - 1 end
if x == 335 then r = r + 335 elseif x > 335 then r = r - 1 end
if x == 336 then r = r + 336 elseif x > 336 then r = r - 1 end
if x == 337 then r = r + 337 elseif x > 337 then r = r - 1 end
if x == 338 then r = r + 338 elseif x > 338 then r = r - 1 end
if x == 339 then r = r + 339 elseif x > 339 then r = r - 1 end
if x == 340 then r = r + 340 elseif x > 340 then r = r - 1 end
if x == 341 then r = r + 341 elseif x > 341 then r = r - 1 end
if x == 342 then r = r + 342 elseif x > 342 then r = r - 1 end
if x == 343 then r = r + 343 elseif x > 343 then r = r - 1 end
if x == 344 then r = r + 344 elseif x > 344 then r = r - 1 end
if x == 345 then r = r + 345 elseif x > 345 then r = r - 1 end
if x == 346 then r = r + 346 elseif x > 346 then r = r - 1 end
if x == 347 then r = r + 347 elseif x > 347 then r = r - 1 end
if x == 348 then r = r + 348 elseif x > 348 then r = r - 1 end
if x == 349 then r = r + 349 elseif x > 349 then r = r - 1 end
if x == 350 then r = r + 350 elseif x > 350 then r = r - 1 end
if x == 351 then r = r + 351 elseif x > 351 then r = r - 1 end
if x == 352 then r = r + 352 elseif x > 352 then r = r - 1 end
if x == 353 then r = r + 353 elseif x > 353 then r = r - 1 end
if x == 354 then r = r + 354 elseif x > 354 then r = r - 1 end
if x == 355 then r = r + 355 elseif x > 355 then r = r - 1 end
if x == 356 then r = r + 356 elseif x > 356 then r = r - 1 end
if x == 357 then r = r + 357 elseif x > 357 then r = r - 1 end
if x == 358 then r = r + 358 elseif x > 358 then r = r - 1 end
if x == 359 then r = r + 359 elseif x > 359 then r = r - 1 end
if x == 360 then r = r + 360 elseif x > 360 then r = r - 1 end
if x == 361 then r = r + 361 elseif x > 361 then r = r - 1 end
if x == 362 then r = r + 362 elseif x > 362 then r = r - 1 end
if x == 363 then r = r + 363 elseif x > 363 then r = r - 1 end
if x == 364 then r = r + 364 elseif x > 364 then r = r - 1 end
if x == 365 then r = r + 365 elseif x > 365 then r = r - 1 end
if x == 366 then r = r + 366 elseif x > 366 then r = r - 1 end
if x == 367 then r = r + 367 elseif x > 367 then r = r - 1 end
if x == 368 then r = r + 368 elseif x > 368 then r = r - 1 end
if x == 369 then r = r + 369 elseif x > 369 then r = r - 1 end
if x == 370 then r = r + 370 elseif x > 370 then r = r - 1 end
if x == 371 then r = r + 371 elseif x > 371 then r = r - 1 end
if x == 372 then r = r + 372 elseif x > 372 then r = r - 1 end
if x == 373 then r = r + 373 elseif x > 373 then r = r - 1 end
if x == 374 then r = r + 374 elseif x > 374 then r = r - 1 end
if x == 375 then r = r + 375 elseif x > 375 then r = r - 1 end
if x == 376 then r = r + 376 elseif x > 376 then r = r - 1 end
if x == 377 then r = r + 377 elseif x > 377 then r = r - 1 end
if x == 378 then r = r + 378 elseif x > 378 then r = r - 1 end
if x == 379 then r = r + 379 elseif x > 379 then r = r - 1 end
if x == 380 then r = r + 380 elseif x > 380 then r = r - 1 end
if x == 381 then r = r + 381 elseif x > 381 then r = r - 1 end
if x == 382 then r = r + 382 elseif x > 382 then r = r - 1 end
if x == 383 then r = r + 383 elseif x > 383 then r = r - 1 end
if x == 384 then r = r + 384 elseif x > 384 then r = r - 1 end
if x == 385 then r = r + 385 elseif x > 385 then r = r - 1 end
if x == 386 then r = r + 386 elseif x > 386 then r = r - 1 end
if x == 387 then r = r + 387 elseif x > 387 then r = r - 1 end
if x == 388 then r = r + 388 elseif x > 388 then r = r - 1 end
if x == 389 then r = r + 389 elseif x > 389 then r = r - 1 end
if x == 390 then r = r + 390 elseif x > 390 then r = r - 1 end
if x == 391 then r = r + 391 elseif x > 391 then r = r - 1 end
if x == 392 then r = r + 392 elseif x > 392 then r = r - 1 end
if x == 393 then r = r + 393 elseif x > 393 then r = r - 1 end
if x == 394 then r = r + 394 elseif x > 394 then r = r - 1 end
if x == 395 then r = r + 395 elseif x > 395 then r = r - 1 end
if x == 396 then r = r + 396 elseif x > 396 then r = r - 1 end
if x == 397 then r = r + 397 elseif x > 397 then r = r - 1 end
if x == 398 then r = r + 398 elseif x > 398 then r = r - 1 end
if x == 399 then r = r + 399 elseif x > 399 then r = r - 1 end
if x == 400 then r = r + 400 elseif x > 400 then r = r - 1 end
if x == 401 then r = r + 401 elseif x > 401 then r = r - 1 end
if x == 402 then r = r + 402 elseif x > 402 then r = r - 1 end
if x == 403 then r = r + 403 elseif x > 403 then r = r - 1 end
if x == 404 then r = r + 404 elseif x > 404 then r = r - 1 end
if x == 405 then r = r + 405 elseif x > 405 then r = r - 1 end
if x == 406 then r = r + 406 elseif x > 406 then r = r - 1 end
if x == 407 then r = r + 407 elseif x > 407 then r = r - 1 end
if x == 408 then r = r + 408 elseif x > 408 then r = r - 1 end
if x == 409 then r = r + 409 elseif x > 409 then r = r - 1 end
if x == 410 then r = r + 410 elseif x > 410 then r = r - 1 end
if x == 411 then r = r + 411 elseif x > 411 then r = r - 1 end
if x == 412 then r = r + 412 elseif x > 412 then r = r - 1 end
if x == 413 then r = r + 413 elseif x > 413 then r = r - 1 end
if x == 414 then r = r + 414 elseif x > 414 then r = r - 1 end
if x == 415 then r = r + 415 elseif x > 415 then r = r - 1 end
if x == 416 then r = r + 416 elseif x > 416 then r = r - 1 end
if x == 417 then r = r + 417 elseif x > 417 then r = r - 1 end
if x == 418 then r = r + 418 elseif x > 418 then r = r - 1 end
if x == 419 then r = r + 419 elseif x > 419 then r = r - 1 end
if x == 420 then r = r + 420 elseif x > 420 then r = r - 1 end
if x == 421 then r = r + 421 elseif x > 421 then r = r - 1 end
if x == 422 then r = r + 422 elseif x > 422 then r = r - 1 end
if x == 423 then r = r + 423 elseif x > 423 then r = r - 1 end
if x == 424 then r = r + 424 elseif x > 424 then r = r - 1 end
if x == 425 then r = r + 425 elseif x > 425 then r = r - 1 end
if x == 426 then r = r + 426 elseif x > 426 then r = r - 1 end
if x == 427 then r = r + 427 elseif x > 427 then r = r - 1 end
if x == 428 then r = r + 428 elseif x > 428 then r = r - 1 end
if x == 429 then r = r + 429 elseif x > 429 then r = r - 1 end
if x == 430 then r = r + 430 elseif x > 430 then r = r - 1 end
if x == 431 then r = r + 431 elseif x > 431 then r = r - 1 end
if x == 432 then r = r + 432 elseif x > 432 then r = r - 1 end
if x == 433 then r = r + 433 elseif x > 433 then r = r - 1 end
if x == 434 then r = r + 434 elseif x > 434 then r = r - 1 end
if x == 435 then r = r + 435 elseif x > 435 then r = r - 1 end
if x == 436 then r = r + 436 elseif x > 436 then r = r - 1 end
if x == 437 then r = r + 437 elseif x > 437 then r = r - 1 end
if x == 438 then r = r + 438 elseif x > 438 then r = r - 1 end
if x == 439 then r = r + 439 elseif x > 439 then r = r - 1 end
if x == 440 then r = r + 440 elseif x > 440 then r = r - 1 end
if x == 441 then r = r + 441 elseif x > 441 then r = r - 1 end
if x == 442 then r = r + 442 elseif x > 442 then r = r - 1 end
if x == 443 then r = r + 443 elseif x > 443 then r = r - 1 end
if x == 444 then r = r + 444 elseif x > 444 then r = r - 1 end
if x == 445 then r = r + 445 elseif x > 445 then r = r - 1 end
if x == 446 then r = r + 446 elseif x > 446 then r = r - 1 end
if x == 447 then r = r + 447 elseif x > 447 then r = r - 1 end
if x == 448 then r = r + 448 elseif x > 448 then r = r - 1 end
if x == 449 then r = r + 449 elseif x > 449 then r = r - 1 end
if x == 450 then r = r + 450 elseif x > 450 then r = r - 1 end
if x == 451 then r = r + 451 elseif x > 451 then r = r - 1 end
if x == 452 then r = r + 452 elseif x > 452 then r = r - 1 end
if x == 453 then r = r + 453 elseif x > 453 then r = r - 1 end
if x == 454 then r = r + 454 elseif x > 454 then r = r - 1 end
if x == 455 then r = r + 455 elseif x > 455 then r = r - 1 end
if x == 456 then r = r + 456 elseif x > 456 then r = r - 1 end
if x == 457 then r = r + 457 elseif x > 457 then r = r - 1 end
if x == 458 then r = r + 458 elseif x > 458 then r = r - 1 end
if x == 459 then r = r + 459 elseif x > 459 then r = r - 1 end
if x == 460 then r = r + 460 elseif x > 460 then r = r - 1 end
if x == 461 then r = r + 461 elseif x > 461 then r = r - 1 end
if x == 462 then r = r + 462 elseif x > 462 then r = r - 1 end
if x == 463 then r = r + 463 elseif x > 463 then r = r - 1 end
if x == 464 then r = r + 464 elseif x > 464 then r = r - 1 end
if x == 465 then r = r + 465 elseif x > 465 then r = r - 1 end
if x == 466 then r = r + 466 elseif x > 466 then r = r - 1 end
if x == 467 then r = r + 467 elseif x > 467 then r = r - 1 end
if x == 468 then r = r + 468 elseif x > 468 then r = r - 1 end
if x == 469 then r = r + 469 elseif x > 469 then r = r - 1 end
if x == 470 then r = r + 470 elseif x > 470 then r = r - 1 end
if x == 471 then r = r + 471 elseif x > 471 then r = r - 1 end
if x == 472 then r = r + 472 elseif x > 472 then r = r - 1 end
if x == 473 then r = r + 473 elseif x > 473 then r = r - 1 end
if x == 474 then r = r + 474 elseif x > 474 then r = r - 1 end
if x == 475 then r = r + 475 elseif x > 475 then r = r - 1 end
if x == 476 then r = r + 476 elseif x > 476 then r = r - 1 end
if x == 477 then r = r + 477 elseif x > 477 then r = r - 1 end
if x == 478 then r = r + 478 elseif x > 478 then r = r - 1 end
if x == 479 then r = r + 479 elseif x > 479 then r = r - 1 end
if x == 480 then r = r + 480 elseif x > 480 then r = r - 1 end
if x == 481 then r = r + 481 elseif x > 481 then r = r - 1 end
if x == 482 then r = r + 482 elseif x > 482 then r = r - 1 end
if x == 483 then r = r + 483 elseif x > 483 then r = r - 1 end
if x == 484 then r = r + 484 elseif x > 484 then r = r - 1 end
if x == 485 then r = r + 485 elseif x > 485 then r = r - 1 end
if x == 486 then r = r + 486 elseif x > 486 then r = r - 1 end
if x == 487 then r = r + 487 elseif x > 487 then r = r - 1 end
if x == 488 then r = r + 488 elseif x > 488 then r = r - 1 end
if x == 489 then r = r + 489 elseif x > 489 then r = r - 1 end
if x == 490 then r = r + 490 elseif x > 490 then r = r - 1 end
if x == 491 then r = r + 491 elseif x > 491 then r = r - 1 end
if x == 492 then r = r + 492 elseif x > 492 then r = r - 1 end
if x == 493 then r = r + 493 elseif x > 493 then r = r - 1 end
if x == 494 then r = r + 494 elseif x > 494 then r = r - 1 end
if x == 495 then r = r + 495 elseif x > 495 then r = r - 1 end
if x == 496 then r = r + 496 elseif x > 496 then r = r - 1 end
if x == 497 then r = r + 497 elseif x > 497 then r = r - 1 end
if x == 498 then r = r + 498 elseif x > 498 then r = r - 1 end
if x == 499 then r = r + 499 elseif x > 499 then r = r - 1 end
if x == 500 then r = r + 500 elseif x > 500 then r = r - 1 end
if x == 501 then r = r + 501 elseif x > 501 then r = r - 1 end
if x == 502 then r = r + 502 elseif x > 502 then r = r - 1 end
if x == 503 then r = r + 503 elseif x > 503 then r = r - 1 end
if x == 504 then r = r + 504 elseif x > 504 then r = r - 1 end
if x == 505 then r = r + 505 elseif x > 505 then r = r - 1 end
if x == 506 then r = r + 506 elseif x > 506 then r = r - 1 end
if x == 507 then r = r + 507 elseif x > 507 then r = r - 1 end
if x == 508 then r = r + 508 elseif x > 508 then r = r - 1 end
if x == 509 then r = r + 509 elseif x > 509 then r = r - 1 end
if x == 510 then r = r + 510 elseif x > 510 then r = r - 1 end
if x == 511 then r = r + 511 elseif x > 511 then r = r - 1 end
if x == 512 then r = r + 512 elseif x > 512 then r = r - 1 end
if x == 513 then r = r + 513 elseif x > 513 then r = r - 1 end
if x == 514 then r = r + 514 elseif x > 514 then r = r - 1 end
if x == 515 then r = r + 515 elseif x > 515 then r = r - 1 end
if x == 516 then r = r + 516 elseif x > 516 then r = r - 1 end
if x == 517 then r = r + 517 elseif x > 517 then r = r - 1 end
if x == 518 then r = r + 518 elseif x > 518 then r = r - 1 end
if x == 519 then r = r + 519 elseif x > 519 then r = r - 1 end
if x == 520 then r = r + 520 elseif x > 520 then r = r - 1 end
if x == 521 then r = r + 521 elseif x > 521 then r = r - 1 end
if x == 522 then r = r + 522 elseif x > 522 then r = r - 1 end
if x == 523 then r = r + 523 elseif x > 523 then r = r - 1 end
if x == 524 then r = r + 524 elseif x > 524 then r = r - 1 end
if x == 525 then r = r + 525 elseif x > 525 then r = r - 1 end
if x == 526 then r = r + 526 elseif x > 526 then r = r - 1 end
if x == 527 then r = r + 527 elseif x > 527 then r = r - 1 end
if x == 528 then r = r + 528 elseif x > 528 then r = r - 1 end
if x == 529 then r = r + 529 elseif x > 529 then r = r - 1 end
if x == 530 then r = r + 530 elseif x > 530 then r = r - 1 end
if x == 531 then r = r + 531 elseif x > 531 then r = r - 1 end
if x == 532 then r = r + 532 elseif x > 532 then r = r - 1 end
if x == 533 then r = r + 533 elseif x > 533 then r = r - 1 end
if x == 534 then r = r + 534 elseif x > 534 then r = r - 1 end
if x == 535 then r = r + 535 elseif x > 535 then r = r - 1 end
if x == 536 then r = r + 536 elseif x > 536 then r = r - 1 end
if x == 537 then r = r + 537 elseif x > 537 then r = r - 1 end
if x == 538 then r = r + 538 elseif x > 538 then r = r - 1 end
if x == 539 then r = r + 539 elseif x > 539 then r = r - 1 end
if x == 540 then r = r + 540 elseif x > 540 then r = r - 1 end
if x == 541 then r = r + 541 elseif x > 541 then r = r - 1 end
if x == 542 then r = r + 542 elseif x > 542 then r = r - 1 end
if x == 543 then r = r + 543 elseif x > 543 then r = r - 1 end
if x == 544 then r = r + 544 elseif x > 544 then r = r - 1 end
if x == 545 then r = r + 545 elseif x > 545 then r = r - 1 end
if x == 546 then r = r + 546 elseif x > 546 then r = r - 1 end
if x == 547 then r = r + 547 elseif x > 547 then r = r - 1 end
if x == 548 then r = r + 548 elseif x > 548 then r = r - 1 end
if x == 549 then r = r + 549 elseif x > 549 then r = r - 1 end
if x == 550 then r = r + 550 elseif x > 550 then r = r - 1 end
if x == 551 then r = r + 551 elseif x > 551 then r = r - 1 end
if x == 552 then r = r + 552 elseif x > 552 then r = r - 1 end
if x == 553 then r = r + 553 elseif x > 553 then r = r - 1 end
if x == 554 then r = r + 554 elseif x > 554 then r = r - 1 end
if x == 555 then r = r + 555 elseif x > 555 then r = r - 1 end
if x == 556 then r = r + 556 elseif x > 556 then r = r - 1 end
if x == 557 then r = r + 557 elseif x > 557 then r = r - 1 end
if x == 558 then r = r + 558 elseif x > 558 then r = r - 1 end
if x == 559 then r = r + 559 elseif x > 559 then r = r - 1 end
if x == 560 then r = r + 560 elseif x > 560 then r = r - 1 end
if x == 561 then r = r + 561 elseif x > 561 then r = r - 1 end
if x == 562 then r = r + 562 elseif x > 562 then r = r - 1 end
if x == 563 then r = r + 563 elseif x > 563 then r = r - 1 end
if x == 564 then r = r + 564 elseif x > 564 then r = r - 1 end
if x == 565 then r = r + 565 elseif x > 565 then r = r - 1 end
if x == 566 then r = r + 566 elseif x > 566 then r = r - 1 end
if x == 567 then r = r + 567 elseif x > 567 then r = r - 1 end
if x == 568 then r = r + 568 elseif x > 568 then r = r - 1 end
if x == 569 then r = r + 569 elseif x > 569 then r = r - 1 end
if x == 570 then r = r + 570 elseif x > 570 then r = r - 1 end
if x == 571 then r = r + 571 elseif x > 571 then r = r - 1 end
if x == 572 then r = r + 572 elseif x > 572 then r = r - 1 end
if x == 573 then r = r + 573 elseif x > 573 then r = r - 1 end
if x == 574 then r = r + 574 elseif x > 574 then r = r - 1 end
if x == 575 then r = r + 575 elseif x > 575 then r = r - 1 end
if x == 576 then r = r + 576 elseif x > 576 then r = r - 1 end
if x == 577 then r = r + 577 elseif x > 577 then r = r - 1 end
if x == 578 then r = r + 578 elseif x > 578 then r = r - 1 end
if x == 579 then r = r + 579 elseif x > 579 then r = r - 1 end
if x == 580 then r = r + 580 elseif x > 580 then r = r - 1 end
if x == 581 then r = r + 581 elseif x > 581 then r = r - 1 end
if x == 582 then r = r + 582 elseif x > 582 then r = r - 1 end
if x == 583 then r = r + 583 elseif x > 583 then r = r - 1 end
if x == 584 then r = r + 584 elseif x > 584 then r = r - 1 end
if x == 585 then r = r + 585 elseif x > 585 then r = r - 1 end
if x == 586 then r = r + 586 elseif x > 586 then r = r - 1 end
if x == 587 then r = r + 587 elseif x > 587 then r = r - 1 end
if x == 588 then r = r + 588 elseif x > 588 then r = r - 1 end
if x == 589 then r = r + 589 elseif x > 589 then r = r - 1 end
if x == 590 then r = r + 590 elseif x > 590 then r = r - 1 end
if x == 591 then r = r + 591 elseif x > 591 then r = r - 1 end
if x == 592 then r = r + 592 elseif x > 592 then r = r - 1 end
if x == 593 then r = r + 593 elseif x > 593 then r = r - 1 end
if x == 594 then r = r + 594 elseif x > 594 then r = r - 1 end
if x == 595 then r = r + 595 elseif x > 595 then r = r - 1 end
if x == 596 then r = r + 596 elseif x > 596 then r = r - 1 end
if x == 597 then r = r + 597 elseif x > 597 then r = r - 1 end
if x == 598 then r = r + 598 elseif x > 598 then r = r - 1 end
if x == 599 then r = r + 599 elseif x > 599 then r = r - 1 end
if x == 600 then r = r + 600 elseif x > 600 then r = r - 1 end
if x == 601 then r = r + 601 elseif x > 601 then r = r - 1 end
if x == 602 then r = r + 602 elseif x > 602 then r = r - 1 end
if x == 603 then r = r + 603 elseif x > 603 then r = r - 1 end
if x == 604 then r = r + 604 elseif x > 604 then r = r - 1 end
if x == 605 then r = r + 605 elseif x > 605 then r = r - 1 end
if x == 606 then r = r + 606 elseif x > 606 then r = r - 1 end
if x == 607 then r = r + 607 elseif x > 607 then r = r - 1 end
if x == 608 then r = r + 608 elseif x > 608 then r = r - 1 end
if x == 609 then r = r + 609 elseif x > 609 then r = r - 1 end
if x == 610 then r = r + 610 elseif x > 610 then r = r - 1 end
if x == 611 then r = r + 611 elseif x > 611 then r = r - 1 end
if x == 612 then r = r + 612 elseif x > 612 then r = r - 1 end
if x == 613 then r = r + 613 elseif x > 613 then r = r - 1 end
if x == 614 then r = r + 614 elseif x > 614 then r = r - 1 end
if x == 615 then r = r + 615 elseif x > 615 then r = r - 1 end
if x == 616 then r = r + 616 elseif x > 616 then r = r - 1 end
if x == 617 then r = r + 617 elseif x > 617 then r = r - 1 end
if x == 618 then r = r + 618 elseif x > 618 then r = r - 1 end
if x == 619 then r = r + 619 elseif x > 619 then r = r - 1 end
if x == 620 then r = r + 620 elseif x > 620 then r = r - 1 end
if x == 621 then r = r + 621 elseif x > 621 then r = r - 1 end
if x == 622 then r = r + 622 elseif x > 622 then r = r - 1 end
if x == 623 then r = r + 623 elseif x > 623 then r = r - 1 end
if x == 624 then r = r + 624 elseif x > 624 then r = r - 1 end
if x == 625 then r = r + 625 elseif x > 625 then r = r - 1 end
if x == 626 then r = r + 626 elseif x > 626 then r = r - 1 end
if x == 627 then r = r + 627 elseif x > 627 then r = r - 1 end
if x == 628 then r = r + 628 elseif x > 628 then r = r - 1 end
if x == 629 then r = r + 629 elseif x > 629 then r = r - 1 end
if x == 630 then r = r + 630 elseif x > 630 then r = r - 1 end
if x == 631 then r = r + 631 elseif x > 631 then r = r - 1 end
if x == 632 then r = r + 632 elseif x > 632 then r = r - 1 end
if x == 633 then r = r + 633 elseif x > 633 then r = r - 1 end
if x == 634 then r = r + 634 elseif x > 634 then r = r - 1 end
if x == 635 then r = r + 635 elseif x > 635 then r = r - 1 end
if x == 636 then r = r + 636 elseif x > 636 then r = r - 1 end
if x == 637 then r = r + 637 elseif x > 637 then r = r - 1 end
if x == 638 then r = r + 638 elseif x > 638 then r = r - 1 end
if x == 639 then r = r + 639 elseif x > 639 then r = r - 1 end
if x == 640 then r = r + 640 elseif x > 640 then r = r - 1 end
if x == 641 then r = r + 641 elseif x > 641 then r = r - 1 end
if x == 642 then r = r + 642 elseif x > 642 then r = r - 1 end
if x == 643 then r = r + 643 elseif x > 643 then r = r - 1 end
if x == 644 then r = r + 644 elseif x > 644 then r = r - 1 end
if x == 645 then r = r + 645 elseif x > 645 then r = r - 1 end
if x == 646 then r = r + 646 elseif x > 646 then r = r - 1 end
if x == 647 then r = r + 647 elseif x > 647 then r = r - 1 end
if x == 648 then r = r + 648 elseif x > 648 then r = r - 1 end
if x == 649 then r = r + 649 elseif x > 649 then r = r - 1 end
if x == 650 then r = r + 650 elseif x > 650 then r = r - 1 end
if x == 651 then r = r + 651 elseif x > 651 then r = r - 1 end
if x == 652 then r = r + 652 elseif x > 652 then r = r - 1 end
if x == 653 then r = r + 653 elseif x > 653 then r = r - 1 end
if x == 654 then r = r + 654 elseif x > 654 then r = r - 1 end
if x == 655 then r = r + 655 elseif x > 655 then r = r - 1 end
if x == 656 then r = r + 656 elseif x > 656 then r = r - 1 end
if x == 657 then r = r + 657 elseif x > 657 then r = r - 1 end
if x == 658 then r = r + 658 elseif x > 658 then r = r - 1 end
if x == 659 then r = r + 659 elseif x > 659 then r = r - 1 end
if x == 660 then r = r + 660 elseif x > 660 then r = r - 1 end
if x == 661 then r = r + 661 elseif x > 661 then r = r - 1 end
if x == 662 then r = r + 662 elseif x > 662 then r = r - 1 end
if x == 663 then r = r + 663 elseif x > 663 then r = r - 1 end
if x == 664 then r = r + 664 elseif x > 664 then r = r - 1 end
if x == 665 then r = r + 665 elseif x > 665 then r = r - 1 end
if x == 666 then r = r + 666 elseif x > 666 then r = r - 1 end
if x == 667 then r = r + 667 elseif x > 667 then r = r - 1 end
if x == 668 then r = r + 668 elseif x > 668 then r = r - 1 end
if x == 669 then r = r + 669 elseif x > 669 then r = r - 1 end
if x == 670 then r = r + 670 elseif x > 670 then r = r - 1 end
if x == 671 then r = r + 671 elseif x > 671 then r = r - 1 end
if x == 672 then r = r + 672 elseif x > 672 then r = r - 1 end
if x == 673 then r = r + 673 elseif x > 673 then r = r - 1 end
if x == 674 then r = r + 674 elseif x > 674 then r = r - 1 end
if x == 675 then r = r + 675 elseif x > 675 then r = r - 1 end
if x == 676 then r = r + 676 elseif x > 676 then r = r - 1 end
if x == 677 then r = r + 677 elseif x > 677 then r = r - 1 end
if x == 678 then r = r + 678 elseif x > 678 then r = r - 1 end
if x == 679 then r = r + 679 elseif x > 679 then r = r - 1 end
if x == 680 then r = r + 680 elseif x > 680 then r = r - 1 end
if x == 681 then r = r + 681 elseif x > 681 then r = r - 1 end
if x == 682 then r = r + 682 elseif x > 682 then r = r - 1 end
if x == 683 then r = r + 683 elseif x > 683 then r = r - 1 end
if x == 684 then r = r + 684 elseif x > 684 then r = r - 1 end
if x == 685 then r = r + 685 elseif x > 685 then r = r - 1 end
if x == 686 then r = r + 686 elseif x > 686 then r = r - 1 end
if x == 687 then r = r + 687 elseif x > 687 then r = r - 1 end
if x == 688 then r = r + 688 elseif x > 688 then r = r - 1 end
if x == 689 then r = r + 689 elseif x > 689 then r = r - 1 end
if x == 690 then r = r + 690 elseif x > 690 then r = r - 1 end
if x == 691 then r = r + 691 elseif x > 691 then r = r - 1 end
if x == 692 then r = r + 692 elseif x > 692 then r = r - 1 end
if x == 693 then r = r + 693 elseif x > 693 then r = r - 1 end
if x == 694 then r = r + 694 elseif x > 694 then r = r - 1 end
if x == 695 then r = r + 695 elseif x > 695 then r = r - 1 end
if x == 696 then r = r + 696 elseif x > 696 then r = r - 1 end
if x == 697 then r = r + 697 elseif x > 697 then r = r - 1 end
if x == 698 then r = r + 698 elseif x > 698 then r = r - 1 end
if x == 699 then r = r + 699 elseif x > 699 then r = r - 1 end
if x == 700 then r = r + 700 elseif x > 700 then r = r - 1 end
if x == 701 then r = r + 701 elseif x > 701 then r = r - 1 end
if x == 702 then r = r + 702 elseif x > 702 then r = r - 1 end
if x == 703 then r = r + 703 elseif x > 703 then r = r - 1 end
if x == 704 then r = r + 704 elseif x > 704 then r = r - 1 end
if x == 705 then r = r + 705 elseif x > 705 then r = r - 1 end
if x == 706 then r = r + 706 elseif x > 706 then r = r - 1 end
if x == 707 then r = r + 707 elseif x > 707 then r = r - 1 end
if x == 708 then r = r + 708 elseif x > 708 then r = r - 1 end
if x == 709 then r = r + 709 elseif x > 709 then r = r - 1 end
if x == 710 then r = r + 710 elseif x > 710 then r = r - 1 end
if x == 711 then r = r + 711 elseif x > 711 then r = r - 1 end
if x == 712 then r = r + 712 elseif x > 712 then r = r - 1 end
if x == 713 then r = r + 713 elseif x > 713 then r = r - 1 end
if x == 714 then r = r + 714 elseif x > 714 then r = r - 1 end
if x == 715 then r = r + 715 elseif x > 715 then r = r - 1 end
if x == 716 then r = r + 716 elseif x > 716 then r = r - 1 end
if x == 717 then r = r + 717 elseif x > 717 then r = r - 1 end
if x == 718 then r = r + 718 elseif x > 718 then r = r - 1 end
if x == 719 then r = r + 719 elseif x > 719 then r = r - 1 end
if x == 720 then r = r + 720 elseif x > 720 then r = r - 1 end
if x == 721 then r = r + 721 elseif x > 721 then r = r - 1 end
if x == 722 then r = r + 722 elseif x > 722 then r = r - 1 end
if x == 723 then r = r + 723 elseif x > 723 then r = r - 1 end
if x == 724 then r = r + 724 elseif x > 724 then r = r - 1 end
if x == 725 then r = r + 725 elseif x > 725 then r = r - 1 end
if x == 726 then r = r + 726 elseif x > 726 then r = r - 1 end
if x == 727 then r = r + 727 elseif x > 727 then r = r - 1 end
if x == 728 then r = r + 728 elseif x > 728 then r = r - 1 end
if x == 729 then r = r + 729 elseif x > 729 then r = r - 1 end
if x == 730 then r = r + 730 elseif x > 730 then r = r - 1 end
if x == 731 then r = r + 731 elseif x > 731 then r = r - 1 end
if x == 732 then r = r + 732 elseif x > 732 then r = r - 1 end
if x == 733 then r = r + 733 elseif x > 733 then r = r - 1 end
if x == 734 then r = r + 734 elseif x > 734 then r = r - 1 end
if x == 735 then r = r + 735 elseif x > 735 then r = r - 1 end
if x == 736 then r = r + 736 elseif x > 736 then r = r - 1 end
if x == 737 then r = r + 737 elseif x > 737 then r = r - 1 end
if x == 738 then r = r + 738 elseif x > 738 then r = r - 1 end
if x == 739 then r = r + 739 elseif x > 739 then r = r - 1 end
if x == 740 then r = r + 740 elseif x > 740 then r = r - 1 end
if x == 741 then r = r + 741 elseif x > 741 then r = r - 1 end
if x == 742 then r = r + 742 elseif x > 742 then r = r - 1 end
if x == 743 then r = r + 743 elseif x > 743 then r = r - 1 end
if x == 744 then r = r + 744 elseif x > 744 then r = r - 1 end
if x == 745 then r = r + 745 elseif x > 745 then r = r - 1 end
if x == 746 then r = r + 746 elseif x > 746 then r = r - 1 end
if x == 747 then r = r + 747 elseif x > 747 then r = r - 1 end
if x == 748 then r = r + 748 elseif x > 748 then r = r - 1 end
if x == 749 then r = r + 749 elseif x > 749 then r = r - 1 end
if x == 750 then r = r + 750 elseif x > 750 then r = r - 1 end
if x == 751 then r = r + 751 elseif x > 751 then r = r - 1 end
if x == 752 then r = r + 752 elseif x > 752 then r = r - 1 end
if x == 753 then r = r + 753 elseif x > 753 then r = r - 1 end
if x == 754 then r = r + 754 elseif x > 754 then r = r - 1 end
if x == 755 then r = r + 755 elseif x > 755 then r = r - 1 end
if x == 756 then r = r + 756 elseif x > 756 then r = r - 1 end
if x == 757 then r = r + 757 elseif x > 757 then r = r - 1 end
if x == 758 then r = r + 758 elseif x > 758 then r = r - 1 end
if x == 759 then r = r + 759 elseif x > 759 then r = r - 1 end
if x == 760 then r = r + 760 elseif x > 760 then r = r - 1 end
if x == 761 then r = r + 761 elseif x > 761 then r = r - 1 end
if x == 762 then r = r + 762 elseif x > 762 then r = r - 1 end
if x == 763 then r = r + 763 elseif x > 763 then r = r - 1 end
if x == 764 then r = r + 764 elseif x > 764 then r = r - 1 end
if x == 765 then r = r + 765 elseif x > 765 then r = r - 1 end
if x == 766 then r = r + 766 elseif x > 766 then r = r - 1 end
if x == 767 then r = r + 767 elseif x > 767 then r = r - 1 end
if x == 768 then r = r + 768 elseif x > 768 then r = r - 1 end
if x == 769 then r = r + 769 elseif x > 769 then r = r - 1 end
if x == 770 then r = r + 770 elseif x > 770 then r = r - 1 end
if x == 771 then r = r + 771 elseif x > 771 then r = r - 1 end
if x == 772 then r = r + 772 elseif x > 772 then r = r - 1 end
if x == 773 then r = r + 773 elseif x > 773 then r = r - 1 end
if x == 774 then r = r + 774 elseif x > 774 then r = r - 1 end
if x == 775 then r = r + 775 elseif x > 775 then r = r - 1 end
if x == 776 then r = r + 776 elseif x > 776 then r = r - 1 end
if x == 777 then r = r + 777 elseif x > 777 then r = r - 1 end
if x == 778 then r = r + 778 elseif x > 778 then r = r - 1 end
if x == 779 then r = r + 779 elseif x > 779 then r = r - 1 end
if x == 780 then r = r + 780 elseif x > 780 then r = r - 1 end
if x == 781 then r = r + 781 elseif x > 781 then r = r - 1 end
if x == 782 then r = r + 782 elseif x > 782 then r = r - 1 end
if x == 783 then r = r + 783 elseif x > 783 then r = r - 1 end
if x == 784 then r = r + 784 elseif x > 784 then r = r - 1 end
if x == 785 then r = r + 785 elseif x > 785 then r = r - 1 end
if x == 786 then r = r + 786 elseif x > 786 then r = r - 1 end
if x == 787 then r = r + 787 elseif x > 787 then r = r - 1 end
if x == 788 then r = r + 788 elseif x > 788 then r = r - 1 end
if x == 789 then r = r + 789 elseif x > 789 then r = r - 1 end
if x == 790 then r = r + 790 elseif x > 790 then r = r - 1 end
if x == 791 then r = r + 791 elseif x > 791 then r = r - 1 end
if x == 792 then r = r + 792 elseif x > 792 then r = r - 1 end
if x == 793 then r = r + 793 elseif x > 793 then r = r - 1 end
if x == 794 then r = r + 794 elseif x > 794 then r = r - 1 end
if x == 795 then r = r + 795 elseif x > 795 then r = r - 1 end
if x == 796 then r = r + 796 elseif x > 796 then r = r - 1 end
if x == 797 then r = r + 797 elseif x > 797 then r = r - 1 end
if x == 798 then r = r + 798 elseif x > 798 then r = r - 1 end
if x == 799 then r = r + 799 elseif x > 799 then r = r - 1 end
if x == 800 then r = r + 800 elseif x > 800 then r = r - 1 end
if x == 801 then r = r + 801 elseif x > 801 then r = r - 1 end
if x == 802 then r = r + 802 elseif x > 802 then r = r - 1 end
if x == 803 then r = r + 803 elseif x > 803 then r = r - 1 end
if x == 804 then r = r + 804 elseif x > 804 then r = r - 1 end
if x == 805 then r = r + 805 elseif x > 805 then r = r - 1 end
if x == 806 then r = r + 806 elseif x > 806 then r = r - 1 end
if x == 807 then r = r + 807 elseif x > 807 then r = r - 1 end
if x == 808 then r = r + 808 elseif x > 808 then r = r - 1 end
if x == 809 then r = r + 809 elseif x > 809 then r = r - 1 end
if x == 810 then r = r + 810 elseif x > 810 then r = r - 1 end
if x == 811 then r = r + 811 elseif x > 811 then r = r - 1 end
if x == 812 then r = r + 812 elseif x > 812 then r = r - 1 end
if x == 813 then r = r + 813 elseif x > 813 then r = r - 1 end
if x == 814 then r = r + 814 elseif x > 814 then r = r - 1 end
if x == 815 then r = r + 815 elseif x > 815 then r = r - 1 end
if x == 816 then r = r + 816 elseif x > 816 then r = r - 1 end
if x == 817 then r = r + 817 elseif x > 817 then r = r - 1 end
if x == 818 then r = r + 818 elseif x > 818 then r = r - 1 end
if x == 819 then r = r + 819 elseif x > 819 then r = r - 1 end
if x == 820 then r = r + 820 elseif x > 820 then r = r - 1 end
if x == 821 then r = r + 821 elseif x > 821 then r = r - 1 end
if x == 822 then r = r + 822 elseif x > 822 then r = r - 1 end
if x == 823 then r = r + 823 elseif x > 823 then r = r - 1 end
if x == 824 then r = r + 824 elseif x > 824 then r = r - 1 end
if x == 825 then r = r + 825 elseif x > 825 then r = r - 1 end
if x == 826 then r = r + 826 elseif x > 826 then r = r - 1 end
if x == 827 then r = r + 827 elseif x > 827 then r = r - 1 end
if x == 828 then r = r + 828 elseif x > 828 then r = r - 1 end
if x == 829 then r = r + 829 elseif x > 829 then r = r - 1 end
if x == 830 then r = r + 830 elseif x > 830 then r = r - 1 end
if x == 831 then r = r + 831 elseif x > 831 then r = r - 1 end
if x == 832 then r = r + 832 elseif x > 832 then r = r - 1 end
if x == 833 then r = r + 833 elseif x > 833 then r = r - 1 end
if x == 834 then r = r + 834 elseif x > 834 then r = r - 1 end
if x == 835 then r = r + 835 elseif x > 835 then r = r - 1 end
if x == 836 then r = r + 836 elseif x > 836 then r = r - 1 end
if x == 837 then r = r + 837 elseif x > 837 then r = r - 1 end
if x == 838 then r = r + 838 elseif x > 838 then r = r - 1 end
if x == 839 then r = r + 839 elseif x > 839 then r = r - 1 end
if x == 840 then r = r + 840 elseif x > 840 then r = r - 1 end
if x == 841 then r = r + 841 elseif x > 841 then r = r - 1 end
if x == 842 then r = r + 842 elseif x > 842 then r = r - 1 end
if x == 843 then r = r + 843 elseif x > 843 then r = r - 1 end
if x == 844 then r = r + 844 elseif x > 844 then r = r - 1 end
if x == 845 then r = r + 845 elseif x > 845 then r = r - 1 end
if x == 846 then r = r + 846 elseif x > 846 then r = r - 1 end
if x == 847 then r = r + 847 elseif x > 847 then r = r - 1 end
if x == 848 then r = r + 848 elseif x > 848 then r = r - 1 end
if x == 849 then r = r + 849 elseif x > 849 then r = r - 1 end
if x == 850 then r = r + 850 elseif x > 850 then r = r - 1 end
if x == 851 then r = r + 851 elseif x > 851 then r = r - 1 end
if x == 852 then r = r + 852 elseif x > 852 then r = r - 1 end
if x == 853 then r = r + 853 elseif x > 853 then r = r - 1 end
if x == 854 then r = r + 854 elseif x > 854 then r = r - 1 end
if x == 855 then r = r + 855 elseif x > 855 then r = r - 1 end
if x == 856 then r = r + 856 elseif x > 856 then r = r - 1 end
if x == 857 then r = r + 857 elseif x > 857 then r = r - 1 end
if x == 858 then r = r + 858 elseif x > 858 then r = r - 1 end
if x == 859 then r = r + 859 elseif x > 859 then r = r - 1 end
if x == 860 then r = r + 860 elseif x > 860 then r = r - 1 end
if x == 861 then r = r + 861 elseif x > 861 then r = r - 1 end
if x == 862 then r = r + 862 elseif x > 862 then r = r - 1 end
if x == 863 then r = r + 863 elseif x > 863 then r = r - 1 end
if x == 864 then r = r + 864 elseif x > 864 then r = r - 1 end
if x == 865 then r = r + 865 elseif x > 865 then r = r - 1 end
if x == 866 then r = r + 866 elseif x > 866 then r = r - 1 end
if x == 867 then r = r + 867 elseif x > 867 then r = r - 1 end
if x == 868 then r = r + 868 elseif x > 868 then r = r - 1 end
if x == 869 then r = r + 869 elseif x > 869 then r = r - 1 end
if x == 870 then r = r + 870 elseif x > 870 then r = r - 1 end
if x == 871 then r = r + 871 elseif x > 871 then r = r - 1 end
if x == 872 then r = r + 872 elseif x > 872 then r = r - 1 end
if x == 873 then r = r + 873 elseif x > 873 then r = r - 1 end
if x == 874 then r = r + 874 elseif x > 874 then r = r - 1 end
if x == 875 then r = r + 875 elseif x > 875 then r = r - 1 end
if x == 876 then r = r + 876 elseif x > 876 then r = r - 1 end
if x == 877 then r = r + 877 elseif x > 877 then r = r - 1 end
if x == 878 then r = r + 878 elseif x > 878 then r = r - 1 end
if x == 879 then r = r + 879 elseif x > 879 then r = r - 1 end
if x == 880 then r = r + 880 elseif x > 880 then r = r - 1 end
if x == 881 then r = r + 881 elseif x > 881 then r = r - 1 end
if x == 882 then r = r + 882 elseif x > 882 then r = r - 1 end
if x == 883 then r = r + 883 elseif x > 883 then r = r - 1 end
if x == 884 then r = r + 884 elseif x > 884 then r = r - 1 end
if x == 885 then r = r + 885 elseif x > 885 then r = r - 1 end
if x == 886 then r = r + 886 elseif x > 886 then r = r - 1 end
if x == 887 then r = r + 887 elseif x > 887 then r = r - 1 end
if x == 888 then r = r + 888 elseif x > 888 then r = r - 1 end
if x == 889 then r = r + 889 elseif x > 889 then r = r - 1 end
if x == 890 then r = r + 890 elseif x > 890 then r = r - 1 end
if x == 891 then r = r + 891 elseif x > 891 then r = r - 1 end
if x == 892 then r = r + 892 elseif x > 892 then r = r - 1 end
if x == 893 then r = r + 893 elseif x > 893 then r = r - 1 end
if x == 894 then r = r + 894 elseif x > 894 then r = r - 1 end
if x == 895 then r = r + 895 elseif x > 895 then r = r - 1 end
if x == 896 then r = r + 896 elseif x > 896 then r = r - 1 end
if x == 897 then r = r + 897 elseif x > 897 then r = r - 1 end
if x == 898 then r = r + 898 elseif x > 898 then r = r - 1 end
if x == 899 then r = r + 899 elseif x > 899 then r = r - 1 end
if x == 900 then r = r + 900 elseif x > 900 then r = r - 1 end
if x == 901 then r = r + 901 elseif x > 901 then r = r - 1 end
if x == 902 then r = r + 902 elseif x > 902 then r = r - 1 end
if x == 903 then r = r + 903 elseif x > 903 then r = r - 1 end
if x == 904 then r = r + 904 elseif x > 904 then r = r - 1 end
if x == 905 then r = r + 905 elseif x > 905 then r = r - 1 end
if x == 906 then r = r + 906 elseif x > 906 then r = r - 1 end
if x == 907 then r = r + 907 elseif x > 907 then r = r - 1 end
if x == 908 then r = r + 908 elseif x > 908 then r = r - 1 end
if x == 909 then r = r + 909 elseif x > 909 then r = r - 1 end
if x == 910 then r = r + 910 elseif x > 910 then r = r - 1 end
if x == 911 then r = r + 911 elseif x > 911 then r = r - 1 end
if x == 912 then r = r + 912 elseif x > 912 then r = r - 1 end
if x == 913 then r = r + 913 elseif x > 913 then r = r - 1 end
if x == 914 then r = r + 914 elseif x > 914 then r = r - 1 end
if x == 915 then r = r + 915 elseif x > 915 then r = r - 1 end
if x == 916 then r = r + 916 elseif x > 916 then r = r - 1 end
if x == 917 then r = r + 917 elseif x > 917 then r = r - 1 end
if x == 918 then r = r + 918 elseif x > 918 then r = r - 1 end
if x == 919 then r = r + 919 elseif x > 919 then r = r - 1 end
if x == 920 then r = r + 920 elseif x > 920 then r = r - 1 end
if x == 921 then r = r + 921 elseif x > 921 then r = r - 1 end
if x == 922 then r = r + 922 elseif x > 922 then r = r - 1 end
if x == 923 then r = r + 923 elseif x > 923 then r = r - 1 end
if x == 924 then r = r + 924 elseif x > 924 then r = r - 1 end
if x == 925 then r = r + 925 elseif x > 925 then r = r - 1 end
if x == 926 then r = r + 926 elseif x > 926 then r = r - 1 end
if x == 927 then r = r + 927 elseif x > 927 then r = r - 1 end
if x == 928 then r = r + 928 elseif x > 928 then r = r - 1 end
if x == 929 then r = r + 929 elseif x > 929 then r = r - 1 end
if x == 930 then r = r + 930 elseif x > 930 then r = r - 1 end
if x == 931 then r = r + 931 elseif x > 931 then r = r - 1 end
if x == 932 then r = r + 932 elseif x > 932 then r = r - 1 end
if x == 933 then r = r + 933 elseif x > 933 then r = r - 1 end
if x == 934 then r = r + 934 elseif x > 934 then r = r - 1 end
if x == 935 then r = r + 935 elseif x > 935 then r = r - 1 end
if x == 936 then r = r + 936 elseif x > 936 then r = r - 1 end
if x == 937 then r = r + 937 elseif x > 937 then r = r - 1 end
if x == 938 then r = r + 938 elseif x > 938 then r = r - 1 end
if x == 939 then r = r + 939 elseif x > 939 then r = r - 1 end
if x == 940 then r = r + 940 elseif x > 940 then r = r - 1 end
if x == 941 then r = r + 941 elseif x > 941 then r = r - 1 end
if x == 942 then r = r + 942 elseif x > 942 then r = r - 1 end
if x == 943 then r = r + 943 elseif x > 943 then r = r - 1 end
if x == 944 then r = r + 944 elseif x > 944 then r = r - 1 end
if x == 945 then r = r + 945 elseif x > 945 then r = r - 1 end
if x == 946 then r = r + 946 elseif x > 946 then r = r - 1 end
if x == 947 then r = r + 947 elseif x > 947 then r = r - 1 end
if x == 948 then r = r + 948 elseif x > 948 then r = r - 1 end
if x == 949 then r = r + 949 elseif x > 949 then r = r - 1 end
if x == 950 then r = r + 950 elseif x > 950 then r = r - 1 end
if x == 951 then r = r + 951 elseif x > 951 then r = r - 1 end
if x == 952 then r = r + 952 elseif x > 952 then r = r - 1 end
if x == 953 then r = r + 953 elseif x > 953 then r = r - 1 end
if x == 954 then r = r + 954 elseif x > 954 then r = r - 1 end
if x == 955 then r = r + 955 elseif x > 955 then r = r - 1 end
if x == 956 then r = r + 956 elseif x > 956 then r = r - 1 end
if x == 957 then r = r + 957 elseif x > 957 then r = r - 1 end
if x == 958 then r = r + 958 elseif x > 958 then r = r - 1 end
if x == 959 then r = r + 959 elseif x > 959 then r = r - 1 end
if x == 960 then r = r + 960 elseif x > 960 then r = r - 1 end
if x == 961 then r = r + 961 elseif x > 961 then r = r - 1 end
if x == 962 then r = r + 962 elseif x > 962 then r = r - 1 end
if x == 963 then r = r + 963 elseif x > 963 then r = r - 1 end
if x == 964 then r = r + 964 elseif x > 964 then r = r - 1 end
if x == 965 then r = r + 965 elseif x > 965 then r = r - 1 end
if x == 966 then r = r + 966 elseif x > 966 then r = r - 1 end
if x == 967 then r = r + 967 elseif x > 967 then r = r - 1 end
if x == 968 then r = r + 968 elseif x > 968 then r = r - 1 end
if x == 969 then r = r + 969 elseif x > 969 then r = r - 1 end
if x == 970 then r = r + 970 elseif x > 970 then r = r - 1 end
if x == 971 then r = r + 971 elseif x > 971 then r = r - 1 end
if x == 972 then r = r + 972 elseif x > 972 then r = r - 1 end
if x == 973 then r = r + 973 elseif x > 973 then r = r - 1 end
if x == 974 then r = r + 974 elseif x > 974 then r = r - 1 end
if x == 975 then r = r + 975 elseif x > 975 then r = r - 1 end
if x == 976 then r = r + 976 elseif x > 976 then r = r - 1 end
if x == 977 then r = r + 977 elseif x > 977 then r = r - 1 end
if x == 978 then r = r + 978 elseif x > 978 then r = r - 1 end
if x == 979 then r = r + 979 elseif x > 979 then r = r - 1 end
if x == 980 then r = r + 980 elseif x > 980 then r = r - 1 end
if x == 981 then r = r + 981 elseif x > 981 then r = r - 1 end
if x == 982 then r = r + 982 elseif x > 982 then r = r - 1 end
if x == 983 then r = r + 983 elseif x > 983 then r = r - 1 end
if x == 984 then r = r + 984 elseif x > 984 then r = r - 1 end
if x == 985 then r = r + 985 elseif x > 985 then r = r - 1 end
if x == 986 then r = r + 986 elseif x > 986 then r = r - 1 end
if x == 987 then r = r + 987 elseif x > 987 then r = r - 1 end
if x == 988 then r = r + 988 elseif x > 988 then r = r - 1 end
if x == 989 then r = r + 989 elseif x > 989 then r = r - 1 end
if x == 990 then r = r + 990 elseif x > 990 then r = r - 1 end
if x == 991 then r = r + 991 elseif x > 991 then r = r - 1 end
if x == 992 then r = r + 992 elseif x > 992 then r = r - 1 end
if x == 993 then r = r + 993 elseif x > 993 then r = r - 1 end
if x == 994 then r = r + 994 elseif x > 994 then r = r - 1 end
if x == 995 then r = r + 995 elseif x > 995 then r = r - 1 end
if x == 996 then r = r + 996 elseif x > 996 then r = r - 1 end
if x == 997 then r = r + 997 elseif x > 997 then r = r - 1 end
if x == 998 then r = r + 998 elseif x > 998 then r = r - 1 end
if x == 999 then r = r + 999 elseif x > 999 then r = r - 1 end
return r
end
print(f(3, true), f(77, false), f(-1, nil))

--== CB_R5C_NEW7_quadratic_lp_repcont_1000
-- NEW7 = CB (see the first entry), second quadratic: N sequential `repeat ... if j == 2 then continue end ... until`
-- loops that update one accumulator. defuse is quadratic as above, and so is `structure`: Structurer:untilStart (k15
-- L7669), okT (L7743) and isExit (L7840, L7850) each iterate ALL p.blocks once per loop (3.2M iterations at N=800, x4.0
-- per doubling; work/prof_count.py), plus Printer flush (L9392) rescanning the output tail (x4.5). k15 O2g0 N=1000
-- total 2.34 s (defuse 1.48, structure 0.68), N=2000 12.26 s (defuse 6.91, structure 4.74). This entry: N=1000.
local s = 0
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 2 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 3 end
do local j = 0 repeat j = j + 1 if j == 2 then continue end s = s - 1 until j >= 1 end
print(s)

--== CF_SA2_loop_bound_self_assign
-- #236: fails on v16j too.
-- #207 probe: `n = n` keeps the loop bound a run-time value, so Luau -O2 neither unrolls the loop nor folds math.floor.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run()
    local n = 2
    n = n
    for i = 1, n do
        print(i, math.floor(i / 2))
    end
end
run()

--== CF_SA2_written_local_function
-- #236 and #237: fails on v16j too.
-- #207 probe: `f = f` marks f written, so Luau -O2 does not inline it and math.floor stays a run-time call.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function f(x)
    return math.floor(x / 2)
end
f = f
print(f(1), f(3))

--== CF_SA2_constant_local
-- #236: fails on v16j too.
-- #207 probe: `c = c` keeps c a run-time value; unwritten, Luau -O2 folds math.floor(c / 2).
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run()
    local c = 3
    c = c
    print(math.floor(c / 2))
end
run()

--== CF_BV_175_folding_env2_1004179
-- #236: fails on v16j too.
-- Issue #175: residual of #9/#31 after #133. O2 drops the redundant `c = c`
-- self-assignment, leaving `math.floor(c / 2)` as a FASTCALL whose argument is
-- arithmetic over an unwritten constant local. Printer:runtimeBuiltin must
-- group `(math.floor)` so recompiling at O2 does not fold it.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end, max = function(...) return "max?" .. tostring((...)) end}, {__index = base.math})
local function f(x)
end
local function u()
    return -8
end
local K = -9
local function make(x)
    return function()
        local c = -4
        c = c
        local function getc()
            return c
        end
        print(bit32.band(K, 7), math.sqrt(u() * u()), math.floor(c / 2), string.byte("A"), string.byte("A"), math.max(2 ^ 2 - 7, 1))
        for i = -2, 2 do
        end
    end
end
local g2 = make(2)()

--== CF_BV_175_nested_unary_and_later_write
-- #236: fails on v16j too.
-- Issue #175 guard: an arithmetic argument referencing a local written later
-- must not force grouping, while an unwritten numeric expression with unary
-- minus must keep the runtime lookup.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run(x)
    local c = -6
    c = c
    local d = 4
    print(math.floor(-c / 2), math.floor(d / 2))
    d = x
    return d
end
print(run(10))

--== CF_BV_176_loop_bound_self_assign
-- #236: fails on v16j too.
-- PR #176 NIT F2: an unrolled numeric for-loop variable (v.fixfLoop, no
-- fixfTree) inside arithmetic (math.floor(i / 2)) was left ungrouped when the
-- loop bound survived folding because of a redundant self-assignment.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end, abs = function(...) return "abs?" .. tostring((...)) end}, {__index = base.math})
local function run()
	local n = 2
	n = n
	for i = 1, n do
		print(i, math.abs(i), math.floor(i / 2))
	end
end
run()

--== CF_SA3_paren_self_assign
-- #236: fails on v16j too.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run()
    local c = 5
    c = (c)
    print(math.floor(c / 2))
end
run()

--== CF_SA3_typed_self_assign
-- #236: fails on v16j too.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run()
    local c = 5
    c = c :: number
    print(math.floor(c / 2))
end
run()

--== CF_SA3_conditional_self_assign
-- #236: fails on v16j too.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run(flag)
    local c = 5
    if flag then
        c = c
    end
    print(math.floor(c / 2))
end
run(false)
run(true)

--== CF_SA3_multi_self_assign
-- #236: fails on v16j too.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function run()
    local c, d = 5, 7
    c, d = c, d
    print(math.floor(c / 2), math.floor(d / 2))
end
run()

--== CF_SA4_dead_branch_write_inlining
-- #237: fails on v16j too.
-- A write under a constant-false condition leaves no bytecode at O1/O2 but keeps `half` written, so Luau -O2 does not inline it.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local DEBUG = false
local function half(x)
    return math.floor(x / 2)
end
if DEBUG then
    half = print
end
print(half(1), half(3))

--== CF_SA4_dead_branch_write_frame_depth
-- #237: fails on v16j too.
local DEBUG = false
local function depth()
    local d = 0
    while debug.info(d + 1, "f") do
        d += 1
    end
    return d
end
local function probe(x)
    return x + depth()
end
if DEBUG then
    probe = print
end
print(probe(1))

--== CF_SA4_if_false_write_inlining
-- #237: fails on v16j too.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function half(x)
    return math.floor(x / 2)
end
if false then
    half = nil
end
print(half(5))

--== CF_SA4_unwritten_inlining_control
-- #237: passing control for the inlining cases (which fail on v16j too).
-- Control: unwritten helper; O2 inlines it in the source too, so folding is expected at O2.
local base = _G[string.reverse("vnefteg")](1)
base.math = setmetatable({floor = function(...) return "floor?" .. tostring((...)) end}, {__index = base.math})
local function half(x)
    return math.floor(x / 2)
end
print(half(1), half(3))

--== CG_R9G_MIXED_ENDPOINTS_PREEXISTING
-- fix_62127 (relaunch #7): bu_case's literal + overwrite (BU shape) and an O-dependent `setmetatable({}, MTN)` table
-- (original O0 order name,on,c; O1/O2 name,c,on) in one chunk. Forced O0gX -> O1/O2 fails on every build (pre-existing
-- mixed endpoints, see the header); the guard is that no BU candidate adds failures.
local LOG = {}
local function L(s) LOG[#LOG + 1] = s end
local function order(name, t)
	local r = {}
	for k, v in pairs(t) do r[#r + 1] = tostring(k) .. "=" .. (type(v) == "table" and "tbl" or tostring(v)) end
	print(name, #t, table.concat(r, ","))
end
local MTN = {__newindex = function(s, k, v) L("new." .. tostring(k)) rawset(s, k, v) end}
local function f0()
	local t = {pos = {}, z = 1, f = 2, x = false, b = 5, h = false, [1] = 1, off = "q"}
	t.f = 0
	order("t", t)
end
local function f2(flag)
	local m1 = setmetatable({}, MTN)
	m1.c = flag and "w" or "v"
	m1.on = "w"
	m1.name = 27
	order("m1", m1)
end
f0()
f2(true)
f2(false)
print(table.concat(LOG, " "))

--== CG_CGH_READ_BEFORE_STORES_SMT
local LOG = {}
local function L(s) LOG[#LOG + 1] = s end
local MTN = {__newindex = function(s, k, v) L("new." .. tostring(k)) rawset(s, k, v) end, __index = function(s, k) L("idx." .. tostring(k)) return nil end}
local function keys(t) local o = {} for k, v in pairs(t) do o[#o + 1] = tostring(k) .. "=" .. tostring(v) end return table.concat(o, ",") end
local function f(a, b)
	local m = setmetatable({}, MTN)
	L(tostring(m.zz))
	m.off = a
	m.kind = b
	m.d = 87
	m.h = a .. b
	m.z = 1
	return m
end
for _, x in {{"p", "q"}, {"r", "s"}} do
	local m = f(x[1], x[2])
	print(keys(m))
end
print(table.concat(LOG, " "))

--== CZ_CZ04_forg_break_continue_closures
-- generic for with continue / break before the long body and closures capturing the loop variables and a
-- per-iteration local written after the body (CLOSEUPVALS at the loop end)
local n = 0
function X() n += 1 end
local function f(t)
	local fs, acc = {}, 0
	for i, v in ipairs(t) do
		local w = v * 10
		fs[#fs + 1] = function() return i, v, w end
		if v == 2 then continue end
		if v > 3 then break end
		acc += v
		X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()
		w += 1
	end
	local s = {}
	for _, g in ipairs(fs) do
		local a, b, c = g()
		s[#s + 1] = a .. ":" .. b .. ":" .. c
	end
	return acc, table.concat(s, " ")
end
print(f({1, 2, 3, 4, 5}))
print(n)

--== CZ_CZ05_forg_inside_huge_if
-- a long generic for inside an `if`: the loop's trampolines are threaded, the if's stays (state machine)
local n = 0
function X() n += 1 end
local function f(c, t)
	local acc = 0
	if c then
		for _, v in ipairs(t) do
			acc += v
			X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()
		end
	end
	return acc
end
print(f(true, {4, 5}), f(false, {4}), n)

--== DC_FRI01_factory_closure_arity
-- PRE-EXISTING (CA class, owner fix_p): at O2 Luau inlines factory(); the returned closure is created in main and called through
-- the local f (a REAL call: f's initializer is a call, so Luau cannot inline it). Every build prints `local function fn1(arg1)`
-- + `fn1(...)`, which Luau inlines when the text is recompiled at O2: debug.info(1, "a") then reports main's arity.
-- Expected (original O2): `nested 1 false`; decompiled + recompiled O2: `nested 0 true` (same-config O2g0-g2, normal + roblox).
local function factory(x) return function(y)
    local n, v = debug.info(1, "a")
    print("nested", n, v)
    return x + y
end end
local f = factory(tonumber("3"))
print(f(tonumber("4")))

--== DC_FRI02_factory_closure_depth
-- PRE-EXISTING (CA class): FRI01 observed through the stack depth instead of the arity (one frame fewer after re-inlining)
local function depth(...)
	local d = 0
	while debug.info(d + 1, "f") do
		d += 1
	end
	return d
end
local function factory(x)
	return function(y)
		print("depth", depth())
		return x * y
	end
end
local f = factory(tonumber("3"))
print(f(tonumber("4")))

--== DM_DFV_OPEN_or_and_local
-- OPEN (not fixed by DF d1): value context. `(x == 1 or c) and y ~= 3` assigned to a local prints as
-- `local v = if arg1 == 1 then arg2 ~= 3 else arg3 and arg2 ~= 3`: tryValueRegion's walkFrom lifts the shared `y ~= 3`
-- block once per path, so the region tree has two copies and nothing to reduce; a source if-expression
-- `if A then Y else B and Y` (two Y blocks) is indistinguishable without block provenance.
--@ absent: then
local M = setmetatable({}, nil)
function M.f(x, y, c)
	local v = (x == 1 or c) and y ~= 3
	return v
end
print(M.f(1, 2, nil), M.f(2, 2, 1), M.f(2, 3, 1), M.f(1, 3, nil), M.f(2, 2, nil))

--== DM_DFV_OPEN_or_and_return_locals
--@ absent: then
local M = setmetatable({}, nil)
function M.f(a, b, y)
	return (a or b) and y
end
print(M.f(1, nil, 3), M.f(nil, 1, false), M.f(nil, nil, 3), M.f(false, nil, 3))

--== DM_DFV_OPEN_or3_and_call_arg
--@ absent: then
local M = setmetatable({}, nil)
function M.g(...)
	return select("#", ...), ...
end
function M.f(a, b, c, y)
	return M.g((a or b or c) and y)
end
print(M.f(1, nil, nil, 3), M.f(nil, nil, 1, 4), M.f(nil, nil, nil, 5))

--== DN_DNR_chain_D4_W1
-- Independent chain depth 4, leaf body length 1.
local function step1(value)
	local function step2(value)
		local function step3(value)
			local function step4(value)
				value = (value + 1) % 100003
				return value
			end
			return step4(value + 3) * 1
		end
		return step3(value + 2) * 1
	end
	return step2(value + 1) * 1
end
print(step1(7), step1(11))

--== DN_DNR_chain_D8_W1
-- Independent chain depth 8, leaf body length 1.
local function step1(value)
	local function step2(value)
		local function step3(value)
			local function step4(value)
				local function step5(value)
					local function step6(value)
						local function step7(value)
							local function step8(value)
								value = (value + 1) % 100003
								return value
							end
							return step8(value + 7) * 1
						end
						return step7(value + 6) * 1
					end
					return step6(value + 5) * 1
				end
				return step5(value + 4) * 1
			end
			return step4(value + 3) * 1
		end
		return step3(value + 2) * 1
	end
	return step2(value + 1) * 1
end
print(step1(7), step1(11))

--== DN_DNR_chain_D12_W1
-- Independent chain depth 12, leaf body length 1.
local function step1(value)
	local function step2(value)
		local function step3(value)
			local function step4(value)
				local function step5(value)
					local function step6(value)
						local function step7(value)
							local function step8(value)
								local function step9(value)
									local function step10(value)
										local function step11(value)
											local function step12(value)
												value = (value + 1) % 100003
												return value
											end
											return step12(value + 11) * 1
										end
										return step11(value + 10) * 1
									end
									return step10(value + 9) * 1
								end
								return step9(value + 8) * 1
							end
							return step8(value + 7) * 1
						end
						return step7(value + 6) * 1
					end
					return step6(value + 5) * 1
				end
				return step5(value + 4) * 1
			end
			return step4(value + 3) * 1
		end
		return step3(value + 2) * 1
	end
	return step2(value + 1) * 1
end
print(step1(7), step1(11))

--== DN_DNR_chain_D16_W1
-- Independent chain depth 16, leaf body length 1.
local function step1(value)
	local function step2(value)
		local function step3(value)
			local function step4(value)
				local function step5(value)
					local function step6(value)
						local function step7(value)
							local function step8(value)
								local function step9(value)
									local function step10(value)
										local function step11(value)
											local function step12(value)
												local function step13(value)
													local function step14(value)
														local function step15(value)
															local function step16(value)
																value = (value + 1) % 100003
																return value
															end
															return step16(value + 15) * 1
														end
														return step15(value + 14) * 1
													end
													return step14(value + 13) * 1
												end
												return step13(value + 12) * 1
											end
											return step12(value + 11) * 1
										end
										return step11(value + 10) * 1
									end
									return step10(value + 9) * 1
								end
								return step9(value + 8) * 1
							end
							return step8(value + 7) * 1
						end
						return step7(value + 6) * 1
					end
					return step6(value + 5) * 1
				end
				return step5(value + 4) * 1
			end
			return step4(value + 3) * 1
		end
		return step3(value + 2) * 1
	end
	return step2(value + 1) * 1
end
print(step1(7), step1(11))

--== DN_DNR_chain_D20_W1
-- Independent chain depth 20, leaf body length 1.
local function step1(value)
	local function step2(value)
		local function step3(value)
			local function step4(value)
				local function step5(value)
					local function step6(value)
						local function step7(value)
							local function step8(value)
								local function step9(value)
									local function step10(value)
										local function step11(value)
											local function step12(value)
												local function step13(value)
													local function step14(value)
														local function step15(value)
															local function step16(value)
																local function step17(value)
																	local function step18(value)
																		local function step19(value)
																			local function step20(value)
																				value = (value + 1) % 100003
																				return value
																			end
																			return step20(value + 19) * 1
																		end
																		return step19(value + 18) * 1
																	end
																	return step18(value + 17) * 1
																end
																return step17(value + 16) * 1
															end
															return step16(value + 15) * 1
														end
														return step15(value + 14) * 1
													end
													return step14(value + 13) * 1
												end
												return step13(value + 12) * 1
											end
											return step12(value + 11) * 1
										end
										return step11(value + 10) * 1
									end
									return step10(value + 9) * 1
								end
								return step9(value + 8) * 1
							end
							return step8(value + 7) * 1
						end
						return step7(value + 6) * 1
					end
					return step6(value + 5) * 1
				end
				return step5(value + 4) * 1
			end
			return step4(value + 3) * 1
		end
		return step3(value + 2) * 1
	end
	return step2(value + 1) * 1
end
print(step1(7), step1(11))

--== SF_R3B_701034_staged_nan_compare
-- #257: v17-only (v16j passes); fails at normal/roblox O2g2.
local LOG = {}
local function fmt(v)
	local t = type(v)
	if t == "number" then
		return string.format("%.17g", v)
	elseif t == "boolean" or t == "nil" then
		return tostring(v)
	end
end
local function log(...)
	local n = select("#", ...)
	local p = {}
	for i = 1, n do
		p[i] = fmt((select(i, ...)))
	end
	LOG[#LOG + 1] = table.concat(p, " ")
end
function GT(x)
	return x
end
local function R(ok, ...)
end
local D = {3, -2, 0.5, 7, 0, 10, -7, 2, 1, 4}
local SD = {"abc", "Hello", "", "x y", "a\0b", "end"}
local function K(k)
end
local function V(n)
	return setmetatable({n = n, id = VID}, MT)
end
local g1 = D[1]
local g2 = D[8]
local go4 = V(D[10])
local function h6(h6_a)
	return GT(h6_a) - h6_a
end
local h7 = function(h7_a)
	return h7_a == h7_a
end
local function h14(h14_a, h14_b)
end
local function h15(h15_a, h15_b, h15_c)
end
local function main1(a, b, c, s)
	for i19 = 1, 3 do
		a = a % 1000
	end
	if h15(v18, g2, a, K(2)) ~= b then
	end
	local v33 = h6(0.5) * g2
	if h7(b) or h7(2) then
		if math.round(g1 / 3) >= v33 then
			log("else", (select(2, 255, 1024) + go4.n))
		end
		local v34 = h14(g2, -1)
		local nan35 = math.huge - math.huge
		if nan35 >= a then log("ge") else log("notge") end
		log(nan35 == nan35, nan35 ~= nan35, not (nan35 <= a), a > nan35, math.max(nan35, 1), math.min(1, nan35))
	elseif h13(g1, 1) then
		local cf39 = function(p40)
			log((v17 - (((if p40 <= g2 then a else 7) - h15(v17, 0.5, a)) + v33)), p40, not h13((b // -2), p40))
		end
		log(cf39((rawequal(h8(3, g1, g2, "extra"), h10(2, c, v33)) and (g1 ~= g2 and h15(a, v33, v18) or h6(-1)) or ((100 - v18) * h14(b, 7)))), cf39(GT(h9((v17 / 0.5), 2))))
	end
end
log("main1", R(pcall(main1, D[2], D[1], D[10], SD[2])))
print(table.concat(LOG, "\n"))

--== SF_R3B_701468_staged_unassigned_local
-- #257: v17-only (v16j passes); fails at normal/roblox O2g2.
local LOG = {}
local function esc(s)
	local o = {}
	for i = 1, #s do
		local b = string.byte(s, i)
		o[i] = if b >= 32 and b < 127 and b ~= 92 then string.char(b) else "\\" .. b
	end
	return table.concat(o)
end
local function fmt(v)
	local t = type(v)
	if t == "number" then
		return string.format("%.17g", v)
	elseif t == "string" then
		return "'" .. esc(v) .. "'"
	elseif t == "boolean" or t == "nil" then
		return tostring(v)
	end
end
local function log(...)
	local n = select("#", ...)
	local p = {}
	for i = 1, n do
		p[i] = fmt((select(i, ...)))
	end
	LOG[#LOG + 1] = table.concat(p, " ")
end
function GT(x)
	log("GT", x)
end
local function E(e)
	return (string.gsub(tostring(e), "^[^\n]-:%d+: ", ""))
end
local function R(ok, ...)
	return ok, E((...))
end
local D = {3, -2, 0.5, 7, 0, 10, -7, 2, 1, 4}
local SD = {"abc", "Hello", "", "x y", "a\0b", "end"}
local BASE = D[2] + D[4]
local g1 = D[6]
local g3 = D[6]
local g4 = D[4]
local function h9(h9_a, h9_b)
	return #(tostring(h9_a) .. "x") + h9_b
end
local function h10(h10_a, h10_b, h10_c)
	return h10_a * 2 + BASE
end
local function h11(h11_a, h11_b, h11_c)
end
local function h13(h13_a)
	return h13_a == h13_a
end
local function h15(h15_a, h15_b)
	return #(tostring(h15_a) .. "x") + h15_b
end
local function h16(h16_a, h16_b)
	if 0.5 >= h9(h16_a, h16_a) then
	end
	return h15((if h16_b < h16_b then 1e-3 else h16_a), 0.5)
end
local v17 = h16(2, g3)
local v23 = (-0 + g4)
local function main1(a, b, c, s)
	if h13(3) then
		log(`%{h11(v23, bit32.band(math.floor(math.min(-0, b, 3)) % 256, 0x0f), h10(h16(v23, v17), 3.14159, math.sign(v17)))}--{(h10((if c ~= g1 then a else g3), 0, h16(v17, v17)) - GT(g1))}é{h13(b)}`)
	elseif (if h13(2) then v23 else h24(c, g1)) <= (a * (go6.n * math.sign(1_000))) then
		log(v17, s, ((h13(g1) and (rawequal(g4, g2) and h15(v23, g3) or (a + g1)) or h10(0, g4, g3)) * h9(g4, 2)))
	end
	local v30 = g3
end
log("main1", R(pcall(main1, D[7], D[9], D[9], SD[5])))
print(table.concat(LOG, "\n"))

--== DS_if_50
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	end
	return acc
end
print(f(true), f(false))

--== DS_if_300
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	end
	return acc
end
print(f(true), f(false))

--== DS_ifelse_50
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	else
		acc = -1
	end
	return acc
end
print(f(true), f(false))

--== DS_ifelse_300
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	else
		acc = -1
	end
	return acc
end
print(f(true), f(false))

--== DS_while_50
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc, i = 0, 0
	while i < n do
		i += 1
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	end
	return acc
end
print(f(0), f(2))

--== DS_while_300
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc, i = 0, 0
	while i < n do
		i += 1
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	end
	return acc
end
print(f(0), f(2))

--== DS_forn_50
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc = 0
	for i = 1, n do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	end
	return acc
end
print(f(0), f(2))

--== DS_forn_300
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc = 0
	for i = 1, n do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	end
	return acc
end
print(f(0), f(2))

--== DS_forg_50
local T = {a = 1, b = 2, c = 3}
local function f(t)
	local acc = 0
	for _, v in ipairs(t) do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	end
	return acc
end
print(f({}), f({1, 2}))

--== DS_forg_300
local T = {a = 1, b = 2, c = 3}
local function f(t)
	local acc = 0
	for _, v in ipairs(t) do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	end
	return acc
end
print(f({}), f({1, 2}))

--== DS_repeat_50
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc, i = 0, 0
	repeat
		i += 1
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	until i >= n
	return acc
end
print(f(0), f(2))

--== DS_repeat_300
local T = {a = 1, b = 2, c = 3}
local function f(n)
	local acc, i = 0, 0
	repeat
		i += 1
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	until i >= n
	return acc
end
print(f(0), f(2))

--== DS_plain_50
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
	end
	return acc
end
print(f(true), f(false))

--== DS_plain_300
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
	end
	return acc
end
print(f(true), f(false))

--== DS_DSBIG_if_1000
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
	end
	return acc
end
print(f(true), f(false))

--== DS_DSBIG_ifelse_1000
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	if c then
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
	else
		acc = -1
	end
	return acc
end
print(f(true), f(false))

--== DS_DSBIG_plain_1000
local T = {a = 1, b = 2, c = 3}
local function f(c)
	local acc = 0
	do
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc * 1.0000001 - T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc * 1.0000001 - T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc * 1.0000001 - T.b
		acc = acc + T.c
		acc = acc + T.a
		acc = acc + T.b
		acc = acc + T.c
		acc = acc + T.a
	end
	return acc
end
print(f(true), f(false))

--== DV_ANDVAL_3
g0 = 0
g1 = 1
g2 = 2
local x = g0 and g1 and g2
print(x)

--== DV_ORVAL_3
local t = {}
local x = t[0] or t[1] or t[2] or 'none'
print(x)

--== DV_ANDOR_3
g0 = 0
g1 = 1
g2 = 2
local y = (g0 and g1) or (g1 and g2) or (g2 and g0)
print(y)

--== DV_ANDIF_3
g0 = 0
g1 = 1
g2 = 2
if g0 and g1 and g2 then print(1) else print(2) end

--== DV_ELSEIF_3
local x, y = tonumber('5'), 0
if x == 0 then y = -1
elseif x == 1 then y = 3
elseif x == 2 then y = 6
end
print(y)

--== DV_ELSEIF_CALL_3
local x = tonumber('7')
if x == 0 then print(0)
elseif x == 1 then print(1)
elseif x == 2 then print(2)
else print('other') end

--== DV_ELSEIF_VAL_3
local x, y = tonumber('3'), nil
if x == 0 then y = 0
elseif x == 1 then y = x and 1 or -1
elseif x == 2 then y = x and 2 or -2
end
print(y)

--== DV_IFEXPR_3
local x = tonumber('2')
local y = if x == 0 then 0 else if x == 1 then 7 else if x == 2 then 14 else -1
print(y)

--== DV_NESTED_3
g0 = 0
g1 = 1
g2 = 2
local function f(a, b)
	if a and b then
		return g0 and g1 and g2
	end
	return a or b
end
print(f(1, 2), f(nil, 3))

--== DV_ANDVAL_12
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
local x = g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11
print(x)

--== DV_ORVAL_12
local t = {}
local x = t[0] or t[1] or t[2] or t[3] or t[4] or t[5] or t[6] or t[7] or t[8] or t[9] or t[10] or t[11] or 'none'
print(x)

--== DV_ANDOR_12
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
local y = (g0 and g1) or (g1 and g2) or (g2 and g3) or (g3 and g4) or (g4 and g5) or (g5 and g6) or (g6 and g7) or (g7 and g8) or (g8 and g9) or (g9 and g10) or (g10 and g11) or (g11 and g0)
print(y)

--== DV_ANDIF_12
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
if g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11 then print(1) else print(2) end

--== DV_ELSEIF_12
local x, y = tonumber('5'), 0
if x == 0 then y = -1
elseif x == 1 then y = 3
elseif x == 2 then y = 6
elseif x == 3 then y = 9
elseif x == 4 then y = 12
elseif x == 5 then y = 15
elseif x == 6 then y = 18
elseif x == 7 then y = 21
elseif x == 8 then y = 24
elseif x == 9 then y = 27
elseif x == 10 then y = 30
elseif x == 11 then y = 33
end
print(y)

--== DV_ELSEIF_CALL_12
local x = tonumber('7')
if x == 0 then print(0)
elseif x == 1 then print(1)
elseif x == 2 then print(2)
elseif x == 3 then print(3)
elseif x == 4 then print(4)
elseif x == 5 then print(5)
elseif x == 6 then print(6)
elseif x == 7 then print(7)
elseif x == 8 then print(8)
elseif x == 9 then print(9)
elseif x == 10 then print(10)
elseif x == 11 then print(11)
else print('other') end

--== DV_ELSEIF_VAL_12
local x, y = tonumber('3'), nil
if x == 0 then y = 0
elseif x == 1 then y = x and 1 or -1
elseif x == 2 then y = x and 2 or -2
elseif x == 3 then y = x and 3 or -3
elseif x == 4 then y = x and 4 or -4
elseif x == 5 then y = x and 5 or -5
elseif x == 6 then y = x and 6 or -6
elseif x == 7 then y = x and 7 or -7
elseif x == 8 then y = x and 8 or -8
elseif x == 9 then y = x and 9 or -9
elseif x == 10 then y = x and 10 or -10
elseif x == 11 then y = x and 11 or -11
end
print(y)

--== DV_IFEXPR_12
local x = tonumber('2')
local y = if x == 0 then 0 else if x == 1 then 7 else if x == 2 then 14 else if x == 3 then 21 else if x == 4 then 28 else if x == 5 then 35 else if x == 6 then 42 else if x == 7 then 49 else if x == 8 then 56 else if x == 9 then 63 else if x == 10 then 70 else if x == 11 then 77 else -1
print(y)

--== DV_NESTED_12
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
local function f(a, b)
	if a and b then
		return g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11
	end
	return a or b
end
print(f(1, 2), f(nil, 3))

--== DV_ANDVAL_40
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
g12 = 2
g13 = 3
g14 = 4
g15 = 0
g16 = 1
g17 = 2
g18 = 3
g19 = 4
g20 = 0
g21 = 1
g22 = 2
g23 = 3
g24 = 4
g25 = 0
g26 = 1
g27 = 2
g28 = 3
g29 = 4
g30 = 0
g31 = 1
g32 = 2
g33 = 3
g34 = 4
g35 = 0
g36 = 1
g37 = 2
g38 = 3
g39 = 4
local x = g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11 and g12 and g13 and g14 and g15 and g16 and g17 and g18 and g19 and g20 and g21 and g22 and g23 and g24 and g25 and g26 and g27 and g28 and g29 and g30 and g31 and g32 and g33 and g34 and g35 and g36 and g37 and g38 and g39
print(x)

--== DV_ORVAL_40
local t = {}
local x = t[0] or t[1] or t[2] or t[3] or t[4] or t[5] or t[6] or t[7] or t[8] or t[9] or t[10] or t[11] or t[12] or t[13] or t[14] or t[15] or t[16] or t[17] or t[18] or t[19] or t[20] or t[21] or t[22] or t[23] or t[24] or t[25] or t[26] or t[27] or t[28] or t[29] or t[30] or t[31] or t[32] or t[33] or t[34] or t[35] or t[36] or t[37] or t[38] or t[39] or 'none'
print(x)

--== DV_ANDOR_40
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
g12 = 2
g13 = 3
g14 = 4
g15 = 0
g16 = 1
g17 = 2
g18 = 3
g19 = 4
g20 = 0
g21 = 1
g22 = 2
g23 = 3
g24 = 4
g25 = 0
g26 = 1
g27 = 2
g28 = 3
g29 = 4
g30 = 0
g31 = 1
g32 = 2
g33 = 3
g34 = 4
g35 = 0
g36 = 1
g37 = 2
g38 = 3
g39 = 4
local y = (g0 and g1) or (g1 and g2) or (g2 and g3) or (g3 and g4) or (g4 and g5) or (g5 and g6) or (g6 and g7) or (g7 and g8) or (g8 and g9) or (g9 and g10) or (g10 and g11) or (g11 and g12) or (g12 and g13) or (g13 and g14) or (g14 and g15) or (g15 and g16) or (g16 and g17) or (g17 and g18) or (g18 and g19) or (g19 and g20) or (g20 and g21) or (g21 and g22) or (g22 and g23) or (g23 and g24) or (g24 and g25) or (g25 and g26) or (g26 and g27) or (g27 and g28) or (g28 and g29) or (g29 and g30) or (g30 and g31) or (g31 and g32) or (g32 and g33) or (g33 and g34) or (g34 and g35) or (g35 and g36) or (g36 and g37) or (g37 and g38) or (g38 and g39) or (g39 and g0)
print(y)

--== DV_ANDIF_40
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
g12 = 2
g13 = 3
g14 = 4
g15 = 0
g16 = 1
g17 = 2
g18 = 3
g19 = 4
g20 = 0
g21 = 1
g22 = 2
g23 = 3
g24 = 4
g25 = 0
g26 = 1
g27 = 2
g28 = 3
g29 = 4
g30 = 0
g31 = 1
g32 = 2
g33 = 3
g34 = 4
g35 = 0
g36 = 1
g37 = 2
g38 = 3
g39 = 4
if g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11 and g12 and g13 and g14 and g15 and g16 and g17 and g18 and g19 and g20 and g21 and g22 and g23 and g24 and g25 and g26 and g27 and g28 and g29 and g30 and g31 and g32 and g33 and g34 and g35 and g36 and g37 and g38 and g39 then print(1) else print(2) end

--== DV_ELSEIF_40
local x, y = tonumber('5'), 0
if x == 0 then y = -1
elseif x == 1 then y = 3
elseif x == 2 then y = 6
elseif x == 3 then y = 9
elseif x == 4 then y = 12
elseif x == 5 then y = 15
elseif x == 6 then y = 18
elseif x == 7 then y = 21
elseif x == 8 then y = 24
elseif x == 9 then y = 27
elseif x == 10 then y = 30
elseif x == 11 then y = 33
elseif x == 12 then y = 36
elseif x == 13 then y = 39
elseif x == 14 then y = 42
elseif x == 15 then y = 45
elseif x == 16 then y = 48
elseif x == 17 then y = 51
elseif x == 18 then y = 54
elseif x == 19 then y = 57
elseif x == 20 then y = 60
elseif x == 21 then y = 63
elseif x == 22 then y = 66
elseif x == 23 then y = 69
elseif x == 24 then y = 72
elseif x == 25 then y = 75
elseif x == 26 then y = 78
elseif x == 27 then y = 81
elseif x == 28 then y = 84
elseif x == 29 then y = 87
elseif x == 30 then y = 90
elseif x == 31 then y = 93
elseif x == 32 then y = 96
elseif x == 33 then y = 99
elseif x == 34 then y = 102
elseif x == 35 then y = 105
elseif x == 36 then y = 108
elseif x == 37 then y = 111
elseif x == 38 then y = 114
elseif x == 39 then y = 117
end
print(y)

--== DV_ELSEIF_CALL_40
local x = tonumber('7')
if x == 0 then print(0)
elseif x == 1 then print(1)
elseif x == 2 then print(2)
elseif x == 3 then print(3)
elseif x == 4 then print(4)
elseif x == 5 then print(5)
elseif x == 6 then print(6)
elseif x == 7 then print(7)
elseif x == 8 then print(8)
elseif x == 9 then print(9)
elseif x == 10 then print(10)
elseif x == 11 then print(11)
elseif x == 12 then print(12)
elseif x == 13 then print(13)
elseif x == 14 then print(14)
elseif x == 15 then print(15)
elseif x == 16 then print(16)
elseif x == 17 then print(17)
elseif x == 18 then print(18)
elseif x == 19 then print(19)
elseif x == 20 then print(20)
elseif x == 21 then print(21)
elseif x == 22 then print(22)
elseif x == 23 then print(23)
elseif x == 24 then print(24)
elseif x == 25 then print(25)
elseif x == 26 then print(26)
elseif x == 27 then print(27)
elseif x == 28 then print(28)
elseif x == 29 then print(29)
elseif x == 30 then print(30)
elseif x == 31 then print(31)
elseif x == 32 then print(32)
elseif x == 33 then print(33)
elseif x == 34 then print(34)
elseif x == 35 then print(35)
elseif x == 36 then print(36)
elseif x == 37 then print(37)
elseif x == 38 then print(38)
elseif x == 39 then print(39)
else print('other') end

--== DV_ELSEIF_VAL_40
local x, y = tonumber('3'), nil
if x == 0 then y = 0
elseif x == 1 then y = x and 1 or -1
elseif x == 2 then y = x and 2 or -2
elseif x == 3 then y = x and 3 or -3
elseif x == 4 then y = x and 4 or -4
elseif x == 5 then y = x and 5 or -5
elseif x == 6 then y = x and 6 or -6
elseif x == 7 then y = x and 7 or -7
elseif x == 8 then y = x and 8 or -8
elseif x == 9 then y = x and 9 or -9
elseif x == 10 then y = x and 10 or -10
elseif x == 11 then y = x and 11 or -11
elseif x == 12 then y = x and 12 or -12
elseif x == 13 then y = x and 13 or -13
elseif x == 14 then y = x and 14 or -14
elseif x == 15 then y = x and 15 or -15
elseif x == 16 then y = x and 16 or -16
elseif x == 17 then y = x and 17 or -17
elseif x == 18 then y = x and 18 or -18
elseif x == 19 then y = x and 19 or -19
elseif x == 20 then y = x and 20 or -20
elseif x == 21 then y = x and 21 or -21
elseif x == 22 then y = x and 22 or -22
elseif x == 23 then y = x and 23 or -23
elseif x == 24 then y = x and 24 or -24
elseif x == 25 then y = x and 25 or -25
elseif x == 26 then y = x and 26 or -26
elseif x == 27 then y = x and 27 or -27
elseif x == 28 then y = x and 28 or -28
elseif x == 29 then y = x and 29 or -29
elseif x == 30 then y = x and 30 or -30
elseif x == 31 then y = x and 31 or -31
elseif x == 32 then y = x and 32 or -32
elseif x == 33 then y = x and 33 or -33
elseif x == 34 then y = x and 34 or -34
elseif x == 35 then y = x and 35 or -35
elseif x == 36 then y = x and 36 or -36
elseif x == 37 then y = x and 37 or -37
elseif x == 38 then y = x and 38 or -38
elseif x == 39 then y = x and 39 or -39
end
print(y)

--== DV_IFEXPR_40
local x = tonumber('2')
local y = if x == 0 then 0 else if x == 1 then 7 else if x == 2 then 14 else if x == 3 then 21 else if x == 4 then 28 else if x == 5 then 35 else if x == 6 then 42 else if x == 7 then 49 else if x == 8 then 56 else if x == 9 then 63 else if x == 10 then 70 else if x == 11 then 77 else if x == 12 then 84 else if x == 13 then 91 else if x == 14 then 98 else if x == 15 then 105 else if x == 16 then 112 else if x == 17 then 119 else if x == 18 then 126 else if x == 19 then 133 else if x == 20 then 140 else if x == 21 then 147 else if x == 22 then 154 else if x == 23 then 161 else if x == 24 then 168 else if x == 25 then 175 else if x == 26 then 182 else if x == 27 then 189 else if x == 28 then 196 else if x == 29 then 203 else if x == 30 then 210 else if x == 31 then 217 else if x == 32 then 224 else if x == 33 then 231 else if x == 34 then 238 else if x == 35 then 245 else if x == 36 then 252 else if x == 37 then 259 else if x == 38 then 266 else if x == 39 then 273 else -1
print(y)

--== DV_NESTED_40
g0 = 0
g1 = 1
g2 = 2
g3 = 3
g4 = 4
g5 = 0
g6 = 1
g7 = 2
g8 = 3
g9 = 4
g10 = 0
g11 = 1
g12 = 2
g13 = 3
g14 = 4
g15 = 0
g16 = 1
g17 = 2
g18 = 3
g19 = 4
g20 = 0
g21 = 1
g22 = 2
g23 = 3
g24 = 4
g25 = 0
g26 = 1
g27 = 2
g28 = 3
g29 = 4
g30 = 0
g31 = 1
g32 = 2
g33 = 3
g34 = 4
g35 = 0
g36 = 1
g37 = 2
g38 = 3
g39 = 4
local function f(a, b)
	if a and b then
		return g0 and g1 and g2 and g3 and g4 and g5 and g6 and g7 and g8 and g9 and g10 and g11 and g12 and g13 and g14 and g15 and g16 and g17 and g18 and g19 and g20 and g21 and g22 and g23 and g24 and g25 and g26 and g27 and g28 and g29 and g30 and g31 and g32 and g33 and g34 and g35 and g36 and g37 and g38 and g39
	end
	return a or b
end
print(f(1, 2), f(nil, 3))

--== DX_R5B_NEW9_one_line_callee_left_inlined_by_BQ4_1_its_parameter_copies_stay_live_255_registers
-- gen_r5b NEW9 (letter pending). CHAIN REGRESSION from #44 deinline2 BQ4.1 a3400f05 (integ k24 4d284a2b and every later chain
-- build: delivered k44 502149c7, chain_d top k69 b27f6417, k69 + DP 71ca08ea); passes integ k23 75b3a3d8 (27/27) and the WIP
-- build under test ab49921a (27/27); stable v16j 9f81ae72, k12 4709b18e and b2e4b910 pass O2g2 (they fail g0/g1 here with
-- "Out of local registers ... exceeded limit 200" = the stable line's known 200-local scope line, not this finding).
-- Verify: `cd tests && PYTHONPATH=$PWD python harness_r3.py ../tasks/gen_r5b/work/chain-k69.luau ../tasks/gen_r5b/out/found.luau
-- normal forced roblox --filter R5B_NEW9`; matrix `sh tasks/gen_r5b/work/p146/run_p146_matrix.sh` -> logs/new9-matrix.txt.
-- Found by: fuzz_r5b.py family press3, seed 146 (job gen_r5b-pr3 part p3wip_0000 showed its pre-existing O0g2 failure; O2g2 fails
-- on k44 / k69 and passes on v16j / WIP); bisect over integ's builds (k16..k23 pass, k24..k69 fail; and k12 / b2e4b910 pass,
-- a3400f05 fails); reduced (work/reduce_regression.py k24 vs k23, O2g2) to 224 lines; this entry is hand-written
-- (work/p146/mk_hand4.py 6 142 99).
-- Original: run declares w (written later), makes 6 calls y_j = g(w, q) of the one-line local function g while Luau's
-- register top is <= 128 (so O2 inlines them), then 142 locals, a 99-operand concatenation and a checksum that reads every
-- local. Prints `145 10863 96 9` / `142 10437 162 16` (tab-separated) at all nine configs.
-- Observed (k24 / k44 / k69, normal + roblox, O2g2; forced passes): recompile "Out of registers when trying to allocate 99
-- registers: exceeded limit 255". k69 prints `local a = w` / `local y1 = (a * 2 + q) % 1009` / `w += 1` / `local a2 = w` / ...
-- (k23 prints `local y1 = g(w, q)`).
-- Root cause (two decisions): (1) BQ4.1's matchInlined (k24) accepts a site only with `lineProven`, a matched line of the
-- callee that is not in diAmbiguousLines; decompileOnce marks every function's linedefined AND last code line ambiguous, so a
-- callee whose whole body is one line (the usual small helper) is never proven and none of its O2-inlined calls is restored
-- (with a two-line body -- control in work/p146/new9_cases.luau -- k24 restores `g(w, q)` and passes). (2) The body is then
-- printed in place, and at g2 the inliner's copy of the written argument w has its own debug local (`a r4 [2,5)`, `a r5
-- [7,10)`: live only during the inlined body; the next local reuses the register). The printer declares it as
-- `local a = w` in the function scope and never ends it at the debug local's endpc, so every such call keeps one more register
-- live to the end of run than the original did. Nothing checks Luau's 255-register budget (ledger AO class), so the
-- concatenation's 99 consecutive registers no longer fit. One extra register per call: k24 fails exactly in the M-wide window
-- of local counts just below the original's own limit (work/p146/mk_hand4.py scan: M = 1 -> N 151; 2 -> 149-150; 3 -> 147-149;
-- 4 -> 145-148; 6 -> 141-146; K = 99).
local function g(a, b)
    return (a * 2 + b) % 1009
end
local function run(p, q)
    local w = p
    local y1 = g(w, q)
    w += 1
    local y2 = g(w, q)
    w += 1
    local y3 = g(w, q)
    w += 1
    local y4 = g(w, q)
    w += 1
    local y5 = g(w, q)
    w += 1
    local y6 = g(w, q)
    w += 1
    local x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 = q + 1, q + 2, q + 3, q + 4, q + 5, q + 6, q + 7, q + 8, q + 9, q + 10
    local x11, x12, x13, x14, x15, x16, x17, x18, x19, x20 = q + 11, q + 12, q + 13, q + 14, q + 15, q + 16, q + 17, q + 18, q + 19, q + 20
    local x21, x22, x23, x24, x25, x26, x27, x28, x29, x30 = q + 21, q + 22, q + 23, q + 24, q + 25, q + 26, q + 27, q + 28, q + 29, q + 30
    local x31, x32, x33, x34, x35, x36, x37, x38, x39, x40 = q + 31, q + 32, q + 33, q + 34, q + 35, q + 36, q + 37, q + 38, q + 39, q + 40
    local x41, x42, x43, x44, x45, x46, x47, x48, x49, x50 = q + 41, q + 42, q + 43, q + 44, q + 45, q + 46, q + 47, q + 48, q + 49, q + 50
    local x51, x52, x53, x54, x55, x56, x57, x58, x59, x60 = q + 51, q + 52, q + 53, q + 54, q + 55, q + 56, q + 57, q + 58, q + 59, q + 60
    local x61, x62, x63, x64, x65, x66, x67, x68, x69, x70 = q + 61, q + 62, q + 63, q + 64, q + 65, q + 66, q + 67, q + 68, q + 69, q + 70
    local x71, x72, x73, x74, x75, x76, x77, x78, x79, x80 = q + 71, q + 72, q + 73, q + 74, q + 75, q + 76, q + 77, q + 78, q + 79, q + 80
    local x81, x82, x83, x84, x85, x86, x87, x88, x89, x90 = q + 81, q + 82, q + 83, q + 84, q + 85, q + 86, q + 87, q + 88, q + 89, q + 90
    local x91, x92, x93, x94, x95, x96, x97, x98, x99, x100 = q + 91, q + 92, q + 93, q + 94, q + 95, q + 96, q + 97, q + 98, q + 99, q + 100
    local x101, x102, x103, x104, x105, x106, x107, x108, x109, x110 = q + 101, q + 102, q + 103, q + 104, q + 105, q + 106, q + 107, q + 108, q + 109, q + 110
    local x111, x112, x113, x114, x115, x116, x117, x118, x119, x120 = q + 111, q + 112, q + 113, q + 114, q + 115, q + 116, q + 117, q + 118, q + 119, q + 120
    local x121, x122, x123, x124, x125, x126, x127, x128, x129, x130 = q + 121, q + 122, q + 123, q + 124, q + 125, q + 126, q + 127, q + 128, q + 129, q + 130
    local x131, x132, x133, x134, x135, x136, x137, x138, x139, x140 = q + 131, q + 132, q + 133, q + 134, q + 135, q + 136, q + 137, q + 138, q + 139, q + 140
    local x141, x142 = q + 141, q + 142
    local s = x1 .. "," .. x2 .. "," .. x3 .. "," .. x4 .. "," .. x5 .. "," .. x6 .. "," .. x7 .. "," .. x8 .. "," .. x9 .. "," .. x10 .. "," .. x11 .. "," .. x12 .. "," .. x13 .. "," .. x14 .. "," .. x15 .. "," .. x16 .. "," .. x17 .. "," .. x18 .. "," .. x19 .. "," .. x20 .. "," .. x21 .. "," .. x22 .. "," .. x23 .. "," .. x24 .. "," .. x25 .. "," .. x26 .. "," .. x27 .. "," .. x28 .. "," .. x29 .. "," .. x30 .. "," .. x31 .. "," .. x32 .. "," .. x33 .. "," .. x34 .. "," .. x35 .. "," .. x36 .. "," .. x37 .. "," .. x38 .. "," .. x39 .. "," .. x40 .. "," .. x41 .. "," .. x42 .. "," .. x43 .. "," .. x44 .. "," .. x45 .. "," .. x46 .. "," .. x47 .. "," .. x48 .. "," .. x49 .. "," .. x50
    local t = 0
    t += x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20
    t += x21 + x22 + x23 + x24 + x25 + x26 + x27 + x28 + x29 + x30 + x31 + x32 + x33 + x34 + x35 + x36 + x37 + x38 + x39 + x40
    t += x41 + x42 + x43 + x44 + x45 + x46 + x47 + x48 + x49 + x50 + x51 + x52 + x53 + x54 + x55 + x56 + x57 + x58 + x59 + x60
    t += x61 + x62 + x63 + x64 + x65 + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 + x76 + x77 + x78 + x79 + x80
    t += x81 + x82 + x83 + x84 + x85 + x86 + x87 + x88 + x89 + x90 + x91 + x92 + x93 + x94 + x95 + x96 + x97 + x98 + x99 + x100
    t += x101 + x102 + x103 + x104 + x105 + x106 + x107 + x108 + x109 + x110 + x111 + x112 + x113 + x114 + x115 + x116 + x117 + x118 + x119 + x120
    t += x121 + x122 + x123 + x124 + x125 + x126 + x127 + x128 + x129 + x130 + x131 + x132 + x133 + x134 + x135 + x136 + x137 + x138 + x139 + x140
    t += x141 + x142
    return #s, t, y1 + y2 + y3 + y4 + y5 + y6, w
end
print(run(3, 5))
print(run(10, 2))

--== DZ_HF_N1_recursion_refused_call_reinlined
-- rev_fix_p hunt (lead 2026-11-05 02:4x) NEW N1 "recursion-refused call re-inlined" (CA family, new mechanism: Luau's
-- no-recursive-inlining rule, not cost drift). Config: normal + roblox O2g0 / O2g1 / O2g2 (forced passes: registers are written).
-- expected `false	true`, actual `false	false` on stable v16j 9f81ae72, WIP ab49921a, integ k71 49019597 (and k71 + DL2).
-- Root cause: at O2 Luau inlines the single-result call `f(1)` one level; inside that copy the recursive call `f(0)` stays a real
-- CALL (Luau refuses to inline f inside its own inline frame). The decompiler prints the copy in main (`local r1 = f(0)`) and f
-- as `local function f` (Printer:assign new-local closure path; CP's namedDef keeps the named form): at the O2 recompile that call
-- site is no longer inside an inline frame of f, so Luau inlines it -> debug.info(1, "f") runs in main. Fuzz witnesses (fuzz_dlr,
-- work/dl/tools): seeds 30041 / 30202 / 30225 / 30347 O2g0 and 30076 O2g1 (pass on WIP only by accident: WIP merges the closure
-- into an older live variable, `function v2(...)`, which is written and never inlined).
local function f(n)
	if n > 0 then
		return f(n - 1)
	end
	return debug.info(1, "f")
end
local r0 = f(0)
local r1 = f(1)
print(r0 == f, r1 == f)

--== DZ_HF_N1b_recursion_refused_call_reinlined_arity
-- N1 observed through debug.info(1, "a") only (no identity, no names). Normal + roblox O2g0-g2; expected `1	10`, actual `1	1` on
-- v16j, WIP, k71. Same root cause as HF_N1.
local function f(n)
	if n > 0 then
		return f(n - 1)
	end
	local a, va = debug.info(1, "a")
	return a * 10 + (va and 1 or 0)
end
local x0 = f(0)
local x1 = f(1)
print(x0, x1)

--== RD1_RD2_r15_shadow_numbered
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD1: source `do ... end` scopes are not recovered (the two `do` blocks are flattened into one scope);
-- RD2: numbered copies of source names (`acc2` inside sum although the outer acc is unused there; `ok2, err2`).
-- Look at O0g2 / O1g2 / O2g2.
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/p5/r15_shadow_numbered.luau (shipped as extra/gen_r4b_rd/p5/r15_shadow_numbered.luau).
-- Readability backlog.
local acc = 0
for i = 1, 3 do
	acc += i
end
local function sum(list)
	local acc = 0
	for i, v in ipairs(list) do
		acc += i * v
	end
	return acc
end
do
	local ok, err = pcall(sum, {1, 2})
	print(ok, err)
end
do
	local ok, err = pcall(sum, {3})
	print(ok, err)
end
print(acc)

--== RD2_RD1_RD2_r15_shadow_numbered
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD1: source `do ... end` scopes are not recovered (the two `do` blocks are flattened into one scope);
-- RD2: numbered copies of source names (`acc2` inside sum although the outer acc is unused there; `ok2, err2`).
-- Look at O0g2 / O1g2 / O2g2.
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/p5/r15_shadow_numbered.luau (shipped as extra/gen_r4b_rd/p5/r15_shadow_numbered.luau).
-- Readability backlog.
local acc = 0
for i = 1, 3 do
	acc += i
end
local function sum(list)
	local acc = 0
	for i, v in ipairs(list) do
		acc += i * v
	end
	return acc
end
do
	local ok, err = pcall(sum, {1, 2})
	print(ok, err)
end
do
	local ok, err = pcall(sum, {3})
	print(ok, err)
end
print(acc)

--== RD8_r13_alias
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD8: the alias local `local k = factor` vanishes at O1+ (`out[i] = v * factor`); O0g2 keeps it.
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/p5/r13_alias.luau (shipped as extra/gen_r4b_rd/p5/r13_alias.luau).
-- Readability backlog.
local function scale(values, factor)
	local k = factor
	local out = {}
	for i, v in ipairs(values) do
		out[i] = v * k
	end
	return out
end
print(table.concat(scale({1, 2, 3}, 10), ","))

--== RD9_c8_return_closure
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD9: a returned closure that captures a local by reference becomes `local function fn1(n) ... end return fn1`
-- (O0g2 = O1g2; the CLOSEUPVALS between NEWCLOSURE and RETURN materializes the closure).
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/p4/c8_return_closure.luau (shipped as extra/gen_r4b_rd/p4/c8_return_closure.luau).
-- Readability backlog.
local function memoize(fn)
	local cache = {}
	local hits = 0
	return function(n)
		local v = cache[n]
		if v == nil then
			v = fn(n)
			cache[n] = v
		else
			hits += 1
		end
		return v, hits
	end
end
local sq = memoize(function(x) return x * x end)
print(sq(3), sq(3))

--== RD9_c9_return_closure_noref
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD9 control: a by-value closure stays `return function(n) ... end`.
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/p4/c9_return_closure_noref.luau (shipped as extra/gen_r4b_rd/p4/c9_return_closure_noref.luau).
-- Readability backlog.
local function adder(k)
	return function(n)
		return n + k
	end
end
print(adder(2)(3))

--== RD13_RD10_RD13_r_underscore
-- readability case (no behaviour bug: the probe passes all configs; judge the printed code).
-- RD10: `local _, n = string.gsub(...)` is printed `local v1, n = ...` (all O at g2);
-- RD13: `x * -10, x // -2` is printed `x * (-10), x // (-2)` at O1/O2 (folded negative constants parenthesized).
-- Source: gen_r4b REPORT section 6 (AG/gen_r4b/REPORT.md) probe rd/r_underscore.luau (shipped as extra/gen_r4b_rd/r_underscore.luau).
-- Readability backlog.
local function countVowels(s)
	local _, n = string.gsub(s, "[aeiou]", "")
	return n
end
local function neg(x)
	return x * -10, x // -2
end
print(countVowels("banana"), neg(3))

--== RD_survey_SV01_swap_indexed_targets
-- survey MULTI_assign_split/lost: Luau's multiple assignment to indexed targets prints as temporaries + stores
-- (k23 at every O: `local v1 = t[j]` / `local v2 = t[i]` / `t[i] = v1` / `t[j] = v2`)
--@ configs: O0g2 O1g2 O2g2
--@ present: t[i], t[j] = t[j], t[i]
--@ absent: local v1 = t[j]
local function rev(t)
	local i, j = 1, #t
	while i < j do
		t[i], t[j] = t[j], t[i]
		i += 1
		j -= 1
	end
	return t
end
print(table.concat(rev({ 1, 2, 3, 4, 5 }), ","))

--== RD_survey_SV02_swap_field_targets
-- survey MULTI_assign_split: k23 prints `local y = p.y` / `local x = p.x` / `p.x = y` / `p.y = x`
--@ configs: O0g2 O1g2 O2g2
--@ present: p.x, p.y = p.y, p.x
--@ absent: local y = p.y
local function swap(p)
	p.x, p.y = p.y, p.x
	return p.x, p.y
end
print(swap({ x = 1, y = 2 }))

--== RD_survey_SV03_multi_assign_locals_without_debug_info
-- survey MULTI_assign_lost: without local debug info (g0) k23 splits `a, b = b, a + b` into `local v1 = arg2` /
-- `arg2 = arg1 + arg2` / `return v1, arg2` (g2 keeps it)
--@ configs: O0g0 O1g0 O2g0
--@ present: arg1, arg2 = arg2, arg1 + arg2
--@ absent: local v1 = arg2
local function f(a, b)
	a, b = b, a + b
	return a, b
end
print(f(1, 2))

--== RD_survey_SV04_insertion_sort_swap_O0
-- survey MULTI_assign_split (fuzz_r4b seed 0/6 shape): at O0 the swap also copies the table into temporaries
-- (`local v1 = stack` / `local v2 = stack` ...)
--@ configs: O0g2
--@ present: stack[hi - 1], stack[hi] = stack[hi], stack[hi - 1]
--@ absent: local v1 = stack
local function isort(stack)
	for i = 2, #stack do
		local hi = i
		while hi > 1 and stack[hi - 1] > stack[hi] do
			stack[hi - 1], stack[hi] = stack[hi], stack[hi - 1]
			hi -= 1
		end
	end
	return table.concat(stack, ",")
end
print(isort({ 5, 2, 4, 1, 3 }))

--== RD_survey_SV05_while_loop_before_shared_return
-- survey LOOP_whiletrue_return / ELSEIF: at O1/O2 k23 copies the shared `return n` into the loop exit and prints
-- `while true do if not (n > 0) or n % 7 == 0 then return n end n -= 1 end` (O0 keeps the source shape)
--@ configs: O0g2 O1g2
--@ present: while n > 0 and n % 7 ~= 0 do
--@ absent: while true do
local function f(key, n)
	if key then
		while n > 0 and n % 7 ~= 0 do
			n -= 1
		end
	else
		n = -n
	end
	return n
end
print(f(true, 20), f(false, 3))

--== RD_survey_SV06_repeat_loop_in_elseif_arm
-- survey LOOP_repeat_as_while / ELSEIF_lost: at O1 the if/elseif/else becomes early returns and the repeat loop
-- `while true do ... if whole < 5 or attempt >= 2 then return whole end end`
--@ configs: O0g2 O1g2
--@ present: until whole < 5 or attempt >= 2
--@ present: elseif string.find(key, ".", 1, true) ~= nil then
--@ absent: while true do
local function f(key, whole)
	if key == "a" then
		whole += 1
	elseif string.find(key, ".", 1, true) ~= nil then
		local attempt = 0
		repeat
			attempt += 1
			whole //= 3
		until whole < 5 or attempt >= 2
	else
		whole -= 1
	end
	return whole
end
print(f("a", 100), f("x.y", 100), f("b", 100))

--== RD_survey_SV07_repeat_loop_with_captured_locals
-- survey LOOP_repeat_as_while (fuzz_r1 seed 1 shape): a repeat loop whose body locals are captured by closures
-- prints as `while true do ... if g >= 2 or u > 7 then break end end`, even at O0
-- Style checks: RD2A_01_SV07_repeat_with_captured_locals in style.luau.
local F = {}
local g = 0
repeat
	g += 1
	local u = g * 3
	F[#F + 1] = function()
		return u
	end
	local c = #F
	F[#F + 1] = function()
		c += 1
		return c
	end
until g >= 2 or u > 7
print(#F, F[1](), F[2](), F[3](), F[4]())

--== RD_survey_SV08_elseif_chain_with_returning_arms
-- survey ELSEIF_lost: arms that end in `return` lose their `elseif` (k23 prints separate `if ... end` blocks, even at
-- O0)
--@ configs: O0g2 O1g2
--@ present: elseif t == "string" then
--@ present: elseif t == "table" then
local function kind(v)
	local t = type(v)
	if t == "number" then
		if v ~= v then
			return "nan"
		end
		return "n" .. v
	elseif t == "string" then
		return "s:" .. v
	elseif t == "table" then
		return "t" .. #v
	end
	return t
end
print(kind(1), kind("x"), kind({ 1 }), kind(true), kind(0 / 0))

--== RD_survey_SV09_returned_closure_stays_anonymous
-- survey FN_names: a returned anonymous closure that captures by reference prints as `local function fn1(n) ...
-- end return fn1`
--@ configs: O0g2 O1g2 O2g2 O1g1
--@ present: return function(n)
--@ absent: local function fn1
local function memoize(fn)
	local cache = {}
	local hits = 0
	return function(n)
		local v = cache[n]
		if v ~= nil then
			hits += 1
			return v, hits
		end
		v = fn(n)
		cache[n] = v
		return v, hits
	end
end
local sq = memoize(function(n)
	return n * n
end)
print(sq(3), sq(3), sq(4))

--== RD_survey_SV10_empty_if_from_folded_and_or
-- survey EMPTY_if_pure: Luau O1 folds `picked and false or true` to a test of `picked` with both outcomes true;
-- k23 prints `if picked then end` (O0 prints `not picked or true`)
--@ configs: O1g2 O2g2
--@ absent: if picked then
local function g(x)
	local picked = x > 1
	local choice = picked and false or true
	return choice, picked
end
print(g(2), g(0))

--== RD_survey_SV11_compound_assignment_rhs_not_parenthesized
-- survey PAREN_compound: k23 prints `value += (step or 1)`, `total += (a + (b or 0))`
--@ present: value += step or 1
--@ absent: += (
local function bump(value, step, a, b)
	value += step or 1
	local total = 0
	total += a + (b or 0)
	return value, total
end
print(bump(1, nil, 2, nil), bump(1, 5, 2, 3))

--== RD_survey_SV13_forward_declared_local_without_nil
-- survey LOCAL_nil_init: `local fib` prints as `local fib = nil`
-- Style checks: SR1_38_local_without_nil_initializer in style.luau.
local fib
fib = function(n)
	if n < 2 then
		return n
	end
	return fib(n - 1) + fib(n - 2)
end
print(fib(10))

--== RD_survey_SV14_nested_function_reuses_loop_name
-- survey NAME_numbered: a nested function's loop variable shadowing an enclosing `i` prints as `i2`, although the
-- nested function never reads the outer `i`
--@ configs: O0g2 O1g2
--@ present: for i = 1, 3 do
--@ absent: i2
for i = 1, 2 do
	local f = function()
		local acc = 0
		for i = 1, 3 do
			acc += i
		end
		return acc
	end
	print(i, f())
end

--== RD_survey_SV15_compound_assignment_on_upvalue_field_O0
-- survey COMPOUND_temp (fuzz_r4b seed 15): at O0 a compound field assignment through an UPVALUE table copies the
-- table into a register; k23 prints `local v1 = self` / `v1.status ..= self.name`
--@ configs: O0g2 O0g1
--@ present: .status ..=
--@ absent: local v1 = self
--@ absent: v1.status ..=
local Obj = {}
Obj.__index = Obj
function Obj:mark()
	local ok = pcall(function()
		self.status ..= self.name
		self.status = self.status:sub(1, 40)
	end)
	return ok, self.status
end
print(setmetatable({ status = "s:", name = "n" }, Obj):mark())

--== RD_survey_SV16_unused_constructor_local_in_branch
-- survey NAME_lost_g2 (fuzz_r4b seed 1: `local labels = {...}` printed `v1 = {...}`, stored into the register of the
-- branch condition's operand `1000 * guard`, now an unrelated variable); read1's RDB1 candidate restores ctor names
-- Style checks: RD_SV16_branch_constructor_local_keeps_name in style.luau.
local function bumpLog(s, n)
	return n
end
local function f(guard)
	if guard == 0 then
		print("zero")
	elseif 1000 * guard >= bumpLog("boss", 8) - guard then
		local labels = { "a", "b" }
	else
		local rounds = 0
		repeat
			rounds += 1
		until rounds >= 2
	end
	return guard
end
print(f(1), f(-1), f(0))

--== RD_survey_SV17_unused_local_function_is_printed
-- survey UNUSED_local_function: a local function that is never called is in the bytecode (its function body is a
-- prototype of the chunk) but k23 drops it from the output entirely (r4b: 311 of 315 such functions in 144 of 151
-- programs; suite 44 of 44), leaving `local SEED = 1` without any use
-- Style checks: SR1_20_unused_local_function_printed in style.luau.
local SEED = 1
local function rand(n)
	SEED = (SEED * 7 + 3) % 100
	return SEED % n + 1
end
local function used(x)
	return x * 2
end
print(used(4))

--== RD_survey_SV18_return_call_with_closure_capturing_by_reference
-- survey MULTRET_emu: returning a call while a local is captured by reference makes Luau emit CLOSEUPVALS before
-- RETURN; k23 prints `local v1 = table.pack(run(function() ... end))` / `return table.unpack(v1, 1, v1.n)`
-- Style checks: S023_SR1_25_returned_call_with_closure_folds in style.luau.
local function run(g)
	return g() + g(), "two"
end
local function mk()
	local hits = 0
	return run(function()
		hits += 1
		return hits
	end)
end
print(mk())

--== RD_survey_SV19_if_expression_keeps_condition
-- survey IFEXPR_swapped: `if id ~= nil then A else B` prints as `if id == nil then B else A`
--@ configs: O0g2 O1g2
--@ present: if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
local function tag(id)
	return if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
end
print(tag(5), tag(nil))

--== BT_R5_1660
-- fuzz_r5 seed 1660 (#8); main triage 50682972774, reduction 50682875544.
-- Same-level triage 50701835922: normal/roblox/forced O2g1 O2g2.
-- Still fails on main 6955605 (run 51576997104): normal/roblox/forced O2g1 O2g2 (pairs order).
local count = 0
local cfg = {n = 1}
local function tick(v)
    count += 1
    return v
end
local function key(k)
    count += 1
    return k
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
    return 7
end
local flag = true
local t = {[1] = if flag then nil else 8, [2] = count, [3] = K(a), [key('d')] = missing, cfg.n, [5] = 2, [1] = if flag then 7 else {id = 7}, tostring(4), [3] = tostring(8), kind = function() return 1 end, [9] = flag and 6 or nil, f = tick(7)}
show("t", t)

--== CG_R5_2389
-- fuzz_r5 seed 2389 (#14); main triage 50682972774, reduction 50682887407.
-- Same-level triage 50701835922: forced O1g0 O1g1 O1g2 O2g0 O2g1 O2g2.
-- Still fails on main 6955605 (run 51576997104): forced O1g0 O1g1 O1g2 O2g0 O2g1 O2g2.
local count = 0
local function tick(v)
    count += 1
    return v
end
local function key(k)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
    return 7
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {c = 0, [1] = flag and 4 or nil, [2] = function() return 1 end, [3] = tick(nil), [4] = tick(5), [5] = K(a), draw = tick(4), [true] = tick(6), if flag then 4 else {id = 4}}
        show("t", t)
    end, ...)
end
run(true, 1, nil, 3)
run(false)

--== BT_R5_131026
-- fuzz_r5 seed 131026 (#8); main triage 50682972774, reduction 50675849115.
-- Same-level triage 50701835922: normal/roblox/forced O1g1 O1g2 O2g1 O2g2.
-- Restored fuzz_r5 show, including the guarded pairs loop and ipairs count.
-- Still fails on main 6955605 (run 51576997104): normal/roblox/forced O1g1 O1g2 O2g1 O2g2 (#t changes from 3 to 0).
local log = {}
local function tick(v)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local function make(flag, ...)
    local t = {h = #log, [1] = flag and 8 or nil, [2] = false, [3] = K(a), tick(nil), [1] = count, z = if flag then nil else 3, if flag then 7 else {id = 7}, if flag then nil else 1, on = missing, [true] = tostring(9), kind = function() return 1 end, pos = missing}
    return t
end
show("t2", make(false))

--== BT_R5_126436
-- fuzz_r5 seed 126436 (#8); main triage 50682972774, reduction 50676726260.
-- Same-level triage 50701835922: normal/roblox/forced O2g1 O2g2.
-- Restored fuzz_r5 show, including the guarded pairs loop and ipairs count.
-- Still fails on main 6955605 (run 51576997104): normal/roblox/forced O2g1 O2g2 (#t changes from 5 to 1).
local cfg = {n = 1}
local function tick(v)
end
local function key(k)
    return k
end
local function tail(...)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local function make(flag, ...)
    local t = {if flag then 5 else {id = 5}, [4] = 5, flag and 1 or nil, [key('b')] = function() return 1 end, [key(5)] = cfg.n, function() return 1 end, tail(9, nil)}
    return t
end
show("t2", make(false))
