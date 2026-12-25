--== R203_numeric_for_nested_ladder
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- Numeric for: nested if/elseif/else ladder followed by a sibling elseif (R092's shape; O2g0 printed 6 continues).
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a + b) % 3 == 0 end
local g = 2
for i = 1, 6 do
	log("top", i)
	if h(i, 1) or h(i, g) then
		if h(i, 2) then
			log("a", i)
		elseif h(i, 3) then
			log("b", i)
			g += 1
		else
			if g < i then
				log("lt")
			elseif h(g, i) then
				log("c")
			elseif g == i then
				log("eq")
			end
		end
	elseif math.abs(i - g) <= 2 then
		log("q", i)
	end
end
print(table.concat(LOG, " "))

--== R203_forin_ladder
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- Generic for: an else arm holding a nested if, then a sibling elseif / else.
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a * b) % 4 == 1 end
for k, v in ipairs({3, 5, 7, 9, 11}) do
	if h(k, v) then
		if h(v, 2) then
			log("x", k)
		else
			log("y", k)
			if h(k, 3) then
				log("z")
			end
		end
	elseif h(v, k + 1) then
		log("w", v)
	else
		log("o", v)
	end
end
print(table.concat(LOG, " "))

--== R203_while_nested_ladder
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- While loop: R092's ladder with an explicit latch (O2g0 printed 6 continues).
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a + b) % 3 == 0 end
local g, n = 2, 0
while n < 6 do
	n += 1
	log("top", n)
	if h(n, 1) or h(n, g) then
		if h(n, 2) then
			log("a", n)
		elseif h(n, 3) then
			log("b", n)
			g += 1
		else
			if g < n then
				log("lt")
			elseif h(g, n) then
				log("c")
			elseif g == n then
				log("eq")
			end
		end
	elseif math.abs(n - g) <= 2 then
		log("q", n)
	end
end
print(table.concat(LOG, " "))

--== R203_repeat_nested_ladder_until_local
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- Repeat-until: the latch is the until test. A local declared in an arm and `r`, assigned on every path,
-- are read by `until`: the nested if/else must keep r's declaration in scope for the until condition.
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a + b) % 3 == 0 end
local g, n = 2, 0
repeat
	n += 1
	local r
	if h(n, 1) or h(n, g) then
		if h(n, 2) then
			r = n * 2
			log("a", r)
		elseif h(n, 3) then
			local tmp = n + 10
			r = tmp
			log("b", tmp)
			g += 1
		else
			if g < n then
				r = -1
				log("lt")
			elseif h(g, n) then
				r = 3
				log("c")
			else
				r = 0
			end
		end
	elseif math.abs(n - g) <= 2 then
		r = 100
		log("q", n)
	else
		r = n
	end
until r > 50 or n >= 8
print(table.concat(LOG, " "), n)

--== R203_repeat_local_until
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- Repeat-until with a local in the else arm and a variable read by until (smaller variant).
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a + b) % 3 == 0 end
local n, last = 0, 0
repeat
	n += 1
	local r
	if h(n, 1) then
		if h(n, 2) then
			r = n * 2
			log("a", r)
		else
			local tmp = n + 10
			r = tmp
			log("b", tmp)
		end
	elseif h(n, 4) then
		r = -n
		log("d", r)
	else
		r = n
	end
	last = r
until r > 9 or n >= 8
print(table.concat(LOG, " "), last)

--== R203_while_cond_duplicated_tail
-- #203: an if arm inside a loop ends with a jump straight to the loop's latch. Structurer:conditionalBody never took that
-- jump as the if/else boundary on the loopExitRecovery attempts (the v16j RF06 exception, for every arm of the function)
-- nor, on any attempt, in its `follows` branch, so each arm printed `continue` and its else part became flat sibling
-- code (R092_NFB_r3b_8032_frame_observer O2g0: 6 `continue`, fuzz_r3b 29 / 282 / 6). Fixed by Structurer:thenEntersElse:
-- the end jump is the boundary unless something other than the condition chain enters the would-be else part.
-- These cases check behaviour at every config; tests/style.luau asserts the if/else form.
-- While loop whose O2 condition is duplicated: both copies of an arm reach the shared `log("e", ...)` tail,
-- so their `continue` statements stay (control for the boundary rule; behaviour only).
local LOG = {}
local function log(...) LOG[#LOG + 1] = table.concat({...}, ",") end
local function h(a, b) log("h", a, b) return (a + b) % 3 == 0 end
local function f(c)
	local w = 0
	while w < 4 and h(w, c) ~= nil do
		w += 1
		if h(w, 7) and not h(c, w) then
			log("x", w)
		elseif (c == w or not h(w, 1)) and h(c, 2) then
			local function rec(k)
				if not (k > 0) then
					return 0
				end
				return k + rec(k - 1)
			end
			log("r", rec(w))
		else
			log("e", w % 0.5 - c)
		end
	end
	return w
end
print(f(1), f(2), table.concat(LOG, " "))
