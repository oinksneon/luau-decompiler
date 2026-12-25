--== S001_tail_if_in_loops_not_continue
-- issue 4 (v16h): `if c then <rest of loop body> end` compiles exactly like `if not c then continue end <rest>` in
-- for / for-in / repeat loops; the decompiler must print the if-form the source most likely had.
--@ absent: continue
--@ present: .on == true then
--@ present: if i ~= 2 then
local out = {}
local list = {{n = "a", on = true}, {n = "b", on = false}, {n = "c", on = true}}
for _, v in ipairs(list) do
	if v.on == true then
		out[#out + 1] = v.n
	end
end
for i = 1, #list do
	if i ~= 2 then
		out[#out + 1] = tostring(i)
	end
end
local k = 0
repeat
	k += 1
	if k % 2 == 1 then
		out[#out + 1] = "r" .. k
	end
until k >= 3
for _, v in ipairs(list) do
	if v.on then
		out[#out + 1] = v.n
		if v.n ~= "a" then
			out[#out + 1] = "!"
		end
	end
end
print(table.concat(out, ","))

--== S002_nested_continue_kept
-- a `continue` inside a nested if that is followed by more loop-body code cannot become an if around the rest: keep it
--@ present: continue
local out = {}
for i = 1, select("#", ...) + 5 do
	if i > 1 then
		if i % 2 == 0 then
			continue
		end
		out[#out + 1] = "a" .. i
	end
	out[#out + 1] = i
end
print(table.concat(out, ","))

--== S003_deinline_helpers
--@ present: local r1 = if a > 1 then a - 1 else a * 2 + 3
--@ present: local r2 = w
--@ present: if not r2 then
--@ present: local x = a
--@ present: local r3
--@ present: while true do
--@ present: if x.box then
--@ present: r3 = x
--@ present: if x == w then
--@ present: r3 = nil
--@ present: x = x.parent

-- v16 de-inlining (R041): O2-inlined local function calls come back as calls
--@ configs: O2g2
local LOG = {}
local function T(x) LOG[#LOG + 1] = tostring(x) return x end
local function h(a) if a > 1 then return a - 1 end return a * 2 + 3 end
local function find(x, stop)
	while true do
		if x.box then return x end
		if x == stop then return nil end
		x = x.parent
	end
end
local v, w = ...
local r1 = h(v)
local r2 = T(w) or h(v + 1)
T(v)
local r3 = find(v, w)
print(r1, r2, r3)

--== S004_function_definitions
-- v16 (R042): definitions like the source
--@ configs: O0g2 O1g2 O2g2
--@ present: function GlobalF(a)
--@ present: function M.field(a)
--@ present: function M:method(a)
--@ present: local function localF(a)
local M = {}
local helper = 5
function GlobalF(a) return a + helper end
function M.field(a) return a * 2 end
function M:method(a) return a - 1 end
local function localF(a) return GlobalF(a) end
print(GlobalF(1), M.field(2), M:method(3), localF(4))

--== S005_multiple_assignment
-- v16 (R043): swaps / rotations rebuilt as one multiple assignment
--@ configs: O0g2 O1g2 O2g2
--@ present: a, b = b, a + 1
local a, b = ...
a = a or 1
b = b or 2
for i = 1, select("#", ...) + 3 do
	a, b = b, a + 1
end
print(a, b)

--== S006_empty_if_plain_condition
-- v16 (R044): `if v then end` must not print as `if not v or true then end`
--@ absent: or true
--@ absent: and false
local t = ...
local n = 0
for _, v in pairs(t or {}) do
	if v then
	end
	n += 1
end
print(n)

--== S007_and_or_chains_flat
-- v16h: `and` / `or` chains print without nested parentheses (`a and b and c`, not `a and (b and c)`)
--@ absent: and (
--@ absent: or (
local a, b, c = ...
local out = {}
if a == 1 and b == 2 and c ~= 3 then
	out[#out + 1] = "x"
end
if a or b or c then
	out[#out + 1] = "y"
end
local v = a and b and c
local w = a or b or c
print(table.concat(out, ","), v, w)

--== S008_two_guards_nest
-- v16i: up to MAX_GUARD_RUN (2) sequential guards print as nested ifs
--@ absent: continue
local out = {}
for _, v in ipairs({{a = true, b = true}, {a = true, b = false}, {a = false, b = true}}) do
	if v.a then
		if v.b then
			out[#out + 1] = "ab"
		end
	end
end
print(table.concat(out, ","))

--== S009_long_guard_run_is_guard_clauses
-- v16i: a run of more than 2 guards (with work between them) prints as guard clauses, not 4 nested ifs
--@ present: continue
--@ absent: 				out[
local out = {}
for i = 1, 6 do
	out[#out + 1] = "a" .. i
	if i == 1 then continue end
	out[#out + 1] = "b" .. i
	if i == 3 then continue end
	out[#out + 1] = "c" .. i
	if i == 5 then continue end
	out[#out + 1] = "d" .. i
	if i == 6 then continue end
	out[#out + 1] = i
end
print(table.concat(out, ","))

--== S010_call_with_arith_argument_not_split
-- v16i: when evaluation order forces a value out, the whole late value is written (`local v = math.floor(x / 2)`),
-- not its pieces (`local floor = math.floor` ...)
--@ present: math.floor(
--@ absent: local floor = math.floor
local x = ...
x = x or 7
local z = math.floor(x / 2)
print(x + z)

--== S011_SN001_or_default_g2
-- problem 1+2 (v16i): `x = x or 1` printed as `local v1 = x or 1` / `local v2 = v1` (O0: the value-region temp is
-- written out because it reads x, then the MOVE into x starts a new local) or folded into its only use
-- `print(x or 1, ...)` (O1/O2). With -g2 the debug info says x / y are ONE local each over the whole chunk: every
-- write to them is an assignment the source made.
--@ configs: O0g2 O1g2 O2g2
--@ present: x = x or 1
--@ present: y = y or 2
--@ present: print(x, y)
--@ absent: local v
local x, y = ...
x = x or 1
y = y or 2
print(x, y)

--== S011_SN002_or_default_g0
-- same program without debug info: `v1 = v1 or 1` updates the variable (the value reads the variable's old value),
-- it is not a temporary
--@ configs: O0g0 O1g0 O2g0 O0g1 O1g1 O2g1
--@ present: v1 = v1 or 1
--@ present: v2 = v2 or 2
--@ present: print(v1, v2)
--@ absent: local v3
local x, y = ...
x = x or 1
y = y or 2
print(x, y)

--== S011_SN003_or_default_later_local_g2
-- problem 3: the O0 temporary of `x = x or 1` was named after `tmp`, a local declared later in the same register
-- (`local tmp = x or 1` ... `local tmp2 = y`)
--@ configs: O0g2 O1g2 O2g2
--@ present: x = x or 1
--@ present: y = y or 2
--@ present: local tmp = y
--@ present: print(x, y, tmp)
--@ absent: tmp2
--@ absent: local v
local x, y = ...
x = x or 1
y = y or 2
local tmp = y
print(x, y, tmp)

--== S011_SN004_swap_named_tmp_g2
-- a swap through a named local: O0 printed `local tmp = x or 1` / `tmp2 = tmp2` / `local v2 = v1`, O1 merged the
-- defaults into the swap (`local tmp = y or 2` / `y = x or 1`)
--@ configs: O0g2 O1g2 O2g2
--@ present: x = x or 1
--@ present: y = y or 2
--@ present: local tmp = y
--@ present: y = x
--@ present: x = tmp
--@ present: print(x, y)
--@ absent: tmp2
--@ absent: local v
local x, y = ...
x = x or 1
y = y or 2
local tmp = y
y = x
x = tmp
print(x, y)

--== S011_SN005_default_params_g2
-- `a = a or 1` on a parameter: O0 printed `local v1 = a or 1` / `a = v1`, O1/O2 folded it into its use
--@ configs: O0g2 O1g2 O2g2
--@ present: a = a or 1
--@ present: b = b or {}
--@ present: b.n = (b.n or 0) + a
--@ absent: local v1
local function f(a, b)
	a = a or 1
	b = b or {}
	b.n = (b.n or 0) + a
	return b.n
end
print(f(), f(2), f(nil, {n = 5}))

--== S011_SN006_default_params_g0
--@ configs: O0g0 O1g0
--@ present: arg1 = arg1 or 1
--@ present: arg2 = arg2 or {}
--@ absent: local v1
local function f(a, b)
	a = a or 1
	b = b or {}
	b.n = (b.n or 0) + a
	return b.n
end
print(f(), f(2), f(nil, {n = 5}))

--== S011_SN006_default_params_g0_O2_inline_body

--@ present: local tbl = {}
--@ present: tbl.n = (tbl.n or 0) + (nil or 1)
--@ present: local v1 = {n = 5} or {}
-- R13: was `print(n, n2, v1.n)`: the bytecode reads `print` before the inlined bodies' field reads, stores and `+`
-- (__index / __newindex / __add can run code); the old spelling reads it after them
--@ present: print2(n, n2, v1.n)

--@ configs: O2g0
local function f(a, b)
	a = a or 1
	b = b or {}
	b.n = (b.n or 0) + a
	return b.n
end
print(f(), f(2), f(nil, {n = 5}))

--== S011_SN007_param_reassigned_from_call_g2
-- `s = tostring(s)`: the call result was written to a new local first (`local v1 = tostring(s)` / `s = v1`)
-- because the pending call reads s, the register the MOVE overwrites
--@ configs: O0g2 O1g2 O2g2
--@ present: s = tostring(s)
--@ present: s = string.lower(s)
--@ absent: return string.lower
--@ absent: local v
local function norm(s)
	s = tostring(s)
	s = string.lower(s)
	return s
end
print(norm("AbC"), norm(12))

--== S011_SN008_param_reassigned_from_call_g0
--@ configs: O0g0 O1g0
--@ present: arg1 = tostring(arg1)
--@ present: arg1 = string.lower(arg1)
--@ present: return arg1
--@ absent: return string.lower
--@ absent: local v
local function norm(s)
	s = tostring(s)
	s = string.lower(s)
	return s
end
print(norm("AbC"), norm(12))

--== S060_RD13_negative_factor_parens
--@ absent: (-10)
--@ absent: (-2)
--@ absent: (-3)
--@ absent: (-4)
-- Issue #60 (RD13): folded negative factors (`x * -10`, `x // -2`, `x / -3`,
-- `x % -4`) were parenthesized as `x * (-10)` at O1/O2 because
-- Printer:expr wrapped every negative number literal at ctxPrec >= 7.
local function countVowels(s)
	local _, n = string.gsub(s, "[aeiou]", "")
	return n
end
local function neg(x)
	return x * -10, x // -2, x / -3, x % -4
end
print(countVowels("banana"), neg(3))

--== S060_RD13_power_guards
--@ configs: O1g0 O1g1 O1g2 O2g0 O2g1 O2g2
--@ present: (-2) ^
--@ present: (-1/0)
--@ present: (0/0)
-- Issue #60 guard: `(-2) ^ x` must stay parenthesized on the left of `^`,
-- and `-1/0` / `0/0` / `-(0/0)` must keep parens in multiplicative contexts.
local function f(x)
	return (-2) ^ x, x * (1 / 0), x * (-1 / 0), x / (0 / 0), x * (-(0 / 0)), -(-5)
end
print(f(3))

--== S011_SN008_param_reassigned_from_call_g0_O2_inline_body

-- v16k integ: k-line spelling of BQ4's row (fix_wx RD15 drops one-result parentheses)
-- R13: was `print(string.lower(tostring("AbC")), string.lower(tostring(12)))`: the bytecode calls tostring before it
-- reads string.lower (and reads `print` before both bodies); the nested spelling reads string.lower before the call
--@ present: local v1 = tostring("AbC")
-- R13: was `absent: local v` (the call's value must be a local to keep that order); the nested spelling must not return
--@ absent: string.lower(tostring(

--@ configs: O2g0
--@ absent: return string.lower
local function norm(s)
	s = tostring(s)
	s = string.lower(s)
	return s
end
print(norm("AbC"), norm(12))

--== S011_SN009_update_then_single_read_g2
-- an update of a named local whose new value is read once must stay an assignment (was `print(s .. "b")`)
--@ configs: O0g2 O1g2 O2g2
--@ present: n += 1
--@ present: print(n)
--@ present: local s = tostring(n)
--@ present: s ..= "b"
--@ present: print(s)
local n = select("#", ...)
n = n + 1
print(n)
local s = tostring(n)
s = s .. "b"
print(s)

--== S011_SN010_assign_value_regions_g2
-- and/or / if-expression values assigned to an existing local were folded into the only read (`print(b or a)`)
-- and the declaration `local x = 0` was left dangling
--@ configs: O0g2 O1g2 O2g2
--@ present: local x = 0
--@ present: x = if a then 1 else 2
--@ present: x = b or a
--@ absent: print(if
--@ absent: print(b or a)
local a, b = ...
local x = 0
x = a and 1 or 2
print(x)
x = if b then 3 else 4
print(x)
x = b or a
print(x)

--== S011_SN011_named_temp_not_merged_with_later_local_g2
-- problem 3: the metatable temporary was printed as `local tmp = {}` (named after `tmp`, declared later in the same
-- register) and the real `tmp` became `tmp2`
--@ configs: O0g2 O1g2 O2g2
--@ present: local r = mt + 1
--@ present: local tmp = r * 2
--@ present: print(r, tmp, #log)
--@ absent: local tmp = {}
--@ absent: tmp2
local log = {}
local mt = setmetatable({}, {__add = function(p, q) log[#log + 1] = "add" return 5 end})
local r = mt + 1
local tmp = r * 2
print(r, tmp, #log)

--== S011_SN012_call_temp_not_named_after_later_local_g2
-- problem 3: the call result `get()` is read twice by the compound assignment (a temporary that has to be printed
-- as a local); it was named `later` after the local declared afterwards in the same register
--@ configs: O0g2 O1g2
--@ present: local later = store.n
--@ present: print(later)
--@ absent: local later = get()
--@ absent: later2
local store = {n = 1}
local function get()
	return store
end
get().n += 5
local later = store.n
print(later)

--== S011_SN013_swap_in_loop_g2
-- guard: swap through a named local inside a loop
--@ configs: O0g2 O1g2
--@ present: local t = a
--@ present: a = b
--@ present: b = t + i
--@ present: print(a, b)
local a, b = 1, 2
for i = 1, 3 do
	local t = a
	a = b
	b = t + i
end
print(a, b)

--== S011_SN014_same_name_in_two_branches_g2
-- guard: a name declared in two sibling branches is reused, not numbered
--@ configs: O0g2 O1g2 O2g2
--@ present: local msg = "yes" .. tostring(x)
--@ absent: msg2
local x = ...
if x then
	local msg = "yes" .. tostring(x)
	print(msg)
else
	local msg = "no"
	print(msg)
end

--== S011_SN015_register_reuse_after_do_g2
-- guard: locals of consecutive do-blocks share registers but keep their own names
--@ configs: O0g2 O1g2 O2g2
--@ present: local a = select("#", ...) + 10
--@ present: local b = "x" .. #out
--@ present: local c = {select("#", ...)}
--@ present: local d = #out
--@ present: print(table.concat(out, ","), d)
local out = {}
do
	local a = select("#", ...) + 10
	out[#out + 1] = a * 2
end
local b = "x" .. #out
out[#out + 1] = b
do
	local c = {select("#", ...)}
	out[#out + 1] = #c
end
local d = #out
print(table.concat(out, ","), d)

--== S011_SN016_counter_accumulator_g2
-- guard: counters / accumulators keep compound assignments
--@ configs: O0g2 O1g2 O2g2
--@ present: local total = 0
--@ present: local count = 0
--@ present: total += v
--@ present: count += 1
--@ present: local avg = count > 0 and total / count or 0
local items = {3, 1, 4, 1, 5}
local total, count = 0, 0
for _, v in ipairs(items) do
	if v > 1 then
		total = total + v
		count += 1
	end
end
local avg = count > 0 and total / count or 0
print(total, count, avg)

--== S011_SN017_counter_accumulator_g0
--@ configs: O0g0 O1g0 O2g0
--@ present: v1 += v
--@ present: v2 += 1
local items = {3, 1, 4, 1, 5}
local total, count = 0, 0
for _, v in ipairs(items) do
	if v > 1 then
		total = total + v
		count += 1
	end
end
local avg = count > 0 and total / count or 0
print(total, count, avg)

--== S011_SN018_sum_with_default_g2
-- guard: default + accumulator on a parameter inside a loop
--@ configs: O0g2 O1g2
--@ present: init = init or 0
--@ present: init += v
--@ present: return init
local function sum(t, init)
	init = init or 0
	for _, v in ipairs(t) do
		init = init + v
	end
	return init
end
print(sum({1, 2, 3}), sum({4}, 10))

--== S011_SN019_unused_and_multi_locals_keep_names_g2
-- guard for the debug-name fix: an unused local and the locals of one `local a, b = ...` statement keep their names
--@ configs: O0g2 O1g2
--@ present: local unused = f()
--@ present: local first = 1
--@ present: local second = 2
local function f()
	return 1
end
local unused = f()
local first, second = 1, 2
print(first + second)

--== S011_SN020_while_counter_g2
-- guard: loop counter updated in the body, copied into another local on a break path
--@ configs: O0g2 O1g2 O2g2
--@ present: i += 1
--@ present: found = i
--@ present: print(i, found)
local i = 0
local found = nil
local list = {5, 7, 9}
while i < #list do
	i = i + 1
	if list[i] == 7 then
		found = i
		break
	end
end
print(i, found)

--== S011_SN021_local_assigned_in_branches_g2
-- `local kind` assigned on every branch of an if: the assignments were collapsed into an if-expression that was
-- folded into the only read, leaving `local kind = nil` dangling
--@ configs: O0g2 O1g2
--@ present: kind = "pos"
--@ present: kind = "neg"
--@ present: return kind .. "!"
--@ absent: local kind2
local function classify(n)
	local kind
	if n > 0 then
		kind = "pos"
	elseif n < 0 then
		kind = "neg"
	else
		kind = "zero"
	end
	return kind .. "!"
end
print(classify(1), classify(-1), classify(0))

--== S011_SN022_assign_from_temp_chain_g2
-- assignments to an existing local from calls / concatenations (MOVE from a temporary) stay assignments
--@ configs: O0g2 O1g2 O2g2
--@ present: name = string.upper(name)
--@ present: name ..= "!"
--@ present: print(name)
local name = tostring(select("#", ...))
name = string.upper(name)
name = name .. "!"
print(name)

--== S011_SN023_event_callback_params_g0
-- problem 4 (no debug info): parameters of callbacks of well-known Roblox events are named like the event's arguments
-- (was `function(arg1)`)
--@ configs: O0g0 O1g0 O2g0 O0g1 O1g1 O2g1
--@ present: workspace.ChildAdded:Connect(function(child)
--@ present: workspace.DescendantAdded:Connect(function(descendant)
--@ present: Players.PlayerAdded:Connect(function(player)
--@ absent: Connect(function(arg
local log = {}
local function signal(...)
	local args = {...}
	return {Connect = function(self, f) f(table.unpack(args)) return "conn" end}
end
local part = {Name = "Part", IsA = function(self, c) return c == "Part" end}
workspace = {ChildAdded = signal(part), DescendantAdded = signal(part)}
Players = {PlayerAdded = signal({Name = "p1"})}
workspace.ChildAdded:Connect(function(child)
	if child:IsA("Part") then
		log[#log + 1] = "child " .. child.Name
	end
end)
workspace.DescendantAdded:Connect(function(d)
	log[#log + 1] = "desc " .. d.Name
end)
Players.PlayerAdded:Connect(function(plr)
	log[#log + 1] = "player " .. plr.Name
end)
print(table.concat(log, ","))

--== S011_SN024_input_callback_params_g0
-- problem 4: `UserInputService.InputBegan:Connect(function(input, gameProcessed)` (was `arg1, arg2`)
--@ configs: O0g0 O1g0 O2g0 O0g1 O1g1 O2g1
--@ present: UserInputService.InputBegan:Connect(function(input, gameProcessed)
--@ present: if gameProcessed then
--@ present: input.KeyCode == Enum.KeyCode.E
--@ absent: Connect(function(arg
local log = {}
Enum = {KeyCode = {E = "E", Q = "Q"}}
UserInputService = {InputBegan = {Connect = function(self, f)
	f({KeyCode = "E"}, false)
	f({KeyCode = "Q"}, true)
end}}
UserInputService.InputBegan:Connect(function(input, processed)
	if processed then
		return
	end
	if input.KeyCode == Enum.KeyCode.E then
		log[#log + 1] = "E"
	end
end)
print(table.concat(log, ","))

--== S011_SN025_wait_and_or_values_g0
-- problem 4: `local Character = player.Character or player.CharacterAdded:Wait()` (was `local v1 = ...`)
--@ configs: O0g0 O1g0 O2g0 O0g1 O1g1 O2g1
--@ present: local Character = player.Character or player.CharacterAdded:Wait()
--@ present: local character = player.CharacterAdded:Wait()
--@ absent: local v1
local function signal(v)
	return {Wait = function(self) return v end}
end
player = {Character = nil, CharacterAdded = signal({Name = "char"})}
local Character = player.Character or player.CharacterAdded:Wait()
print(Character.Name, Character.Name)
local character = player.CharacterAdded:Wait()
print(character.Name, character.Name)

--== S011_SN026_pcall_results_g0
-- problem 4: `local success, result = pcall(f)` (was `local v1, v2 = pcall(...)`)
--@ configs: O0g0 O1g0 O2g0 O0g1 O1g1 O2g1
--@ present: local success, result = pcall(
--@ absent: local v1, v2
local function risky(n)
	if n > 1 then
		error("too big", 0)
	end
	return n * 2
end
local ok, res = pcall(risky, 1)
print(ok, res)
local ok2, err = pcall(risky, 5)
print(ok2, err)

--== S011_SN027_param_used_as_input_g0
-- problem 4: a parameter used with InputObject-only fields is named `input`
--@ configs: O0g0 O1g0 O0g1 O1g1
--@ present: (input)
--@ present: input.UserInputType
--@ absent: arg1
Enum = {UserInputType = {Keyboard = 1}, KeyCode = {E = 2}}
local function isKey(inp)
	return inp.UserInputType == Enum.UserInputType.Keyboard and inp.KeyCode == Enum.KeyCode.E
end
print(isKey({UserInputType = 1, KeyCode = 2}), isKey({UserInputType = 1, KeyCode = 3}))

--== S011_SN027_param_used_as_input_g0_O2_inline_body

--@ present: tbl.UserInputType == Enum.UserInputType.Keyboard
--@ present: tbl.KeyCode == Enum.KeyCode.E
-- R13: was `print(v1, tbl2.UserInputType`: the bytecode reads `print` before the first inlined body, whose reads of the
-- non-standard global `Enum` and of fields can run code (an environment getter, __index); the old spelling reads it
-- after `local v1 = ...`
--@ present: print2(v1, tbl2.UserInputType

-- problem 4: a parameter used with InputObject-only fields is named `input`
--@ configs: O2g0 O2g1
--@ absent: arg1
Enum = {UserInputType = {Keyboard = 1}, KeyCode = {E = 2}}
local function isKey(inp)
	return inp.UserInputType == Enum.UserInputType.Keyboard and inp.KeyCode == Enum.KeyCode.E
end
print(isKey({UserInputType = 1, KeyCode = 2}), isKey({UserInputType = 1, KeyCode = 3}))

--== S011_SN028_if_expression_keeping_old_value_g2
-- the if-statement form (SN021) is not used when a path keeps the variable's value: `v = if c then v else v + 1`
-- would print as `if c then v = v else v += 1 end`
--@ configs: O0g2 O1g2 O2g2
--@ present: v = v or 3
--@ present: v = if c then v else v + 1
--@ absent: 	v = v
local v, c = ...
v = v or 3
v = if c then v else v + 1
print(v)

--== S011_SN029_elseif_chain_assigning_local_g2
-- an if / elseif / else chain assigning a declared local on every path stays a statement (not an if-expression)
--@ configs: O0g2 O1g2 O2g2
--@ present: local m = 0
--@ present: elseif b then
--@ present: 	m = 2
--@ absent: if a then 1
local a, b = ...
local m = 0
if a then
	m = 1
elseif b then
	m = 2
else
	m = 3
end
print(m)

--== S011_SN030_inlined_calls_do_not_reuse_dead_local_g2
-- O2 inlines both calls of `sum` (not de-inlined: loop body). The second call's table argument lives in the register
-- of the first call's `init` after that local ended; it was printed as `init = {4}` (a dead `local init = nil` was
-- kept as the variable of the register)
--@ configs: O2g2
--@ absent: init = {4}
--@ present: = {4}
local function sum(t, init)
	init = init or 0
	for _, v in ipairs(t) do
		init = init + v
	end
	return init
end
print(sum({1, 2, 3}), sum({4}, 10))

--== DX_written_numeric_index_keeps_body_locals
--@ configs: O1g2 O2g2
--@ present: local scaled
local function run(n)
	for i = 1, n do
		i += 1
		local scaled = i * 10
		local shifted = scaled + 1
		print(shifted)
	end
end
run(3)

--== DX_single_generic_index_keeps_body_locals
--@ configs: O0g2 O1g2 O2g2
--@ present: local scaled
for k in {1, 2, 3, 4} do
	local scaled = k * 10
	local shifted = scaled + 1
	print(shifted)
end

--== S011_SN031_swap_temporaries_then_named_locals_g2
-- (names2, nm3 on BASE_v16j0) the two field reads of `t[i], t[j] = t[j], t[i]` stay temporaries since R057 (Lifter:emit
-- writes them out before the stores) and were given the store's pc instead of their own: initDebugName (nm3) then
-- correctly refused the name `a` for the temporary, but `local a, b = 1, 2` in the same registers could not start a
-- new variable (`v1 = 1` / `v1, b = b, v1`); before nm3 the temporary itself was named after `a`
--@ configs: O0g2 O1g2 O2g2
--@ present: local a = 1
--@ present: a, b = b, a
--@ present: print(t[1], t[2], t[3], a, b)
--@ absent: v1 = 1
--@ absent: local a = t[
local t = {1, 2, 3}
local i, j = 1, 3
t[i], t[j] = t[j], t[i]
local a, b = 1, 2
a, b = b, a
print(t[1], t[2], t[3], a, b)

--== S012_SF001_staged_constants_and_positive_flag
-- v16j (R047): an O2-inlined helper needs a staged predicate, not triple negation or `if not v1`.
--@ configs: O2g0 O2g1 O2g2
--@ present: local cond
--@ present: cond = false
--@ present: cond = true
--@ present: if cond then
--@ absent: not not
--@ absent: if not cond
--@ absent: state machine
local LOG = {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
local function T(x) LOG[#LOG + 1] = "T:" .. tostring(x) return x end
local function main(a0)
	if not (a0 <= 1) or T(false) then
		local s = string.format("%d-%s", math.floor(a0), tostring(a0 > 2))
		log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	elseif a0 == 0 then
		log("zero")
	else
		log("other")
	end
	log("after", a0)
end
main(3) main(-2) main(0) main(1)
print(table.concat(LOG, "\n"))

--== RD11_long_and_or
-- The trampoline before the last test used to introduce local cond, cond2.
--@ absent: local cond
--@ absent: state machine
--@ present: and
--@ present: or
local n = 0
function X() n += 1 end
local function f(a, b, c)
	if a and b or c then
		X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()X()
	end
end
f(true, true, false)
f(false, true, false)
f(true, false, true)
print(n)

--== S012_SF002_staged_dynamic_truth_conversion
-- v16j (R050): arbitrary helper results still need boolean conversion; only the synthetic flag is negated.
--@ configs: O2g0 O2g1 O2g2
--@ present: local cond
--@ present: cond = not not
--@ present: if cond then
--@ absent: not not not
--@ absent: if not cond
--@ absent: state machine
local LOG = {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
local function T(x) LOG[#LOG + 1] = "T:" .. tostring(x) return x end
local function main(a, b)
	if a or T(b) then
		local s = string.format("%d-%s", 7, tostring(b ~= nil))
		log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	elseif T(nil) then
		log("unreachable")
	else
		log("else")
	end
	log("after")
end
main(false, false) main(false, true) main(true, false)
main(nil, 0) main(nil, nil) main(false, "yes")
print(table.concat(LOG, "\n"))

--== S012_SF003_staged_boolean_comparison
-- v16j: a comparison already returns a boolean. Its metamethod runs after the helper's logging, once.
--@ configs: O2g0 O2g1 O2g2
--@ present: local cond
--@ present: if cond then
--@ absent: not not
--@ absent: if not cond
--@ absent: state machine
local LOG = {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
local function T(a) LOG[#LOG + 1] = "compare-next" return a end
local MT = {__le = function(a, b) log("compare", a.n, b.n) return a.n <= b.n end}
local function V(n) return setmetatable({n = n}, MT) end
local function main(skip, a, b)
	if skip or T(a) <= b then
		local s = string.format("%d-%s", 7, tostring(skip))
		log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	elseif skip == nil then
		log("nil")
	else
		log("else")
	end
	log("after")
end
main(false, V(1), V(2)) main(false, V(3), V(2)) main(true, V(3), V(2))
main(nil, 0/0, 1) main(false, 2, 2)
print(table.concat(LOG, "\n"))

--== S012_SF004_resolved_break_stays_structured
-- v16j (RF01): recover the loop-exit edge as a normal if/break without a flag or dispatcher.
--@ present: break
--@ absent: state machine
--@ absent: _pc
--@ absent: local cond
local LOG = {}
local function run(stop)
	local n = 0
	for i = 1, 4 do
		if (i == stop) and (5 > 1) then
			break
		end
		n += i
		LOG[#LOG + 1] = n
	end
	LOG[#LOG + 1] = "end:" .. n
end
run(1) run(3) run(9)
print(table.concat(LOG, ","))

--== S012_SF005_condition_name_collision
-- v16j (R047): a real parameter called cond must keep its binding; the synthetic flag uses cond2.
--@ configs: O2g2
--@ present: local cond2
--@ present: if cond2 then
--@ absent: if not cond2
--@ absent: not not
--@ absent: state machine
local LOG = {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
local function T(x) LOG[#LOG + 1] = "T:" .. tostring(x) return x end
local function main(cond, a0)
	if not (a0 <= 1) or T(false) then
		local s = string.format("%d-%s", math.floor(a0), tostring(a0 > 2))
		log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	elseif a0 == 0 then
		log("zero")
	else
		log("other")
	end
	log("after", cond, a0)
end
main("original", 3) main("unchanged", 0)
print(table.concat(LOG, "\n"))

--== S012_SF006_staging_preserves_unrelated_condition_regions
-- v16j (RF12): only the large shared body needs a flag; retain the ordinary neighboring small regions.
--@ configs: O2g2
--@ present: local cond
--@ present: if cond then
--@ present: if small then
--@ absent: cond = not not
--@ absent: state machine
local LOG = {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
local function T(label, x) LOG[#LOG + 1] = label .. ":" .. tostring(x) return x end
local function main(a0, small)
	if a0 == 1 or T("before", small) then
		log("small-before", a0)
	end
	if not (a0 <= 1) or T("large", false) then
		local s = string.format("%d-%s", math.floor(a0), tostring(a0 > 2))
		log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	elseif a0 == 0 then
		log("zero")
	else
		log("other")
	end
	if a0 == 0 or T("after", small) then
		log("small-after", a0)
	end
	log("after", a0)
end
main(3, false) main(-2, true) main(0, 0) main(1, nil)
print(table.concat(LOG, "\n"))

--== S013_M001_live_local_refusal_reanalyzed_before_recovery
-- v16j merge (names x fallback): with -g2, names keeps a value region that assigns a live debug local as statements
-- (`if c then v4 = a else v4 = b end`). Here that leaves a condition with one resolved exit (`(v4 == 6) and (3 > 4)`
-- folds to `v4 == 6 and false`) that ordinary structuring cannot express; names then analyzes the function again
-- with the region collapsed (`v4 = if v4 == 6 then 8 else 8`). Combined with fallback's single-exit recovery, the
-- recovery structured the refused version first and printed `if v4 ~= 6 then end` + `v4 = 8`, which neither
-- component prints. The second analysis must come before the loop-exit / single-exit recoveries (analyzeProto).
--@ configs: O1g2 O2g2
--@ absent: if v4 ~= 6 then
--@ present: v4 = if v4 == 6 then 8 else 8
local v4 = 9
local g8 = 0
while g8 < 1 do
	g8 += 1
	v4 = if (v4 == 6) and (3 > 4) then g8 else 8
	v4 += 1
end
print(v4)

--== S014_SF001_self_alias_keeps_method_sugar
-- v16k fix-self: at -O1+ `local signal = self` has no instruction (the alias shares self's register). A `:` method
-- that captures it must read it through the source's alias name, declared before the definition, and keep the `:`
-- sugar (not `function node.Disconnect(self2)`).
--@ configs: O0g2 O1g2 O2g2
--@ present: local signal = self
--@ present: function node:Disconnect()
--@ present: if signal._head == node then
--@ present: signal._head = node.next
--@ absent: self2
local Signal = {}
Signal.__index = Signal
function Signal.new()
	return setmetatable({}, Signal)
end
function Signal:Connect(fn)
	local node = {fn = fn, next = self._head}
	self._head = node
	local signal = self
	function node:Disconnect()
		if signal._head == node then
			signal._head = node.next
		end
	end
	return node
end
local s = Signal.new()
local c = s:Connect(print)
c:Disconnect()
print(s._head == nil, c._head)

--== S014_SF002_self_alias_both_selves
-- v16k fix-self: the method uses its own self and the alias of the outer self: two distinct names, `:` kept.
--@ configs: O0g2 O1g2 O2g2
--@ present: local pool = self
--@ present: function item:release()
--@ present: self.alive = false
--@ present: return self.tag, pool.count
--@ absent: self2
local Pool = {}
Pool.__index = Pool
function Pool:add(tag)
	local item = {tag = tag, alive = true}
	self.count = (self.count or 0) + 1
	local pool = self
	function item:release()
		self.alive = false
		pool.count -= 1
		return self.tag, pool.count
	end
	return item
end
local p = setmetatable({count = 0}, Pool)
local a = p:add("a")
print(a:release())
print(p.count, a.alive)

--== S014_SF003_self_alias_through_upvalue
-- v16k fix-self: the alias reaches the method as an upvalue of a plain closure (captured by value all the way): the
-- closure declares the alias before the definition, the method keeps `:`.
--@ configs: O0g2 O1g2 O2g2
--@ present: local owner = self
--@ present: function t:get()
--@ present: return owner.name, self.v, self == t
--@ absent: self2
local Obj = {}
Obj.__index = Obj
function Obj:maker()
	local owner = self
	return function(v)
		local t = {v = v}
		function t:get()
			return owner.name, self.v, self == t
		end
		return t
	end
end
local o = setmetatable({name = "obj"}, Obj)
local mk = o:maker()
print(mk(10):get())

--== S014_SF004_self_alias_shared_in_scope
-- v16k fix-self: several methods in the same open scope (also in a nested block) share one alias declaration.
--@ configs: O0g2 O1g2 O2g2
--@ present: local store = self
--@ present: function t:put(k, v)
--@ present: function t:get(k)
--@ present: return store.data[k], self.count
--@ absent: local store2
--@ absent: self2
local Store = {}
Store.__index = Store
function Store:open(t, n)
	local store = self
	function t:put(k, v)
		store.data[k] = v
		self.count = (self.count or 0) + 1
	end
	if n > 0 then
		function t:get(k)
			return store.data[k], self.count
		end
	end
	return t
end
local s = setmetatable({data = {}}, Store)
local h = s:open({}, 1)
h:put("a", 1)
print(h:get("a"))

--== S014_SF005_self_alias_nested_methods
-- v16k fix-self: a method inside a method, each capturing an alias of its enclosing self.
--@ configs: O0g2 O1g2 O2g2
--@ present: local outer = self
--@ present: local inner = self
--@ present: function t:mid(u)
--@ present: function u:leaf()
--@ present: return outer.name, inner.name, self.name
--@ absent: self2
local C = {}
C.__index = C
function C:build(t)
	local outer = self
	function t:mid(u)
		local inner = self
		function u:leaf()
			return outer.name, inner.name, self.name
		end
		return u
	end
	return t
end
local c = setmetatable({name = "c"}, C)
print(c:build({name = "t"}):mid({name = "u"}):leaf())

--== S015_SR1_01_vararg_method_sugar
-- read1 RD3: Luau starts the parameters' debug ranges after PREPVARARGS (pc 1): vararg methods lost `:` and `self`
-- (base: `function Signal.Fire(arg1, ...)` / `arg1.fired`)
--@ configs: O0g2 O1g2 O2g2
--@ present: function Signal:Fire(...)
--@ present: self.fired = (self.fired or 0) + 1
--@ absent: arg1
local Signal = {}
Signal.__index = Signal
function Signal:Fire(...)
	self.fired = (self.fired or 0) + 1
	return select("#", ...)
end
local s = setmetatable({}, Signal)
print(s:Fire(1, 2), s:Fire(), s.fired)

--== S015_SR1_03_local_self
-- read1 RD4: `local self = ...` kept its name (base: `self2`, AVOID contained `self`)
--@ configs: O0g2 O1g2 O2g2
--@ present: local self = setmetatable(
--@ present: self.hp = hp
--@ present: return self
--@ absent: self2
local Npc = {}
Npc.__index = Npc
function Npc.new(name, hp)
	local self = setmetatable({}, Npc)
	self.name = name
	self.hp = hp
	return self
end
local n = Npc.new("a", 3)
print(n.name, n.hp)

--== S015_SR1_04_self_alias_vararg_method_guard
-- read1 RD3 + RD4 safety: more `:` sugar (vararg methods) and variables printed `self` must not reopen bug 1 (fix_self,
-- regress R072_*): an alias of self captured by a `:` method is re-created (`local signal = self` / `local me = self`)
-- or the sugar is dropped, never read through the method's own self
--@ configs: O0g2 O1g2 O2g2
--@ present: function Signal:Connect(fn, ...)
--@ present: local me = self
local Signal = {}
Signal.__index = Signal
function Signal:Connect(fn, ...)
	local node = {fn = fn, next = self._head, n = select("#", ...)}
	self._head = node
	local signal = self
	function node:Disconnect(...)
		if signal._head == node then
			signal._head = node.next
		end
		return select("#", ...)
	end
	return node
end
local s = setmetatable({}, Signal)
local a = s:Connect(print, 1, 2)
print(a:Disconnect(1), s._head == nil, a.n)
local obj = {}
function obj.make(...)
	local self = {tag = {}, v = select("#", ...)}
	local me = self
	function self.tag:get(...)
		return me.v + select("#", ...), self == me
	end
	return self
end
local o = obj.make(1, 2, 3)
print(o.tag:get(9))

--== S015_SR1_05_underscore_local
-- read1 RD10: `local _, n = ...` (base: `local v1, n`; sanitize maps `_` to nil)
--@ configs: O0g2 O1g2 O2g2
--@ present: local _, n = string.gsub(
--@ absent: local v1, n
local function countVowels(s)
	local _, n = string.gsub(s, "[aeiou]", "")
	return n
end
print(countVowels("banana"), countVowels("sky"))

--== S015_SR1_06_underscore_only_when_never_read
-- read1 RD10 safety: a `_` that is read, assigned or captured keeps a unique name; `_` declarations in nested blocks
--@ configs: O0g2 O1g2 O2g2
--@ present: local _, cnt = string.gsub(
--@ absent: return _
local function readUnderscore(x)
	local _ = x * 2
	return _ + 1
end
local function assignUnderscore(x)
	local _, m = string.gsub(x, "a", "b")
	_ = m .. "!"
	return _
end
local function capturedUnderscore(x)
	local _, k = x, x + 1
	return function()
		return _, k
	end
end
local function nested(list)
	local out = {}
	for i = 1, #list do
		local _, cnt = string.gsub(list[i], "%d", "")
		if cnt > 0 then
			local _, more = string.gsub(list[i], "x", "")
			out[#out + 1] = cnt + more
		end
	end
	return table.concat(out, ",")
end
print(readUnderscore(4), assignUnderscore("abc"), capturedUnderscore(5)())
print(nested({"a1x", "b", "22xx"}))

--== S015_SR1_07_underscore_global_with_discard_local
-- read1 RD10 + RR1_01: no local is printed `_` when the chunk uses a global `_` (flattened scopes would hide it)
--@ configs: O0g2 O1g2 O2g2 O0g0 O1g1
--@ absent: local _,
_ = "G"
local function f(s)
	do
		local _, n = string.gsub(s, "a", "")
		print(n)
	end
	return _
end
print(f("banana"))

--== S015_SR1_08_argN_nested_params
-- read1 RD14: parameters without debug names are arg1, arg2, ... in every function (they may shadow an enclosing
-- function's argN that the new function never refers to); a captured outer arg1 forces `arg1_2` (base: `arg12`)
--@ configs: O0g0 O1g0 O0g1 O1g1
--@ present: (arg1)
--@ present: (arg1_2)
--@ absent: arg12
local function outer(a, b)
	local function inner(x)
		return x + 1
	end
	local function adder(y)
		return y + a
	end
	local function deep(z)
		return function(w)
			return z + w + b
		end
	end
	return inner(a) + inner(b) + adder(b) + deep(1)(2)
end
print(outer(1, 2))

--== S015_SR1_09_argN_twelfth_param
-- read1 RD14: a real 12th parameter stays `arg12`; numbered copies of a name ending in a digit use `_` (arg1_2)
--@ configs: O0g1 O1g1
--@ present: arg11, arg12)
--@ present: function(arg1_2)
local function many(p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12)
	return function(q)
		return q + p1 + p12
	end
end
print(many(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)(100))

--== S015_SR1_10_argN_never_hides_deinlined_outer_local_function
-- read1 RD14 safety: an argN parameter must not take the name of an enclosing local function that a de-inlined call
-- in the new function reaches by name (Printer:expr "outerlocal", no upvalue): FuncCtx:canShadow checks the enclosing
-- functions' closure variables. Without that check (probe work/probe_no_closurevars_check.luau) O2g1 prints
-- `local function inner(arg1) return arg1(arg1) + 1 end` -> ERROR attempt to call a number value.
--@ configs: O2g1 O2g0 O1g1 O1g0 O0g1
--@ absent: return arg1(arg1)
X, Y, Z = 5, 1, 2
local function outer()
	local function arg1(x)
		local t = {x, x * 2}
		return t[2] + #t
	end
	local function inner(y)
		return arg1(y) + 1
	end
	local function inner2(y, z)
		return arg1(y) + arg1(z)
	end
	return inner(X), inner2(Y, Z), inner
end
local a, b, f = outer()
print(a, b, f(7))

--== S015_SR1_11_underscore_in_mixed_multiple_assignment
-- read1 RD10 safety: a statement that assigns an existing variable and declares a new `_` (`local _` + `a, _ = f()`);
-- cand_7787ad5c printed the hidden `_` target as `__R2` (a global write; probe work/probes/g_underscore_anynew.luau)
--@ configs: O0g2 O1g2 O2g2
--@ absent: __R2 = f()
local function f()
	return 1, 2
end
local function g(cond)
	do
		local a = 10
		print(a)
	end
	if cond then
		local b, _ = f()
		print(b)
	end
	return rawget(getfenv(), "__R2")
end
print(g(true))

--== S016_RD5_parameter_fields
--@ configs: O0g2 O1g2 O2g2
--@ present: {x = x, y = y}
--@ absent: node.x = x
local function mk(x, y)
	local node = {x = x, y = y}
	return node
end
local ok, node = pcall(mk, 1, 2)
print(ok, node.x, node.y)

--== S016_RD5_error_argument
--@ configs: O0g2 O1g2 O2g2
--@ present: error({code = x, message = "bad"})
--@ absent: local error2 = error
local function fail(x)
	error({code = x, message = "bad"})
end
local ok, err = pcall(fail, 3)
print(ok, err.code, err.message)

--== S016_RD5_metatable_argument
--@ configs: O0g2 O1g2 O2g2
--@ present: {__index = Base}
--@ absent: tbl.__index = Base
local function derive(Base)
	return setmetatable({}, {__index = Base})
end
local ok, derived = pcall(derive, {value = 12})
print(ok, derived.value)

--== S016_RD6_upvalue_compound
--@ configs: O0g2 O1g2 O2g2
--@ present: STATS.bumps += 1
--@ present: STATS.total += delta
--@ absent: = STATS
local STATS = {bumps = 0, total = 0}
local function bump(delta)
	STATS.bumps += 1
	STATS.total += delta
	return STATS.total
end
print(pcall(bump, 2))
print(pcall(bump, 3))
print(STATS.bumps, STATS.total)

--== S016_RD6_import_compound
--@ configs: O1g2 O2g2
--@ present: math.read2Bumps += delta
math.read2Bumps = 0
local function bump(delta)
	math.read2Bumps += delta
end
print(pcall(bump, 3), math.read2Bumps)

--== S016_RD6_numeric_key
-- O0 has a separate two-use key temporary between the load and update.
--@ configs: O1g2 O2g2
--@ present: STATS[1] += delta
local STATS = {0}
local function bump(delta)
	STATS[1] += delta
	return STATS[1]
end
print(pcall(bump, 2))
print(pcall(bump, 3))

--== S016_RD7_setmetatable_prediction
--@ configs: O1g2 O2g2
--@ present: setmetatable({}, Npc)
--@ absent: _ = nil
local Npc = {}
Npc.__index = Npc
function Npc.new(name, hp)
	local self = setmetatable({}, Npc)
	self.name = name
	self.hp = hp
	return self
end
local n = Npc.new("a", 3)
print(n.name, n.hp)

--== S016_RD7_setmetatable_array_prediction
--@ configs: O1g2 O2g2
--@ present: setmetatable({}, mt)
--@ absent: setmetatable({nil
local mt = {}
local function make(a, b)
	local t = setmetatable({}, mt)
	t[1] = a
	t[2] = b
	return t
end
local ok, t = pcall(make, 3, 4)
print(ok, #t, t[1], t[2])

--== S016_R1_duplicate_template_literal
--@ configs: O0g2 O1g2 O2g2
--@ present: {a = 1, a = 2, e = 3}
local t = {a = 1, a = 2, e = 3}
t.b = 4
local result = {}
for k, v in pairs(t) do
	result[#result + 1] = k .. "=" .. v
end
print(table.concat(result, ","))

--== S017_SR1_12_nested_split_keeps_source_names_r4b_seed137
-- read1 AH readability guard (lead 05:08): the AH hybrid without carriesOut (work/cand_814c703c.luau) changed 267/604
-- fuzz_r4b outputs (results/read1-v8a/rdcompare_prev.txt), losing source names: in this program (fuzz_r4b seed 137)
-- `local queue = {25, -10, guard, 25}` became an assignment to a reused variable. a533ab61 and c103e4c0 keep it.
--@ configs: O0g2 O1g2
--@ present: local queue = {25, -10, guard, 25}
--!strict
local LOG = {}
local function fmt(v: any): string
	local t = typeof(v)
	if t == "number" then
		if v ~= v then
			return "nan"
		end
		if v == math.floor(v) and math.abs(v) < 2 ^ 53 then
			return string.format("%d", v)
		end
		return string.format("%.17g", v)
	elseif t == "string" then
		return "\"" .. (string.gsub(v, "[^ -~]", function(c)
			return "\\" .. string.byte(c)
		end)) .. "\""
	elseif t == "table" then
		local mt = getmetatable(v)
		if type(mt) == "table" and rawget(mt, "__tostring") then
			return tostring(v)
		end
		local id = rawget(v, "id")
		return if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
	elseif t == "nil" or t == "boolean" then
		return tostring(v)
	end
	return t
end
local function log(...)
	local n = select("#", ...)
	local parts = table.create(n)
	for i = 1, n do
		parts[i] = fmt((select(i, ...)))
	end
	LOG[#LOG + 1] = table.concat(parts, " ")
end
local function E(e: any): string
	if type(e) == "table" then
		local mt = getmetatable(e)
		if type(mt) == "table" and rawget(mt, "__tostring") then
			return "obj:" .. tostring(e)
		end
		return "tbl:" .. tostring(rawget(e, "code")) .. ":" .. tostring(rawget(e, "message"))
	end
	return (string.gsub(tostring(e), "^[^\n]-:%d+: ", ""))
end
local function R(ok: boolean, ...): ...any
	if ok then
		return ok, ...
	end
	return ok, E((...))
end
local function sortedKeys(t: {[any]: any}): {any}
	local keys = {}
	for k in pairs(t) do
		table.insert(keys, k)
	end
	table.sort(keys, function(a, b)
		return tostring(a) < tostring(b)
	end)
	return keys
end
local SEED = 12345
local function rand(n: number): number
	SEED = (SEED * 1103515245 + 12345) % 2147483648
	return SEED % n + 1
end
export type Callback = (number, string?) -> ()
type Map<K, V> = {[K]: V}
local STATS = {bumps = 0, total = 0}
local idCounter = 0
local TALLY = {}
local function firstOr(list, default)
	return list[1] or default
end
local function trim(s)
	return s:match("^%s*(.-)%s*$") or s
end
local function getOr(map, key, default)
	local v = map[key]
	if v == nil then
		return default
	end
	return v
end
local damageText = function(amount, crit)
	if crit then
		return `CRIT {amount}!`
	end
	return tostring(amount)
end
local function nextId()
	idCounter += 1
	return idCounter
end
local function percent(part: number, whole: number): number
	if whole == 0 then
		return 0
	end
	return math.floor(part / whole * 100)
end
local function isBlank(s: string): boolean
	return s:match("^%s*$") ~= nil
end
local Signal = {}
Signal.__index = Signal
local nextConnectionId = 0
function Signal.new(name: string?)
	return setmetatable({_name = name or "signal", _byId = {}, _order = {}, fired = 0}, Signal)
end
function Signal:Connect(fn)
	nextConnectionId += 1
	local id = nextConnectionId
	self._byId[id] = fn
	table.insert(self._order, id)
	local signal = self
	return {
		Connected = true,
		Disconnect = function(conn)
			conn.Connected = false
			signal._byId[id] = nil
		end,
	}
end
function Signal:Once(fn)
	local conn
	local fired = false
	conn = self:Connect(function(...)
		if fired then
			return
		end
		fired = true
		conn:Disconnect()
		return fn(...)
	end)
	return conn
end
function Signal:Fire(...)
	self.fired += 1
	local args = table.pack(...)
	for _, id in ipairs(table.clone(self._order)) do
		local fn = self._byId[id]
		if fn then
			fn(table.unpack(args, 1, args.n))
		end
	end
end
function Signal:DisconnectAll()
	table.clear(self._byId)
	table.clear(self._order)
end
function Signal:Count(): number
	local c = 0
	for _, id in ipairs(self._order) do
		if self._byId[id] then
			c += 1
		end
	end
	return c
end
local Truck = {}
Truck.__index = Truck
Truck.instances = 0
function Truck.new(name, range)
	local self = setmetatable({}, Truck)
	self.name = name
	Truck.instances += 1
	self.id = Truck.instances
	self.range = range
	self.visible = false
	self.enabled = true
	return self
end
function Truck:resolve()
	local function checkInput(value: any, kind: string?): (boolean, string?)
		if not value then
			return false, "missing"
		end
		if type(value) ~= "number" then
			return false, "type"
		end
		if value < 0 or value > 100 then
			return false, "range"
		end
		return true
	end
	log("checkInput", checkInput("5", "mud"))
	log("checkInput", checkInput("5", "mud"))
	do
		local ok, why = checkInput(nil, nil)
		if not ok and why then
			log("rejected", why)
		elseif ok then
			log("accepted")
		end
	end
	if -(3 % 100) == percent(16, 7) then
		local guard = 0
		while guard < 2 and (guard > guard or guard == 0) do
			guard += 1
			log("L0", guard == nextId(), tostring(guard), ("ünïcödé"):sub(2, 6) .. ("\u{20AC}5"):upper())
			local jobs = {}
			for i = 1, 2 do
				local elapsed = math.max(i, guard)
				if i == 2 then
					elapsed += 1
				end
				jobs[i] = function(arg)
					return guard + elapsed + i
				end
				elapsed *= 2
			end
			for _, f in ipairs(jobs) do
				log("cb", f(4))
			end
			if "Potion" == "Hello" then
				log("case", "Hello", 0)
			elseif "Potion" == "running" then
				log("case", "running", 1)
			elseif "Potion" == "boss" then
				log("L1", guard, getOr({idle = 50, alpha = 1000, beta = guard}, "\u{1F600}", guard) > guard * 1000)
			elseif "Potion" == "north" then
				log("case", "north", 3)
			elseif "Potion" == "alpha" then
				local amount: number = -guard
			elseif "Potion" == "idle" then
				log("L2", guard, 8 < guard, guard > guard)
			elseif "Potion" == "quest" then
				log("case", "quest", 6)
			end
		end
		local queue: {number} = {25, -10, guard, 25}
		local function canUse(value: any, kind: string?): (boolean, string?)
			if not value then
				return false, "missing"
			end
			if type(value) ~= "number" then
				return false, "type"
			end
			if value ~= value then
				return false, "nan"
			end
			return true
		end
		log("canUse", canUse(nil, "ice"))
		log("canUse", canUse(0/0, "ice"))
		log("canUse", canUse(885, "ice"))
		do
			local ok, why = canUse(0/0, "ice")
			if not ok and why then
				log("rejected", why)
			elseif ok then
				log("accepted")
			end
		end
	elseif damageText(25 + -10, -2 <= 20) == "Shield" then
		for j = 1, 5 do
			local size = j
			local function refresh(remaining, weight): number
				local function canUse(value: any, kind: string?): (boolean, string?)
					if not value then
						return false, "missing"
					end
					if type(value) ~= "number" then
						return false, "type"
					end
					if value < 0 or value > 100 then
						return false, "range"
					end
					if kind ~= nil and kind ~= "fire" and kind ~= "ice" then
						return false, "kind:" .. tostring(kind)
					end
					if kind == "ice" and value % 2 == 1 then
						return false, "odd ice"
					end
					return true
				end
				log("canUse", canUse("5", "ice"))
				log("canUse", canUse("5", nil))
				log("canUse", canUse(1802, "mud"))
				log("canUse", canUse(-14, nil))
				log("canUse", canUse(0/0, "fire"))
				do
					local ok, why = canUse(0/0, "ice")
					if not ok and why then
						log("rejected", why)
					elseif ok then
						log("accepted")
					end
				end
				local loops = 0
				while isBlank("beta" .. "north") and loops < 3 do
					loops += 1
					local text = "\xff\x00\x7f"
					log("L3", text, size)
				end
				local tries = 0
				repeat
					tries += 1
					local slot = loops
					local costs = {}
				until slot > 50 or tries >= 3
				return remaining
			end
			log("refresh", refresh(-5, getOr({}, "\xff\x00\x7f", j)), 4)
			log("L4", not (size <= size))
			local attempts = 0
			while attempts < 4 and (j <= attempts or attempts == 0) do
				attempts += 1
				local function scale(combo, level, offset)
					offset = (offset * 2 + combo) % 256
					local ready = 3 > attempts
					return offset
				end
				log("scale", scale(size, percent(size, j), size * attempts), 1_000)
				log("scale", scale(j, size, self.range), 16)
				log("scale", scale(j - 1000, size, nextId()), 255)
				self.visible, self.enabled = self.enabled, self.visible
				log("fswap", self.visible, self.enabled)
				local chunks = {}
				for i = 1, 1 do
					table.insert(chunks, "a,b,,c")
				end
				log("joined", table.concat(chunks, "|"), #chunks)
			end
		end
		local progress = getOr({gamma = 255, alpha = 1000, Sword = 1000}, "loot", 3 > 10 and 3 or -1 * 7)
	else
		log("L5", math.min(0xFF, -10), string.rep("fire", 1):sub(3, -1), 10)
	end
	local chunks = {}
	for n = 1, 1 do
		table.insert(chunks, "alpha")
	end
	log("joined", table.concat(chunks, ""), #chunks)
	return 25
end
function Truck:compute(changed, display)
	log("L6", self.name, string.len(display), string.len(display))
	local pieces = {}
	for i = 1, 2 do
		table.insert(pieces, `€ {i} | {display}`)
	end
	log("joined", table.concat(pieces, "\n"), #pieces)
	log("L7", display, display < table.concat(pieces, ","))
	local results = {4 * 7, self:resolve(), 0 - 8, 12 + 50}
	return self.range
end
function Truck:tickle(speed, index)
	log("h8", damageText(-speed, index > index), index * index)
	if isBlank(tostring(index)) then
		return 20 == 3 * 16
	end
	self.visible, self.enabled = self.enabled, self.visible
	log("fswap", self.visible, self.enabled)
	log("h8", nextId(), if speed ~= speed then index else 1000)
	index, speed = speed, index
	log("swap", index, speed)
	return isBlank("running")
end
function Truck:isA(class): boolean
	local mt = getmetatable(self)
	while mt do
		if mt == class then
			return true
		end
		mt = getmetatable(mt)
		if mt then
			mt = mt.__index
		end
	end
	return false
end
local unit = Truck.new("Dax", 255)
log("m8", unit:resolve())
log("L8", 255 - 7, trim(tostring(255 <= 7)), unit.id)
do
	local producer = coroutine.create(function(a: number, tag: string)
		local received = {}
		for i = 1, 2 do
			local got = coroutine.yield(a + i, tag)
			table.insert(received, tostring(got))
		end
		return table.concat(received, ",")
	end)
	log("resume", coroutine.resume(producer, 5, "p"))
	log("status", coroutine.status(producer))
	local step = 0
	while coroutine.status(producer) == "suspended" do
		step += 1
		log("resume", step, coroutine.resume(producer, step * 10))
	end
	log("dead", coroutine.status(producer), R(coroutine.resume(producer)))
	local gen = coroutine.wrap(function(...)
		local args = {...}
		for i = #args, 1, -1 do
			local ok, err = pcall(function()
				if args[i] == 0 then
					error("zero", 0)
				end
				coroutine.yield(args[i])
			end)
			if not ok then
				coroutine.yield("err:" .. E(err))
			end
		end
		return "end"
	end)
	log("gen", gen(3, 0, 2), gen(), gen(), gen())
	local yieldable = coroutine.wrap(function()
		coroutine.yield(coroutine.isyieldable())
		return "done"
	end)
	log("yieldable", yieldable(), yieldable())
	local c = coroutine.create(function() coroutine.yield(1) end)
	coroutine.resume(c)
	log("close", coroutine.close(c), coroutine.status(c))
end
local function scenario0(owner)
	local picked = -5 == 16 and ("ünïcödé"):sub(1, 2) or 12
	log("andor", picked)
	local speed = getOr({Potion = 2}, (" padded "):sub(3, 4), if 12 <= 5 then 1000 else 50)
	local changed: boolean = (if speed == speed then speed else speed) == speed
	local parts = {}
	for i = 1, 1 do
		table.insert(parts, trim(` | {1000}n={speed}€ {changed}`))
	end
	log("joined", table.concat(parts, ""), #parts)
	log("L9", speed > speed // 10, "running")
	return speed
end
log("L10", math.abs(12) >= unit:resolve(), (if -5 < 16 then "fire" else "world") == "idle", 10)
local quotient, remainder = unit:compute(12 > 1000, "%s=%s") // 4, 8 % 3
log("divmod", quotient, remainder)
log("L11", remainder > quotient)
local function check(slot, value)
	log("L12", unit.enabled)
	if -10 >= 1 then
		return unit.id
	end
	return value
end
log("check", check(remainder, quotient), remainder)
log("check", check(quotient, unit.id), 2)
log("scenario0", R(pcall(scenario0, unit)))
log("scenario0", R(pcall(scenario0, unit)))
log("stats", STATS.bumps, STATS.total, idCounter, #sortedKeys(TALLY))
print(table.concat(LOG, "\n"))

--== S018_ST_R6_replaced_library_keeps_parens
-- R6: math.max replaced by the program -> the source's truncation parens are required at every level
--@ configs: O1g2 O2g2
--@ present: (math.max(a, b))
math.max = function(...) return ... end
local function P(a, b) print(a, (math.max(a, b))) end
local V = {1, 2}
P(V[1], V[2])

--== S018_ST_R6_loadstring_keeps_parens
-- R6: tonumber replaced by loadstring'd code (no visible write) -> parens required
--@ configs: O1g2 O2g2
--@ present: (tonumber(s))
loadstring("tonumber = function(s) return 1, 2 end")()
local function P(s) return 0, (tonumber(s)) end
local V = {"7"}
print(select("#", P(V[1])), P(V[1]))

--== S020_SR1_13_ctor_items_local_keeps_name
-- read1 backlog RDB1: a debug local that starts after a constructor's item stores / a closure's CAPTUREs (or AT
-- a `local function`'s closure) keeps its source name when the register held another variable (probe BLP01_loop_ctor_items,
-- work/bl/probes/p1_kinds.luau; a66c09b7 and k5 reuse the old variable).
--@ configs: O0g2 O1g2 O2g2
--@ present: local t = {i, i * 2, KC}
--@ absent: v1 = {i, i * 2, KC}
local CT = {0, 0, 0}
local KC = 0
local function K(k) KC += 1 return k end
for i = 1, 2 do
	CT[K(1)] += i
	local t = {i, i * 2, KC}
	print(#t, t[1], t[3])
end
print(CT[1], KC)

--== S020_SR1_14_ctor_fields_local_keeps_name
-- read1 backlog RDB1: a debug local that starts after a constructor's item stores / a closure's CAPTUREs (or AT
-- a `local function`'s closure) keeps its source name when the register held another variable (probe BLP02_loop_ctor_fields,
-- work/bl/probes/p1_kinds.luau; a66c09b7 and k5 reuse the old variable).
--@ configs: O0g2 O1g2 O2g2
--@ present: local cfg = {name = "n" .. i, size = i * 3}
--@ absent: v1 = {name
local CT = {0, 0, 0}
local KC = 0
local function K(k) KC += 1 return k end
for i = 1, 2 do
	CT[K(2)] += i
	local cfg = {name = "n" .. i, size = i * 3}
	print(cfg.name, cfg.size)
end
print(CT[2], KC)

--== S020_SR1_15_local_function_with_capture_keeps_name
-- read1 backlog RDB1: a debug local that starts after a constructor's item stores / a closure's CAPTUREs (or AT
-- a `local function`'s closure) keeps its source name when the register held another variable (probe BLP03_loop_closure_capture,
-- work/bl/probes/p1_kinds.luau; a66c09b7 and k5 reuse the old variable).
--@ configs: O0g2 O1g2 O2g2
--@ present: local function show()
--@ present: out[#out + 1] = show
--@ absent: function v1()
local CT = {0, 0, 0}
local KC = 0
local function K(k) KC += 1 return k end
local out = {}
for i = 1, 3 do
	CT[K(3)] += 1
	local function show() return "i=" .. i end
	out[#out + 1] = show
end
print(out[1](), out[3](), CT[3])

--== S020_SR1_16_recursive_local_function_keeps_name
-- read1 backlog RDB1: a debug local that starts after a constructor's item stores / a closure's CAPTUREs (or AT
-- a `local function`'s closure) keeps its source name when the register held another variable (probe BLP04_nested_if_local_function_rec,
-- work/bl/probes/p1_kinds.luau; a66c09b7 and k5 reuse the old variable).
--@ configs: O0g2 O1g2 O2g2
--@ present: local function fact(n)
--@ present: n * fact(n - 1)
--@ absent: function v1(n)
local CT = {0, 0, 0}
local KC = 0
local function K(k) KC += 1 return k end
local function main(a)
	CT[K(1)] += a
	if a > 0 then
		local function fact(n) if n <= 1 then return 1 end return n * fact(n - 1) end
		print(fact(a + 2))
	end
	return CT[1]
end
print(main(2), main(-1))

--== RD_SV16_branch_constructor_local_keeps_name
-- The unused constructor should retain its debug name after the branch test.
--@ configs: O0g2 O1g2
--@ present: local labels = {"a", "b"}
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

--== RD_survey_SV12_interpolated_string_tail_argument
-- survey PAREN_simple: an interpolated string as the last argument keeps the single-result parentheses of the
-- string.format call it compiles to (`log("x", (`...`))`), although the interpolated form always truncates
-- Scoped to O0g2/O1g2/O2g2 because g0/g1 rename parameter `n` to `arg1` (the `(`n=` absent check holds across all 9).
--@ configs: O0g2 O1g2 O2g2
--@ present: print("id", `n={n}`)
--@ absent: (`n=
local function show(n)
	print("id", `n={n}`)
end
show(3)

--== S020_SR1_18_ctor_in_nested_loop_keeps_name
-- read1 backlog RDB1: a debug local that starts after a constructor's item stores / a closure's CAPTUREs (or AT
-- a `local function`'s closure) keeps its source name when the register held another variable (probe BLP09_nested_while_ctor,
-- work/bl/probes/p1_kinds.luau; a66c09b7 and k5 reuse the old variable).
--@ configs: O0g2 O1g2 O2g2
--@ present: local row = {w, a}
--@ absent: v2 = {w, a}
local CT = {0, 0, 0}
local KC = 0
local function K(k) KC += 1 return k end
local function main(a)
	CT[K(1)] += 1
	if a then
		local w = 0
		while w < 2 do
			w += 1
			local row = {w, a}
			print(row[1], row[2])
		end
	end
	return CT[1]
end
print(main(2), main(nil))

--== S020_SR1_19_rdb1_fuzz_r2_seed19_ctor_and_recursive_function_names
-- read1 backlog RDB1 (ledger readability backlog row, extra/cases/RDbacklog_refcap_fuzz_r2_seed19.luau, raw fuzz_r2 seed 19):
-- the source's `local t10 = {2, -1, w9}` and `local function rec11(n)` (a66c09b7 / k5 / v16j: `v2 = {2, -1, w9}`, `function v2(n)`).
--@ configs: O0g2
--@ present: local t10 = {2, -1, w9}
--@ present: local function rec11(n)
--@ absent: v2 = {2, -1, w9}
-- readability backlog (no behaviour bug; judge the printed code): ref-captured registers are never split, so they print a
-- generic temp name: at O0g2 the source's `local t10 = {2, -1, w9}` is printed `v2 = {2, -1, w9}` (it was `t10` before
-- names-rebase2, v16j1). Re-checked by ops 2026-11-02 22:27 on stable v16j and WIP k5 (both print `v2 = {2, -1, w9}`).
-- Raw fuzz_r2 seed 19 program (`fuzz_r2.gen(19)`, not reduced). Readability backlog.
local LOG = {}
local function log(...)
	local n = select('#', ...)
	local t = {}
	for i = 1, n do local v = select(i, ...) t[i] = type(v) == 'number' and string.format('%.6g', v) or tostring(v) end
	LOG[#LOG + 1] = table.concat(t, ' ')
end
local function T(x) LOG[#LOG + 1] = 'T' .. tostring(x) return x end
local KC = 0
local function K(k) KC += 1 return k end
local CT = {0, 0, 0}
local VM = {}
VM.__index = function(t, k) return 'idx:' .. tostring(k) end
VM.__add = function(a, b) return setmetatable({n = a.n + b.n}, VM) end
VM.__eq = function(a, b) return a.n == b.n end
VM.__lt = function(a, b) return a.n < b.n end
VM.__le = function(a, b) return a.n <= b.n end
VM.__concat = function(a, b) return 'V' .. tostring(a.n) .. tostring(b) end
VM.__len = function(a) return a.n * 10 end
VM.__call = function(a, x) return a.n + x end
local function V(n) return setmetatable({n = n}, VM) end
local function VA(...) return select('#', ...), ... end
local function RANGE(n) local i = 0 return function() i += 1 if i <= n then return i, i * i end end end
local PL = {}
local PX = setmetatable({}, {__newindex = function(t, k, v) PL[#PL + 1] = k rawset(t, k, v) end})
local x1 = 10
local x2 = 10
local x3 = -1
local function main(a0)
	local c4 = 0
	local function mk4(base)
		return function(d) return function() c4 += d base += 1 return base + c4 end end
	end
	local g4 = mk4(a0)(2)
	log(g4(), g4(), c4)
	for it5a, it5b in RANGE(2) do
		log(it5a, it5b)
		local co6 = coroutine.wrap(function(a) for q = 1, 3 do a = coroutine.yield(a + q) end return 'done' end)
		log(co6(1), co6(10), co6(100), co6(0))
		local ok6, e6 = pcall(function(z) if z > 3 then error({code = z}) end return z * 2 end, a0)
		log(ok6, type(e6) == 'table' and e6.code or e6)
	end
	for i7 = 0, 1, 0.5 do
		CT[K(2)] += 0
		log(CT[1], CT[2], CT[3], KC)
		for it8a, it8b in RANGE(3) do
			log(it8a, it8b)
			a0, it8a = it8a, a0 + 1
			log(a0, it8a)
		end
		if (1 < -1) and T(i7) ~= nil then
			local w9 = 0
			while T(w9 < 1) and (w9 >= 0 or T(nil)) do
				w9 += 1
				local t10 = {2, -1, w9}
				table.insert(t10, 1, a0)
				table.insert(t10, -1)
				log(table.remove(t10), #t10)
				table.sort(t10, function(a, b) return a > b end)
				log(table.concat(t10, ','))
				CT[K(1)] += i7
				log(CT[1], CT[2], CT[3], KC)
			end
			local function rec11(n) if n <= 1 then return 1 end return n * rec11(n - 1) end
			log(rec11(6))
		elseif i7 < 2.5 then
			local c12 = 0
			local function mk12(base)
				return function(d) return function() c12 += d base += 1 return base + c12 end end
			end
			local g12 = mk12(i7)(2)
			log(g12(), g12(), c12)
			if (a0 < 3) and T(i7) ~= nil then
				return i7, 'early'
			end
		elseif not (-4 > i7) or T(false) then
			local w13 = 0
			while T(w13 < 3) and (w13 >= 0 or T(nil)) do
				w13 += 1
				log(w13 // 3, w13 % -3, -w13 % 4, 2 ^ (w13 % 4), math.floor(w13 / 2))
				local x14 = i7
			end
			PX.k14 = i7
			log(PX.k14, rawget(PX, 'k14'), PL[#PL])
		else
			local arr15 = {1, 2, nil, 4}
			for i, v in ipairs(arr15) do log('ip', i, v) end
			for _, v in ipairs({2}) do log('one', v) end
			for i16 = 0, 1, 0.5 do
				a0 = (a0 + i7) % 97
			end
		end
	end
	return a0
end
log(main(3))
log(main(-2))
print(table.concat(LOG, '\n'))

--== S021_SB01_vector_number_arithmetic_keeps_no_cast
-- BX control: vector arithmetic with number / vector operands is computed by the VM itself -> no BX guard. Checked
-- at O2, where the vectors are folded constants: at O0 / O1 vector.create is a run-time call whose result BY no
-- longer trusts (style_by.luau SY03)
--@ configs: O2g0 O2g1 O2g2
--@ absent: :: any
--@ absent: : any
local function two()
	return 2
end
local n = two()
local v = vector.create(1, 2, 3)
local w = vector.create(4, 5, 6)
print(7 + (v * n).X, 3 * (v + w).Y, 5 + (n * w).Z, 11 + (w / n).X, 13 * (-v).Y)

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

--== RD_survey_SV19_if_expression_keeps_condition
-- survey IFEXPR_swapped: `if id ~= nil then A else B` printed as `if id == nil then B else A` (#232). Luau compiles
-- the guard with the `== nil` edge taken; a surviving value if-expression whose nil outcome is a constant keeps `~=`.
-- O1/O2 compile `tag` to statements (see RD232_SV19_statement_form_keeps_guard)
--@ configs: O0g2
--@ present: return if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
--@ absent: if id == nil
local function tag(id)
	return if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
end
print(tag(5), tag(nil))

--== RD232_SV19_statement_form_keeps_guard
-- #232: optimized levels print SV19 as an early-return statement that already keeps the source guard
--@ configs: O1g2 O2g2
--@ present: if id ~= nil then
--@ absent: if id == nil
local function tag(id)
	return if id ~= nil then "T<" .. tostring(id) .. ">" else "T"
end
print(tag(5), tag(nil))

--== RD232_left_nil_operand_keeps_order
-- #232: the restored guard keeps the operand order (`nil ~= id`, never `id ~= nil`)
--@ configs: O0g2
--@ present: return if nil ~= id then "T<" .. tostring(id) .. ">" else "T"
local function tag(id)
	return if nil ~= id then "T<" .. tostring(id) .. ">" else "T"
end
print(tag(5), tag(nil))

--== RD232_both_literal_arms_stay_eq
-- #232 control: both outcomes constant -> no preference, the normalized `==` form stays
--@ configs: O0g2
--@ present: return if id == nil then "none" else "some"
local function tag(id)
	return if id == nil then "none" else "some"
end
print(tag(5), tag(nil))

--== RD232_non_nil_comparison_stays_eq
-- #232 control: only nil guards are restored; `== 0` keeps its polarity
--@ configs: O0g2
--@ present: return if id == 0 then "zero" else tostring(id)
--@ absent: id ~= 0
local function tag(id)
	return if id == 0 then "zero" else tostring(id)
end
print(tag(0), tag(3))

--== RD232_elseif_chain_stays_eq
-- #232 control: a chained else arm keeps the `==` head so the chain prints as elseif
--@ configs: O0g2
--@ present: return if id == nil then "none" elseif k then tostring(id) .. "!" else tostring(id)
local function tag(id, k)
	return if id == nil then "none" elseif k then tostring(id) .. "!" else tostring(id)
end
print(tag(nil, 1), tag(2, true), tag(3, false))

--== RD232_nested_guards_still_fold
-- #232 control: inner guards keep the normalized arms, so the two nil guards still fold into one `or` test
--@ configs: O0g2
--@ present: local t = if id == nil or w == nil then 1 else w .. id
local function tag(id, w)
	local t = if id ~= nil then (if w ~= nil then w .. id else 1) else 1
	return t
end
print(tag("a", "b"), tag("a", nil), tag(nil, "b"))

--== S021_SB02_vector_string_arithmetic_is_guarded
-- BX: a printed string operand (O2 inlined the call) -> the site keeps its order through a cast
--@ configs: O2g0 O2g1 O2g2
--@ present: (7 :: any) +
local function word()
	return "3"
end
local s = word()
local v = vector.create(1, 2, 3)
print(7 + (v * s).X)

--== S021_SY01_foldable_left_builtin_next_to_a_literal
-- BY (B2): a foldable builtin on the LEFT never needs a guard (k's run-time type cannot matter) -> no cast
--@ absent: :: any
--@ absent: : any
local function run(arg1, arg2)
	for i = 1, math.abs(arg2) + 1 do
		print(i, arg1)
	end
end
run("x", -2)

--== S021_SY02_untrusted_builtin_on_the_right
-- BY: a builtin's result on the RIGHT of an unswapped constant is guarded (no library trust), at O0 / O1 where the
-- bytecode keeps `LOADN k; ADD`
--@ configs: O0g0 O0g1 O0g2 O1g0 O1g1 O1g2
--@ present: (16 :: any) + math.fmod(
local t = { x = 7 }
print(16 + math.fmod(t.x, 3))

--== S021_SY03_runtime_vector_constructor_is_guarded
-- BY: at O0 / O1 vector.create is a run-time call (folded to a constant only at O2), and a library function's result
-- is not trusted -> the vector locals feeding `3 * (v + w).Y` get `: any`; at O2 the folded constants need nothing
--@ configs: O0g0 O0g1 O0g2 O1g2
--@ present: : any = vector.create(1, 2, 3)
local v = vector.create(1, 2, 3)
local w = vector.create(4, 5, 6)
print(3 * (v + w).Y)

--== S022_SV01_RVF09_numeric_only_control
-- rev_fix_f review_tests.luau RVF09 (READABILITY note), unchanged program: numeric counters and arithmetic of a
-- numeric-for variable are numbers at run time -> no `: any` / cast (v3.4 annotates `value` at O0/O1).
--@ absent: : any
--@ absent: :: any
local value = 2
local scale = 3
local bias = -5
for i = 1, 5 do
	value += i
	local derived = value * value
	print(bias + derived, scale * value, #tostring(value))
end

--== S022_SV02_RVF16_numeric_only_inlined_initializer_control
-- rev_fix_f review_tests.luau RVF16, unchanged program: O2 inlines initial() into `local value = 2`; every value
-- assigned later is a run-time number (v3.4 annotates `value` at O2).
--@ absent: : any
--@ absent: :: any
local function initial()
	return 2
end
local value = initial()
for i = 1, 5 do
	value += i
	local derived = value * value
	print(79 + derived, 83 * value)
end

--== S022_SV03_loop_variable_arithmetic_ife_neg
-- v4: arithmetic, unary minus and if-expressions of a never-written numeric-for variable are run-time numbers.
--@ absent: : any
--@ absent: :: any
local acc = 1
for i = 1, 4 do
	acc = acc * i - (if i > 2 then i else -i)
	print(7 + acc, 5 * acc)
end

--== S022_SV04_nested_loops_descending
-- v4: nested numeric-for loops (descending outer, inner bounded by the outer variable).
--@ absent: : any
--@ absent: :: any
local sum = 0
for i = 3, 1, -1 do
	for j = 1, i do
		sum += i * j
	end
end
print(100 + sum, 2 * sum)

--== S022_SV05_inlined_initializer_float_step
-- v4: inlined numeric initializer, fractional step, the loop variable assigned directly.
--@ absent: : any
--@ absent: :: any
local function start()
	return 0.5
end
local last = start()
for t = 0, 1, 0.25 do
	last = t
	print(3 + last, 4 * last)
end

--== S023_SR1_24_returned_closure_by_reference_folds
-- read1 survey item 2 (= p_closure C2): a returned closure that captures a local by reference makes Luau emit
-- CLOSEUPVALS before RETURN; bc92e7e8 printed `local function fn1() ... end return fn1`
--@ configs: O0g2 O1g2
--@ present: return function()
--@ absent: local function fn1
local function mk()
	local hits = 0
	return function()
		hits += 1
		return hits
	end
end
local f = mk()
print(f(), f())

--== S023_SR1_25_returned_call_with_closure_folds
-- read1 survey item 2 (= style_survey SV18): returning a call whose argument closure captures by reference;
-- bc92e7e8 printed `local v1 = table.pack(run(function() ... end))` / `return table.unpack(v1, 1, v1.n)`
--@ configs: O0g2 O1g2 O2g2
--@ present: return run(function()
--@ absent: table.pack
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

--== S023_SR1_26_memoize_returned_closure_folds
-- read1 survey item 2 (= style_survey SV09 at the configs where the source keeps `memoize`; at O2 the compiler inlines
-- it): the returned closure stays anonymous
--@ configs: O0g2 O1g2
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

--== S023_SR1_27_returned_closure_folds_without_local_names
-- read1 survey item 2: the same at g0 / g1 (no local names; parameters print as argN; at g0 `counter` itself is fn1)
--@ configs: O0g0 O0g1 O1g0 O1g1
--@ present: return function(
local function counter(start)
	local n = start
	return function(step)
		n += step
		return n
	end
end
local c = counter(10)
print(c(1), c(2))

--== S023_SR1_28_returned_closure_among_other_values
-- read1 survey item 2: several returned values, one of them a closure capturing by reference, evaluated in source
-- order (the closure before the call that changes the captured local)
--@ configs: O0g2 O1g2
--@ present: return label, function()
--@ absent: local function fn1
local function make(label)
	local n = 0
	local function bump()
		n += 1
		return n
	end
	return label, function()
		return n
	end, bump()
end
local name, get, first = make("a")
print(name, get(), first)

--== S023_SR1_29_returned_closure_inside_branch_folds
-- read1 survey item 2: a return inside an if-branch closes the captured local of the whole function too
--@ configs: O0g2 O1g2
--@ present: return function()
--@ absent: local function fn1
local function pick(flag)
	local count = 0
	if flag then
		return function()
			count += 1
			return count
		end
	end
	count = 100
	return nil
end
local g = pick(true)
print(g(), g(), pick(false))

--== READ2_BT_MODULE_FUNCTIONS
--@ configs: O1g1 O1g2 O2g1 O2g2
--@ present: = {}
--@ present: .f()
--@ absent: ["f"] = false
local M = {}
function M.f() return 1 end
function M.g() return 2 end
print(M.f(), M.g())

--== READ2_BT_MODULE_PREFIX
--@ configs: O1g1 O1g2 O2g1 O2g2
--@ present: = {}
--@ present: .VERSION = "1.0"
--@ absent: ["VERSION"] = false
local M = {}
M.VERSION = "1.0"
function M.f() return 1 end
function M.g() return 2 end
print(M.VERSION, M.f(), M.g())

--== READ2_BT_FIELD_TAIL_ONE_RESULT
--@ configs: O1g2 O2g2
--@ present: (math.abs(a))
local saved = math.abs
math.abs = function(n) return 17, 29 end
local function make(a)
    return {tag = 4, [1] = math.abs(a)}
end
local ok, t = pcall(make, -1)
math.abs = saved
print(ok, #t, t[1], t[2], t.tag)

--== READ2_BT_O0_NUMERIC_SOURCE
--@ configs: O0g2
--@ present: a = x, [1] = x + 1
--@ absent: ["a"] =
local function make(x) return {a = x, [1] = x + 1} end
local ok, t = pcall(make, 3)
print(ok, t.a, t[1], #t)

--== READ2_BT_NON_SEQUENTIAL_KEY
--@ configs: O0g2 O1g2 O2g2
--@ present: a = x, [2] = x + 1
--@ absent: ["a"] =
local function make(x) return {a = x, [2] = x + 1} end
local ok, t = pcall(make, 3)
print(ok, t.a, t[2], #t)

--== READ2_BT_OBSERVED_ARRAY_DECLARATION
--@ configs: O1g2 O2g2
--@ present: local t = {}
--@ absent: [1] = false
local function build(x)
    local t = {}
    t[1] = x
    print(t.q)
    t.a = 1
    t.b = 2
    t.c = 3
    return t
end
local ok, t = pcall(build, 7)
print(ok, #t, t[1], t.a, t.b, t.c)

--== READ2_BT_G0_CLEAN_INLINE
--@ configs: O1g0 O2g0
--@ present: pairs({
--@ absent: ["on"] = false
local t = {on = 7, e = function() return 1 end, hp = 59, c = 2, name = 0, [true] = 1}
local rows = {}
for k in pairs(t) do rows[#rows + 1] = tostring(k) end
print(table.concat(rows, ","))

--== SR1_20_unused_local_function_printed
-- read1 U1 (survey item 1; = style_survey SV17): a never-called local function is in the bytecode; bc92e7e8 dropped it
--@ configs: O0g2 O1g2 O2g2
--@ present: local function rand(n)
--@ present: SEED = (SEED * 7 + 3) % 100
local SEED = 1
local function rand(n)
	SEED = (SEED * 7 + 3) % 100
	return SEED % n + 1
end
local function used(x)
	return x * 2
end
print(used(4))

--== SR1_21_unused_function_expression_printed
-- read1 U1: `local cb = function` that is never called (bc92e7e8 dropped it)
--@ configs: O0g2 O1g2 O2g2
-- (read1 CP: the source function is anonymous, so the faithful form is the anonymous one)
--@ present: local cb = function(x)
local cb = function(x)
	return x * 3
end
print("ok")

--== SR1_22_unused_nested_function_inside_used_function
-- read1 U1: the unused inner function is printed at its defining site, inside `outer`; at O2 `outer` is inlined into
-- the main chunk, which re-creates its nested closures there -- those copies stay skipped (work/u1/dupcheck.py)
--@ configs: O0g2 O1g2 O2g2
--@ present: local function unusedInner(v)
local function outer(t)
	local function helper(v)
		return v + 1
	end
	local function unusedInner(v)
		return v - 1
	end
	return helper(t)
end
print(outer(1))

--== SR1_23_unused_local_function_without_local_names
-- read1 U1: at g1 (function names, no local names) the dropped function is printed with its function name
--@ configs: O0g1 O1g1 O2g1
--@ present: local function rand(
local SEED = 1
local function rand(n)
	SEED = (SEED * 7 + 3) % 100
	return SEED % n + 1
end
print(SEED)

--== R082_one_shot_different_exits
-- A break skips the effectful until test, a continue runs it. The two
-- exits cannot both be represented by a single relocated-arm follow.
--@ configs: O1g0
--@ present: state machine
local function test(x)
	print("test", x)
	return x
end
local function run(a, b, c, d)
	repeat
		if test(a) then
			print("owner")
		elseif test(b) then
			break
		elseif test(c) and test(d) or false then
			return "early"
		else
			continue
		end
		print("tail")
	until test("until") or true
	return "join"
end
print(run(true, false, false, false), run(false, true, false, false))
print(run(false, false, true, true), run(false, false, false, false))

--== R082_seed38_two_live_tail_predecessors
-- Both siblings own the tail. A single-arm relocation would drop one
-- write; leave this to the separate shared-tail recovery.
--@ configs: O1g0
--@ present: state machine
local function test(x)
	print("test", x)
	return x
end
local function run(a, b, c, d)
	repeat
		if test(a) then
			print("first")
		elseif test(b) then
			print("second")
		elseif test(c) and test(d) or false then
			return "early"
		else
			continue
		end
		print("tail")
	until true
	return "join"
end
print(run(true, false, false, false), run(false, true, false, false))
print(run(false, false, true, true), run(false, false, false, false))

--== S036_DI_cast_marker_table_wrap
--@ configs: O0g0 O0g1
--@ present: return {aa = 1 + 2 + arg1, bb = 3 + 4 + arg2, cc = 5 + 6 + arg3, dd = 7 + 8 + arg4, e = ""}
-- Issue #36 (DI): deferred cast markers (`\3id\4` / `\5id\4`) were counted
-- toward a table constructor's 100-column single-line width before removal,
-- forcing a table shorter than 100 columns to wrap onto multiple lines at O0g0/O0g1.
local function f(a, b, c, d)
	return {aa = (1 + 2) + a, bb = (3 + 4) + b, cc = (5 + 6) + c, dd = (7 + 8) + d, e = ""}
end
print(f(1, 2, 3, 4).aa)

--== DA01_found_case_forin_tail
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
for _, f in ipairs({}) do print("x", f()) end
print(a)

--== DA02_numeric_for_tail
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
for i = 1, 2 do print("i", i) end
print(a)

--== DA03_while_tail
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
local i = 0
while i < 2 do
	i += 1
	print("w", i)
end
print(a)

--== DA04_repeat_tail
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
local i = 0
repeat
	i += 1
	print("r", i)
until i >= 2
print(a)

--== DA05_loop_not_adjacent
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
print("between", a)
local t = {}
for k = 1, 3 do t[k] = k * a end
print(#t, t[3])

--== DA06_in_function_body
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(p)
	local a
	if ((M.N(p) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
		a = 5
	else
		a = 10
	end
	for i = 1, 2 do
		a += i
	end
	return a
end
print(g(3), g(20))

--== DA07_two_swapped_in_chain
--@ absent: state machine
--@ present: N(4) >=
--@ present: N(2) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) >= M.N(1)) and (M.N(2) > M.N(9))) or (M.N(4) >= M.N(4)) then
	a = 5
else
	a = 10
end
for i = 1, 2 do print(i) end
print(a)

--== DA08_not_swapped_in_chain
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if ((M.N(3) > M.N(10)) and not (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
	a = 5
else
	a = 10
end
for i = 1, 2 do print(i) end
print(a)

--== DA09_or_and_mix
--@ absent: state machine
--@ present: N(2) >
--@ present: N(3) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if (M.N(1) == 1 or M.N(2) > M.N(9)) and (M.N(3) >= M.N(4) or M.N(5) == 5) then
	a = 5
else
	a = 10
end
for i = 1, 2 do print(i) end
print(a)

--== DA10_nested_if_in_else
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if M.N(1) == 2 then
	a = 1
else
	if ((M.N(3) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(1)) then
		a = 5
	else
		a = 10
	end
end
for i = 1, 2 do print(i) end
print(a)

--== DA11_elseif_ladder
--@ absent: state machine
--@ present: N(2) >=
--@ present: N(7) >=
--@ present: N(1) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a
if M.N(1) > M.N(2) then
	a = 1
elseif (M.N(3) > M.N(10) and M.N(2) >= M.N(9)) or 6 == M.N(1) then
	a = 5
elseif M.N(7) >= M.N(8) then
	a = 7
else
	a = 10
end
for i = 1, 2 do print(i) end
print(a)

--== DA12_inside_loop_body
--@ absent: state machine
--@ present: N(2) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local s = 0
for k = 1, 3 do
	if ((M.N(k) > M.N(10)) and (M.N(2) >= M.N(9))) or (6 == M.N(k)) then
		s += 1
	else
		s += 10
	end
	for j = 1, 2 do s += j end
end
print(s)

--== DA13_value_context
--@ absent: N(9) <=
--@ absent: N(1) <
--@ present: N(2) >=
--@ present: N(5) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local b = M.N(2) >= M.N(9)
local c = M.N(5) > M.N(1)
print(b, c)

--== DA14_if_assign_value_region
--@ absent: N(9) <
--@ present: N(2) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local x
if M.N(2) > M.N(9) then
	x = "gt"
else
	x = "le"
end
print(x)

--== DA15_while_condition
--@ absent: <=
--@ present: N(5) >=
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local i = 0
while M.N(5) >= M.N(i) do
	i += 2
end
print(i)

--== DA16_repeat_until_condition
--@ absent: N(3) <
--@ present: ) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local i = 0
repeat
	i += 1
until M.N(i) > M.N(3)
print(i)

--== DA17_two_operand_and
--@ absent: N(2) <
--@ present: N(5) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a = 0
if M.N(1) == 1 and M.N(5) > M.N(2) then
	a = 1
end
print(a)

--== DA18_return_value
--@ absent: N(4) <
--@ present: ) >=
--@ present: ) >
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(p)
	return M.N(p) >= M.N(4), M.N(p) > M.N(4)
end
print(g(3), g(4), g(5))

--== DA19_constant_left_kept
-- DA: a constant evaluated before the other operand keeps its side (the Printer FLIP would load it after the call)
--@ absent: >= 5
--@ absent: > 3
--@ present: 5 <=
--@ present: 3 <
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local a = 0
if 5 <= M.N(9) then
	a = 1
end
local b = 3 < M.N(2)
print(a, b)

--== S203_numeric_for_ladder_not_continue
-- #203: an if/elseif/else ladder ending at the loop latch prints as if/else, not continue (R092's shape)
--@ configs: O1g1 O2g0 O2g1 O2g2
--@ absent: continue
--@ present: elseif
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

--== S203_forin_ladder_not_continue
-- #203: generic for: nested else arm and sibling elseif / else stay nested
--@ configs: O1g1 O2g0 O2g1 O2g2
--@ absent: continue
--@ present: else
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

--== S203_while_ladder_not_continue
-- #203: while loop: the ladder before the latch prints as if/elseif/else
--@ configs: O1g1 O2g0 O2g1 O2g2
--@ absent: continue
--@ present: elseif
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

--== S203_repeat_ladder_until_local_not_continue
-- #203: repeat-until: nested ladder with an arm local and a variable read by until; no continue
--@ configs: O1g1 O2g0 O2g1 O2g2
--@ absent: continue
--@ present: until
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

--== S203_rf06_nested_guard_keeps_continue
-- #203: control: the inner `if b % 2 == 0 then continue end` enters the code after the outer if, so that
-- code is not an else part and the source's continue stays (regress R068_RF06)
--@ configs: O1g1 O2g0 O2g1 O2g2
--@ present: continue
local LOG, saved = {}, {}
local function log(...)
	local a = table.pack(...)
	for i = 1, a.n do a[i] = tostring(a[i]) end
	LOG[#LOG + 1] = table.concat(a, ",", 1, a.n)
end
for k in {1, 2, 3, 4} do
	local a, b = k, k + 10
	a = a + 0
	saved[#saved + 1] = function(d) a += d return a, b end
	if k >= 2 then
		b = a
		if b % 2 == 0 then
			continue
		end
	end
	local s = string.format("%d-%s", a, tostring(b > 2))
	log(s:upper(), #s, s:sub(1, 2) .. "|" .. s:rep(2, ","), s < "m")
	local t = string.format("%d:%g", b, a / 2)
	log(t:lower(), t:sub(1, 1), t:rep(2, ":"), a + b)
	saved[#saved + 1] = function(d) a += d return a, b end
end
for _, f in saved do log(f(1)) log(f(2)) end
print(table.concat(LOG, "\n"))

--== RD2A_01_SV07_repeat_with_captured_locals
-- read1 survey #2a (SV07): a repeat whose body locals are captured printed as `while true do .. if c then break end end`
--@ configs: O0g2 O1g2 O2g2
--@ present: until g >= 2 or u > 7
--@ absent: while true do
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

--== RD2A_02_repeat_captured_simple_until
--@ configs: O0g2 O1g2 O2g2
--@ present: until n >= 3
--@ absent: while true do
local F = {}
local function build()
	local n = 0
	repeat
		n += 1
		local k = n * 10
		F[#F + 1] = function()
			return k
		end
	until n >= 3
	return n
end
print(build(), F[1](), F[2](), F[3]())

--== RD2A_03_repeat_captured_with_break
-- O1/O2 only: at O0 the loop's exit is a bare CLOSEUPVALS falling into the return and the closed `break` jumps past it,
-- so Structurer:loop's v13e continuation (tails) prints `while true` first (pre-existing, v4n too; not addressed here)
--@ configs: O1g2 O2g2
--@ present: until i >= 4
--@ absent: while true do
local F = {}
local function run(stop)
	local i = 0
	repeat
		i += 1
		local v = i + 100
		F[#F + 1] = function()
			v += 1
			return v
		end
		if i == stop then
			break
		end
	until i >= 4
	return i
end
print(run(2), run(9), #F, F[1](), F[1](), F[#F]())

--== RD2A_04_repeat_captured_until_reads_captured
--@ configs: O0g2 O1g2 O2g2
--@ present: until total > 20 or s > 8
--@ absent: while true do
local F = {}
local total = 0
repeat
	local s = total + 3
	F[#F + 1] = function()
		s *= 2
		return s
	end
	total += s
until total > 20 or s > 8
print(total, F[1](), F[#F]())

--== RD2A_05_nested_repeat_captured
--@ configs: O0g2 O1g2 O2g2
--@ present: until b >= 2
--@ present: until a >= 2
--@ absent: while true do
local F = {}
local a = 0
repeat
	a += 1
	local b = 0
	repeat
		b += 1
		local p = a * 10 + b
		F[#F + 1] = function()
			return p
		end
	until b >= 2
until a >= 2
print(#F, F[1](), F[2](), F[3](), F[4]())

--== RD2A_06_while_true_break_with_capture_stays_while
-- control: a while-true loop ending in `if c then break end` with a captured local keeps its shape at O0 (its break
-- closes the capture itself: `CLOSEUPVALS; JUMP exit`); at O1/O2 it is bytecode-identical to `repeat .. until n >= 3`
-- (AMBIG), where printing the repeat is fine
--@ configs: O0g2
--@ present: while true do
--@ absent: repeat
local F = {}
local n = 0
while true do
	n += 1
	local q = n
	F[#F + 1] = function()
		return q
	end
	if n >= 3 then
		break
	end
end
print(n, F[1](), F[3]())

--== SR1_36_compound_rhs_without_parentheses
-- read1 survey item 4 (= style_survey SV11): Luau parses `x op= exp` with a whole expression on the right; bc92e7e8
-- printed `value += (step or 1)` and `total += (a + (b or 0))`
--@ configs: O0g2 O1g2 O2g2
--@ present: value += step or 1
--@ present: total += a + (b or 0)
--@ absent: += (
local function bump(value, step, a, b)
	value += step or 1
	local total = 0
	total += a + (b or 0)
	return value, total
end
print(bump(1, nil, 2, nil), bump(1, 5, 2, 3))

--== SR1_37_compound_rhs_other_operators
-- read1 survey item 4: `-=`, `*=`, `//=` with lower-precedence right-hand sides, a table field target and an
-- if-expression on the right
--@ configs: O0g2 O1g2
--@ present: x -= a - b
--@ present: y *= a + b
--@ present: t.n //= a + 1
--@ present: x += if a < b then 1 else 2
--@ absent: = (
local function ops(a, b)
	local x, y = 100, 3
	local t = {n = 50}
	x -= a - b
	y *= a + b
	t.n //= a + 1
	x += if a < b then 1 else 2
	return x, y, t.n
end
print(ops(4, 1), ops(1, 4))

--== SR1_38_local_without_nil_initializer
-- read1 survey item 4 (= style_survey SV13): `local fib` and `local conn` printed as `local fib = nil` /
-- `local conn = nil` (Luau compiles both forms to the same code)
--@ configs: O0g2 O1g2
--@ present: local fib
--@ absent: = nil
local fib
fib = function(n)
	if n < 2 then
		return n
	end
	return fib(n - 1) + fib(n - 2)
end
local function connect(flag)
	local conn
	if flag then
		conn = "on"
	end
	return conn
end
print(fib(10), connect(true), connect(false))

--== DA_RD11_CF1_and_or_condition_with_else_then_any_loop_whole_function_state_machine
-- fix_close close hunt (2026-11-04), readability, NOT close family (no capture in it): found by gen/mut_close.py seed 89
-- (base FC_AX06 + the mutant's dump loop), reduced by line delta-debugging. An if/else whose condition is
-- `(A and B) or C` with CALL operands, followed by ANY loop (for-in, numeric for, while; anywhere after it), turns the
-- WHOLE function into a normal-mode state machine at O0 and O1 (g0-g2); O2 is structured. Correct output (behaviour
-- passes), unreadable. Every build: v16j 9f81ae72, k16 789eb582, k28+sl3+a7 6fba9dc5, k43'' f273b9e4. Not triggered by
-- `A or C`, `A and B`, local-variable operands, no else arm, or no loop after it. Structurer messages (diagnostic copy
-- logging Structurer:unstructured) at O0g0: `conditional jump to 25 at pc 17` (the `and` arm's true edge into the
-- then-block), `conditional jump to 27 at pc 23`, `unexpected jump to pc 28 at pc 26` (the then-arm's jump to the merge,
-- which is the loop's setup). ROOT CAUSE (instrumented copy, Structurer:chain / conditionalBody logging): the middle
-- operand `N(2) >= N(9)` compiles to `JUMPIFLE R(N(9)), R(N(2))` with N(2) evaluated first; the decompiler prints it in
-- bytecode operand order `fn1(9) <= v3` and so must hoist `local v3 = fn1(2)` to keep the evaluation order. That
-- statement makes the block fail Structurer:isCondOnly (`#b.stmts == 0`), so Structurer:chain stops at the first test
-- (exits 11,19 instead of one 3-test chain with exits 25,27); the split chain is only structured by staging a `cond`
-- flag AND duplicating the merge tail (without the loop the output is `cond = ...; if cond then if 6 == fn1(1) then
-- v1 = 5 print(v1) return end else v1 = 5 print(v1) return end v1 = 10 print(v1)`), and a tail holding a loop is not
-- duplicable -> state machine. Variants: the same condition written in bytecode order `(N(10) < N(3)) and (N(9) <=
-- N(2))` or with only the FIRST operand swapped is structured at all levels; `A or (B > C)` / `A and (B > C)` too.
-- Suggested fix direction (not implemented): print a comparison whose right operand was evaluated first as the swapped
-- comparison (`N(2) >= N(9)`; Luau compiles `x >= y` to `LE y, x` with x evaluated first: same bytecode, no hoist).
-- Ledger: an RD11 trigger (normal-mode state-machine fallbacks; fix_gij) or a lifter readability row -- lead decides.
--@ absent: state machine
local function N(i) return i end
local a
if ((N(3) > N(10)) and (N(2) >= N(9))) or (6 == N(1)) then
	a = 5
else
	a = 10
end
for _, f in ipairs({}) do print("x", f()) end
print(a)

--== DF_or_and_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (x == 1 or c) and y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_or_and_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (x == 1 or c) and y ~= 3 then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF_or_not_and_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (x == 1 or not c) and y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_or_not_and_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (x == 1 or not c) and y ~= 3 then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF_not_or_and_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (not c or x == 1) and y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_not_or_and_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (not c or x == 1) and y ~= 3 then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF_not_and_or_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (not c and x == 1) or y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_not_and_or_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (not c and x == 1) or y ~= 3 then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF_or_and_or_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (x == 1 or c) and (y ~= 3 or not c) then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_or_and_or_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (x == 1 or c) and (y ~= 3 or not c) then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF_calls_or_and_if_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function f(x, y, c)
	local r
	if (M.N(x) == 1 or M.N(c)) and M.N(y) ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true), f(2, 3, true), f(1, 2, false))

--== DF_calls_or_and_in_loop_elseif

--@ absent: if if
local M = setmetatable({}, nil)
function M.N(i)
	return i
end
local function g(x, y, c)
	local n = 0
	while n < 3 do
		n += 1
		if (M.N(x) == 1 or M.N(c)) and M.N(y) ~= 3 then
			x += 1
		elseif n == 2 then
			y += 1
		end
	end
	return x, y
end
print(g(1, 2, true), g(2, 3, false), g(1, 3, nil))

--== DF2_repeat_tail

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, y, c)
	local r, n = "", 0
	if (x == 1 or c) and y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	repeat
		r ..= "!"
		n += 1
	until n >= 2
	return r
end
print(M.f(1, 2, true), M.f(2, 2, false), M.f(2, 3, false), M.f(1, 3, true), M.f(2, 3, true), M.f(2, 2, nil))

--== DF2_forin_tail

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, y, c, list)
	local r = ""
	if (x == 1 or not c) and y ~= 3 then
		r = "t"
	else
		r = "e"
	end
	for _, v in ipairs(list) do
		r ..= v
	end
	for k, v in { "p", "q" } do
		r ..= k .. v
	end
	return r
end
print(M.f(1, 2, true, { "a" }), M.f(2, 2, false, {}), M.f(2, 3, false, { "b", "c" }), M.f(2, 2, true, { "d" }))

--== DF2_elseif_cond

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(n, x, y, c)
	local r = 0
	if n == 0 then
		r = 5
	elseif (x == 1 or c) and y ~= 3 then
		r = 1
	else
		r = 2
	end
	while r < 7 do
		r += 3
	end
	return r
end
print(M.f(0, 1, 2, false), M.f(1, 1, 2, false), M.f(1, 2, 2, false), M.f(1, 2, 2, true), M.f(1, 1, 3, true))

--== DF2_or3_and

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, c, d, y)
	local r = "e"
	if (x == 1 or c or d) and y ~= 3 then
		r = "t"
	else
		r = "f"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, false, false, 2), M.f(2, true, false, 2), M.f(2, false, 1, 2), M.f(2, nil, nil, 2), M.f(1, true, true, 3))

--== DF2_or_and_and

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, c, y, d)
	local r = "e"
	if (x == 1 or c) and y ~= 3 and d then
		r = "t"
	else
		r = "f"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, false, 2, true), M.f(2, true, 2, false), M.f(2, false, 2, true), M.f(1, nil, 3, true), M.f(2, 1, 2, 1))

--== DF3_or_and_then_or

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(a, b, c, d)
	local r, n = 0, 0
	if ((a or b) and c) or d then
		r = 1
		n = 7
	else
		r = 2
	end
	for i = 1, 2 do
		r += i
	end
	return r, n
end
for _, v in { { 1, nil, 1, nil }, { nil, 1, 1, nil }, { nil, nil, 1, nil }, { 1, nil, nil, 1 }, { nil, nil, nil, nil }, { false, 1, false, false } } do
	print(M.f(v[1], v[2], v[3], v[4]))
end

--== DF3_or_paren_and_then_and

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(x, b, c, y)
	local n = 0
	while n < 3 do
		n += 1
		if (x == 1 or (b and c)) and y ~= 3 then
			x += 1
		end
	end
	return x, n
end
print(M.f(1, nil, nil, 2), M.f(2, 1, 1, 2), M.f(2, 1, nil, 2), M.f(1, 1, 1, 3))

--== DF3_two_shared_groups

--@ absent: if if
--@ absent: (if
local log = {}
local function T(k, v)
	table.insert(log, k)
	return v
end
local M = setmetatable({}, nil)
function M.f(y, c, d, e)
	local r = 0
	if ((c or e) and d) or ((e or d) and (d and T("f", y ~= 2))) then
		r = 1
	end
	return r
end
for _, v in { { 1, 1, 1, nil }, { 2, nil, 1, 1 }, { 3, nil, 1, nil }, { 2, 1, nil, nil }, { 1, nil, nil, 1 }, { 1, false, 1, false } } do
	print(M.f(v[1], v[2], v[3], v[4]), table.concat(log, ","))
	table.clear(log)
end

--== DF3_elseif_or_and_or

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(x, a, b, c)
	local r, n = 0, 0
	if x == 3 then
		r = 5
	elseif ((a or b) and c) or x == 2 then
		r = 1
		n = 7
	else
		r = 2
	end
	for i = 1, 2 do
		r += i
	end
	return r, n
end
print(M.f(3, nil, nil, nil), M.f(1, 1, nil, 1), M.f(2, nil, nil, nil), M.f(1, nil, 1, nil), M.f(1, nil, nil, 1))

--== DF3_while_or_and_and

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(a, b, c)
	local n = 0
	while n < 4 and (a or b) and (c or n == 1) do
		n += 1
	end
	return n
end
print(M.f(1, nil, 1), M.f(nil, 1, nil), M.f(nil, nil, 1), M.f(1, 1, nil))

--== DF3_until_or_and

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(a, b, c)
	local n = 0
	repeat
		n += 1
	until n > 3 or (a or b) and (c or n == 2)
	return n
end
print(M.f(1, nil, 1), M.f(nil, 1, nil), M.f(nil, nil, 1), M.f(1, 1, nil))

--== DF3_continue_in_repeat_then_until

--@ absent: until if
local M = setmetatable({}, nil)
function M.f(k)
	local m = 0
	local stop = 0
	repeat
		m += 1
		stop = m * 2
		if m == k then
			continue
		end
	until stop > 5
	return m, stop
end
print(M.f(1), M.f(2), M.f(9))

--== DF3_cmp_or_not_and_or

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(x, y, c)
	local r = 0
	if (x == 1 or not c) and y ~= 3 or x > y then
		r = 1
	end
	for i = 1, 2 do
		r += i
	end
	return r
end
print(M.f(1, 2, true), M.f(2, 2, false), M.f(2, 3, false), M.f(1, 3, true), M.f(5, 3, true), M.f(0, 2, true))

--== DFR_calls_order

--@ absent: if if
local log = {}
local function t(n, v) table.insert(log, n) return v end
local function f(a, b, c)
	local r = 0
	if (t("a", a) or t("b", b)) and t("c", c) then
		r = 1
	else
		r = 2
	end
	for i = 1, 2 do r += i end
	return r
end
for _, v in { {1, 2, 3}, {nil, 2, 3}, {nil, nil, 3}, {1, nil, nil}, {false, 2, false} } do
	print(f(v[1], v[2], v[3]), table.concat(log, ","))
	table.clear(log)
end

--== DFR_meta_lt_order

--@ absent: if if
local seen = {}
local mt = { __lt = function(a, b) table.insert(seen, a.n .. "<" .. b.n) return a.n < b.n end }
local function O(n) return setmetatable({ n = n }, mt) end
local function f(a, b, c, d)
	local r = 0
	if (a < b or c) and d > a then r = 1 end
	repeat r += 1 until r > 3
	return r
end
print(f(O(1), O(2), false, O(3)), table.concat(seen, ";"))
table.clear(seen)
print(f(O(2), O(1), false, O(3)), table.concat(seen, ";"))
table.clear(seen)
print(f(O(2), O(1), true, O(0)), table.concat(seen, ";"))

--== DF2_nested_if

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(a, x, y, c)
	local r = 0
	if a then
		if (x == 1 or c) and y ~= 3 then
			r = 1
		else
			r = 2
		end
	end
	for i = 1, 2 do
		r += i
	end
	return r
end
print(M.f(true, 1, 2, false), M.f(true, 2, 2, false), M.f(false, 1, 2, true), M.f(1, 2, 2, true), M.f(true, 1, 3, true))

--== DF2_while_cond

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(n, m, c)
	local k = 0
	while (n < 3 or c) and m < 5 do
		n += 1
		m += 1
		k += 1
	end
	return k, n, m
end
print(M.f(0, 0, false), M.f(5, 0, true), M.f(5, 0, false), M.f(0, 9, true), M.f(1, 4, nil))

--== DF2_until_cond

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(n, m, c)
	repeat
		n += 1
		m += 1
	until (n > 3 or c) and m > 2
	return n, m
end
print(M.f(0, 0, false), M.f(0, 0, true), M.f(5, -3, false), M.f(0, 5, nil))

--== DF2_not_paren_or_and

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, y, c)
	local r = "e"
	if not (x == 1 or c) and y ~= 3 then
		r = "t"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, 2, false), M.f(2, 2, false), M.f(2, 2, true), M.f(2, 3, nil))

--== DF2_or_and_not

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, c, d)
	local r = "e"
	if (x == 1 or c) and not d then
		r = "t"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, false, false), M.f(2, true, false), M.f(2, false, false), M.f(1, true, 1), M.f(2, nil, nil))

--== DF2_and_or_else_loop

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(x, c, y)
	local r = "e"
	if (x == 1 and c) or y ~= 3 then
		r = "t"
	else
		r = "f"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, true, 3), M.f(1, false, 3), M.f(2, true, 3), M.f(2, nil, 2), M.f(1, 1, 2))

--== DF2_ands_ors

--@ absent: if if
local M = setmetatable({}, nil)
function M.f(a, b, c, d)
	local r = "e"
	if (a and b) or (c and d) then
		r = "t"
	else
		r = "f"
	end
	for i = 1, 2 do
		r ..= i
	end
	return r
end
print(M.f(1, 1, nil, nil), M.f(1, nil, 1, 1), M.f(nil, 1, 1, nil), M.f(false, false, false, false), M.f(1, false, 1, false))

--== DF3_and_or_and_then_and

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(a, b, c, d, y)
	local r = 0
	if ((a and b) or (c and d)) and y then
		r = 1
	end
	return r
end
for _, v in { { 1, 1, nil, nil, 1 }, { 1, nil, 1, 1, 1 }, { nil, 1, 1, nil, 1 }, { 1, 1, 1, 1, nil }, { nil, nil, 1, 1, 1 }, { false, false, false, false, false } } do
	print(M.f(v[1], v[2], v[3], v[4], v[5]))
end

--== DF3_not_or_and_or

--@ absent: if if
--@ absent: (if
local M = setmetatable({}, nil)
function M.f(a, b, c, d)
	local r = "e"
	if (not a or b) and c or d then
		r = "t"
	end
	repeat
		r ..= "!"
	until #r > 2
	return r
end
print(M.f(1, nil, 1, nil), M.f(nil, nil, 1, nil), M.f(1, 1, nil, 1), M.f(1, nil, nil, nil), M.f(false, false, 1, false))

--== DF3_calls_or_and_or_order

--@ absent: if if
--@ absent: (if
local log = {}
local function T(k, v)
	table.insert(log, k)
	return v
end
local M = setmetatable({}, nil)
function M.f(a, b, c, d)
	local r = 0
	if (T("a", a) or T("b", b)) and T("c", c) or T("d", d) then
		r = 1
	end
	for i = 1, 2 do
		r += i
	end
	return r
end
for _, v in { { 1, nil, 1, nil }, { nil, 1, nil, 1 }, { nil, nil, 1, nil }, { 1, 1, nil, nil }, { false, nil, false, 1 } } do
	print(M.f(v[1], v[2], v[3], v[4]), table.concat(log, ","))
	table.clear(log)
end

--== DFR_nan_not_or_and

--@ absent: if if
local function f(x, y, c, z)
	local r = "e"
	if (not (x < y) or c) and z ~= 3 then
		r = "t"
	end
	local n = 0
	while n < 2 do n += 1; r ..= n end
	return r
end
local nan = 0 / 0
print(f(nan, 1, false, 1), f(1, nan, false, 1), f(1, 2, false, 1), f(2, 1, false, 1), f(nan, nan, true, 3), f(1, 2, nil, 2))

--== DFG_polarity_not_a_and_not_c

--@ absent: if if
--@ absent: (if
--@ configs: O0g2 O1g2 O2g2
--@ present: not a and not c
local M = setmetatable({}, nil)
function M.f(a, b, c, d)
	if (a and not b) or (c and d) or (not a and not c) then
		return 1
	end
	return 0
end
print(M.f(1, nil, nil, nil), M.f(nil, 1, 1, 1), M.f(nil, nil, nil, nil), M.f(1, 1, nil, 1), M.f(nil, nil, 1, nil))

--== RDFB_01_hunt_FB1_or_of_inlined_guard_helpers_then_if
-- hunt_r4a RD11_R4A_FB1 (probe11/rd11_or_inlined_guard.luau): whole-function state machine at O2 on v4o
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
-- READABILITY case (no behaviour bug: passes every config in normal / forced / roblox; judge the printed code).
-- hunt_r4a instance #9 (2026-11-04), found as the cause of fuzz_r4s's ~14% normal-mode state-machine fallbacks (all O2).
-- Shape: `if check(a) or check(b) then X else Y end` followed by ANY conditional statement (if / while), where `check`
-- is a small local function that Luau O2 inlines and that contains an `if` (here a guard `if hits > 100 then error() end`).
-- Result: at O2g0, O2g1, O2g2 the WHOLE function `classify` is printed as a normal-mode state machine (`_pc` dispatch)
-- on EVERY build checked: v16j 9f81ae72, WIP k16 789eb582, delivered k28 3f0e8871, chain_d k44 502149c7, fix_gij v4n
-- d4d5ef03 and v4o e92c6076. O0 / O1 (no inlining) print it structured.
-- Bytecode (O2g1, proto classify): 0 n = 0; 1-11 inlined check(a) guard; 12-16 r3 = a % 3 == 0 (LOADB pair);
--   17 JUMPIF r3 -> 35 (THREADED: Luau sends the first operand's true exit straight to the then-arm, past the second
--   operand's re-test of the same register); 18-33 inlined check(b) (guard + r3 = b % 3 == 0); 34 JUMPIFNOT r3 -> 37;
--   35 n = 1; 36 JUMP 38; 37 n = 2; 38-46 `if n > 1 then print(..) end`; 47 RETURN.
-- Root cause (k44 502149c7 line numbers; dbg/dbg_k44_fb.luau trace): Structurer:chain (7562-) stops at block 12 (the
-- second operand's block 18 carries statements), so Structurer:conditionalBody (8397-) sees exits {18, 35}, ft = 18,
-- other = 35 and takes the generic path: `if not r3 then range(18, 35) end`. Inside range(18, 35) the second operand's
-- test (block 29, term 34) has exits {35 = the region end, 37 = the else arm OUTSIDE the region}; no rule applies, so
-- conditionalBody ends in `self:unstructured(out, "conditional jump to 37", 34)` (8712-8715) and range's JUMP case
-- reports `unexpected jump to pc 38` at 36 (8202-8204) -> structErrors > 0 -> dispatch fallback for the whole function.
-- Without the trailing conditional (probe11/fb_nat_notail.luau, fb_nat_ret.luau) the else arm's tail is straight-line
-- code ending in RETURN, Structurer:exitBlockStmts copies it into every exit and the function stays structured -- but
-- the tail (`v2 = 1; print(..); return v2`) is printed 3 times. With `and` instead of `or` the threaded edge goes to the
-- else arm and the function is structured (probe11/fb_sub.py: and_chain 000).
-- Probes: probe11/mk_fb_variants.py (helpers WITHOUT an inner if never fall back), probe11/fb_sub.py on probe11/fb_h1.luau
-- (needs: the inner if in the inlined operand helper, `or` (also `not D or D`, `D or D or D`), an else arm, and a
-- conditional statement after the if/else).
-- Suggested direction (owner of RD11 = fix_gij, survey #12): un-thread the edge -- when a chain node's exit jumps to the
-- fall-through of a later conditional block that tests the SAME register with a polarity that would also go there and
-- nothing between writes it, treat the edge as entering that test: then the code is `local c = A; if not c then <stmts>;
-- c = B end; if c then X else Y end` (or, at g1+ with BQ's rules, `if check(a) or check(b) then`).
local hits = 0
local function check(x)
	hits += 1
	if hits > 100 then
		error("too many checks")
	end
	return x % 3 == 0
end
local M = {}
function M.classify(a, b)
	local n = 0
	if check(a) or check(b) then
		n = 1
	else
		n = 2
	end
	if n > 1 then
		print("no multiple of 3", a, b)
	end
	return n
end
for _, p in {{3, 4}, {4, 6}, {4, 5}} do
	print(M.classify(p[1], p[2]))
end
print(hits)

--== RDFB_02_hunt_FB1b_tail_is_a_while_loop
-- hunt_r4a RD11_R4A_FB1b
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
-- READABILITY: as RD11_R4A_FB1, the statement after the if/else is a `while` loop: state machine at O2g0-O2g2 on every
-- build listed above.
local calls = 0
local function ok(x)
	calls += 1
	if calls > 50 then
		error("budget")
	end
	return x > 2
end
local M = {}
function M.run(a, b)
	local level
	if ok(a) or ok(b) then
		level = 3
	else
		level = 1
	end
	while level > 0 do
		print("level", level)
		level -= 1
	end
	return calls
end
print(M.run(1, 5), M.run(4, 0), M.run(0, 1))

--== RDFB_03_fbh1_base
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 base: `if D(1) or D(2) then .. else .. end T(18)` (T has a guard if) (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== RDFB_04_fbh1_or3
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 or3: `D(1) or D(2) or D(3)` (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) or D(3) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== RDFB_05_fbh1_tail_if_plain
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 tail_if_plain: tail `if a > 5 then .. end` (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) then
		a = a + 1
	else
		log("s", a)
	end
	if a > 5 then
		log("big")
	end
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== RDFB_06_fbh1_tail_while
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 tail_while: tail `while a > 5 do .. end` (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) then
		a = a + 1
	else
		log("s", a)
	end
	while a > 5 do
		a -= 1
	end
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== RDFB_07_fbh1_D_simple_r
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 D_simple_r (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = POS % 2 == 1
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== RDFB_08_fbh1_D_err_to_assign
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- fb_h1 D_err_to_assign: the guard assigns instead of error() (hunt_r4a probe11/fb_h1.luau + fb_sub.py substitution)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		FUEL = 0
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) or D(2) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_FB1c_no_trailing_conditional
-- structured on v4o already (tail copied); unchanged by the candidate
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
-- READABILITY: the same `or` without a conditional after the if/else stays structured, but the tail after the if/else is
-- copied into every exit (printed 3 times: `v2 = 1; print(..); return v2`, again after the else, and after the merge).
local hits = 0
local function check(x)
	hits += 1
	if hits > 100 then
		error("too many checks")
	end
	return x % 3 == 0
end
local M = {}
function M.classify(a, b)
	local n = 0
	if check(a) or check(b) then
		n = 1
	else
		n = 2
	end
	print("n", a, b)
	return n
end
for _, p in {{3, 4}, {4, 6}, {4, 5}} do
	print(M.classify(p[1], p[2]))
end
print(hits)

--== GUARD_RDFB_fbh1_and_chain
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- `and` chain: structured on v4o already
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) and D(2) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_fbh1_no_or
-- R16 (rev_fix_gij, 2026-11-04): logger fixed to tostring every value (the hunter's fb_h1 logger passed booleans to
-- table.concat, so every original raised in its own logger and only error traces were compared).
-- no `or`: structured on v4o already; plain `if D(1) then`
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local SCHED, POS, FUEL = "", 0, 0
local function log(...)
	local t = table.pack(...)
	for i = 1, t.n do
		t[i] = tostring(t[i])
	end
	LOG[#LOG + 1] = table.concat(t, " ", 1, t.n)
end
local function D(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	POS = POS % #SCHED + 1
	local r = string.byte(SCHED, POS) == 49
	log("D", k, r)
	return r
end
local function T(k)
	FUEL -= 1
	if FUEL < 0 then
		error("fuel", 0)
	end
	log("T", k)
	return k
end
local function f1(a)
	if D(1) then
		a = a + 1
	else
		log("s", a)
	end
	T(18)
	return a
end
for _, s in {"0", "1", "01", "10"} do
	SCHED, POS, FUEL = s, 0, 40
	log("R", s, pcall(f1, 1))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT1_or_value_kept_in_local_then_if_and_later_use
-- hunt_r4a probe11/unthread_variants.luau UT1: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local ok = check(a) or check(b)
	if ok then
		log("then", a)
	else
		log("else", b)
	end
	if c > 2 then
		log("c", c)
	end
	return ok
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT2_while_condition_or_of_inlined_guards
-- hunt_r4a probe11/unthread_variants.luau UT2: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local n = 0
	while check(a + n) or check(b + n) do
		n += 1
		if n > 4 then
			break
		end
	end
	if n > 1 then
		log("n", n)
	end
	return n
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== RDFB_09_hunt_UT3_three_way_or_then_conditional_tail
-- hunt_r4a probe11/unthread_variants.luau UT3 (state machine at O2g0-g2 on v4o; structured by the candidate)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local r
	if check(a) or check(b) or check(c) then
		r = 1
	else
		r = 2
	end
	if r > 1 then
		log("two", r)
	end
	return r
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== RDFB_10_hunt_UT4_and_of_two_ors
-- hunt_r4a probe11/unthread_variants.luau UT4 (state machine at O2g0-g2 on v4o; structured by the candidate)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local r = 0
	if (check(a) or check(b)) and (check(c) or check(d)) then
		r = 1
	else
		r = 2
	end
	while r > 0 do
		r -= 1
		log("w", r)
	end
	return r
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== RDFB_11_hunt_UT5_elseif_chain_of_ors_with_tail
-- hunt_r4a probe11/unthread_variants.luau UT5 (state machine at O2g0-g2 on v4o; structured by the candidate)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local r
	if check(a) or check(b) then
		r = "ab"
	elseif check(c) or check(d) then
		r = "cd"
	else
		r = "none"
	end
	if #r > 2 then
		log("long", r)
	end
	return r
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT6_in_loop_arms_break_continue
-- hunt_r4a probe11/unthread_variants.luau UT6: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local s = 0
	for i = 1, 4 do
		if check(a + i) or check(b + i) then
			s += i
			if s > 5 then
				break
			end
		else
			continue
		end
		if s % 2 == 0 then
			log("even", s)
		end
	end
	return s
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT7_then_arm_returns
-- hunt_r4a probe11/unthread_variants.luau UT7: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	if check(a) or check(b) then
		return "early"
	else
		log("else", c)
	end
	if c > 3 then
		log("big", c)
	end
	return "late"
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== RDFB_12_hunt_UT8_or_inside_value_region
-- hunt_r4a probe11/unthread_variants.luau UT8 (state machine at O2g0-g2 on v4o; structured by the candidate)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local v = (check(a) or check(b)) and c or d
	if v > 4 then
		log("v", v)
	end
	local w = if check(c) or check(d) then a else b
	if w then
		log("w", w)
	end
	return v, w
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== RDFB_13_hunt_UT9_helper_with_or_inlined_twice
-- hunt_r4a probe11/unthread_variants.luau UT9 (state machine at O2g0-g2 on v4o; structured by the candidate)
--@ configs: O2g0 O2g1 O2g2
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
local function both(x, y)
	local r = 0
	if check(x) or check(y) then
		r = 1
	else
		r = -1
	end
	if r > 0 then
		log("pos", x)
	end
	return r
end
function M.f(a, b, c, d)
	local p = both(a, b)
	local q = both(c, d)
	return p + q
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT10_or_register_written_in_then_arm
-- hunt_r4a probe11/unthread_variants.luau UT10: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local ok = check(a) or check(b)
	if ok then
		ok = check(c)
		log("then", ok)
	end
	if ok then
		log("again", d)
	end
	return ok
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT12_or_then_empty_arm
-- hunt_r4a probe11/unthread_variants.luau UT12: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local r = 5
	if check(a) or check(b) then
	else
		r = 7
	end
	if r > 6 then
		log("seven", r)
	end
	return r
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT13_or_with_captured_temp
-- hunt_r4a probe11/unthread_variants.luau UT13: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local ok = check(a) or check(b)
	local get = function() return ok end
	if ok then
		ok = false
	end
	if c > 1 then
		log("get", get())
	end
	return get()
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== GUARD_RDFB_hunt_UT14_repeat_body_or_then_tail
-- hunt_r4a probe11/unthread_variants.luau UT14: structured on v4o in all 9 configs, must stay so
--@ absent: emitted as a state machine
--@ absent: _pc
local LOG = {}
local hits = 0
local function log(...) local t = table.pack(...) for i = 1, t.n do t[i] = tostring(t[i]) end LOG[#LOG + 1] = table.concat(t, " ", 1, t.n) end
local function check(x)
	hits += 1
	if hits > 400 then
		error("too many checks")
	end
	log("chk", x)
	return x % 3 == 0
end
local M = {}
function M.f(a, b, c, d)
	local n = 0
	repeat
		n += 1
		local hit = 0
		if check(a + n) or check(b + n) then
			hit = 1
		end
		if hit > 0 then
			log("hit", n)
		end
	until n >= 3
	return n
end
for _, p in {{3, 4, 5, 6}, {4, 6, 1, 2}, {4, 5, 7, 9}, {1, 2, 3, 4}, {5, 7, 8, 9}} do
	log("R", pcall(M.f, p[1], p[2], p[3], p[4]))
end
print(table.concat(LOG, "\n"))

--== DF_RDCF2_or_then_and_condition_printed_as_if_expression_condition
-- fix_close (2026-11-04 05:31), readability, NOT close family, NOT DA (identical on base and DA a3): found through the DA
-- identity matrix's `chain` context. `if (A or B) and C then .. end` prints as `if if A then C else B and C then` at O0g0-
-- O1g2 on v16j 9f81ae72, k16 789eb582, k43'' f273b9e4 and DA a3 76fbaa78 (O2 structured as written); same with `not B`;
-- `A and (B or C)` is printed as written. Behaviour correct. Owner/letter: lead (conditions / Structurer:chain family).
-- Decision point (instrumented copy, O0g1): Structurer:conditionalBody gets ONE 3-test chain (`condBody b=0 e=11
-- exits=9,7 nodes=3`), so structuring succeeds; the if-expression comes from building the condition from that chain:
-- bytecode `JUMPIFEQ x,1 -> 4 (test C)`, `JUMPIFNOT c -> 9 (false)`, then 4: `JUMPIFEQ y,3 -> 9`, 7: then-block. Test C is
-- shared by the two true paths of `x == 1 or c`; Structurer:chainCond emits `if A then C else B and C` instead of
-- factoring the shared successor as `(A or B) and C`.
--@ absent: if if
local function f(x, y, c)
	if (x == 1 or c) and y ~= 3 then
		return 1
	end
	return 0
end
print(f(1, 2, true), f(2, 2, false), f(2, 3, false), f(1, 3, true))

--== CS_STYLE_GHOST_RETURNED
--@ configs: O1g1 O2g1
--@ present: v1.Color3 = Color3.fromRGB(136, 0, 0)
--@ present: v1.SurfaceColor3 = Color3.fromRGB(111, 0, 0)
--@ present: v1.Color3 = Color3.fromRGB(0, 0, 0)
--@ present: v1.SurfaceColor3 = Color3.fromRGB(0, 0, 0)
local ghost = nil
local function update(ok)
	if not ok then
		ghost.Color3 = Color3.fromRGB(136, 0, 0)
		ghost.SurfaceColor3 = Color3.fromRGB(111, 0, 0)
	else
		ghost.Color3 = Color3.fromRGB(0, 0, 0)
		ghost.SurfaceColor3 = Color3.fromRGB(0, 0, 0)
	end
end
local function spawnGhost(part)
	ghost = part
	update(false)
end
return spawnGhost, update

--== CS_STYLE_RECEIVER_DIRECT
--@ configs: O1g2
--@ present: = current
--@ absent: current.value = replace()
local original = {}
local current = original
local function replace()
	current = {}
	return 42
end
local function update()
	current.value = replace()
end
update()
print(original.value, current.value)

--== DG193_STYLE_DYNAMIC_CAPTURE
--@ absent: ({})
local cache = {}
local seen = {}
local function add(k, v)
	cache[k] = v
	seen[#seen + 1] = k
end
return add

--== DG193_STYLE_GENERIC_LOOP
--@ absent: ({})
local function build(list)
	local out = {}
	for i, v in list do
		out[v] = i
	end
	return out
end
return build

--== DG193_STYLE_NONPREDICTING
--@ configs: O0g1 O1g1 O1g2
--@ absent: ({})
local z, t = 0, {}
return function()
	t[2] = z
	t["not a field"] = z
	for i = 1, 17 do t[i] = z end
	return t
end

--== DG193_STYLE_FIELDS
--@ configs: O0g1 O1g1 O1g2
--@ present: ({})
local function build(a)
	local z, t = 0, {}
	t.c = a
	t.on = a
	return z, t
end
return build

--== DG193_STYLE_FIRST_INDEX
--@ configs: O0g1 O1g1 O1g2
--@ present: ({})
local z, t = 0, {}
t[1] = z
return t, z

--== DG193_STYLE_LOOP_INDEX
--@ configs: O0g1 O1g1 O1g2
--@ present: ({})
local z, t = 0, {}
for i = 1, 4 do t[i] = z end
return t, z

--== DG193_STYLE_NESTED
--@ configs: O0g1 O1g1 O1g2
--@ present: ({})
local z, t = 0, {}
return function()
	return function()
		t.c = 1
		t.on = 2
		return z
	end
end

--== DG193_STYLE_FUNCTION
--@ configs: O0g1 O1g1 O1g2
--@ present: ({})
local z, t = 0, {}
function t.m() return z end
function t:n() return self.m() end
return t, z

--== S257_fuzz_r3b_67_staged_prefix_stays_structured
-- #257 structure control: fuzz_r3b seed 67's main2 at O2g2 goes through Structurer:stageForward with an inlined
-- operand prefix whose locals are read only inside their staged blocks. The first #262 head refused that staging and
-- the function fell back to the state machine; it must stay structured.
--@ configs: O2g2
--@ absent: _pc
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
		if v ~= v then
			return "nan"
		end
		return string.format("%.17g", v)
	elseif t == "string" then
		return "'" .. esc(v) .. "'"
	elseif t == "vector" then
		return string.format("v(%.9g,%.9g,%.9g)", v.x, v.y, v.z)
	elseif t == "table" then
		local id = rawget(v, "id")
		return if id ~= nil then "T" .. tostring(id) else "tbl"
	elseif t == "boolean" or t == "nil" then
		return tostring(v)
	end
	return t
end
local function log(...)
	local n = select("#", ...)
	local p = {}
	for i = 1, n do
		p[i] = fmt((select(i, ...)))
	end
	LOG[#LOG + 1] = table.concat(p, " ")
end
function glog(...)
	log(...)
end
local function T(x)
	log("T", x)
	return x
end
function GT(x)
	log("GT", x)
	return x
end
local function E(e)
	if type(e) == "table" then
		return rawget(e, "code") or "tbl"
	end
	return (string.gsub(tostring(e), "^[^\n]-:%d+: ", ""))
end
local function R(ok, ...)
	if ok then
		return ok, ...
	end
	return ok, E((...))
end
local D = {3, -2, 0.5, 7, 0, 10, -7, 2, 1, 4}
local SD = {"abc", "Hello", "", "x y", "a\0b", "end"}
local KC = 0
local function K(k)
	KC += 1
	log("K", k)
	return k
end
local MT = {}
local VID = 0
local function V(n)
	VID += 1
	return setmetatable({n = n, id = VID}, MT)
end
local function N(x)
	if type(x) == "table" then
		return rawget(x, "n")
	end
	return x
end
MT.__add = function(a, b) log("__add", N(a), N(b)) return V(N(a) + N(b)) end
MT.__sub = function(a, b) log("__sub", N(a), N(b)) return V(N(a) - N(b)) end
MT.__mul = function(a, b) log("__mul", N(a), N(b)) return V(N(a) * N(b)) end
MT.__div = function(a, b) log("__div", N(a), N(b)) return V(N(a) / N(b)) end
MT.__mod = function(a, b) log("__mod", N(a), N(b)) return V(N(a) % N(b)) end
MT.__idiv = function(a, b) log("__idiv", N(a), N(b)) return V(N(a) // N(b)) end
MT.__pow = function(a, b) log("__pow", N(a), N(b)) return V(N(a) ^ N(b)) end
MT.__unm = function(a) log("__unm", N(a)) return V(-N(a)) end
MT.__concat = function(a, b) log("__concat", N(a), N(b)) return tostring(N(a)) .. "&" .. tostring(N(b)) end
MT.__len = function(a) log("__len", N(a)) return 2 * N(a) end
MT.__eq = function(a, b) log("__eq", N(a), N(b)) return N(a) == N(b) end
MT.__lt = function(a, b) log("__lt", N(a), N(b)) return N(a) < N(b) end
MT.__le = function(a, b) log("__le", N(a), N(b)) return N(a) <= N(b) end
MT.__call = function(self, x, y) log("__call", N(self), x, y) return N(self) + (x or 0), "c" end
MT.__index = function(t, k) log("__index", k) if k == "dbl" then return 2 * rawget(t, "n") end return nil end
MT.__newindex = function(t, k, v) log("__newindex", k, v) rawset(t, k, v) end
MT.__iter = function(t)
	local i = 0
	return function()
		i += 1
		if i <= 3 then
			return i, rawget(t, "n") * i
		end
		return nil
	end
end
local BASEC = {greet = function(self, x) log("greet", rawget(self, "id"), x) return "hi" .. tostring(x) end, kind = "base"}
local MIDC = setmetatable({mid = function(self) return "mid" end}, {__index = BASEC})
local FNC = setmetatable({}, {__index = function(t, k) log("FNC.__index", k) return MIDC[k] end})
local function C(id)
	return setmetatable({id = id}, {__index = FNC})
end
local BASE = D[2] + D[4]
local ACC = 0
local TBL = {}
local CL = {}
local CT = {0, 0, 0}
local CS = {s = ""}
local function BUMP(d)
	ACC += d
	return ACC
end
local g1 = D[7]
local g2 = D[5]
local g3 = D[10]
local gs4 = SD[4]
local go5 = V(D[8])
local go6 = V(D[10])
local function h7(h7_a)
	local t8 = (h7_a ~= h7_a and (h7_a - h7_a) or h7_a)
	log("h7", t8)
	return t8 + h7_a
end
local function h9(h9_a, h9_b, h9_c)
	return math.max(h9_a, h9_b) + bit32.band(math.floor(math.abs(h9_a)) % 1024, 7)
end
local function h10(h10_a, h10_b, h10_c)
	local t11 = h7(h10_a)
	glog("h10", t11)
	return t11 + h10_a
end
local function h12(h12_a)
	return h10(math.ceil(h12_a / 2), (select("#", h12_a, h12_a)), (if h12_a >= h12_a then 0.1 else -1)) * 2 - h7(h12_a)
end
local function h13(h13_a)
	if h13_a > h13_a then
		return true
	end
	glog("h13")
	return h13_a == h13_a
end
local function h14(h14_a, h14_b)
	log("h14", h14_a, h14_b)
end
local function h15(h15_a, h15_b, h15_c)
	local t16 = (if h13(0.5) then h15_c else h10(h15_b, h15_c, h15_c))
	glog("h15", t16)
	return t16 + h15_a
end
log("\xB1ve", (h15(g3, (GT(g2) // -3), g3) - g1))
local v17 = g3
log((math.sign((0xff - v17)) - v17) >= h12(g3))
g3 = if (if not h13(g1) then g2 else h12(g2)) <= ((h15(g3, g3, g1) + h7(g1)) - h10(1, v17, h15(g3, g3, v17))) then (h9(1, v17, GT(12.75)) + h15(g1, (g1 - v17), 3)) else g3
local function main1(a, b, c, s)
	local h18 = function(h18_a, h18_b)
		return h15(h18_a, 1, h18_a) * 2 - h9(h9(h18_b, 0.5, 100), h7(0), h18_a)
	end
	local h19 = function(h19_a, h19_b)
		local s20 = h7(0)
		for i21 = 1, 1 do
			s20 = (s20 + h19_a * i21) % 1000
			if s20 > 5 then
				break
			end
		end
		return s20
	end
	h15(b, (bit32.band(math.floor((a + g1)) % 256, 0x0f) % 3), (if not h13(b) then 0.5 else (h19(g2, v17) - h18(a, 1))))
	for i, v in go6 do
		log("iter", i, v)
	end
	local t22 = {1, 2, 3}
	t22[1], t22[0 % 3 + 1] = t22[3], GT(v17)
	log(t22[1], t22[2], t22[3])
	log(bit32.bor(2, 8), ('a.b.c'):len(), bit32.extract(2, 0, 2))
	log(-100)
	log(v17, s)
	return h15(v17, g1, h9((if (-100 ~= g3 and g2 == a) then 3.14159 else h7(g3)), b, 0.5))
end
local function main2(a, b, c, s)
	local function h23(h23_a, h23_b)
		return h23_a * 2 + BASE
	end
	local function h24(h24_a, h24_b)
		return h24_a .. "-" .. string.rep("ab", h24_b % 3)
	end
	if h13(a) then
	elseif h13(0, T(0)) then
	end
	for i25 = 1, math.min(3, 4) do
		local cf26 = function(p27)
			b %= 0.5
			b = b % 1000
			log(b)
			h14(h7(p27), p27)
			return h9(100, h23(g2, c), 3)
		end
		CL[#CL + 1] = cf26
		local t28 = {}
		for i29 = 1, 6 do
			if i29 % 2 ~= 0 then
				t28[i29] = i29 * (1.5 % 0.5)
			end
		end
		log(#t28, select("#", table.unpack(t28)))
		for k, v in ipairs(t28) do log("ip", k, v) end
		local v30 = h23(b, math.floor(h10(a, 2, g3)))
	end
	local t31 = {a = {(b + (if 1024 >= -1 then 0b101 else 0.1)), math.clamp((a < 1e-3 and a or g1), -5, 5)}, ["export"] = c, {h15(h7(2), g3, v17), nil}, f = tostring(0b101) .. [[%d%s%%]]}
	log(#t31.a, t31["export"], #t31[1], t31.f, #t31)
	log(h7(a), "[[x]]", tostring(h12(g3)), ((h13(g3) and (h13(g3) and h13(b))) and bit32.band(math.floor(h23(a, (if b == 12.75 then g1 else g1))) % 256, 0x0f) or 1.5))
	local t32 = table.create(4, -math.min(v17, g1, 3))
	t32[6] = nil
	local t32b = table.move(t32, 1, 4, 2, table.clone(t32))
	log(#t32, #t32b, t32b[1], t32b[5], table.isfrozen(t32))
	table.clear(t32)
	log(#t32, next(t32) == nil)
	return 1_000
end
log("main1", R(pcall(main1, D[3], D[3], D[3], SD[3])))
log("main1", R(pcall(main1, D[1], D[9], D[4], SD[4])))
log("main2", R(pcall(main2, D[7], D[1], D[1], SD[3])))
log("main2", R(pcall(main2, D[10], D[6], D[7], SD[4])))
log("main2", R(pcall(main2, D[4], D[4], D[5], SD[6])))
for i = 1, #CL do
	log("CL", i, CL[i](i))
end
log("end", ACC, KC, #TBL, CT[1], CT[2], CT[3], CS.s)
print(table.concat(LOG, "\n"))
