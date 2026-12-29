--== BQ192_ISSUE_MIRROR_METHOD
-- The store of `function M.get()` shares get's header line with no inlined code of get.
local function mirror(v)
	local w = v * 2
	return w + 1
end

local function useMirror(a)
	local x = mirror(a)
	local y = mirror(x)
	return x, y
end

local M = {}
function M.get()
	return 1
end

print(pcall(useMirror, 3))
print(pcall(useMirror, -4))
print(pcall(M.get))
return useMirror, M

--== BQ192_ISSUE_MIRROR_LOCAL
local function mirror(v)
	local w = v * 2
	return w + 1
end

local function useMirror(a)
	local x = mirror(a)
	local y = mirror(x)
	return x, y
end

local function get()
	return 1
end

print(pcall(useMirror, 5))
print(pcall(get))
return useMirror, get

--== BQ192_ISSUE_PREDICATE
-- The caller's JUMPIFNOT keeps mirror's last line just past the restored call.
local function mirror(v)
	local w = v * 2
	return w > 3
end

local function useMirror(a, b)
	if mirror(a) then
		return b
	end
	return a
end

print(pcall(useMirror, 1, "b"))
print(pcall(useMirror, 2, "b"))
return useMirror

--== BQ192_ASSIGNED_FIELD_FUNCTION
local function scale(v)
	local w = v * 3
	return w - 1
end

local function useScale(a)
	local x = scale(a)
	local y = scale(x)
	return x, y
end

local M = {}
M.get = function()
	return 2
end

print(pcall(useScale, 2))
print(pcall(M.get))
return useScale, M

--== BQ192_CONNECT_CALLBACK
-- The receiver read and the NAMECALL share the callback's header line; the CALL shares its closing line. The method
-- definition's table load (`button.Click`) shares Connect's header line and is not the closure's own data flow, so
-- the coverage check refuses the chunk: behaviour only.
local function double(v)
	local w = v * 2
	return w + 3
end

local fired = {}
local button = { Click = {} }
function button.Click:Connect(fn)
	table.insert(fired, fn)
	return #fired
end

local function useDouble(a)
	local x = double(a)
	local y = double(x)
	return x, y
end

local id = button.Click:Connect(function(n)
	print("clicked", n)
	return n * 2
end)

print(id, pcall(useDouble, 4))
print(pcall(fired[1], 7))
return useDouble

--== BQ192_TABLE_OF_CLOSURES
local function triple(v)
	local w = v * 3
	return w + 2
end

local function useTriple(a)
	local x = triple(a)
	local y = triple(x)
	return x, y
end

local handlers = {
	function(v)
		return v + 1
	end, function(v)
		return v - 1
	end,
	named = function(v)
		return v * 10
	end,
}

print(pcall(useTriple, 3))
print(pcall(handlers[1], 1), pcall(handlers[2], 1), pcall(handlers.named, 2))
return useTriple, handlers

--== BQ192_IIFE
local function bump(v)
	local w = v + 4
	return w * 2
end

local function useBump(a)
	local x = bump(a)
	local y = bump(x)
	return x, y
end

-- A vararg function expression is never inlined: its creation and call share its header and closing lines.
local value = (function(...)
	local n = ...
	return n * 5
end)(3)

print(value, pcall(useBump, 1))
return useBump

--== BQ192_CLOSING_LINE_CONSUMER
local function shift(v)
	local w = v - 2
	return w * 4
end

local seen = {}
local function apply(fn, ...) -- vararg: never inlined, so the call below stays a call
	fn(...)
	return #seen
end

local function useShift(a)
	local x = shift(a)
	local y = shift(x)
	return x, y
end

-- The callback's implicit return is on the closing line, with the argument load and the call. The argument load is
-- not the closure's own data flow, so the coverage check refuses the chunk: behaviour only.
local applied = apply(function(v)
	table.insert(seen, v + 100)
end, 5)

print(applied, seen[1], pcall(useShift, 6))
return useShift

--== BQ192_PLAIN_PREDICATE_TAIL
local function weight(v)
	local w = v * 2
	return w - 6
end

local function pick(a, b)
	if weight(a) then
		return b
	end
	return a
end

local function positive(a)
	if not weight(a) then
		return "falsy"
	end
	return "truthy"
end

print(pcall(pick, 3, "b"), pcall(pick, 9, "c"))
print(pcall(positive, 1))
return pick, positive

--== BQ192_COMPARISON_TAIL
local function weight(v)
	local w = v * 2
	return w - 6
end

local function atLeast(a, b)
	if weight(a) >= b then
		return "yes"
	end
	return "no"
end

local function equalsTwo(a)
	return weight(a) == 2
end

print(pcall(atLeast, 5, 4), pcall(atLeast, 2, 4))
print(pcall(equalsTwo, 4), pcall(equalsTwo, 5))
return atLeast, equalsTwo

--== BQ192_REVERSED_COMPARISON
local function weight(v)
	local w = v * 2
	return w - 6
end

local function below(a, b)
	if b < weight(a) then
		return "above"
	end
	return "below"
end

local function isTwo(a)
	return 2 == weight(a)
end

print(pcall(below, 5, 1), pcall(below, 1, 5))
print(pcall(isTwo, 4), pcall(isTwo, 1))
return below, isTwo

--== BQ192_NEG_OBSERVABLE_STORE
-- c's own body stores on its single line: a store there can be inlined code of c. The restorable keep calls make the
-- coverage check run, and the observer shows a wrongly exempt store at O0/O1.
local log = {}
local M = setmetatable({}, { __newindex = function(t, k, v)
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, k .. ":" .. d)
	rawset(t, k, v)
end })
local function keep(v)
	local w = v * 2
	return w
end

local function run(a)
	local p = keep(a)
	local q = keep(p)
	local function c(x) M.k = x end c(c)
	return p + q, M.k ~= nil, table.concat(log, ",")
end

print(pcall(run, 1))

--== BQ192_NEG_OVERLAPPING_ONE_LINE_OWNERS
-- Two one-line owners share a line, so it is f's and g's. The keep calls make the coverage check run; f observes.
local function keep(v)
	local w = v * 2
	return w
end
local function useBoth(a)
	local p = keep(a)
	local q = keep(p)
	local function f(v) return v + #debug.traceback() * 0 + 1 end local function g(v) return f(v) * 2 end
	return p + q, f(a), g(a), g(f(a))
end

print(pcall(useBoth, 3))

--== BQ192_NEG_TAIL_OTHER_CONSUMER
local function mirror(v)
	local w = v * 2
	return w + 1
end

local function pack(a, b, c)
	local t = { mirror(a) }
	if (b and mirror(a) or mirror(c)) then
		return t[1], "left"
	end
	return t[1], "right"
end

print(pcall(pack, 1, true, 2), pcall(pack, 1, false, 2))
print(pcall(pack, 0, nil, -1))
return pack

--== BQ192_NEG_ADJACENT_SPECIALIZED_TAIL
local function mirror(v)
	local w = v * 2
	return w + 1
end

local function same(v)
	if mirror(v) == mirror(2) then
		return "same"
	end
	return "different"
end

print(pcall(same, 2), pcall(same, 3))
return same

--== BQ192_NEG_NESTED_RESIDUAL
-- P(P(x, 2), 3): the inner copy is a residual of the outer one. The keep calls make the coverage check run; P observes.
local names = {}
local function depth()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(names, d)
	return 0
end
local function keep(v)
	local w = v * 2
	return w
end
local function P(a, k)
	local w = a * k + depth()
	return w + 1
end

local function nest(x)
	local p = keep(x)
	local q = keep(p)
	return p + q, P(P(x, 2), 3)
end

print(pcall(nest, 1))
print(table.concat(names, ","))

--== BQ192_NEG_INLINED_FUNCTION_EXPRESSION
-- O2 inlines (and folds) a called function expression: unrestorable inline code, a real gap.
local function bump(v)
	local w = v + 4
	return w * 2
end

local function useBump(a)
	local x = bump(a)
	local y = bump(x)
	return x, y
end

local value = (function(n)
	return n * 5
end)(3)

print(value, pcall(useBump, 1))
return useBump

--== BQ192_NEG_H_CONSTANT_INDEX
-- #192 review: the copy's constant-index GETTABLEKS takes the index line, f's last line (Compiler.cpp setDebugLine).
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function f(t, k)
	return t[
		k], k
end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_ADD_NIL_CLASS
-- #192 review: the copy's ADD lands on f's last line, which holds only f's bare return.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function f(a, b) local r = a +
b end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_INDEX_NIL_CLASS
-- #192 review: the copy's GETTABLEKS lands on f's last line, which holds only f's bare return.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function f(t, k) local v = t[
k] end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_INDEX_GLUE_CLASS
-- #192 review: the copy's GETTABLEKS lands on f's last line, which holds only loads and returns.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function f(t, k) local v = t[
k] return v end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_UPVALUE_HEADER
-- #192 review: f's upvalues are the caller's locals, so the copy needs no GETUPVAL and its ADD takes f's header line.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function outer(x, y)
	local function f() local r = x +
	y end
	local p = keep(x)
	local q = keep(x)
	f()
	return p, q
end
print(outer(setmetatable({}, mt), 1))
print(table.concat(log, ","))

--== BQ192_NEG_H_NONE_HEADER
-- #192 review: f has no code on its header line; its copy's MINUS lands there.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = {}
mt.__mul = onOp
mt.__add = onOp
mt.__unm = onOp
mt.__index = onOp
local function keep(v)
	local w = v * 2
	return w
end
local function outer(x)
	local function f() local r = -
	x end
	local p = keep(x)
	local q = keep(x)
	f()
	return p, q
end
print(outer(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_CREATION_WINDOW_STORE
-- A copy of two-line f runs on f's closing line before the store that consumes f; its index op lands there.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = { __index = onOp, __mul = onOp }
local function keep(v)
	local w = v * 2
	return w
end
local M = {}
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) local v = t[
k] end f(x, "s") M.k = f
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_CREATION_WINDOW_GLOBAL
-- As BQ192_NEG_H_CREATION_WINDOW_STORE, consumed by a global store.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = { __index = onOp, __mul = onOp }
local function keep(v)
	local w = v * 2
	return w
end
local M = {}
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) local v = t[
k] end f(x, "s") G = f
	return p, q
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_H_CREATION_WINDOW_UPVALUE
-- As BQ192_NEG_H_CREATION_WINDOW_STORE, consumed by an upvalue store.
local log = {}
local function onOp()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local mt = { __index = onOp, __mul = onOp }
local function keep(v)
	local w = v * 2
	return w
end
local M = {}
local up
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) local v = t[
k] end f(x, "s") up = f
	return p, q, up ~= nil
end
print(use(setmetatable({}, mt)))
print(table.concat(log, ","))

--== BQ192_NEG_TAIL_JUMP_INTO
-- T rejection (bqJumpsInto): the `a` branch of `a and weight(b)` also jumps to the comparison after weight's body.
local log = {}
local function weight(v)
	local w = v * 2
	return w - 6
end
local function pick(a, b)
	if (a and weight(b)) == 0 then
		table.insert(log, type(debug.info(1, "f")))
		return "yes"
	end
	return "no"
end
print(pcall(pick, false, 3), pcall(pick, true, 4), pcall(pick, 1, 3))
print(table.concat(log, ","))

--== BQ192_NEG_SPLIT_INDEX_HEADER
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local function keep(v)
	local w = v * 2
	return w
end
local ID = {}
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local h = x[1] local function f(t, k) return t[
k] end
	ID[f] = "f"
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, { __index = note, __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_SPLIT_INDEX_DISJOINT
-- A later function's field read cannot be the key in get's return.
local function get(t, k) return t[k] end
local function mirror(v)
	local w = v * 2
	return w + 1
end
local function use(t)
	local a = t.field
	local p = mirror(a)
	local q = mirror(p)
	return p, q
end
print(use({ field = 4 }))
return use, get

--== BQ192_TRAILING_GETTER
local function mirror(v)
	local w = v * 2
	return w + 1
end
local function use(a)
	local p = mirror(a)
	local q = mirror(p)
	return p, q
end
local M = { n = 3 }
local function get(t, k) return t[k] end
print(use(M.n))
return use, get

--== BQ192_NEG_SPLIT_INDEX_WIDE
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local function keep(v)
	local w = v * 2
	return w
end
local ID = {}
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local h = x[1] local function f(t, k) return t[
k] end
	ID[f] = "f"
	f(x, 300)
	f(x, 1.5)
	f(x, true)
	return p, q
end
print(use(setmetatable({}, { __index = note, __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_SPLIT_ADD_HEADER
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 3
end
local function keep(v)
	local w = v * 2
	return w
end
local ID = {}
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local h = x[1] local function f(a, b) return a +
b end
	ID[f] = "f"
	f(x, "s")
	return p, q
end
print(use(setmetatable({}, { __index = note, __mul = note, __add = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_ALIAS_STORE
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x, M)
	local p = keep(x)
	local q = keep(x)
	local function f(t, v) t.k = v end f(M, f)
	return p, q, M.k == f
end
print(use(4, {}))
return use

--== BQ192_NEG_NESTED_CREATION
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function outer(v)
		local function f(t)
			local function g() return t end
			return g
		end
		return f(v)
	end
	local inner = outer(x)
	return p, q, inner()
end
print(use(7))
return use

--== BQ192_NEG_CALL_FRAME
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x)
	local p = keep(x)
	local q = keep(x)
	-- Reassignment keeps the self-argument call in bytecode instead of specializing it away.
	local function f(fn) return type(fn) end local v = f(f)
	f = keep
	return p, q, v, f == keep
end
print(use(5))
return use

--== BQ192_NEG_OPEN_ARGUMENTS
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x, g)
	local p = keep(x)
	local q = keep(x)
	return p, q, (g
	)(function() return x end)
end
print(use(6, function(fn) return fn(), 8, 9 end))
return use

--== BQ192_VARARG_LIST
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x, g, ...)
	local p = keep(x)
	local q = keep(x)
	local t = { function() return x end, ... }
	return p, q, t[1](), #t, g(function() return x end, ...)
end
print(use(6, function(fn, ...) return fn(), ... end, 8, 9))
return use

--== BQ192_NEG_TW_WRAPPER2
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	return weight(t) == -2
end
local function use(x)
	print("check")
	local q = isLight(x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_TW_PURE_IF
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	return weight(t)
end
local function use(x)
	print("check")
	if isLight(x) then
		return 1
	end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_TW_PURE_WRAPPER
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	return weight(t)
end
local function use(x)
	local q = isLight(x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_W_NE
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t) return weight(t) ~= -2 end
local function use(x)
	print("check")
	local q = isLight(x)
	return q
end
print(pcall(use, setmetatable({}, { __index = note, __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_W_TRACEBACK
local log = {}
local function note()
	table.insert(log, select(2, string.gsub(debug.traceback(), "\n", "")))
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t) return weight(t) == -2 end
local function use(x)
	print("check")
	local q = isLight(x)
	return q
end
print(pcall(use, setmetatable({}, { __index = note, __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_TW_WRAPPER_FOLDED
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t, loud)
	if loud then
		print("checking")
	end
	return weight(t) == -2
end
local function use(x)
	local q = isLight(x, false)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_TW_WRAPPER_FOLDED_IF
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function measure(t, loud)
	if loud then
		print("checking")
	end
	return weight(t)
end
local function use(x)
	if measure(x, false) then
		return "heavy"
	end
	return "none"
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_THR_20
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	w += 1
	w += 1
	w += 1
	w += 1
	w += 1
	w += 1
	w += 1
	w += 1
	return w - 6
end
local function isLight(t, p, q, r, s)
	return weight(t) == -2
end
local function use(x, y)
	local s = y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	s += y
	local q = isLight(x, 1, 2, 3, 4)
	return q, s
end
local function outer(x, y)
	local a, b = use(x, y)
	return a, b
end
print(pcall(outer, setmetatable({}, { __mul = note }), 1))
print(table.concat(log, ","))
return use

--== BQ192_NEG_OPEN_ARGS_OWN_LINE
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x, g)
	local p = keep(x)
	local q = keep(x)
	return p, q, (g
	)(function() return x end)
end
local cb = function(fn) return fn(), 8, 9 end
print(use(6, cb))
return use

--== BQ192_APPLY_WEIGHT
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
print(pcall(use, 4), pcall(use, -1))
return use

--== BQ192_SIBLING_CALLERS
local function weight(v)
	local w = v * 2
	return w - 6
end
local function f1(x)
	local a = weight(x)
	return a + 1
end
local function f2(x)
	local b = weight(x)
	return b + 2
end
print(pcall(f1, 5), pcall(f2, 5))
return f1, f2

--== BQ192_USE_AND_MAIN_CALLERS
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local a = weight(x)
	return a + 1
end
local x = ...
local b = weight(x or 5)
print(pcall(use, 5), b)
return use, b

--== BQ192_UNRELATED_RECURSIVE
local function weight(v)
	local w = v * 2
	return w - 6
end
local function fact(n)
	if n <= 1 then return 1 end
	return n * fact(n - 1)
end
local function use(x)
	local a = weight(x)
	return a + 1
end
print(pcall(fact, 4), pcall(use, 5))
return fact, use

--== BQ192_UNRELATED_LOCAL_UPVAL
local floor = math.floor
local function weight(v)
	local w = v * 2
	return w - 6
end
local function rnd(x)
	return floor(x + 0.5)
end
local function use(x)
	local a = weight(x)
	return a + 1
end
print(pcall(rnd, 2.6), pcall(use, 5))
return rnd, use

--== BQ192_UNRELATED_BOOL_ARG
local function weight(v)
	local w = v * 2
	return w - 6
end
local function show(a)
	print("v", a == 1)
end
local function use(x)
	local a = weight(x)
	return a + 1
end
print(pcall(show, 1), pcall(use, 5))
return show, use

--== BQ192_UNRELATED_ZERO_ARG_CB
local cb = ...
local function unrelated()
	return cb()
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local q = weight(x) == -2
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated

--== BQ192_TW_DIRECT_CONTROL
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local q = weight(x) == -2
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_TAIL_DISCARD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	if weight(t) == -2 then return 1 end
	return 0
end
local function use(x)
	print("check")
	isLight(x)
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_IF_TAIL_DISCARD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	if weight(t) == -2 then return 1 end
	return 0
end
local function use(x)
	print("check")
	if x then isLight(x) end
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_SWALLOWED_MOVE
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function gate(t)
	local q = weight(t)
	return q
end
local function use(x)
	local y = gate(x)
	return y
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_HO_PARAM_WRAPPER
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function apply(fn, t)
	return fn(t) == -2
end
local function use(x)
	print("check")
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	local q = apply(weight, x)
	return q, weight
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_APPLY_WEIGHT_FRAMES
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v, ...)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_APPLY_WEIGHT_UNRELATED_PARAM
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v, ...)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated

--== BQ192_NOOP_SAME_LINE_RETURN
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local M = {}
	local y = weight(x)
	if y then
		function M.noop() end return end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NOOP_CMP_SAME_LINE_RETURN
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local M = {}
	local y = weight(x)
	if y then
		function M.noop(a) return a == 1 end return end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_EACH_HELPER
local function weight(v)
	local w = v * 2
	return w - 6
end
local function each(list, fn)
	for _, v in list do fn(v) end
end
local function use(x)
	local a = weight(x)
	local b = weight(a)
	return a + b
end
print(pcall(use, 5))
return use, each

--== BQ192_SIBLING_TAIL_ACCESSORS
local function weight(v)
	local w = v * 2
	return w - 6
end
local function total(t)
	return weight(t.a)
end
local function other(t)
	return weight(t.b)
end
print(pcall(total, { a = 5 }), pcall(other, { b = 7 }))
return total, other

--== BQ192_NESTED_HELPER_CHAIN
local function weight(v)
	local w = v * 2
	return w - 6
end
local function helper(x, n)
	print("h", n)
	local a = weight(x)
	local s = a
	for i = 1, n do
		s = s + i * 2 - 1
	end
	for j = 1, n do
		s = s - j + 3
	end
	if s > 50 then
		s = s - 10
	elseif s < -50 then
		s = s + 10
	end
	return s
end
local function use(x, n)
	local a = weight(x)
	local r = helper(a, n)
	local t = helper(r, n)
	return r + t
end
print(pcall(use, 5, 3))
return use, helper

--== BQ192_NEG_TAIL_DISCARD_RETVAL
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t)
	if weight(t) == -2 then return 1 end
	return 0
end
local function use(x)
	print("check")
	isLight(x)
	return x
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_AND_DISCARD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t, n)
	local a = weight(t)
	return n and a
end
local function use(x)
	print("check")
	isLight(x, false)
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_OR_DISCARD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function isLight(t, n)
	local a = weight(t)
	return n or a
end
local function use(x)
	print("check")
	isLight(x, -2)
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_FASTCALL_ABS
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function w(t, n)
	local k = math.abs(n)
	return weight(t) == -k
end
local function use(x)
	print("check")
	if w(x, -2) then return 1 end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_FASTCALL_MAX
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function w(t, k)
	local m = math.max(k, 1)
	return weight(t)
end
local function use(x)
	print("check")
	return (w(x, 1))
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_HO_PARAM_OMITTED_ARG
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function apply(fn, t)
	return fn(t) == -2
end
local function use(x)
	print("check")
	local function weight(v, opt)
		local w = v * 2
		return w - 6
	end
	local q = apply(weight, x)
	return q, weight
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_PARAM_CALL_PREFIX
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function w(t, n)
	n()
	return weight(t) == -2
end
local function use(x)
	print("check")
	local function empty() end
	local q = w(x, empty)
	return q, empty
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_PARAM_CALL_POST
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function w(t, n)
	local a = weight(t)
	n()
end
local function use(x)
	print("check")
	local function empty() end
	w(x, empty)
	return empty
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_LOCAL_CALL_PREFIX_FOLD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function h(flag)
	if flag then
		local a = 1 + 2 + 3
		local b = a * 4 * 5
		local c = b - 6 - 7
		local d = c + 8 + 9
		local e = d * 10
		local f = e + 11
		local g = f + 12
		print(g)
	end
end
local function w(t, flag)
	h(flag)
	return weight(t) == -2
end
local function use(x)
	print("check")
	return w(x, false)
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_HO_PARAM_LOCAL_ALIAS
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(fn, t)
	return fn(t) == -2
end
local function use(x)
	print("check")
	local f = weight
	return apply(f, x), f
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_SETUPVAL_SELF_ASSIGN
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	print("check")
	local y = 0
	local function w(t)
		y = y
		return weight(t) == -2
	end
	local a = w(x)
	return a, w
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_NEG_SETUPVAL_POST_DISCARD
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	print("check")
	local y = 0
	local function w(t)
		local a = weight(t)
		y = y
	end
	w(x)
	return w
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use

--== BQ192_TAIL_DISCARD_RETLOAD_BRANCH
local D = {}
function D.p(x) local n = 1 while debug.info(n, "f") do n += 1 end print(x, n) end
local function F(v) local w = v * 2 D.p(w + 1) end
local function W(c) if c then F(1) else F(2) end return 1 end
local function use(c) W(c) end
local T = {use}
T[1](true)
T[1](false)
return W, F

--== BQ192_NEG_TAIL_DISCARD_RETLOAD_WRAPPER
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function W(t, c)
	if c then
		local _ = weight(t)
	else
		local _ = weight(t)
	end
	return 1
end
local function use(x, c, y)
	print("check")
	W(x, c)
	return y
end
print(pcall(use, setmetatable({}, { __mul = note }), true, 9))
print(pcall(use, setmetatable({}, { __mul = note }), false, 9))
print(table.concat(log, ","))
return use

--== BQ192_NEG_HO_PARAM_LOOP_ALIAS
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(fn, t)
	return fn(t) == -2
end
local function outer(t)
	local out = {}
	for i, v in ipairs(t) do
		local f = weight
		local function use(x)
			print("check")
			local g = f
			return apply(g, x or v), g
		end
		out[i] = use
	end
	return out
end
local xs = outer({ setmetatable({}, { __mul = note }) })
print(pcall(xs[1], false))
print(table.concat(log, ","))
return xs

--== BQ192_NEG_HO_PARAM_REUSED_REG_ALIAS
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(fn, t)
	return fn(t) == -2
end
local function outer()
	local u
	do
		local tmp = setmetatable({}, {})
		print(type(tmp))
	end
	do
		local f = weight
		local function use(x)
			print("check")
			local g = f
			return apply(g, x), g
		end
		u = use
	end
	local tmp2 = setmetatable({}, {})
	return u, type(tmp2)
end
local u = outer()
print(pcall(u, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return u
