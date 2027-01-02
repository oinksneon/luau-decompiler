--== AUD_R23_loop_twice
-- PR F (R23 closure identity): self-recursive local function registered through an O2-inlined helper
-- and created in a loop must keep DUPCLOSURE sharing (`rawequal` == true).
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local seen = {}
for i = 1, 2 do
	local function f(n)
		if n > 0 then
			return f(n - 1)
		end
		return n
	end
	register("f", f)
	seen[i] = f
end
print(rawequal(seen[1], seen[2]))

--== AUD_R23_factory_noinline
-- PR F (R23 closure identity): non-inlined factory returning a registered self-recursive local function
-- must share the closure across calls.
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local M = {}
function M.make()
	local function f(n)
		if n > 0 then
			return f(n - 1)
		end
		return n
	end
	register("f", f)
	return f
end
local a, b = M.make(), M.make()
print(rawequal(a, b), a(2), b(3))

--== AUD_R23_loop_named_upval
-- PR F (R23 closure identity): loop-created self-recursive handler with custom name keeps identity.
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local out = {}
for i = 1, 3 do
	local function tick(n)
		if n > 0 then
			return tick(n - 1)
		end
		return "done"
	end
	register("tick", tick)
	out[i] = tick
end
print(out[1] == out[2], out[2] == out[3], out[3](4))

--== AUD_R23_combo_loop_inlined_level
-- PR F (R23 combo): repeated creation (DUPCLOSURE identity) AND an O2-inlined recursive call level
-- (debug.info frame identity) must both hold simultaneously across O2g0-g2.
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local seen = {}
for i = 1, 2 do
	local function f(n)
		if n > 0 then
			return f(n - 1)
		end
		return debug.info(1, "f")
	end
	register("f", f)
	local r1 = f(1)
	seen[i] = f
	print(r1 == f)
end
print(rawequal(seen[1], seen[2]))

--== AUD_R23_combo_factory_inlined_level
-- PR F (R23 combo): factory variant with both DUPCLOSURE identity and O2-inlined recursive frame.
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local M = {}
function M.make()
	local function f(n)
		if n > 0 then
			return f(n - 1)
		end
		return debug.info(1, "f")
	end
	register("f", f)
	local r1 = f(1)
	return f, r1 == f
end
local a, x = M.make()
local b, y = M.make()
print(rawequal(a, b), x, y)

--== PRF_GUARDLINE_STMT_AFTER_EXPR
-- PR F (guardLine): statement-position `(nil or f)(args)` emitted right after an expression-ending line
-- must be wrapped (`do ... end`) so it cannot parse as a call on the previous expression.
local log = {}
local function ping(n)
	if n > 0 then
		ping(n - 1)
		return
	end
	table.insert(log, debug.info(1, "f") == ping and "ok" or "bad")
end
local t = setmetatable({}, {
	__call = function()
		error("previous expression parsed as call")
	end,
})
local holder = nil
local function use(x)
	holder = x
	ping(1)
end
use(t)
print(holder == t, table.concat(log, ","))

--== PRF_GUARDLINE_INDEX_ASSIGN
-- PR F (guardLine): indexed store on a guarded call result right after an expression-ending line
-- (`do (nil or getBox)(0).hit = 9 end`).
local log = {}
local box = { hit = 0 }
local function getBox(n)
	if n > 0 then
		return getBox(n - 1)
	end
	table.insert(log, debug.info(1, "f") == getBox and "ok" or "bad")
	return box
end
local t = setmetatable({}, {
	__call = function()
		error("previous expression parsed as call")
	end,
})
local holder = nil
local function use(x)
	holder = x;
	(nil or getBox)(0).hit = 9
end
use(t)
print(holder == t, box.hit, table.concat(log, ","))

--== PRF_NO_IMPORTS_SELFREC
-- PR F (B1/B2): chunk with zero GETIMPORTs (overwritten global + module form) still guards
-- external self-recursive calls while retiring DL R23 `protect`.
debug = debug
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local function f(n)
	if n > 0 then
		return f(n - 1)
	end
	return debug.info(1, "f")
end
register("f", f)
return f(1) == f, handlers.f(1) == f

--== PRF_NO_IMPORTS_NO_OPT_OPCODES
-- PR F (Astra B1): O2-inlined self-recursive local function with ZERO positive optimized-opcode
-- witnesses (reference-captured upvalues -> NEWCLOSURE, overwritten global -> GETGLOBAL,
-- `#` length -> no LOADN, boolean recursion -> no SUBK) must still keep its recursive frame.
debug = debug
local handlers = {}
local one = { "x" }
local lvl = #one
local function register(name, fn)
	handlers[name] = fn
end
local function f(n)
	if n then
		return f(nil)
	end
	return debug.info(lvl, "f")
end
register("f", f)
local same = f(true) == f
handlers = nil
lvl = nil
return same

--== PRF_OWN_LINE_SELFREC
-- PR F (B2): external self-recursive call on caller's own line (`(nil or f)(0)` / second round-trip)
-- preserves its call frame across O2g0-g2 while keeping DUPCLOSURE sharing.
local handlers = {}
local function register(name, fn)
	handlers[name] = fn
end
local seen = {}
for i = 1, 2 do
	local function f(n)
		if n > 0 then
			return f(n - 1)
		end
		return debug.info(1, "f")
	end
	register("f", f)
	seen[i] = f
	print((nil or f)(0) == f, (true and f)(0) == f)
end
print(rawequal(seen[1], seen[2]))

--== PRF_B1_REFCAP_STORE
-- PR F (Astra B1 / Sonnet F1): local function immediately stored into a table (`sink.apply = apply`)
-- with a mutable ref-captured upvalue (`NEWCLOSURE; CAPTURE REF; SETTABLEKS`) whose call is inlined
-- into `use` must keep its owner interval and guard the residual call across all 9 configs.
local sink = {}
local flag = 0
local function f(a)
	return a.x
end
local function apply(h, x)
	flag += 1
	local v = h(x)
	return v
end
sink.apply = apply
local function use(x)
	local y = apply(f, x)
	return y
end
local mt = { __index = function() return debug.info(2, "f") == f end }
print(pcall(use, setmetatable({}, mt)), flag)
return sink
