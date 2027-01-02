--== PARAM_CALL_WITH_UNRELATED_LOOP_HELPER
local log = {}
local ID = {}
local mt = {}
mt.__index = function()
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local function keep(v)
	local w = v * 2
	return w
end
local function helper(t)
	local v = t.k
	return v
end
ID[helper] = "helper"
local function apply(g, t)
	local r = g(t)
	return r
end
local function total(items)
	local sum = 0
	for _, item in items do
		sum += item
	end
	return sum
end
local function use(x)
	local p = keep(1)
	local a = apply(helper, x)
	local n = total({p, 2})
	local m = total({n, 3})
	return a, n, m
end
ID[use] = "use"
print(use(setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use
--== PARAM_CALL_CONTROL_NO_LOOP
local log = {}
local ID = {}
local mt = {}
mt.__index = function()
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local function keep(v)
	local w = v * 2
	return w
end
local function helper(t)
	local v = t.k
	return v
end
ID[helper] = "helper"
local function apply(g, t)
	local r = g(t)
	return r
end
local function use(x)
	local p = keep(1)
	local a = apply(helper, x)
	return a, p
end
ID[use] = "use"
print(use(setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_param__C_self_arg+store_field
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end
	local v = t[k] end f(x, f) M.k = f
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_param__C_self_arg+store_upval
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end
	local v = t[k] end f(x, f) U = f
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_1L__C_self_arg+store_field
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end local v = t[k] end f(x, f) M.k = f
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_1L__C_self_arg+store_upval
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end local v = t[k] end f(x, f) U = f
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_param__C_self_arg
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end
	local v = t[k] end f(x, f)
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_param__C_store_field+self_arg
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end
	local v = t[k] end M.k = f f(x, f)
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_1L__C_self_arg
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end local v = t[k] end f(x, f)
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use

--== DF_call_1L__C_store_field+self_arg
local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }

local function use(x)
	local p = keep(x)
	local q = keep(x)
	local function f(t, k) if type(k) == "function" then k(t, 1) end local v = t[k] end M.k = f f(x, f)
	ID[f] = "f"
	return p, q
end
ID[use] = "use"
print(pcall(use, setmetatable({}, mt)))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use
