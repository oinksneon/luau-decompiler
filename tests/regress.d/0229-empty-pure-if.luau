--== R229_folded_local_test
-- Both outcomes of the folded choice are true. Only the test of the
-- saved local can disappear; the comparison must still run exactly once.
local mt = { __lt = function(a, b)
	print("lt", a.n, b.n)
	return a.n < b.n
end }
local function choose(a, b)
	local picked = a < b
	local choice = picked and false or true
	return choice, picked
end
local x, y = setmetatable({ n = 1 }, mt), setmetatable({ n = 2 }, mt)
print(choose(x, y))
print(choose(y, x))

--== R229_empty_call_and_index
-- Empty arms still evaluate the call and getter, respecting short circuiting.
local t = setmetatable({}, { __index = function(_, k)
	print("get", k)
	return true
end })
local function test(v)
	print("call", v)
	return v
end
for _, v in { false, true } do
	if test(v) then end
	if t.first then end
	if v and not t.second then end
end

--== R229_empty_comparisons
-- Comparing two locals can run code even when neither arm has statements.
local mt = {
	__lt = function() print("lt") return false end,
	__le = function() print("le") return true end,
	__eq = function() print("eq") return false end,
}
local a, b = setmetatable({}, mt), setmetatable({}, mt)
if a < b then end
if a <= b then end
if a == b then end
