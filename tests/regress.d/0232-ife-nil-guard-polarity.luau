-- Regression cases for #232 (a surviving value if-expression nil guard keeps its `~=` polarity).
-- The polarity assertions are in style.luau (RD_survey_SV19 and RD232_*); these check behaviour.

--== RD232_guard_keeps_eq_call_order
-- The restored `~=` keeps the condition's evaluation position: the condition call runs first, then exactly one arm,
-- and a competing call after the if-expression stays after it. Distinct markers make any reordering visible
local log = {}
local function mark(tag, x)
	table.insert(log, tag)
	return x
end
local function tag(id)
	local r = if mark("cond", id) ~= nil then "v" .. tostring(mark("arm", id)) else mark("lit", "T")
	mark("side", 0)
	return r
end
local function flip(id)
	local r = if mark("cond", id) ~= nil then "v" .. tostring(mark("arm", id)) else "T"
	mark("side", 0)
	return r
end
print(tag(5), tag(nil), tag(false), table.concat(log, ","))
table.clear(log)
print(flip(5), flip(nil), flip(false), table.concat(log, ","))

--== RD232_nested_guard_inside_value_arm
-- An inner nil guard nested in a value if-expression keeps the normalized form; results are unchanged
local function tag(id, k)
	return if k then (if id ~= nil then tostring(id) else "n") else "k"
end
print(tag(1, true), tag(nil, true), tag(1, false))

--== RD232_guard_in_statement_condition
-- A nil guard used as a statement condition (truthiness context) is not rewritten. The nil-constant fallback keeps
-- the if-expression alive through simplifyCore (a `false` fallback would fold to `and` first)
local function tag(id)
	if (if id ~= nil then tostring(id) else nil) then
		return 1
	end
	return 2
end
local function pick(id)
	while if id ~= nil then id else nil do
		return "loop"
	end
	return "none"
end
print(tag(5), tag(nil), tag(false), pick(1), pick(nil))

--== RD232_guard_into_local_and_fold
-- A local value guard and an and / or fold of two guards keep their results
local function tag(id, w)
	local s = if id ~= nil then id .. "x" else 0
	local t = if id ~= nil then (if w ~= nil then w .. id else 1) else 1
	return s, t
end
print(tag("a", "b"))
print(tag("a", nil))
print(tag(nil, "b"))
