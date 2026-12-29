"""Cross-optimization regressions: the whole trace must match one original endpoint."""
from collections import Counter
from pathlib import Path
import re
import sys

from harness_r3 import CONFIGS, Decompiler, code_offsets, load_cases, roblox_encode, run_program

# #192: restored calls a false BQ4.1 gap used to discard (case -> (call text, count at O2g1/g2, normal and roblox)).
BQ192_CALLS = {
    "BQ192_TRAILING_GETTER": ("mirror(", 2),
    "BQ192_SPLIT_INDEX_DISJOINT": ("mirror(", 2),
    "BQ192_ISSUE_MIRROR_METHOD": ("mirror(", 2), "BQ192_ISSUE_MIRROR_LOCAL": ("mirror(", 2),
    "BQ192_ISSUE_PREDICATE": ("mirror(", 1), "BQ192_ASSIGNED_FIELD_FUNCTION": ("scale(", 2),
    "BQ192_TABLE_OF_CLOSURES": ("triple(", 2), "BQ192_IIFE": ("bump(", 2),
    "BQ192_PLAIN_PREDICATE_TAIL": ("weight(", 2), "BQ192_COMPARISON_TAIL": ("weight(", 2),
    "BQ192_REVERSED_COMPARISON": ("weight(", 2),
    "BQ192_APPLY_WEIGHT": ("apply(", 1),
    "BQ192_APPLY_WEIGHT_FRAMES": ("apply(", 1),
    "BQ192_APPLY_WEIGHT_UNRELATED_PARAM": ("apply(", 1),
    "BQ192_NOOP_SAME_LINE_RETURN": ("weight(", 1),
    "BQ192_NOOP_CMP_SAME_LINE_RETURN": ("weight(", 1),
    "BQ192_EACH_HELPER": ("weight(", 2),
    "BQ192_SIBLING_TAIL_ACCESSORS": ("weight(", 2),
    "BQ192_NESTED_HELPER_CHAIN": ("weight(", 2),
    "BQ192_SIBLING_CALLERS": ("weight(", 2),
    "BQ192_USE_AND_MAIN_CALLERS": ("weight(", 2),
    "BQ192_UNRELATED_RECURSIVE": ("weight(", 1),
    "BQ192_UNRELATED_LOCAL_UPVAL": ("weight(", 1),
    "BQ192_UNRELATED_BOOL_ARG": ("weight(", 1),
    "BQ192_UNRELATED_ZERO_ARG_CB": ("weight(", 1),
    "BQ192_TW_DIRECT_CONTROL": ("weight(", 1),
}

# Non-vararg frame-depth checks at O2g1/O2g2 (O2g0 has no line info for de-inlining, so g0 hits the unrelated
# printer-side indirect-call F0 loss). Verifies both 1-attempt restoration AND full O2/O1/O0 frame preservation.
# Optional 3rd tuple element `call_needle` overrides the default `"apply("` restored-call assertion.
BQ192_NONVARARG_APPLY_CHECKS = [
    ("BQ192_APPLY_WEIGHT_NONVARARG", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_APPLY_WEIGHT_UNRELATED_ARITY2_NONVARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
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
"""),
    ("BQ192_APPLY_WEIGHT_UNRELATED_ARITY2_WITH_LOG_NONVARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	table.insert(log, 0)
	local q = apply(weight, x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated
"""),
    ("BQ192_APPLY_WEIGHT_UNRELATED_ARITY2_WITH_PING_NONVARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local ping = print
local function use(x)
	ping("check")
	local q = apply(weight, x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated
"""),
    ("BQ192_APPLY_WEIGHT_UNRELATED_ARITY2_WITH_FIXED_MULTI_PING_NONVARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local function getPing()
	return true, print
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
local function apply(g, x)
	local r = g(x)
	return r
end
local ok, ready, ping = pcall(getPing)
local function use(x)
	ping("check")
	local q = apply(weight, x)
	return q
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated, ok, ready
"""),
    ("BQ192_N2T_UPVALUE_ARG_TOPLEVEL", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local q = apply(weight, w2)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_N2T_PARAM_ARG_CONTROL", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_N2_IPAIRS_LOOP_CLOSURE", """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local w2 = setmetatable({}, { __mul = note })
for i, f in ipairs({ w2 }) do
	local function use(x)
		local q = apply(weight, x or f)
		return q
	end
	print(pcall(use, f))
end
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_T_SETLIST_TEMPS", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local m = { 1, 2, 3 }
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
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated
"""),
    ("BQ192_DEAD_ARG_TEMPS_SUFFIX", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
local keep = table.pack(""" + ",".join(["apply"] * 96) + """)
local flag = _G.isMissing
""" + "if flag then return end\n" * 40 + """print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated
"""
    )),
    ("BQ192_MANY_HELPERS_AND_BRANCHES", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
"""
        + "".join(f"local function h{i}(v)\n\tlocal t = v * 2\n\treturn t + {i}\nend\n" for i in range(1, 36))
        + "local flag = _G.isMissing\n"
        + "if flag then return end\n" * 80
        + "".join(f"local function c{i}(y)\n\tlocal a = h{i}(y)\n\treturn a + 1\nend\n" for i in range(1, 36))
        + """local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
local keep = table.pack(""" + ",".join(["apply"] * 96) + """)
"""
        + "if flag then return end\n" * 40
        + """local function tailUse(y)
	return y + keep.n
end
local function holdH()
	return """ + ", ".join(f"h{i}" for i in range(1, 36)) + """
end
print(pcall(use, setmetatable({}, { __mul = note })), pcall(tailUse, 1))
print(table.concat(log, ","))
return use, unrelated, holdH, """ + ", ".join(f"c{i}" for i in range(1, 36)) + "\n"
    )),
    ("BQ192_LATER_LOOP_BUDGET_ISOLATION", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
local flag = _G.isMissing
local a0 = apply
local """ + ", ".join(f"a{i}" for i in range(1, 97)) + "\nfor _, v in ipairs({}) do\n"
        + "if flag then return end\n" * 80
        + "".join(f"a{i} = a{i - 1}\n" for i in range(96, 0, -1))
        + """end
local function sink() return a96 end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated, sink
"""
    )),
    ("BQ192_SEQUENTIAL_LOOPS_LINEAR_SCHEDULER", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
local x, y = apply, nil
local xs = {}
""" + ("for _, v in ipairs(xs) do y = x end\nx = nil\nfor _, v in ipairs(xs) do x = y end\ny = nil\n") * 48
        + """local function sink() return x end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated, sink
"""
    )),
    ("BQ192_N3_VAL_ALIAS_APPLY", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local h = apply
local function use(x)
	if h == nil then print("nil") end
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_N3_REF_HOLDS_APPLY_MUTATED_AFTER", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local h = apply
local function use(x)
	if h == nil then print("nil") end
	local q = apply(weight, x)
	return q
end
h = nil
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_N3C_DIRECT_H_CALL", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local h = apply
local function use(x)
	if h == nil then print("nil") end
	local q = h(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_PARAM_WRAPPER_FORCED_PLUS8_APPLY", """
local function unrelated(fn, a, b)
	return fn(a, b) + 8
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_PARAM_WRAPPER_FORCED_PRINT_APPLY", """
local function unrelated(fn, a, b)
	local r = fn(a, b)
	print("not called")
	return r
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_PARAM_WRAPPER_FORCED_PLUS8_LEAF", """
local function unrelated(fn, a)
	return fn(a) + 8
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local a = weight
	local q = weight(x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
""", "weight("),
    ("BQ192_PARAM_WRAPPER_FORCED_PRINT_LEAF", """
local function unrelated(fn, a)
	local r = fn(a)
	print("not called")
	return r
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local a = weight
	local q = weight(x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
""", "weight("),
    ("BQ192_PARAM_WRAPPER_FORCED_2LINE_EQ_LEAF", """
local function unrelated(fn, a)
	local r = fn(a)
	return r == -2
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function use(x)
	local a = weight
	local q = weight(x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
""", "weight("),
    ("BQ192_N3C_WRAP_LOCAL_APPLY_SAME_O2", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local h = 0
local function use(x)
	if h == nil then print("nil") end
	local f = apply
	local q = unrelated(f, weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
""", "apply(", True),
    ("BQ192_N3C_WRAP_LOCALF_OF_H_SAME_O2", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local h = apply
local function use(x)
	if h == nil then print("nil") end
	local f = h
	local q = unrelated(f, weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
""", "apply(", True),
    ("BQ192_MUST_JOIN_REUSE_ANDK", """
local function unrelated(fn, a, b)
	return fn(a, b) + (b and 8)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local use
do
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	if _G.unset then print(1) end
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_JOIN_REUSE_PURE", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local use
do
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	if _G.unset then print(1) end
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_JOIN_LEN_ADD", """
local function unrelated(fn, a, b)
	return fn(a, b) + #b + 8
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local use
do
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	if _G.unset then print(1) end
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_NEST10_PURE", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
"""
        + "".join(f"local function nest{i}()\n" for i in range(10))
        + """local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q
end
return use
end
"""
        + "".join(f"return nest{i}\nend\n" for i in range(9, 0, -1))
        + """local t = {nest0}
local u = t[1]()()()()()()()()()()
print(pcall(u, w2))
print(table.concat(log, ","))
return unrelated
"""
    )),
    ("BQ192_NOOP_FIELD_EARLY_RET", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
	local M = {}
	local q = apply(weight, x)
	if q then
		function M.noop(a,b) if a then return 1 end return 2 end return end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_NOOP_FIELD_EARLY_RET_VAL", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
	local M = {}
	local q = apply(weight, x)
	if q then
		function M.noop(a,b) if a then return 1 end return 2 end return 1 end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_NOOP_LOCAL_EARLY_RET_SELF", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
	if q then
		local function noop(a,b) if a then return 1 end return 2 end return noop end
	return 0
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_MUST_REF_CLOSED_BEFORE", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local use
do
	local dummy = 1
	local function replace() dummy += 1 end
	pcall(replace)
end
do
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_REF_AFTER_USE", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local use
do
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
do
	local dummy = 1
	local function replace() dummy += 1 end
	pcall(replace)
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_REF_CLOSED_IN_USE", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	do
		local pad, dummy = 1, 2
		local function replace() dummy += 1 end
		pcall(replace)
	end
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""),
    ("BQ192_MUST_SCC_EXHAUST_INVARIANT_12", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local """ + ", ".join(f"g{i}" for i in range(12)) + " = " + ", ".join(["weight"] * 12) + "\n"
        + "while _G.unset do\n"
        + "".join(f"\tg{i} = g{i + 1}\n" for i in range(11))
        + "\tg11 = nil\n\tif g0 then print(g0) end\nend\n"
        + """local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""
    )),
    ("BQ192_MUST_SCC_EXHAUST_INVARIANT_24", (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local function weight(v)
	local w = v * 2
	return w - 6
end
local """ + ", ".join(f"g{i}" for i in range(24)) + " = " + ", ".join(["weight"] * 24) + "\n"
        + "while _G.unset do\n"
        + "".join(f"\tg{i} = g{i + 1}\n" for i in range(23))
        + "\tg23 = nil\nend\n"
        + """local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""
    )),
    ("BQ192_NOOP_FIELD_EARLY_RET_DISTINCT_NEXT", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
	local M = {}
	local q = apply(weight, x)
	if q then
		function M.noop(a,b) if a then return 1 end return 2 end return end return x
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_NOOP_LOCAL_EARLY_RET_DISTINCT_NEXT", """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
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
	if q then
		local function noop(a,b) if a then return 1 end return 2 end return noop end return x
end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use
"""),
    ("BQ192_MUST_LOADNIL_REUSE", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local box = {}
local use
do
	do
		local dummy = nil
		if _G.unset then dummy = 1 end
		box[1] = dummy
	end
	local function weight(v)
		local w = v * 2
		return w - 6
	end
	box[2] = weight
	box[3] = weight
	function use(x)
		local a = apply
		local q = apply(weight, x)
		return q
	end
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated, box
"""),
]

# Non-vararg Pass-1 & Pass-2 refusal controls: each entry is (name, src, needle, exp_pass, exp_owner).
# Every entry MUST refuse on attempt 1 (2 attempts, exact pass & owner debugname, needle count == 1) and
# reproduce the exact O2 endpoint (`expected`) across ALL target optimization levels (O0, O1, O2).
_REF_MUT_PARAM_TEMPLATE = """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function other(v, ...)
	local w = v * 2
	return w + 8
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	local g = weight
	local function replace() g = other end
	__STMT__
	local q = unrelated(a, g, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""

_REF_MUT_DIRECT_WRAP_SRC = """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function other(v, ...)
	local w = v * 2
	return w + 8
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function wrap(g, x)
	return apply(g, x)
end
local function use(x)
	local g = weight
	local function replace() g = other end
	pcall(replace)
	local q = wrap(g, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return wrap
"""

_SELF_STORE_TEMPLATE = """
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local function keep(v)
	local w = v * 2
	return w + 1
end
local function use(x, M)
	local p = keep(x)
	local q = keep(x)
	__STMT__
end
print(pcall(use, setmetatable({}, {__mul=note}), setmetatable({}, {__newindex=note})))
print(table.concat(log, ","))
return use
"""

_EQUAL_PROTO_JOIN_TEMPLATE = """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local a = apply
	__BODY__
	local q = unrelated(a, g, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""

BQ192_NONVARARG_REFUSAL_NEGATIVES = [
    ("BQ192_NEG_REF_MUT_COND_IF", _REF_MUT_PARAM_TEMPLATE.replace("__STMT__", "if x then pcall(replace) end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_REF_MUT_UNCOND", _REF_MUT_PARAM_TEMPLATE.replace("__STMT__", "pcall(replace)"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_REF_MUT_WHILE", _REF_MUT_PARAM_TEMPLATE.replace("__STMT__", "local i = 1; while i > 0 do pcall(replace); i -= 1 end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_REF_MUT_IPAIRS", _REF_MUT_PARAM_TEMPLATE.replace("__STMT__", "for _, i in ipairs({1}) do pcall(replace) end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_REF_MUT_DIRECT_WRAP", _REF_MUT_DIRECT_WRAP_SRC, "apply(", 2, "wrap"),
    ("BQ192_NEG_SELF_STORE_KS", _SELF_STORE_TEMPLATE.replace("__STMT__", "local function f(t,v) t.k = v end f(M, f)\n\treturn p"), "keep(", 1, "f"),
    ("BQ192_NEG_SELF_STORE_N", _SELF_STORE_TEMPLATE.replace("__STMT__", "local function f(t,v) t[1] = v end f(M, f)\n\treturn p"), "keep(", 1, "f"),
    ("BQ192_NEG_SELF_STORE_IDX", _SELF_STORE_TEMPLATE.replace("__STMT__", "local function f(t,v,k) t[k] = v end f(M, f, x)\n\treturn p"), "keep(", 1, "f"),
    ("BQ192_NEG_REC_STALE_VARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local preserve = {}
do
	local function stale(v) return v end
	preserve[1] = stale
end
if w2 then preserve[2] = w2 end
local function use(x, ...)
	if x == true then
		local a = apply
		local q = unrelated(a, use, w2)
		return q
	end
	local w = x * 2
	return w - 6
end
print(pcall(use, true))
print(table.concat(log, ","))
return unrelated, preserve
""", "apply(", 2, "unrelated"),
    ("BQ192_NEG_REC_SELF_NONVARARG", """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	if x == true then
		local a = apply
		local q = unrelated(a, use, w2)
		return q
	end
	local w = x * 2
	return w - 6
end
print(pcall(use, true))
print(table.concat(log, ","))
return unrelated
""", "apply(", 2, "unrelated"),
    ("BQ192_NEG_EQUAL_PROTO_IF_ELSE", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__", "local g\n\tif x then g = weight else g = weight end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_EQUAL_PROTO_IF_MAYBE", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__", "local g = weight\n\tif _G.unset then g = weight end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_EQUAL_PROTO_IPAIRS", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__", "local g = weight\n\tfor _, v in ipairs({}) do g = weight end"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_EQUAL_PROTO_REPEAT", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__", "local g = weight\n\trepeat g = weight until x"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_STRAIGHT_REASSIGN_G", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__\n\tlocal q = unrelated(a, g, x)\n\treturn q", "local g = nil\n\tif x == 99 then print(g) end\n\tg = weight\n\tlocal q = unrelated(a, g, x)\n\treturn q, g"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_LOOP_ASSIGN_IPAIRS_RET_G", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__\n\tlocal q = unrelated(a, g, x)\n\treturn q", "local g, q\n\tfor _, v in ipairs({x}) do g = weight; q = unrelated(a, g, v) end\n\treturn q, g"), "apply(", 2, "unrelated"),
    ("BQ192_NEG_LOOP_ASSIGN_FORN_G2", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__\n\tlocal q = unrelated(a, g, x)\n\treturn q", "local g, q\n\tfor i = 1, 1 do g = weight; q = unrelated(a, g, x) end\n\treturn q"), "apply(", 2, "unrelated", (2,)),
    ("BQ192_NEG_POST_REASSIGN_G2", _EQUAL_PROTO_JOIN_TEMPLATE.replace("__BODY__\n\tlocal q = unrelated(a, g, x)\n\treturn q", "local g = weight\n\tlocal q = unrelated(a, g, x)\n\tg = nil\n\treturn q, g"), "apply(", 2, "unrelated", (2,)),
]


def _make_seq_loops_src(n_pairs):
    return (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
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
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	print("check")
	local q = apply(weight, x)
	return q
end
local x, y = apply, nil
local xs = {}
"""
        + ("for _, v in ipairs(xs) do y = x end\nx = nil\nfor _, v in ipairs(xs) do x = y end\ny = nil\n") * n_pairs
        + """local function sink() return x end
print(pcall(use, setmetatable({}, { __mul = note })))
print(table.concat(log, ","))
return use, unrelated, sink
"""
    )


def _make_seq_do_closures_src(n_blocks):
    blocks = "".join(
        f"""do
	local function weight{i}(v)
		local w = v * 2
		return w - 6
	end
	local function use{i}(x)
		local f = apply
		local q = apply(weight{i}, x)
		return q
	end
	t[{i + 1}] = use{i}
end
"""
        for i in range(n_blocks)
    )
    return (
        """
local function unrelated(fn, a, b)
	return fn(a, b)
end
local function apply(g, x)
	local r = g(x)
	return r
end
local t = {}
"""
        + blocks
        + "return unrelated, t\n"
    )


def attempt_counter(build):
    """A decompiler that counts decompileOnce calls, gap metadata, and full outermost protoFlowOf/mustFlowOf timings."""
    src = Path(build).read_text()
    anchor = "local function decompileOnce(bytecode, options, outerSkip, clock0, ctorSkip, forceRefusals)\n"
    probe = src.replace(anchor, anchor + "\tDecompiler.attempts = (Decompiler.attempts or 0) + 1\n", 1)
    assert probe != src, "decompileOnce anchor not found in build"
    consumer = "local function bqConsumes(p, F, j, held)\n"
    assert consumer in probe
    probe = probe.replace(consumer, consumer + """
    if j.op == OP.CALL then
        if held[j.a] and held[j.a + 1] and j.b == 2 then Decompiler.heldCall = true end
        if not held[j.a] and held[j.a + 1] and j.b == 2 and j.c == 0 then Decompiler.openCall = true end
    end
""", 1)
    gap_anchor = "outerSkip.noInline, outerSkip.inlineGap = true, chunk.inlineGap\n"
    assert gap_anchor in probe
    probe = probe.replace(
        gap_anchor,
        gap_anchor
        + "\t\tDecompiler.inlineGap = chunk.inlineGap ~= nil\n"
        + "\t\tDecompiler.inlineGapPass = chunk.inlineGap and chunk.inlineGap.pass or 0\n"
        + "\t\tlocal _go = chunk.inlineGap and chunk.protos[chunk.inlineGap.owner]\n"
        + "\t\tDecompiler.inlineGapOwnerName = _go and (_go.debugname or '') or ''\n",
        1,
    )
    # Time the ENTIRE outermost chunk.siteLiveProtos / chunk.mustLocalCallPcs queries (every return path,
    # zero double-counting of nested recursive calls).
    slp_anchor = "\tchunk.siteLiveProtos = function(X, sites)\n"
    assert probe.count(slp_anchor) == 1, "siteLiveProtos anchor not unique in build"
    probe = probe.replace(
        slp_anchor,
        slp_anchor + "\t\tlocal _pf_t0 = os.clock()\n",
        1,
    )
    slp_ret_anchor = "\t\treturn (protoFlowOf(X, 0, siteMap, siteWritten))\n"
    assert probe.count(slp_ret_anchor) == 1, "siteLiveProtos return anchor not unique in build"
    probe = probe.replace(
        slp_ret_anchor,
        "\t\tlocal _pf_r = protoFlowOf(X, 0, siteMap, siteWritten)\n"
        + "\t\tDecompiler.pfTime = (Decompiler.pfTime or 0) + (os.clock() - _pf_t0)\n"
        + "\t\treturn _pf_r\n",
        1,
    )
    must_anchor = "\tchunk.mustLocalCallPcs = function(p, mayBeLocal)\n"
    assert probe.count(must_anchor) == 1, "mustLocalCallPcs anchor not unique in build"
    probe = probe.replace(
        must_anchor,
        must_anchor
        + "\t\tlocal _mf_t0 = os.clock()\n"
        + "\t\tlocal flow = mustFlowOf(p, mayBeLocal)\n"
        + "\t\tDecompiler.mfTime = (Decompiler.mfTime or 0) + (os.clock() - _mf_t0)\n"
        + "\t\treturn if flow then flow.calls else EMPTY_LIST\n"
        + "\tend\n"
        + "\tlocal _dead_must_skip = function(p, mayBeLocal)\n",
        1,
    )
    mf_step_anchor = "\t\tlocal function stepBlock(bi, record, killCyclic)\n"
    assert probe.count(mf_step_anchor) == 1, "mustFlowOf stepBlock anchor not unique in build"
    probe = probe.replace(
        mf_step_anchor,
        mf_step_anchor + "\t\t\tDecompiler.mustSteps = (Decompiler.mustSteps or 0) + 1\n",
        1,
    )
    step_anchor = "\t\tlocal function stepBlock(bi)\n"
    assert probe.count(step_anchor) == 1, "stepBlock anchor not unique in build"
    probe = probe.replace(step_anchor, step_anchor + "\t\t\tDecompiler.flowSteps = (Decompiler.flowSteps or 0) + 1\n", 1)
    scc_anchor = "\t\tlocal budgetScale = math.max(32, nUsed * 8)\n\t\tfor ci = nScc, 1, -1 do\n\t\t\tlocal comp = sccs[ci]\n"
    assert probe.count(scc_anchor) == 1, "scc loop anchor not unique in build"
    probe = probe.replace(
        scc_anchor,
        "\t\tDecompiler.flowBlocks = (Decompiler.flowBlocks or 0) + nBlocks\n"
        + "\t\tlocal budgetScale = math.max(32, nUsed * 8)\n"
        + "\t\tfor ci = nScc, 1, -1 do\n"
        + "\t\t\tDecompiler.schedInspections = (Decompiler.schedInspections or 0) + 1\n"
        + "\t\t\tlocal comp = sccs[ci]\n",
        1,
    )
    seed_anchor = "\t\t\t\tfor k = #comp, 1, -1 do\n\t\t\t\t\tlocal bi = comp[k]\n\t\t\t\t\tif inState[bi] then\n"
    assert probe.count(seed_anchor) == 2, "queue seed anchor count changed in build"
    # Instrument the second occurrence (protoFlowOf; first is mustFlowOf).
    idx_seed = probe.rfind(seed_anchor)
    probe = (
        probe[:idx_seed]
        + "\t\t\t\tfor k = #comp, 1, -1 do\n"
        + "\t\t\t\t\tDecompiler.schedInspections = (Decompiler.schedInspections or 0) + 1\n"
        + "\t\t\t\t\tlocal bi = comp[k]\n"
        + "\t\t\t\t\tif inState[bi] then\n"
        + probe[idx_seed + len(seed_anchor):]
    )
    pop_anchor = "\t\t\t\twhile qHead <= curQTail do\n\t\t\t\t\tlocal bi = q[qHead]\n"
    assert probe.count(pop_anchor) == 2, "queue pop anchor count changed in build"
    idx_pop = probe.rfind(pop_anchor)
    probe = (
        probe[:idx_pop]
        + "\t\t\t\twhile qHead <= curQTail do\n"
        + "\t\t\t\t\tDecompiler.schedInspections = (Decompiler.schedInspections or 0) + 1\n"
        + "\t\t\t\t\tlocal bi = q[qHead]\n"
        + probe[idx_pop + len(pop_anchor):]
    )
    tarjan_anchor = "\t\twhile dn > 0 do\n\t\t\tlocal u, step = dfsNode[dn], dfsStep[dn]\n"
    assert probe.count(tarjan_anchor) == 2, "tarjan loop anchor count changed in build"
    idx_tj = probe.rfind(tarjan_anchor)
    probe = (
        probe[:idx_tj]
        + "\t\twhile dn > 0 do\n"
        + "\t\t\tDecompiler.tarjanSteps = (Decompiler.tarjanSteps or 0) + 1\n"
        + "\t\t\tlocal u, step = dfsNode[dn], dfsStep[dn]\n"
        + probe[idx_tj + len(tarjan_anchor):]
    )
    probe_path = Path(".scratch") / "cross_power_attempts.luau"
    probe_path.parent.mkdir(exist_ok=True)
    probe_path.write_text(probe)
    dec = Decompiler(str(probe_path))
    reset = dec.L.load_chunk(
        "DEC.attempts, DEC.heldCall, DEC.openCall, DEC.inlineGap, DEC.inlineGapPass, DEC.inlineGapOwnerName, "
        "DEC.flowSteps, DEC.flowBlocks, DEC.schedInspections, DEC.tarjanSteps, DEC.pfTime, DEC.mustSteps, DEC.mfTime "
        "= 0, false, false, false, 0, '', 0, 0, 0, 0, 0, 0, 0"
    )
    count = dec.L.load_chunk(
        "return DEC.attempts, DEC.heldCall, DEC.openCall, DEC.inlineGap, DEC.inlineGapPass, DEC.inlineGapOwnerName, "
        "DEC.flowSteps, DEC.flowBlocks, DEC.schedInspections, DEC.tarjanSteps, DEC.pfTime, DEC.mustSteps, DEC.mfTime"
    )

    def decompile(bc):
        reset()
        ok, text, errors = dec.decompile(bc)
        (
            attempts, held, opened, has_gap, gap_pass, gap_owner_name,
            flow_steps, flow_blocks, sched_insp, tarjan_steps, pf_time, must_steps, mf_time,
        ) = count()
        return (
            ok, text, errors, int(attempts), held, opened, has_gap, int(gap_pass), str(gap_owner_name),
            int(flow_steps), int(flow_blocks), int(sched_insp), int(tarjan_steps),
            float(pf_time), int(must_steps), float(mf_time),
        )
    return decompile


def compare(build):
    cases = (load_cases("tests/regress.d/0021-power-saved-reads.luau")
             + load_cases("tests/regress.d/0152-cr-cross-level-power.luau"))
    assert cases
    cases.extend(load_cases("tests/regress.d/0008-cross-level-table-sizing.luau"))
    tables = load_cases("tests/regress.d/0034-dg-unsized-tables.luau")
    cases.extend(case for case in tables if case[0].startswith(("DG_CG1C_MV_", "DG_R19_")))
    cases.extend(load_cases("tests/regress.d/0068-cross-level-constructor.luau"))
    cases.extend(load_cases("tests/regress.d/0069-stripped-table-order.luau"))
    cases.extend(load_cases("tests/regress.d/0126-buffered-table-stores.luau"))
    cases.extend(load_cases("tests/regress.d/0194-saved-receivers.luau"))
    cases.extend(load_cases("tests/regress.d/0193-unsized-grouping.luau"))
    cases.extend(load_cases("tests/regress.d/0192-bq41-line-attribution.luau"))
    fastcalls = load_cases("tests/regress.d/0005-fastcall-captured-argument.luau")
    cases.extend(case for case in fastcalls if case[0] != "AO_S384_LOCAL_LIMIT")
    keep, offsets = code_offsets(Path(build).read_text())
    plain = Decompiler(build)
    forced = Decompiler(build, ", forceDispatch=true")
    counted = attempt_counter(build)
    failures = Counter()
    comparisons = 0
    for name, src in cases:
        before = failures.total()
        originals = {cfg: run_program(src, *cfg) for cfg in CONFIGS}
        assert all(ok for ok, _, _ in originals.values()), name
        if name.startswith("AO_S384_"):
            assert all("=> RET " in trace for _, trace, _ in originals.values()), name
            if name.endswith("_WRITER"):
                assert originals[0, 0][1] != originals[2, 0][1], name
        for source, (_, expected, bc) in originals.items():
            for mode, dec, data in (("normal", plain, bc), ("forced", forced, bc),
                                    ("roblox", plain, roblox_encode(bc, offsets(bc)))):
                ok, text, errors = dec.decompile(data)
                assert ok and not errors, (name, mode, source, text)
                if name.startswith("AO_S384_") and source[0] == 2 and mode != "forced":
                    inline = re.search(r"math\.max\(\w+, \(\w+\(4\)\)\)", text)
                    assert bool(inline) == (not name.endswith("_WRITER")), (name, mode, source, text)
                if name in BQ192_CALLS and source[0] == 2 and source[1] > 0 and mode != "forced":
                    call, count = BQ192_CALLS[name]
                    assert text.count(call) == count + 1, (name, mode, source, text)  # + the definition
                    if mode == "normal":
                        _, again, _, attempts = counted(data)[:4]
                        assert again == text and attempts == 1, (name, source, attempts)
                # A negative keeps at least one restorable call, so the coverage check runs and refuses: an exemption
                # or gate that wrongly lets the chunk through takes one attempt.
                if name.startswith("BQ192_NEG_") and source[0] == 2 and source[1] > 0 and mode == "normal":
                    attempts, held, opened, has_gap, gap_pass = counted(data)[3:8]
                    assert attempts == 2 and has_gap and gap_pass in (1, 2), (name, source, attempts, has_gap, gap_pass)
                    if name == "BQ192_NEG_CALL_FRAME":
                        assert held, (name, source, text)
                    if name in ("BQ192_NEG_OPEN_ARGUMENTS", "BQ192_NEG_OPEN_ARGS_OWN_LINE"):
                        assert opened, (name, source, text)
                if name == "DG_BUFFERED_OTHER_RECEIVER" and source[0] == 2 and mode != "forced":
                    assert " = {}" in text, (name, mode, source, text)
                # Either trace alone would also allow pinning the empty local to O0.
                if name == "R19_VARIABLE_KEY_OPEN_LIST" and source in ((0, 0), (0, 1)) and mode != "forced":
                    assert " = {}" in text, (name, mode, source, text)
                for target, (_, alternate, _) in originals.items():
                    # Forced O0 register stores do not follow target prediction (#14).
                    if (mode == "forced" and source[0] == 0 and target[0] != 0
                            and name in ("DG_R19_UNKNOWN_MIX", "R19_SINGLE_ARRAY_KEY")):
                        continue
                    comparisons += 1
                    ok, got, _ = run_program(text, *target)
                    if not ok or got not in (expected, alternate):
                        key = name, mode
                        if not failures[key]:
                            print(key, source, "->", target, "expected", repr(expected),
                                  "or", repr(alternate), "got", repr(got))
                        failures[key] += 1
        print(name, "mismatches:", failures.total() - before, flush=True)
    for entry in BQ192_NONVARARG_APPLY_CHECKS:
        name, src = entry[0], entry[1]
        call_needle = entry[2] if len(entry) >= 3 else "apply("
        same_o2_only = entry[3] if len(entry) >= 4 else False
        before = failures.total()
        target_opts = (2,) if same_o2_only else (0, 1, 2)
        originals = {(o, g): run_program(src, o, g) for o in target_opts for g in (1, 2)}
        assert all(ok for ok, _, _ in originals.values()), name
        for g in (1, 2):
            source = (2, g)
            _, expected, bc = originals[source]
            for mode, dec, data in (("normal", plain, bc), ("roblox", plain, roblox_encode(bc, offsets(bc)))):
                ok, text, errors = dec.decompile(data)
                assert ok and not errors, (name, mode, source, text)
                assert text.count(call_needle) == 2, (name, mode, source, call_needle, text)
                if mode == "normal":
                    (
                        _, again, _, attempts, _, _, _, _, _,
                        flow_steps, flow_blocks, sched_insp, tarjan_steps, _, _, _,
                    ) = counted(data)
                    assert again == text and attempts == 1, (name, source, attempts)
                    if name == "BQ192_SEQUENTIAL_LOOPS_LINEAR_SCHEDULER":
                        # Linear Tarjan-SCC work bound: 96 sequential ipairs loops (~289 blocks) must bound
                        # actual scheduler selection/dispatch inspections (SCC iterations + queue seeds + pops)
                        # as well as block transfers and Tarjan DFS steps linearly in flow_blocks.
                        assert flow_blocks > 0 and sched_insp < 4 * flow_blocks and flow_steps < 4 * flow_blocks, (
                            name, source, sched_insp, flow_steps, flow_blocks
                        )
                        assert tarjan_steps < 8 * flow_blocks, (name, source, tarjan_steps, flow_blocks)
                for o in target_opts:
                    target = (o, g)
                    _, alternate, _ = originals[target]
                    comparisons += 1
                    ok, got, _ = run_program(text, *target)
                    if not ok or got != alternate:
                        key = name, mode
                        if not failures[key]:
                            print(key, source, "->", target, "expected", repr(alternate), "got", repr(got))
                        failures[key] += 1
        print(name, "mismatches:", failures.total() - before, flush=True)
    for entry in BQ192_NONVARARG_REFUSAL_NEGATIVES:
        name, src, needle, exp_pass, exp_owner = entry[:5]
        dbg_levels = entry[5] if len(entry) >= 6 else (1, 2)
        before = failures.total()
        originals = {(o, g): run_program(src, o, g) for o in (0, 1, 2) for g in dbg_levels}
        assert all(ok for ok, _, _ in originals.values()), name
        for g in dbg_levels:
            source = (2, g)
            _, expected, bc = originals[source]
            for mode, dec, data in (("normal", plain, bc), ("roblox", plain, roblox_encode(bc, offsets(bc)))):
                ok, text, errors = dec.decompile(data)
                assert ok and not errors, (name, mode, source, text)
                assert text.count(needle) == 1, (name, mode, source, needle, text)
                if mode == "normal":
                    _, again, _, attempts, _, _, has_gap, gap_pass, gap_owner_name = counted(data)[:9]
                    assert (
                        again == text and attempts == 2 and has_gap
                        and gap_pass == exp_pass and gap_owner_name == exp_owner
                    ), (name, source, attempts, has_gap, gap_pass, exp_pass, gap_owner_name, exp_owner)
                for o in (0, 1, 2):
                    target = (o, g)
                    comparisons += 1
                    ok, got, _ = run_program(text, *target)
                    if not ok or got != expected:
                        key = name, mode
                        if not failures[key]:
                            print(key, source, "->", target, "expected exact O2", repr(expected), "got", repr(got))
                        failures[key] += 1
        print(name, "mismatches:", failures.total() - before, flush=True)
    # Two-size empirical scaling guards (catches unhooked quadratic inner loops across all phases):
    # 1. protoFlowOf: 8x jump on sequential ipairs loops (48 -> 384, ~289 -> ~2305 blocks), timing the entire
    #    outermost siteLiveProtos call over 8 accumulated passes (no double-counting, covers early returns);
    #    linear grows ~8x while triangular/full quadratic grows ~18x-64x -> threshold 16x.
    bc_pf_s = run_program(_make_seq_loops_src(48), 2, 1)[2]
    bc_pf_l = run_program(_make_seq_loops_src(384), 2, 1)[2]
    t_pf_s = min(sum(counted(bc_pf_s)[13] for _ in range(8)) for _ in range(3))
    r_pf_l_samples = [[counted(bc_pf_l) for _ in range(8)] for _ in range(3)]
    t_pf_l = min(sum(r[13] for r in sample) for sample in r_pf_l_samples)
    r_pf_l0 = r_pf_l_samples[0][0]
    assert r_pf_l0[3] == 1 and r_pf_l0[10] >= 2000, ("pf_scale", r_pf_l0[3], r_pf_l0[10])
    assert t_pf_l < max(0.005, 16.0 * t_pf_s), ("pf_scale_quadratic", t_pf_s, t_pf_l)
    # 2. mustFlowOf (B4 resolver): 8x jump on sequential do-blocks reusing a physical register (24 -> 192 blocks),
    #    verifying both exact linear block-step count and accumulated outermost timing ratio < 16x.
    bc_mf_s = run_program(_make_seq_do_closures_src(24), 2, 1)[2]
    bc_mf_l = run_program(_make_seq_do_closures_src(192), 2, 1)[2]
    r_mf_s_samples = [[counted(bc_mf_s) for _ in range(8)] for _ in range(3)]
    r_mf_l_samples = [[counted(bc_mf_l) for _ in range(8)] for _ in range(3)]
    t_mf_s = min(sum(r[15] for r in sample) for sample in r_mf_s_samples)
    t_mf_l = min(sum(r[15] for r in sample) for sample in r_mf_l_samples)
    r_mf_s0, r_mf_l0 = r_mf_s_samples[0][0], r_mf_l_samples[0][0]
    assert r_mf_l0[3] == 1 and r_mf_l0[1].count("apply(") == 193, ("mf_scale_att", r_mf_l0[3], r_mf_l0[1].count("apply("))
    assert r_mf_s0[14] > 0 and r_mf_l0[14] <= 10 * r_mf_s0[14], ("mf_scale_steps", r_mf_s0[14], r_mf_l0[14])
    assert t_mf_l < max(0.005, 16.0 * t_mf_s), ("mf_scale_quadratic", t_mf_s, t_mf_l)
    print(
        f"scaling: pf(48->384, x8)={t_pf_s*1e3:.3f}ms->{t_pf_l*1e3:.3f}ms ({t_pf_l/max(t_pf_s,1e-9):.2f}x) "
        f"mf(24->192, x8)={t_mf_s*1e3:.3f}ms->{t_mf_l*1e3:.3f}ms ({t_mf_l/max(t_mf_s,1e-9):.2f}x, steps {r_mf_s0[14]}->{r_mf_l0[14]})",
        flush=True,
    )
    print(build, comparisons, "comparisons; mismatches:", dict(failures))
    return failures


if __name__ == "__main__":
    sys.exit(bool(compare(sys.argv[1])))
