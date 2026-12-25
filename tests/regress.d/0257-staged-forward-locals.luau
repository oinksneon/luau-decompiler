--== R257_r3b_701034_staged_local_read_after_scope
-- #257: Structurer:stageForward (#165) prints each staged block of an inlined operand prefix inside its own
-- `if flag then .. end`. With debug locals (g2) the printer declares a source local where its startpc lies, i.e. inside
-- that block's scope; a later staged block or the code after the staging then read the register through an older
-- binding (701034: `nan35` printed as `h15_b`) or through the hoisted, never-assigned local (701468: `h10_a`). Fixed
-- in the printer (laterDefEscapes in splitStaysInBlock): a debug local is not split off inside a block when a later
-- definition of its register printed in that block is read after the block.
-- fuzz_r3b seed 701034, reduced; failed normal / roblox O2g2 (`not (nan <= a)` and `a > nan` swapped).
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

--== R257_r3b_701468_staged_local_read_in_later_block
-- #257: Structurer:stageForward (#165) prints each staged block of an inlined operand prefix inside its own
-- `if flag then .. end`. With debug locals (g2) the printer declares a source local where its startpc lies, i.e. inside
-- that block's scope; a later staged block or the code after the staging then read the register through an older
-- binding (701034: `nan35` printed as `h15_b`) or through the hoisted, never-assigned local (701468: `h10_a`). Fixed
-- in the printer (laterDefEscapes in splitStaysInBlock): a debug local is not split off inside a block when a later
-- definition of its register printed in that block is read after the block.
-- fuzz_r3b seed 701468, reduced; failed normal / roblox O2g2 (lost the `'GT' 10` line, arithmetic on nil).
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

--== R257_staged_local_not_read_after_scope
-- #257: Structurer:stageForward (#165) prints each staged block of an inlined operand prefix inside its own
-- `if flag then .. end`. With debug locals (g2) the printer declares a source local where its startpc lies, i.e. inside
-- that block's scope; a later staged block or the code after the staging then read the register through an older
-- binding (701034: `nan35` printed as `h15_b`) or through the hoisted, never-assigned local (701468: `h10_a`). Fixed
-- in the printer (laterDefEscapes in splitStaysInBlock): a debug local is not split off inside a block when a later
-- definition of its register printed in that block is read after the block.
-- Neighbour: 701034 with the staged block's local read only inside its own block (behaviour control).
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
		log(a > 0, a < 0)
	elseif h13(g1, 1) then
		local cf39 = function(p40)
			log((v17 - (((if p40 <= g2 then a else 7) - h15(v17, 0.5, a)) + v33)), p40, not h13((b // -2), p40))
		end
		log(cf39((rawequal(h8(3, g1, g2, "extra"), h10(2, c, v33)) and (g1 ~= g2 and h15(a, v33, v18) or h6(-1)) or ((100 - v18) * h14(b, 7)))), cf39(GT(h9((v17 / 0.5), 2))))
	end
end
log("main1", R(pcall(main1, D[2], D[1], D[10], SD[2])))
print(table.concat(LOG, "\n"))
