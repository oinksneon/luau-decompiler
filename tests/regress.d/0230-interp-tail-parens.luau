-- Regression cases for #230 (interpolated string tail arguments omit single-result parens).

--== RD230_interp_tail_return_and_table
-- An interpolated string printed from a `%*` string.format call always yields one string value,
-- including in return, call-argument, and table-constructor tail positions. Ordinary library calls
-- in tail position keep their single-result parentheses (CK01-CK06).
local function pack(a, b)
	return a, b
end
local function fmtReturn(n)
	return `n={n}`
end
local function fmtTable(n)
	return { "k", `n={n}` }
end
local saved = string.format
local ok, err = pcall(function()
	local r1, r2 = pack(fmtReturn(7), fmtTable(9)[2])
	print(r1, r2, `x={r1}`)
	print("id", `v={7}`)
	print("lib", (tostring(42)))
	string.format = function()
		return "replaced", "extra"
	end
	print("rep", fmtReturn(3))
end)
string.format = saved
print(ok, err)
