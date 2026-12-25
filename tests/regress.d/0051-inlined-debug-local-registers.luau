--== DX_parameter_write_and_multiple_results
local function pair(a, b) a += b; return a * 2, a - b end
local function run(w, q)
    local x, y = pair(w, q)
    w += 1
    print(w, x, y, pair(w, q))
end
run(7, 3)

--== DX_captured_argument_snapshot
local function combine(a, change) local b = change(); return a * 2 + b end
local function run(w)
    local function change() w += 5; return w end
    local y = combine(w, change)
    print(y, w)
end
run(7)

--== DX_nested_inlined_calls
local function inner(a, b) return a * 2 + b end
local function outer(a, b) return inner(a, b) % 17 end
local function run(w, q)
    local y = outer(w, q)
    w += 1
    print(y, outer(w, q))
end
run(9, 2)

--== DX_source_alias_loop
local function run(factor)
    local k = factor
    local total = 0
    for i = 1, 4 do
        factor += i
        total += k * i + k
    end
    print(total, factor)
end
run(3)

--== DX_200_local_boundary
-- Two parameters, w, y and 196 live locals.
local function g(a, b) return (a * 2 + b) % 1009 end
local function run(p, q)
    local w = p
    local y = g(w, q)
    w += 1
    local x1 = q + 1
    local x2 = q + 2
    local x3 = q + 3
    local x4 = q + 4
    local x5 = q + 5
    local x6 = q + 6
    local x7 = q + 7
    local x8 = q + 8
    local x9 = q + 9
    local x10 = q + 10
    local x11 = q + 11
    local x12 = q + 12
    local x13 = q + 13
    local x14 = q + 14
    local x15 = q + 15
    local x16 = q + 16
    local x17 = q + 17
    local x18 = q + 18
    local x19 = q + 19
    local x20 = q + 20
    local x21 = q + 21
    local x22 = q + 22
    local x23 = q + 23
    local x24 = q + 24
    local x25 = q + 25
    local x26 = q + 26
    local x27 = q + 27
    local x28 = q + 28
    local x29 = q + 29
    local x30 = q + 30
    local x31 = q + 31
    local x32 = q + 32
    local x33 = q + 33
    local x34 = q + 34
    local x35 = q + 35
    local x36 = q + 36
    local x37 = q + 37
    local x38 = q + 38
    local x39 = q + 39
    local x40 = q + 40
    local x41 = q + 41
    local x42 = q + 42
    local x43 = q + 43
    local x44 = q + 44
    local x45 = q + 45
    local x46 = q + 46
    local x47 = q + 47
    local x48 = q + 48
    local x49 = q + 49
    local x50 = q + 50
    local x51 = q + 51
    local x52 = q + 52
    local x53 = q + 53
    local x54 = q + 54
    local x55 = q + 55
    local x56 = q + 56
    local x57 = q + 57
    local x58 = q + 58
    local x59 = q + 59
    local x60 = q + 60
    local x61 = q + 61
    local x62 = q + 62
    local x63 = q + 63
    local x64 = q + 64
    local x65 = q + 65
    local x66 = q + 66
    local x67 = q + 67
    local x68 = q + 68
    local x69 = q + 69
    local x70 = q + 70
    local x71 = q + 71
    local x72 = q + 72
    local x73 = q + 73
    local x74 = q + 74
    local x75 = q + 75
    local x76 = q + 76
    local x77 = q + 77
    local x78 = q + 78
    local x79 = q + 79
    local x80 = q + 80
    local x81 = q + 81
    local x82 = q + 82
    local x83 = q + 83
    local x84 = q + 84
    local x85 = q + 85
    local x86 = q + 86
    local x87 = q + 87
    local x88 = q + 88
    local x89 = q + 89
    local x90 = q + 90
    local x91 = q + 91
    local x92 = q + 92
    local x93 = q + 93
    local x94 = q + 94
    local x95 = q + 95
    local x96 = q + 96
    local x97 = q + 97
    local x98 = q + 98
    local x99 = q + 99
    local x100 = q + 100
    local x101 = q + 101
    local x102 = q + 102
    local x103 = q + 103
    local x104 = q + 104
    local x105 = q + 105
    local x106 = q + 106
    local x107 = q + 107
    local x108 = q + 108
    local x109 = q + 109
    local x110 = q + 110
    local x111 = q + 111
    local x112 = q + 112
    local x113 = q + 113
    local x114 = q + 114
    local x115 = q + 115
    local x116 = q + 116
    local x117 = q + 117
    local x118 = q + 118
    local x119 = q + 119
    local x120 = q + 120
    local x121 = q + 121
    local x122 = q + 122
    local x123 = q + 123
    local x124 = q + 124
    local x125 = q + 125
    local x126 = q + 126
    local x127 = q + 127
    local x128 = q + 128
    local x129 = q + 129
    local x130 = q + 130
    local x131 = q + 131
    local x132 = q + 132
    local x133 = q + 133
    local x134 = q + 134
    local x135 = q + 135
    local x136 = q + 136
    local x137 = q + 137
    local x138 = q + 138
    local x139 = q + 139
    local x140 = q + 140
    local x141 = q + 141
    local x142 = q + 142
    local x143 = q + 143
    local x144 = q + 144
    local x145 = q + 145
    local x146 = q + 146
    local x147 = q + 147
    local x148 = q + 148
    local x149 = q + 149
    local x150 = q + 150
    local x151 = q + 151
    local x152 = q + 152
    local x153 = q + 153
    local x154 = q + 154
    local x155 = q + 155
    local x156 = q + 156
    local x157 = q + 157
    local x158 = q + 158
    local x159 = q + 159
    local x160 = q + 160
    local x161 = q + 161
    local x162 = q + 162
    local x163 = q + 163
    local x164 = q + 164
    local x165 = q + 165
    local x166 = q + 166
    local x167 = q + 167
    local x168 = q + 168
    local x169 = q + 169
    local x170 = q + 170
    local x171 = q + 171
    local x172 = q + 172
    local x173 = q + 173
    local x174 = q + 174
    local x175 = q + 175
    local x176 = q + 176
    local x177 = q + 177
    local x178 = q + 178
    local x179 = q + 179
    local x180 = q + 180
    local x181 = q + 181
    local x182 = q + 182
    local x183 = q + 183
    local x184 = q + 184
    local x185 = q + 185
    local x186 = q + 186
    local x187 = q + 187
    local x188 = q + 188
    local x189 = q + 189
    local x190 = q + 190
    local x191 = q + 191
    local x192 = q + 192
    local x193 = q + 193
    local x194 = q + 194
    local x195 = q + 195
    local x196 = q + 196
    y += x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14
    y += x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 + x24 + x25 + x26 + x27 + x28
    y += x29 + x30 + x31 + x32 + x33 + x34 + x35 + x36 + x37 + x38 + x39 + x40 + x41 + x42
    y += x43 + x44 + x45 + x46 + x47 + x48 + x49 + x50 + x51 + x52 + x53 + x54 + x55 + x56
    y += x57 + x58 + x59 + x60 + x61 + x62 + x63 + x64 + x65 + x66 + x67 + x68 + x69 + x70
    y += x71 + x72 + x73 + x74 + x75 + x76 + x77 + x78 + x79 + x80 + x81 + x82 + x83 + x84
    y += x85 + x86 + x87 + x88 + x89 + x90 + x91 + x92 + x93 + x94 + x95 + x96 + x97 + x98
    y += x99 + x100 + x101 + x102 + x103 + x104 + x105 + x106 + x107 + x108 + x109 + x110 + x111 + x112
    y += x113 + x114 + x115 + x116 + x117 + x118 + x119 + x120 + x121 + x122 + x123 + x124 + x125 + x126
    y += x127 + x128 + x129 + x130 + x131 + x132 + x133 + x134 + x135 + x136 + x137 + x138 + x139 + x140
    y += x141 + x142 + x143 + x144 + x145 + x146 + x147 + x148 + x149 + x150 + x151 + x152 + x153 + x154
    y += x155 + x156 + x157 + x158 + x159 + x160 + x161 + x162 + x163 + x164 + x165 + x166 + x167 + x168
    y += x169 + x170 + x171 + x172 + x173 + x174 + x175 + x176 + x177 + x178 + x179 + x180 + x181 + x182
    y += x183 + x184 + x185 + x186 + x187 + x188 + x189 + x190 + x191 + x192 + x193 + x194 + x195 + x196
    return y, w
end
print(run(8, 8))

--== DX_fuzz_r5_160_wide_concat
-- Reduced seed 160: calls in multi-local lists prevent full call restoration.
local function g(a, b)
    local t = a * 2 + b
    return t % 1009
end
local function run(p, q)
    local w = p
    local y1 = g(w, q)
    w += 1
    local y2 = g(w, q)
    local x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 = q + 1, q + 2, q + 3, q + 4, q + 5, g(q, 6), q + 7, q + 8, q + 9, q + 10
    local x11, x12, x13, x14, x15, x16, x17, x18, x19, x20 = q + 11, q + 12, q + 13, q + 14, q + 15, g(q, 16), g(q, 17), g(q, 18), g(q, 19), q + 20
    local x21, x22, x23, x24, x25, x26, x27, x28, x29, x30 = q + 21, q + 22, g(q, 23), q + 24, q + 25, q + 26, q + 27, q + 28, q + 29, q + 30
    local x31, x32, x33, x34, x35, x36, x37, x38, x39, x40 = q + 31, q + 32, q + 33, q + 34, g(q, 35), q + 36, q + 37, q + 38, q + 39, q + 40
    local x41, x42, x43, x44, x45, x46, x47, x48, x49, x50 = q + 41, q + 42, q + 43, q + 44, q + 45, q + 46, q + 47, q + 48, q + 49, q + 50
    local x51, x52, x53, x54, x55, x56, x57, x58, x59, x60 = g(q, 51), q + 52, q + 53, q + 54, q + 55, q + 56, q + 57, q + 58, q + 59, q + 60
    local x61, x62, x63, x64, x65, x66, x67, x68, x69, x70 = q + 61, g(q, 62), q + 63, q + 64, q + 65, q + 66, q + 67, q + 68, g(q, 69), q + 70
    local x71, x72, x73, x74, x75, x76, x77, x78, x79, x80 = q + 71, q + 72, q + 73, q + 74, g(q, 75), q + 76, g(q, 77), q + 78, q + 79, q + 80
    local x81, x82, x83, x84, x85, x86, x87, x88, x89, x90 = g(q, 81), q + 82, g(q, 83), q + 84, q + 85, q + 86, q + 87, q + 88, q + 89, g(q, 90)
    local x91, x92, x93, x94, x95, x96, x97, x98, x99, x100 = q + 91, g(q, 92), q + 93, g(q, 94), g(q, 95), g(q, 96), q + 97, q + 98, q + 99, q + 100
    local x101, x102, x103, x104, x105, x106, x107, x108, x109, x110 = q + 101, q + 102, q + 103, q + 104, q + 105, g(q, 106), q + 107, q + 108, q + 109, g(q, 110)
    local x111, x112, x113, x114, x115, x116, x117, x118, x119, x120 = q + 111, q + 112, q + 113, q + 114, q + 115, q + 116, q + 117, q + 118, q + 119, q + 120
    local x121, x122, x123, x124, x125, x126, x127, x128, x129, x130 = q + 121, g(q, 122), q + 123, q + 124, q + 125, q + 126, q + 127, g(q, 128), q + 129, q + 130
    local x131, x132, x133, x134, x135, x136, x137, x138, x139, x140 = q + 131, q + 132, q + 133, q + 134, q + 135, q + 136, q + 137, q + 138, q + 139, q + 140
    local x141, x142, x143, x144, x145, x146, x147, x148, x149, x150 = q + 141, q + 142, q + 143, g(q, 144), q + 145, q + 146, q + 147, g(q, 148), q + 149, q + 150
    local x151, x152, x153, x154, x155, x156, x157, x158, x159, x160 = q + 151, g(q, 152), q + 153, q + 154, g(q, 155), g(q, 156), q + 157, q + 158, g(q, 159), g(q, 160)
    local x161, x162, x163, x164 = q + 161, q + 162, q + 163, q + 164
    local s = x129 .. "," .. x150 .. "," .. x30 .. "," .. x159 .. "," .. x64 .. "," .. x77 .. "," .. x30 .. "," .. x141 .. "," .. x89 .. "," .. x41 .. "," .. x115 .. "," .. x73 .. "," .. x117 .. "," .. x157 .. "," .. x38 .. "," .. x50 .. "," .. x153 .. "," .. x153 .. "," .. x84 .. "," .. x129 .. "," .. x146 .. "," .. x36 .. "," .. x48 .. "," .. x83 .. "," .. x43 .. "," .. x3 .. "," .. x83 .. "," .. x25 .. "," .. x94 .. "," .. x25 .. "," .. x39 .. "," .. x11
    local t = 0
    t += x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20
    t += x21 + x22 + x23 + x24 + x25 + x26 + x27 + x28 + x29 + x30 + x31 + x32 + x33 + x34 + x35 + x36 + x37 + x38 + x39 + x40
    t += x41 + x42 + x43 + x44 + x45 + x46 + x47 + x48 + x49 + x50 + x51 + x52 + x53 + x54 + x55 + x56 + x57 + x58 + x59 + x60
    t += x61 + x62 + x63 + x64 + x65 + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 + x76 + x77 + x78 + x79 + x80
    t += x81 + x82 + x83 + x84 + x85 + x86 + x87 + x88 + x89 + x90 + x91 + x92 + x93 + x94 + x95 + x96 + x97 + x98 + x99 + x100
    t += x101 + x102 + x103 + x104 + x105 + x106 + x107 + x108 + x109 + x110 + x111 + x112 + x113 + x114 + x115 + x116 + x117 + x118 + x119 + x120
    t += x121 + x122 + x123 + x124 + x125 + x126 + x127 + x128 + x129 + x130 + x131 + x132 + x133 + x134 + x135 + x136 + x137 + x138 + x139 + x140
    t += x141 + x142 + x143 + x144 + x145 + x146 + x147 + x148 + x149 + x150 + x151 + x152 + x153 + x154 + x155 + x156 + x157 + x158 + x159 + x160
    t += x161 + x162 + x163 + x164
    return s, t, y1 + y2, w
end
print(run(8, 8))

--== DX_R5B_NEW9_one_line_callee_left_inlined_by_BQ4_1_its_parameter_copies_stay_live_255_registers
-- gen_r5b NEW9 (letter pending). CHAIN REGRESSION from #44 deinline2 BQ4.1 a3400f05 (integ k24 4d284a2b and every later chain
-- build: delivered k44 502149c7, chain_d top k69 b27f6417, k69 + DP 71ca08ea); passes integ k23 75b3a3d8 (27/27) and the WIP
-- build under test ab49921a (27/27); stable v16j 9f81ae72, k12 4709b18e and b2e4b910 pass O2g2 (they fail g0/g1 here with
-- "Out of local registers ... exceeded limit 200" = the stable line's known 200-local scope line, not this finding).
-- Verify: `cd tests && PYTHONPATH=$PWD python harness_r3.py ../tasks/gen_r5b/work/chain-k69.luau ../tasks/gen_r5b/out/found.luau
-- normal forced roblox --filter R5B_NEW9`; matrix `sh tasks/gen_r5b/work/p146/run_p146_matrix.sh` -> logs/new9-matrix.txt.
-- Found by: fuzz_r5b.py family press3, seed 146 (job gen_r5b-pr3 part p3wip_0000 showed its pre-existing O0g2 failure; O2g2 fails
-- on k44 / k69 and passes on v16j / WIP); bisect over integ's builds (k16..k23 pass, k24..k69 fail; and k12 / b2e4b910 pass,
-- a3400f05 fails); reduced (work/reduce_regression.py k24 vs k23, O2g2) to 224 lines; this entry is hand-written
-- (work/p146/mk_hand4.py 6 142 99).
-- Original: run declares w (written later), makes 6 calls y_j = g(w, q) of the one-line local function g while Luau's
-- register top is <= 128 (so O2 inlines them), then 142 locals, a 99-operand concatenation and a checksum that reads every
-- local. Prints `145 10863 96 9` / `142 10437 162 16` (tab-separated) at all nine configs.
-- Observed (k24 / k44 / k69, normal + roblox, O2g2; forced passes): recompile "Out of registers when trying to allocate 99
-- registers: exceeded limit 255". k69 prints `local a = w` / `local y1 = (a * 2 + q) % 1009` / `w += 1` / `local a2 = w` / ...
-- (k23 prints `local y1 = g(w, q)`).
-- Root cause (two decisions): (1) BQ4.1's matchInlined (k24) accepts a site only with `lineProven`, a matched line of the
-- callee that is not in diAmbiguousLines; decompileOnce marks every function's linedefined AND last code line ambiguous, so a
-- callee whose whole body is one line (the usual small helper) is never proven and none of its O2-inlined calls is restored
-- (with a two-line body -- control in work/p146/new9_cases.luau -- k24 restores `g(w, q)` and passes). (2) The body is then
-- printed in place, and at g2 the inliner's copy of the written argument w has its own debug local (`a r4 [2,5)`, `a r5
-- [7,10)`: live only during the inlined body; the next local reuses the register). The printer declares it as
-- `local a = w` in the function scope and never ends it at the debug local's endpc, so every such call keeps one more register
-- live to the end of run than the original did. Nothing checks Luau's 255-register budget (ledger AO class), so the
-- concatenation's 99 consecutive registers no longer fit. One extra register per call: k24 fails exactly in the M-wide window
-- of local counts just below the original's own limit (work/p146/mk_hand4.py scan: M = 1 -> N 151; 2 -> 149-150; 3 -> 147-149;
-- 4 -> 145-148; 6 -> 141-146; K = 99).
local function g(a, b)
    return (a * 2 + b) % 1009
end
local function run(p, q)
    local w = p
    local y1 = g(w, q)
    w += 1
    local y2 = g(w, q)
    w += 1
    local y3 = g(w, q)
    w += 1
    local y4 = g(w, q)
    w += 1
    local y5 = g(w, q)
    w += 1
    local y6 = g(w, q)
    w += 1
    local x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 = q + 1, q + 2, q + 3, q + 4, q + 5, q + 6, q + 7, q + 8, q + 9, q + 10
    local x11, x12, x13, x14, x15, x16, x17, x18, x19, x20 = q + 11, q + 12, q + 13, q + 14, q + 15, q + 16, q + 17, q + 18, q + 19, q + 20
    local x21, x22, x23, x24, x25, x26, x27, x28, x29, x30 = q + 21, q + 22, q + 23, q + 24, q + 25, q + 26, q + 27, q + 28, q + 29, q + 30
    local x31, x32, x33, x34, x35, x36, x37, x38, x39, x40 = q + 31, q + 32, q + 33, q + 34, q + 35, q + 36, q + 37, q + 38, q + 39, q + 40
    local x41, x42, x43, x44, x45, x46, x47, x48, x49, x50 = q + 41, q + 42, q + 43, q + 44, q + 45, q + 46, q + 47, q + 48, q + 49, q + 50
    local x51, x52, x53, x54, x55, x56, x57, x58, x59, x60 = q + 51, q + 52, q + 53, q + 54, q + 55, q + 56, q + 57, q + 58, q + 59, q + 60
    local x61, x62, x63, x64, x65, x66, x67, x68, x69, x70 = q + 61, q + 62, q + 63, q + 64, q + 65, q + 66, q + 67, q + 68, q + 69, q + 70
    local x71, x72, x73, x74, x75, x76, x77, x78, x79, x80 = q + 71, q + 72, q + 73, q + 74, q + 75, q + 76, q + 77, q + 78, q + 79, q + 80
    local x81, x82, x83, x84, x85, x86, x87, x88, x89, x90 = q + 81, q + 82, q + 83, q + 84, q + 85, q + 86, q + 87, q + 88, q + 89, q + 90
    local x91, x92, x93, x94, x95, x96, x97, x98, x99, x100 = q + 91, q + 92, q + 93, q + 94, q + 95, q + 96, q + 97, q + 98, q + 99, q + 100
    local x101, x102, x103, x104, x105, x106, x107, x108, x109, x110 = q + 101, q + 102, q + 103, q + 104, q + 105, q + 106, q + 107, q + 108, q + 109, q + 110
    local x111, x112, x113, x114, x115, x116, x117, x118, x119, x120 = q + 111, q + 112, q + 113, q + 114, q + 115, q + 116, q + 117, q + 118, q + 119, q + 120
    local x121, x122, x123, x124, x125, x126, x127, x128, x129, x130 = q + 121, q + 122, q + 123, q + 124, q + 125, q + 126, q + 127, q + 128, q + 129, q + 130
    local x131, x132, x133, x134, x135, x136, x137, x138, x139, x140 = q + 131, q + 132, q + 133, q + 134, q + 135, q + 136, q + 137, q + 138, q + 139, q + 140
    local x141, x142 = q + 141, q + 142
    local s = x1 .. "," .. x2 .. "," .. x3 .. "," .. x4 .. "," .. x5 .. "," .. x6 .. "," .. x7 .. "," .. x8 .. "," .. x9 .. "," .. x10 .. "," .. x11 .. "," .. x12 .. "," .. x13 .. "," .. x14 .. "," .. x15 .. "," .. x16 .. "," .. x17 .. "," .. x18 .. "," .. x19 .. "," .. x20 .. "," .. x21 .. "," .. x22 .. "," .. x23 .. "," .. x24 .. "," .. x25 .. "," .. x26 .. "," .. x27 .. "," .. x28 .. "," .. x29 .. "," .. x30 .. "," .. x31 .. "," .. x32 .. "," .. x33 .. "," .. x34 .. "," .. x35 .. "," .. x36 .. "," .. x37 .. "," .. x38 .. "," .. x39 .. "," .. x40 .. "," .. x41 .. "," .. x42 .. "," .. x43 .. "," .. x44 .. "," .. x45 .. "," .. x46 .. "," .. x47 .. "," .. x48 .. "," .. x49 .. "," .. x50
    local t = 0
    t += x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20
    t += x21 + x22 + x23 + x24 + x25 + x26 + x27 + x28 + x29 + x30 + x31 + x32 + x33 + x34 + x35 + x36 + x37 + x38 + x39 + x40
    t += x41 + x42 + x43 + x44 + x45 + x46 + x47 + x48 + x49 + x50 + x51 + x52 + x53 + x54 + x55 + x56 + x57 + x58 + x59 + x60
    t += x61 + x62 + x63 + x64 + x65 + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 + x76 + x77 + x78 + x79 + x80
    t += x81 + x82 + x83 + x84 + x85 + x86 + x87 + x88 + x89 + x90 + x91 + x92 + x93 + x94 + x95 + x96 + x97 + x98 + x99 + x100
    t += x101 + x102 + x103 + x104 + x105 + x106 + x107 + x108 + x109 + x110 + x111 + x112 + x113 + x114 + x115 + x116 + x117 + x118 + x119 + x120
    t += x121 + x122 + x123 + x124 + x125 + x126 + x127 + x128 + x129 + x130 + x131 + x132 + x133 + x134 + x135 + x136 + x137 + x138 + x139 + x140
    t += x141 + x142
    return #s, t, y1 + y2 + y3 + y4 + y5 + y6, w
end
print(run(3, 5))
print(run(10, 2))
