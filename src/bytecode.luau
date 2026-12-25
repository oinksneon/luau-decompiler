----------------------------------------------------------------------------------------------------
-- Opcodes
----------------------------------------------------------------------------------------------------
local OPNAMES = {
	[0] = "NOP", "BREAK", "LOADNIL", "LOADB", "LOADN", "LOADK", "MOVE", "GETGLOBAL", "SETGLOBAL",
	"GETUPVAL", "SETUPVAL", "CLOSEUPVALS", "GETIMPORT", "GETTABLE", "SETTABLE", "GETTABLEKS", "SETTABLEKS",
	"GETTABLEN", "SETTABLEN", "NEWCLOSURE", "NAMECALL", "CALL", "RETURN", "JUMP", "JUMPBACK", "JUMPIF",
	"JUMPIFNOT", "JUMPIFEQ", "JUMPIFLE", "JUMPIFLT", "JUMPIFNOTEQ", "JUMPIFNOTLE", "JUMPIFNOTLT", "ADD", "SUB",
	"MUL", "DIV", "MOD", "POW", "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK", "AND", "OR", "ANDK", "ORK",
	"CONCAT", "NOT", "MINUS", "LENGTH", "NEWTABLE", "DUPTABLE", "SETLIST", "FORNPREP", "FORNLOOP", "FORGLOOP",
	"FORGPREP_INEXT", "FASTCALL3", "FORGPREP_NEXT", "NATIVECALL", "GETVARARGS", "DUPCLOSURE", "PREPVARARGS",
	"LOADKX", "JUMPX", "FASTCALL", "COVERAGE", "CAPTURE", "SUBRK", "DIVRK", "FASTCALL1", "FASTCALL2",
	"FASTCALL2K", "FORGPREP", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS", "IDIV", "IDIVK",
	-- newer opcodes (bytecode versions 7+)
	"GETUDATAKS", "SETUDATAKS", "NAMECALLUDATA", "NEWCLASSMEMBER", "CALLFB", "CMPPROTO", "FASTPCALL", "NEWCLASS",
	"CONSTRUCT", "FINCONSTRUCT", "GETPRIVATEFIELD", "SETPRIVATEFIELD",
}
local OP = {}
for i = 0, #OPNAMES do
	OP[OPNAMES[i]] = i
end
Decompiler.OP = OP
Decompiler.OPNAMES = OPNAMES

local HAS_AUX = {}
for _, n in { "GETGLOBAL", "SETGLOBAL", "GETIMPORT", "GETTABLEKS", "SETTABLEKS", "NAMECALL", "JUMPIFEQ",
	"JUMPIFLE", "JUMPIFLT", "JUMPIFNOTEQ", "JUMPIFNOTLE", "JUMPIFNOTLT", "NEWTABLE", "SETLIST", "FORGLOOP",
	"LOADKX", "FASTCALL2", "FASTCALL2K", "FASTCALL3", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS",
	"GETUDATAKS", "SETUDATAKS", "NAMECALLUDATA", "NEWCLASSMEMBER", "CALLFB", "CMPPROTO", "NEWCLASS", "CONSTRUCT",
	"GETPRIVATEFIELD", "SETPRIVATEFIELD" } do
	HAS_AUX[OP[n]] = true
end

----------------------------------------------------------------------------------------------------
-- Byte reader
----------------------------------------------------------------------------------------------------
local Reader = {}
Reader.__index = Reader

function Reader.new(s)
	return setmetatable({ s = s, p = 1 }, Reader)
end
function Reader:byte()
	local b = string.byte(self.s, self.p)
	if b == nil then
		error("unexpected end of bytecode at offset " .. self.p, 0)
	end
	self.p += 1
	return b
end
function Reader:varint()
	local result, shift = 0, 0
	repeat
		local b = self:byte()
		result += bit32.lshift(bit32.band(b, 0x7f), shift)
		shift += 7
	until bit32.band(b, 0x80) == 0 or shift > 35
	return result
end
function Reader:u32()
	if self.p + 3 > #self.s then
		error("unexpected end of bytecode at offset " .. self.p, 0)
	end
	local v = string.unpack("<I4", self.s, self.p)
	self.p += 4
	return v
end
function Reader:i32()
	local v = string.unpack("<i4", self.s, self.p)
	self.p += 4
	return v
end
function Reader:f32()
	local v = string.unpack("<f", self.s, self.p)
	self.p += 4
	return v
end
function Reader:f64()
	local v = string.unpack("<d", self.s, self.p)
	self.p += 8
	return v
end
function Reader:bytes(n)
	local v = string.sub(self.s, self.p, self.p + n - 1)
	if #v ~= n then
		error("unexpected end of bytecode at offset " .. self.p, 0)
	end
	self.p += n
	return v
end

----------------------------------------------------------------------------------------------------
-- Instruction decoding
----------------------------------------------------------------------------------------------------
do --[[v16k integ (kH): open H0]] local function sext(v, bits)
	local m = bit32.lshift(1, bits - 1)
	if v >= m then
		return v - bit32.lshift(1, bits)
	end
	return v
end end --[[v16k integ (kH): close H0]]

local band, rshift = bit32.band, bit32.rshift
local function decodeInsn(word, opKeyInverse)
	local op = band(word, 0xff)
	if opKeyInverse then
		op = (op * opKeyInverse) % 256
	end
	-- d / e: signed 16 / 24-bit fields (same as sext)
	local d = rshift(word, 16)
	if d >= 0x8000 then
		d -= 0x10000
	end
	local e = rshift(word, 8)
	if e >= 0x800000 then
		e -= 0x1000000
	end
	return {
		op = op,
		a = band(rshift(word, 8), 0xff),
		b = band(rshift(word, 16), 0xff),
		c = rshift(word, 24),
		d = d,
		e = e,
	}
end

-- Newer opcodes that are variants of older ones are rewritten onto the older form so the rest of the
-- decompiler only deals with one shape. The original opcode is kept in insn.rawop for disassembly.
local CLASS_OPS = {}
local function normalizeInsn(insn)
	local op = insn.op
	if op == OP.GETUDATAKS then
		insn.rawop, insn.op, insn.aux = op, OP.GETTABLEKS, bit32.band(insn.aux, 0xffff)
	elseif op == OP.SETUDATAKS then
		insn.rawop, insn.op, insn.aux = op, OP.SETTABLEKS, bit32.band(insn.aux, 0xffff)
	elseif op == OP.NAMECALLUDATA then
		insn.rawop, insn.op, insn.aux = op, OP.NAMECALL, bit32.band(insn.aux, 0xffff)
	elseif op == OP.CALLFB then
		insn.rawop, insn.op = op, OP.CALL -- CALL with a feedback slot in AUX
	elseif op == OP.FASTPCALL then
		insn.rawop, insn.op = op, OP.FASTCALL -- builtin fast path with a CALL fallback after it
	elseif op == OP.CMPPROTO then
		insn.rawop, insn.op = op, OP.JUMP -- prototype guard: take the general path
	elseif CLASS_OPS[op] then
		insn.unsupported = OPNAMES[op]
	elseif op > #OPNAMES then
		insn.unsupported = "OP" .. op
	end
end

local function inverseMod256(k)
	for i = 1, 255, 2 do
		if (k * i) % 256 == 1 then
			return i
		end
	end
	error("opcodeKey must be odd", 0)
end

----------------------------------------------------------------------------------------------------
-- Chunk parser
----------------------------------------------------------------------------------------------------
local decodeCode, parseChunk do --[[v16k integ (kH): open H1]] for _, n in { "NEWCLASSMEMBER", "NEWCLASS", "CONSTRUCT", "FINCONSTRUCT", "GETPRIVATEFIELD", "SETPRIVATEFIELD" } do
	CLASS_OPS[OP[n]] = true
end

local K_NIL, K_BOOL, K_NUMBER, K_STRING, K_IMPORT, K_TABLE, K_CLOSURE, K_VECTOR, K_TABLECONST = 0, 1, 2, 3, 4, 5, 6, 7, 8
local K_INTEGER, K_CLASSSHAPE, K_VECTOR64 = 9, 10, 11
local MIN_VERSION, MAX_VERSION = 3, 14
Decompiler.MIN_VERSION, Decompiler.MAX_VERSION = MIN_VERSION, MAX_VERSION

-- unsigned 64-bit varint kept exact as two 32-bit halves
local function readVar64(r)
	local lo, hi = 0, 0
	for i = 0, 9 do
		local b = r:byte()
		local v = bit32.band(b, 0x7f)
		for j = 0, 6 do
			if bit32.btest(v, bit32.lshift(1, j)) then
				local bitn = i * 7 + j
				if bitn < 32 then
					lo += 2 ^ bitn
				elseif bitn < 64 then
					hi += 2 ^ (bitn - 32)
				else
					error("uint64 varint overflow", 0)
				end
			end
		end
		if b < 128 then
			return lo, hi
		end
	end
	error("unterminated uint64 varint", 0)
end

-- v16k opt: instructions of one function (parseChunk; parseAuto decodes once it knows the opcode encoding)
function decodeCode(words, sizecode, opKeyInverse, noThread)
	local code = {}
	local pc = 0
	local opJumpX, hasJumpX = OP.JUMPX, false -- v16k gen_r5c (CZ): see the trampoline threading below
	while pc < sizecode do
		local insn = decodeInsn(words[pc + 1], opKeyInverse)
		insn.pc = pc
		if HAS_AUX[insn.op] then
			insn.aux = words[pc + 2]
			insn.size = 2
		else
			insn.size = 1
		end
		normalizeInsn(insn)
		code[pc] = insn
		if insn.op == opJumpX then
			hasJumpX = true
		end
		pc += insn.size
	end
	-- v16k gen_r5c (CZ): Luau's BytecodeBuilder::expandJumps gives every jump OP whose offset is >= 10922 (once any
	-- offset of the function exceeds 16 bits) a trampoline in front of it: `JUMP +1; JUMPX target; OP -2`. The rest of
	-- the decompiler expects ordinary jumps (the generic-for case read the JUMPX as the FORGLOOP: regress CZ01-CZ03), so
	-- every trampoline is threaded here: OP jumps where its JUMPX leads (chains followed) without moving any live
	-- instruction (lineinfo and the debug info's pc ranges are unchanged); a jump into a threaded slot is
	-- retargeted the same way. #58: forward jumps (if / else / elseif, `continue` and an `if` ending a loop body, an `if`
	-- around a whole loop) are threaded too. They were left as trampolines, which the structurer cannot express (the
	-- function became a state machine: CZ04, CZ05), while the structured path for a huge `if` value region was
	-- quadratic (#29, fixed).
	if hasJumpX and not noThread then -- noThread: an error-only parse (#206, parseChunk's errorOnly)
		local isCond = {}
		for _, n in { "JUMPIF", "JUMPIFNOT", "JUMPIFEQ", "JUMPIFLE", "JUMPIFLT", "JUMPIFNOTEQ",
			"JUMPIFNOTLE", "JUMPIFNOTLT", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS" } do
			isCond[OP[n]] = true
		end
		local isJump = table.clone(isCond)
		for _, n in { "JUMP", "JUMPBACK", "FORNPREP", "FORNLOOP",
			"FORGPREP", "FORGPREP_INEXT", "FORGPREP_NEXT", "FORGLOOP" } do
			isJump[OP[n]] = true
		end
		-- slot -> where executing it leads: a trampoline's `JUMP +1` -> its OP, its JUMPX -> the JUMPX's target
		local slot, tramps, nslots = {}, {}, 0
		for tpc = 2, sizecode - 1 do
			local ti = code[tpc]
			if ti and isJump[ti.op] and ti.d == -2 then
				local x, j = code[tpc - 1], code[tpc - 2]
				if x and j and x.op == opJumpX and j.op == OP.JUMP and j.d == 1 then
					slot[tpc - 2] = tpc
					slot[tpc - 1] = tpc + x.e
					table.insert(tramps, tpc)
					nslots += 2
				end
			end
		end
		local function lead(t)
			local n = 0
			while slot[t] ~= nil and n <= nslots do
				t = slot[t]
				n += 1
			end
			return t
		end
		-- every live edge into any trampoline slot (D-offset jumps, JUMPX, LOADB's skip; the owning OP of each trampoline
		-- included) is retargeted to where executing that slot leads, chains followed through every trampoline (Luau's
		-- own labels never point into a slot, so for compiler output only the owning OPs change). If any live jump
		-- still targets a slot (a cycle of slots), the function is left exactly as decoded.
		local undo = {}
		local function set(i, f, v)
			table.insert(undo, { i, f, i[f] })
			i[f] = v
		end
		for q = 0, sizecode - 1 do
			local i = code[q]
			if i and not slot[q] then
				if isJump[i.op] then
					if slot[q + 1 + i.d] ~= nil then
						set(i, "d", lead(q + 1 + i.d) - (q + 1))
					end
				elseif i.op == opJumpX then
					if slot[q + 1 + i.e] ~= nil then
						set(i, "e", lead(q + 1 + i.e) - (q + 1))
					end
				elseif i.op == OP.LOADB and i.c ~= 0 and slot[q + 1 + i.c] ~= nil then
					set(i, "c", lead(q + 1 + i.c) - (q + 1))
				end
			end
		end
		local broken = false
		for q = 0, sizecode - 1 do
			local i = code[q]
			if i and not slot[q] then
				local t = nil
				if isJump[i.op] then
					t = q + 1 + i.d
				elseif i.op == opJumpX then
					t = q + 1 + i.e
				elseif i.op == OP.LOADB and i.c ~= 0 then
					t = q + 1 + i.c
				end
				if t and slot[t] then
					broken = true
					break
				end
			end
		end
		if broken then
			for k = #undo, 1, -1 do
				local u = undo[k]
				u[1][u[2]] = u[3]
			end
		else
			for _, tpc in tramps do
				-- A NOP-only fallthrough block splits an and/or chain. Extend only condition tests:
				-- loop bodies start at PREP.pc + 1, and jump offsets still use pc + 1, not size.
				local prev = code[tpc - 3] or code[tpc - 4] -- skip a possible AUX word
				if prev and isCond[prev.op] and prev.pc + prev.size == tpc - 2 then
					prev.size += 2
					code[tpc - 2], code[tpc - 1] = nil, nil
				else
					code[tpc - 2].op, code[tpc - 1].op = OP.NOP, OP.NOP
				end
			end
		end
	end
	return code
end

-- deferDecode (internal): leave p.code unset (only the opcode-independent structure and the raw words)
-- errorOnly (internal): decode without the JUMPX threading (#206: parseAuto's error path keeps only the error)
function parseChunk(bytecode, options, deferDecode, errorOnly)
	local r = Reader.new(bytecode)
	local version = r:byte()
	if version == 0 then
		error("bytecode contains a compile error: " .. string.sub(bytecode, 2), 0)
	end
	if version < MIN_VERSION or version > MAX_VERSION then
		error(("unsupported bytecode version %d (supported: %d-%d)"):format(version, MIN_VERSION, MAX_VERSION), 0)
	end
	local typesVersion = 0
	if version >= 4 then
		typesVersion = r:byte()
		if typesVersion > 3 then
			error(("unsupported types version %d"):format(typesVersion), 0)
		end
	end

	local strings = {}
	for i = 1, r:varint() do
		strings[i] = r:bytes(r:varint())
	end

	local userdataTypes = {}
	if typesVersion == 3 then
		local index = r:byte()
		while index ~= 0 do
			userdataTypes[index] = strings[r:varint()]
			index = r:byte()
		end
	end

	local opKeyInverse = options.opcodeKey and inverseMod256(options.opcodeKey) or nil

	local protos = {}
	local protoCount = r:varint()
	for pid = 0, protoCount - 1 do
		local p = { id = pid }
		-- v12+: each function body is prefixed with its byte size
		local declaredSize = version >= 12 and r:varint() or nil
		local bodyStart = r.p
		p.maxstack = r:byte()
		p.numparams = r:byte()
		p.nups = r:byte()
		p.isvararg = r:byte() ~= 0
		if version >= 4 then
			p.flags = r:byte()
			p.typeinfo = r:bytes(r:varint())
		end

		local sizecode = r:varint()
		if r.p + sizecode * 4 - 1 > #r.s then
			error("unexpected end of bytecode at offset " .. r.p, 0)
		end
		local words = table.create(sizecode)
		do
			local str, pos = r.s, r.p
			local i = 1
			while i + 31 <= sizecode do
				words[i], words[i + 1], words[i + 2], words[i + 3], words[i + 4], words[i + 5], words[i + 6], words[i + 7],
				words[i + 8], words[i + 9], words[i + 10], words[i + 11], words[i + 12], words[i + 13], words[i + 14], words[i + 15],
				words[i + 16], words[i + 17], words[i + 18], words[i + 19], words[i + 20], words[i + 21], words[i + 22], words[i + 23],
				words[i + 24], words[i + 25], words[i + 26], words[i + 27], words[i + 28], words[i + 29], words[i + 30], words[i + 31] =
					string.unpack("<I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4I4", str, pos)
				pos += 128
				i += 32
			end
			while i <= sizecode do
				words[i] = string.unpack("<I4", str, pos)
				pos += 4
				i += 1
			end
			r.p = pos
		end
		if not deferDecode then
			p.code = decodeCode(words, sizecode, opKeyInverse, errorOnly)
		end
		p.sizecode = sizecode
		p.words = words -- opt1: raw words, lets auto-detection re-decode opcodes without a second full parse

		local consts = {}
		for i = 0, r:varint() - 1 do
			local t = r:byte()
			local k
			if t == K_NIL then
				k = { type = "nil" }
			elseif t == K_BOOL then
				k = { type = "boolean", value = r:byte() ~= 0 }
			elseif t == K_NUMBER then
				k = { type = "number", value = r:f64() }
			elseif t == K_STRING then
				k = { type = "string", value = strings[r:varint()] }
			elseif t == K_IMPORT then
				k = { type = "import", id = r:u32() }
			elseif t == K_TABLE then
				local keys = {}
				for j = 1, r:varint() do
					keys[j] = r:varint()
				end
				k = { type = "table", keys = keys }
			elseif t == K_CLOSURE then
				k = { type = "closure", proto = r:varint() }
			elseif t == K_VECTOR then
				k = { type = "vector", value = { r:f32(), r:f32(), r:f32(), r:f32() } }
			elseif t == K_TABLECONST then
				local keys, vals = {}, {}
				for j = 1, r:varint() do
					keys[j] = r:varint()
					vals[j] = r:i32()
				end
				k = { type = "table", keys = keys, values = vals }
			elseif t == K_INTEGER and version >= 8 then
				local negative = r:byte()
				local lo, hi = readVar64(r)
				k = { type = "integer", negative = negative == 1, lo = lo, hi = hi }
			elseif t == K_CLASSSHAPE and version >= 10 then
				local shape = { name = r:varint(), properties = {}, methods = {} }
				local np = r:varint()
				local nm = r:varint()
				for j = 1, np do
					shape.properties[j] = r:varint()
				end
				for j = 1, nm do
					shape.methods[j] = r:varint()
				end
				k = { type = "classshape", value = shape }
			elseif t == K_VECTOR64 and version >= 13 then
				k = { type = "vector", value = { r:f64(), r:f64(), r:f64(), r:f64() } }
			else
				error(("unknown constant type %d in proto %d"):format(t, pid), 0)
			end
			consts[i] = k
		end
		p.k = consts

		local children = {}
		for i = 0, r:varint() - 1 do
			children[i] = r:varint()
		end
		p.p = children

		p.linedefined = r:varint()
		local dn = r:varint()
		p.debugname = dn ~= 0 and strings[dn] or nil

		if r:byte() ~= 0 then
			local gaplog2 = r:byte()
			-- v16: both tables are cumulative (as in Luau's loader): offsets accumulate as uint8, bases as int32
			local lineinfo = {}
			local lastoffset = 0
			-- v16j perf: the sizecode offset bytes read in blocks of 8 instead of one r:byte() call each (same values;
			-- a truncated table raises r:byte()'s error for its first missing byte, at offset #s + 1)
			do
				local str, pos = r.s, r.p
				if pos + sizecode - 1 > #str then
					error("unexpected end of bytecode at offset " .. (#str + 1), 0)
				end
				local i = 0
				while i + 7 < sizecode do
					local b0, b1, b2, b3, b4, b5, b6, b7 = string.byte(str, pos, pos + 7)
					lastoffset = (lastoffset + b0) % 256
					lineinfo[i] = lastoffset
					lastoffset = (lastoffset + b1) % 256
					lineinfo[i + 1] = lastoffset
					lastoffset = (lastoffset + b2) % 256
					lineinfo[i + 2] = lastoffset
					lastoffset = (lastoffset + b3) % 256
					lineinfo[i + 3] = lastoffset
					lastoffset = (lastoffset + b4) % 256
					lineinfo[i + 4] = lastoffset
					lastoffset = (lastoffset + b5) % 256
					lineinfo[i + 5] = lastoffset
					lastoffset = (lastoffset + b6) % 256
					lineinfo[i + 6] = lastoffset
					lastoffset = (lastoffset + b7) % 256
					lineinfo[i + 7] = lastoffset
					pos += 8
					i += 8
				end
				while i < sizecode do
					lastoffset = (lastoffset + string.byte(str, pos)) % 256
					lineinfo[i] = lastoffset
					pos += 1
					i += 1
				end
				r.p = pos
			end
			local intervals = bit32.rshift(sizecode - 1, gaplog2) + 1
			local abs = {}
			local lastline = 0
			for i = 0, intervals - 1 do
				lastline += r:i32()
				abs[i] = lastline
			end
			local lines = {}
			local last = 0
			local gapmask = bit32.lshift(1, gaplog2) - 1 -- v16j perf: computed once (same value every iteration)
			for i = 0, sizecode - 1 do
				if bit32.band(i, gapmask) == 0 then
					last = abs[bit32.rshift(i, gaplog2)]
				end
				lines[i] = last + lineinfo[i]
			end
			p.lines = lines
		end

		if r:byte() ~= 0 then
			local locvars = {}
			for i = 1, r:varint() do
				local name = strings[r:varint()]
				local startpc = r:varint()
				local endpc = r:varint()
				local reg = r:byte()
				locvars[i] = { name = name, startpc = startpc, endpc = endpc, reg = reg }
			end
			p.locvars = locvars
			local upnames = {}
			for i = 0, r:varint() - 1 do
				upnames[i] = strings[r:varint()]
			end
			p.upvalnames = upnames
		end
		if version >= 11 then
			-- feedback slots (runtime profiling data, not needed for decompilation)
			p.feedback = {}
			for i = 1, r:varint() do
				p.feedback[i] = { kind = r:byte(), value = r:varint() }
			end
		end
		if version >= 12 and p.flags and bit32.btest(p.flags, 8) then
			p.costLo, p.costHi = readVar64(r)
		end
		if declaredSize and r.p - bodyStart ~= declaredSize then
			error(("function %d: declared size %d but read %d bytes"):format(pid, declaredSize, r.p - bodyStart), 0)
		end
		protos[pid] = p
	end
	local mainId = r:varint()
	if not protos[mainId] then
		error(("invalid main function index %d"):format(mainId), 0)
	end
	-- extra data after a complete chunk (Roblox appends some): ignored, reported in the header
	local trailingBytes = #bytecode + 1 - r.p
	for pid = 0, protoCount - 1 do
		local p = protos[pid]
		for _, child in p.p do
			if not protos[child] then
				error(("function %d references missing child function %d"):format(pid, child), 0)
			end
			-- v16k read1: Luau writes every function after the functions it creates (the main function last): a child
			-- that is not defined before its parent (the function itself, or a cycle) would make the printer nest it
			-- forever (bug AT: a corrupted chunk whose main function lists itself as a child)
			if child >= pid then
				error(("function %d references child function %d that is not defined before it"):format(pid, child), 0)
			end
		end
		for _, k in p.k do
			if k.type == "closure" and not protos[k.proto] then
				error(("function %d references missing function %d"):format(pid, k.proto), 0)
			end
			if k.type == "closure" and k.proto >= pid then
				error(("function %d references function %d that is not defined before it"):format(pid, k.proto), 0)
			end
		end
	end
	return {
		version = version,
		typesVersion = typesVersion,
		strings = strings,
		protos = protos,
		main = protos[mainId],
		userdataTypes = userdataTypes,
		trailingBytes = trailingBytes,
	}
end end --[[v16k integ (kH): close H1]]
Decompiler.parseChunk = function(bytecode, options)
	return parseChunk(bytecode, options)
end

----------------------------------------------------------------------------------------------------
-- Constant helpers
----------------------------------------------------------------------------------------------------
local function importPath(p, id)
	local count = bit32.rshift(id, 30)
	local names = {}
	local ids = { bit32.band(bit32.rshift(id, 20), 1023), bit32.band(bit32.rshift(id, 10), 1023), bit32.band(id, 1023) }
	for i = 1, count do
		local k = p.k[ids[i]]
		names[i] = k and k.value or "?"
	end
	return names
end

-- v16k fix_f (AV): the sign bit of a NaN is observable (string.pack, string.format("%g") on glibc) and Luau keeps
-- it: `0/0` yields the platform's default NaN (divided at run time at O0, folded by the compiler at O1+: the same
-- bits on one machine) and `-(0/0)` its negation (the folder and the VM's unary minus flip the sign bit). Every NaN
-- Luau produces from source -- arithmetic, folded math.* calls, vector components -- is one of these two (quiet bit,
-- zero payload). fmtNumber computes the default at run time from a zero the compiler cannot fold (select("#")),
-- on the machine that runs the decompiler, where the decompiled program is assumed to be compiled and run.
local function fmtNumber(n)
	-- v16k fix-r4a: +-inf as the constant expressions 1/0 and -1/0 (like NaN = 0/0, folded by the compiler at O1+):
	-- `math.huge` is a run-time read of the global `math` (always at O0/O1), which the original never did; `math`
	-- can be reassigned, absent or traced by the environment (regress R4A_B1-B4)
	if n ~= n then
		-- v16k fix_f (AV): every NaN used to print as `0/0`, which rebuilds the DEFAULT NaN: a constant folded from
		-- `-(0/0)` (or math.abs(0/0), math.log(-1), ...) at O1+ flipped its sign (regress AV01-AV07, AV09). Computed
		-- here, not in chunk-level locals (lead rule: no new chunk-level locals)
		local zero = select("#")
		local defaultNegative = string.byte(string.pack(">d", zero / zero), 1) >= 128
		return ((string.byte(string.pack(">d", n), 1) >= 128) == defaultNegative) and "0/0" or "-(0/0)"
	elseif n == math.huge then
		return "1/0"
	elseif n == -math.huge then
		return "-1/0"
	elseif n == math.floor(n) and math.abs(n) < 2 ^ 53 then
		if n == 0 and 1 / n < 0 then
			return "-0"
		end
		return string.format("%d", n)
	end
	for prec = 14, 17 do
		local s = string.format("%." .. prec .. "g", n)
		if tonumber(s) == n then
			return s
		end
	end
	return string.format("%.17g", n)
end

local ESCAPES = { ["\a"] = "\\a", ["\b"] = "\\b", ["\f"] = "\\f", ["\n"] = "\\n", ["\r"] = "\\r", ["\t"] = "\\t",
	["\v"] = "\\v", ["\\"] = "\\\\", ['"'] = '\\"' }

-- v16j: explicit ASCII classes: %c / %a / %w / %u depend on the C locale (e.g. Latin-1 letters, or bytes 128-159
-- as control characters, which split UTF-8 sequences: regress R060)
local fmtStringEsc local function fmtString(s) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- Printable ASCII is already valid UTF-8 and needs only quote and backslash checks.
	if type(s) == "string" and #s > 1024 and not string.find(s, '"', 1, true) and not string.find(s, "\\", 1, true)
		and not string.find(s, "[^ -~]") then
		return '"' .. s .. '"'
	end
	local pattern = utf8.len(s) and '[\0-\31\127\\"]' or '[\0-\31\127\\"\128-\255]'
	local out = string.gsub(s, pattern, fmtStringEsc or (function() fmtStringEsc = function(ch)
		local e = ESCAPES[ch]
		if e then
			return e
		end
		return string.format("\\%03d", string.byte(ch))
	end return fmtStringEsc end)()) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	return '"' .. out .. '"'
end

local function fmtConst(p, idx)
	local k = p.k[idx]
	if not k then
		return "<K" .. tostring(idx) .. "?>"
	end
	if k.type == "nil" then
		return "nil"
	elseif k.type == "boolean" or k.type == "number" then
		return k.type == "number" and fmtNumber(k.value) or tostring(k.value)
	elseif k.type == "string" then
		return fmtString(k.value)
	elseif k.type == "import" then
		return table.concat(importPath(p, k.id), ".")
	elseif k.type == "vector" then
		local v = k.value
		return ("vector.create(%s, %s, %s)"):format(fmtNumber(v[1]), fmtNumber(v[2]), fmtNumber(v[3]))
	elseif k.type == "integer" then
		return (k.negative and "-" or "") .. string.format("%.0f", k.hi * 2 ^ 32 + k.lo) .. "i64"
	elseif k.type == "classshape" then
		return "<class shape>"
	elseif k.type == "closure" then
		return "<closure proto " .. k.proto .. ">"
	elseif k.type == "table" then
		return "<table template>"
	end
	return "?"
end

----------------------------------------------------------------------------------------------------
-- Disassembler
----------------------------------------------------------------------------------------------------
local function disassembleProto(chunk, p, out)
	table.insert(out, ("-- proto %d '%s' params=%d vararg=%s ups=%d maxstack=%d line=%d"):format(p.id,
		p.debugname or "?", p.numparams, tostring(p.isvararg), p.nups, p.maxstack, p.linedefined))
	local pc = 0
	while pc < p.sizecode do
		local i = p.code[pc]
		local name = OPNAMES[i.rawop or i.op] or ("OP" .. i.op)
		local extra = ""
		local op = i.op
		if op == OP.LOADK or op == OP.GETIMPORT then
			extra = fmtConst(p, i.d)
		elseif op == OP.LOADKX then
			extra = fmtConst(p, i.aux)
		elseif op == OP.GETGLOBAL or op == OP.SETGLOBAL or op == OP.GETTABLEKS or op == OP.SETTABLEKS or op == OP.NAMECALL then
			extra = fmtConst(p, i.aux)
		elseif op >= OP.ADDK and op <= OP.POWK or op == OP.ANDK or op == OP.ORK or op == OP.IDIVK then
			extra = fmtConst(p, i.c)
		elseif op == OP.SUBRK or op == OP.DIVRK then
			extra = fmtConst(p, i.b)
		elseif op == OP.JUMPXEQKN or op == OP.JUMPXEQKS then
			extra = fmtConst(p, bit32.band(i.aux, 0xffffff)) .. (bit32.btest(i.aux, 0x80000000) and " NOT" or "")
		elseif op == OP.JUMPXEQKB then
			extra = tostring(bit32.band(i.aux, 1) == 1) .. (bit32.btest(i.aux, 0x80000000) and " NOT" or "")
		elseif op == OP.JUMPXEQKNIL then
			extra = bit32.btest(i.aux, 0x80000000) and "NOT" or ""
		end
		local target = ""
		if op == OP.JUMP or op == OP.JUMPBACK or op == OP.JUMPIF or op == OP.JUMPIFNOT or (op >= OP.JUMPIFEQ and op <= OP.JUMPIFNOTLT)
			or op == OP.FORNPREP or op == OP.FORNLOOP or op == OP.FORGLOOP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT
			or op == OP.FORGPREP_NEXT or (op >= OP.JUMPXEQKNIL and op <= OP.JUMPXEQKS) then
			target = " -> " .. (pc + 1 + i.d)
		elseif op == OP.JUMPX then
			target = " -> " .. (pc + 1 + i.e)
		elseif op == OP.LOADB and i.c ~= 0 then
			target = " -> " .. (pc + 1 + i.c)
		end
		table.insert(out, ("%4d  %-15s A=%d B=%d C=%d D=%d%s%s%s"):format(pc, name, i.a, i.b, i.c, i.d,
			i.aux and (" aux=" .. i.aux) or "", target, extra ~= "" and ("  ; " .. extra) or ""))
		pc += i.size
	end
	if p.locvars then
		for _, lv in p.locvars do
			table.insert(out, ("  local %s R%d [%d, %d)"):format(lv.name, lv.reg, lv.startpc, lv.endpc))
		end
	end
	table.insert(out, "")
end

--[[local parseAuto: hoisted]] -- defined with Decompiler.decompile
function Decompiler.disassemble(bytecode, options)
	options = options or {}
	local chunk = parseAuto(bytecode, options)
	local out = {}
	for id = 0, #chunk.protos do
		disassembleProto(chunk, chunk.protos[id], out)
	end
	return table.concat(out, "\n")
end


