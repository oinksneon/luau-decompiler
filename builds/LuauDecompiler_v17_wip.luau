--!nocheck
--[[
	LuauDecompiler
	Decompiles Luau bytecode (version 3..6, types version 1..3) back to Luau source.

	Usage:
		local Decompiler = require(path.to.LuauDecompiler)
		local source = Decompiler.decompile(bytecodeString, {
			opcodeKey = nil,      -- Roblox client-encoded opcodes: set to 227 (opcode = raw * 227 mod 256); nil = auto,
			                      -- false = force plain
			strict = false,       -- true -> error on trailing bytes after the chunk and on ambiguous opcode auto-detection
			disassemble = false,  -- true -> return a disassembly listing instead of source
			header = true,        -- emit a comment header
			vectorCtor = "Vector3.new", -- how vector constants are printed
		})
		local info = Decompiler.lastInfo -- { ms, trailingBytes, opcodeKey, detection = "explicit"|"plain"|"roblox"|
		                                  --   "ambiguous", warnings }

	* With debug level 2 (-g2) local and upvalue names are recovered exactly. With debug level 0/1 names are
	  inferred heuristically (GetService / require / FindFirstChild / Instance.new / indexing / loop shapes ...).

	Version v16j (work in progress). Changes since v16g (details at the `-- v16h:` / `-- v16i:` / `-- v16j:` comments,
	tests in regress.luau):
	  v16h  loop bodies print `if c then <rest> end` instead of `if not c then continue end <rest>` (tail guards);
	        `a and b and c` without nested parentheses
	  v16i  R046 multiple assignment not rebuilt across code that can observe captured targets; R047-R053
	        condition temporaries instead of the `_pc` state machine; R054 tail-guard nesting capped (per loop and
	        by total depth), long guard runs printed as guard clauses; R055 scope wrapping counts locals of
	        enclosing scopes; R056 closures inside and/or / if-expression values count as captures; R057
	        evaluation order: arithmetic, comparisons, concatenation, #, unary minus, field and global reads (and
	        imports when the chunk uses getfenv/setfenv) can run code and keep their order, stores to captured
	        locals stay after pending code, strict-order lifting when ordering does not converge; R058 one
	        condition temporary per function
	  v16j  R060 string escapes and R061 identifiers use ASCII classes (locale independent); R062 collision-free hash
	        padding for split constructors; R063 uncertain keyed stores stay statements to preserve array/hash
	        allocation; R064 value regions keep dead-result effects and their evaluation order; R065 de-inlined
	        calls to enclosing functions bind the exact closure definition (dominating, immutable, in scope) or
	        stay inlined
	        staged conditions use one collision-safe `cond` flag, oriented toward its consumer; first restrict
	        staging to condition regions that failed ordinary structuring (regress R047-R053, RF12)
	        loop-exit recovery after the ordinary retries: optimized breaks and continue tails (regress RF01-RF08)
	        converging condition exits keep their effects and skip only dead code / bare jumps (regress RF09-RF11)
]]

local Decompiler = {} --[[shared: names several modules assign; see src/README.md]] local ASSIGNS_LOCAL, CLOSURE_WRITTEN, CUR_BLOCK, DI_CHUNK, ENV_DYNAMIC, MENTIONS_REG, REF_CAPTURED, REJOIN_CTORS, encodedHashSize, isIdent, parseAuto, simplify

do (function(...) ----------------------------------------------------------------------------------------------------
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


do (function(...) ----------------------------------------------------------------------------------------------------
-- Instruction classification
----------------------------------------------------------------------------------------------------
local COND_JUMPS = {}
for _, n in { "JUMPIF", "JUMPIFNOT", "JUMPIFEQ", "JUMPIFLE", "JUMPIFLT", "JUMPIFNOTEQ", "JUMPIFNOTLE",
	"JUMPIFNOTLT", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS" } do
	COND_JUMPS[OP[n]] = true
end

local IGNORED = {}
for _, n in { "NOP", "BREAK", "PREPVARARGS", "COVERAGE", "FASTCALL", "FASTCALL1", "FASTCALL2", "FASTCALL2K",
	"FASTCALL3", "NATIVECALL" } do
	IGNORED[OP[n]] = true
end

local function successors(p, i)
	local op, pc = i.op, i.pc
	local nextpc = pc + i.size
	if op == OP.JUMP or op == OP.JUMPBACK then
		return { pc + 1 + i.d }
	elseif op == OP.JUMPX then
		return { pc + 1 + i.e }
	elseif COND_JUMPS[op] then
		return { nextpc, pc + 1 + i.d }
	elseif op == OP.LOADB and i.c ~= 0 then
		return { pc + 1 + i.c }
	elseif op == OP.RETURN then
		return {}
	elseif op == OP.FORNPREP or op == OP.FORNLOOP or op == OP.FORGLOOP then
		return { nextpc, pc + 1 + i.d }
	elseif op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
		return { pc + 1 + i.d }
	end
	if nextpc < p.sizecode then
		return { nextpc }
	end
	return {}
end

-- ops whose target is pc + 1 + D
local JT_D = {}
for _, n in { "JUMP", "JUMPBACK", "FORNPREP", "FORNLOOP", "FORGPREP", "FORGPREP_INEXT", "FORGPREP_NEXT", "FORGLOOP" } do
	JT_D[OP[n]] = true
end
for op in COND_JUMPS do
	JT_D[op] = true
end
local OP_JUMPX, OP_LOADB = OP.JUMPX, OP.LOADB
-- memoized on the instruction: op/pc/c/d/e never change after parsing
local function jumpTarget(i)
	local jt = i.jt
	if jt ~= nil then
		return jt or nil
	end
	local op = i.op
	if JT_D[op] then
		jt = i.pc + 1 + i.d
	elseif op == OP_JUMPX then
		jt = i.pc + 1 + i.e
	elseif op == OP_LOADB and i.c ~= 0 then
		jt = i.pc + 1 + i.c
	end
	i.jt = jt or false
	return jt
end

local function endsBlock(i)
	return jumpTarget(i) ~= nil or i.op == OP.RETURN
end

local function range(a, b)
	local t = {}
	for r = a, b do
		table.insert(t, r)
	end
	return t
end

-- v16k perf: the shared empty register list (frozen: no caller modifies these lists -- readsWrites / rawRW results,
-- i.reads / i.writes, and defUses / useDefs of instructions without writes / reads, which computeDefUse never fills)
local NO_REGS = table.freeze({})

-- registers read / written by an instruction
local function readsWrites(i)
	local op, A, B, C = i.op, i.a, i.b, i.c
	if i.pseudo then
		return i.reads, { i.target }
	end
	if op == OP.LOADNIL or op == OP.LOADB or op == OP.LOADN or op == OP.LOADK or op == OP.LOADKX
		or op == OP.GETGLOBAL or op == OP.GETUPVAL or op == OP.GETIMPORT or op == OP.NEWCLOSURE
		or op == OP.DUPCLOSURE or op == OP.NEWTABLE or op == OP.DUPTABLE then
		return NO_REGS, { A }
	elseif op == OP.MOVE or op == OP.NOT or op == OP.MINUS or op == OP.LENGTH then
		return { B }, { A }
	elseif op == OP.SETGLOBAL or op == OP.SETUPVAL then
		return { A }, NO_REGS
	elseif op == OP.GETTABLE then
		return { B, C }, { A }
	elseif op == OP.SETTABLE then
		if i.ctor then
			return { C, A }, NO_REGS
		end
		return { B, C, A }, NO_REGS
	elseif op == OP.GETTABLEKS or op == OP.GETTABLEN then
		return { B }, { A }
	elseif op == OP.SETTABLEKS or op == OP.SETTABLEN then
		if i.ctor then
			return { A }, NO_REGS
		end
		return { B, A }, NO_REGS
	elseif op == OP.CAPTURE then
		if A == 0 or A == 1 then
			return { B }, NO_REGS
		end
		return NO_REGS, NO_REGS
	elseif op == OP.NAMECALL then
		return { B }, { A, A + 1 }
	elseif op == OP.CALL then
		local reads = B == 0 and range(A, i.mr or A) or range(A, A + B - 1)
		local writes = C == 0 and { A } or range(A, A + C - 2)
		return reads, writes
	elseif op == OP.RETURN then
		if B == 0 then
			return range(A, i.mr or A), NO_REGS
		end
		return range(A, A + B - 2), NO_REGS
	elseif op == OP.JUMPIF or op == OP.JUMPIFNOT or (op >= OP.JUMPXEQKNIL and op <= OP.JUMPXEQKS) then
		return { A }, NO_REGS
	elseif op >= OP.JUMPIFEQ and op <= OP.JUMPIFNOTLT then
		return { A, i.aux }, NO_REGS
	elseif (op >= OP.ADD and op <= OP.POW) or op == OP.AND or op == OP.OR or op == OP.IDIV then
		return { B, C }, { A }
	elseif (op >= OP.ADDK and op <= OP.POWK) or op == OP.ANDK or op == OP.ORK or op == OP.IDIVK then
		return { B }, { A }
	elseif op == OP.SUBRK or op == OP.DIVRK then
		return { C }, { A }
	elseif op == OP.CONCAT then
		return range(B, C), { A }
	elseif op == OP.SETLIST then
		local reads = i.ctor and {} or { A }
		local last = C == 0 and (i.mr or B) or (B + C - 2)
		for r = B, last do
			table.insert(reads, r)
		end
		return reads, NO_REGS
	elseif op == OP.FORNPREP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
		return { A, A + 1, A + 2 }, { A, A + 1, A + 2 }
	elseif op == OP.FORNLOOP then
		return NO_REGS, { A + 2 }
	elseif op == OP.FORGLOOP then
		return NO_REGS, range(A + 3, A + 2 + bit32.band(i.aux, 0xff))
	elseif op == OP.GETVARARGS then
		if B == 0 then
			return NO_REGS, { A }
		end
		return NO_REGS, range(A, A + B - 2)
	end
	return NO_REGS, NO_REGS
end

-- write set only (depends on parse-time fields only): cached on the instruction, callers must not modify it
local function writesOf(i)
	local w = i.wcache
	if not w then
		local _, ww = readsWrites(i)
		w = ww
		i.wcache = w
	end
	return w
end
----------------------------------------------------------------------------------------------------
-- Per-proto analysis
----------------------------------------------------------------------------------------------------
local function eachInsn(p)
	local pc = 0
	return function()
		while pc < p.sizecode do
			local i = p.code[pc]
			pc += i.size
			if i and not i.dead then
				return i
			end
		end
		return nil
	end
end

-- link multret consumers to their producer register
local function linkMultret(p)
	local last = nil
	for i in eachInsn(p) do
		local op = i.op
		if (op == OP.CALL and i.b == 0) or (op == OP.RETURN and i.b == 0) or (op == OP.SETLIST and i.c == 0) then
			i.mr = last
		end
		if (op == OP.CALL and i.c == 0) or (op == OP.GETVARARGS and i.b == 0) then
			last = i.a
		end
	end
end

local function encHash(n)
	if n == 0 then
		return 0
	end
	local b = 0
	while bit32.lshift(1, b) < n do
		b += 1
	end
	return b + 1
end
-- mark stores that belong to a table constructor
DI_CHUNK = nil -- chunk being decompiled (function names for constructor folding)
-- A run of nested record literals allocates increasing registers, then fills them
-- inside out. Each inner scan stops at the very next store (it reads the table
-- as its value). Leave the outermost scan to handle any subsequent fields.
local function nestedRecords(p, leaders, first)
	local code = p.code
	local last = first
	local j = code[last.pc + last.size]
	while j and j.op == OP.DUPTABLE and not j.dead and not leaders[j.pc] and j.a == last.a + 1 do
		last = j
		j = code[j.pc + j.size]
	end
	-- DUPTABLE occupies one word. Validate the entire run before marking
	-- anything: an inner field must not read any of the still-open records.
	if last == first or not j or j.op ~= OP.SETTABLEKS or (j.a >= first.a and j.a <= last.a) then
		return first.pc
	end
	local store = j
	for pc = last.pc, first.pc + 1, -1 do
		local i = code[pc]
		if j.dead or leaders[j.pc] or j.op ~= OP.SETTABLEKS or j.b ~= i.a then
			return first.pc
		end
		local template, key = p.k[i.d], p.k[j.aux]
		if not template or not template.keys or #template.keys ~= 1 or not key or key.type ~= "string" or not key.value
			or template.keys[1] ~= j.aux then
			return first.pc
		end
		j = code[j.pc + j.size]
		if not j or j.dead or leaders[j.pc] or j.op ~= OP.SETTABLEKS or j.a ~= i.a or j.b ~= i.a - 1 then
			return first.pc
		end
	end
	for pc = last.pc, first.pc + 1, -1 do
		store.ctor = true
		code[pc].ctorEnd = store.pc
		store = code[store.pc + store.size]
	end
	return last.pc
end

-- DUPTABLE template key -> number of occurrences (a missing template has none)
local function ctorTemplateCounts(p, i)
	local tmplKeys = {}
	local tk = p.k[i.d]
	if tk and tk.keys then
		for _, kidx in tk.keys do
			local kk = p.k[kidx]
			if kk then
				-- v16k read2: DUPTABLE length includes duplicate keys and determines capacity (R1).
				tmplKeys[kk.value] = (tmplKeys[kk.value] or 0) + 1
			end
		end
	end
	return tmplKeys
end

local function ctorInArray(i, hasPositional, j)
	return i.op == OP.NEWTABLE and not hasPositional and j.op == OP.SETTABLEN and j.c + 1 <= (i.aux or 0)
end

-- Clears the keyed items of a NEWTABLE constructor whose [k] items are not the predicted array part.
local function ctorValidateArray(p, i, r)
	local na, nh, ordered = 0, 0, true
	local q = i.pc + i.size
	while q <= i.ctorEnd do
		local j = p.code[q]
		if j.ctor and j.b == r then
			if j.op == OP.SETTABLEN then
				na += 1
				if j.c + 1 ~= na then
					ordered = false
				end
			elseif j.op == OP.SETTABLEKS then
				nh += 1
			elseif j.op == OP.SETTABLE then
				ordered = false
			end
		end
		q += j.size
	end
	if na > 0 and (not ordered or na ~= i.aux or encHash(nh) ~= i.b) then
		q = i.pc + i.size
		while q <= i.ctorEnd do
			local j = p.code[q]
			if j.b == r and (j.op == OP.SETTABLEN or j.op == OP.SETTABLEKS or j.op == OP.SETTABLE) then
				j.ctor = nil
			end
			q += j.size
		end
		i.ctorEnd = nil
	end
end

local function markConstructors(p, leaders)
	local nestedEnd = -1
	for i in eachInsn(p) do
		if i.op == OP.NEWTABLE or i.op == OP.DUPTABLE then
			if i.pc <= nestedEnd then
				continue
			end
			if i.op == OP.DUPTABLE and p.code[i.pc + 1] and p.code[i.pc + 1].op == OP.DUPTABLE then
				nestedEnd = nestedRecords(p, leaders, i)
			end
			local r = i.a
			-- hash entries seen so far (NEWTABLE only): a store from a local register belongs to the constructor
			-- only while the declared hash size still needs more entries
			local hashSeen = 0
			-- Invert encHash once: B=0 admits only zero, B=1 only one, then each
			-- bucket starts just above half its capacity.
			local hashMax = i.op == OP.NEWTABLE and i.b > 0 and 2 ^ (i.b - 1) or 0
			local hashMin = hashMax > 0 and math.floor(hashMax / 2) + 1 or 0
			-- v10: a keyed store is a constructor entry only if the constructor's declared shape still has room for
			-- it (NEWTABLE: encoded hash size; DUPTABLE: key present in the template). Otherwise folding it would
			-- change the table's allocation and thus #t for tables with holes (regress_r1 R004).
			local tmplKeys = i.op == OP.DUPTABLE and ctorTemplateCounts(p, i) or nil
			local regConst = {} -- register -> string constant loaded into it during this scan
			local closureName = {} -- register -> debug name of the function created into it
			-- v16k fix_62127 (BU): number constants loaded during this scan (O0 loads every constructor key with LOADK),
			-- the string keys of the items so far, the [k] items seen, and whether the items so far are only records and
			-- the keys 1, 2, .. in order (the shape Luau's O1+ compiler sizes as array part + records)
			local regNum, ctorKeys, idxSeen, seqIdx, otherItem = {}, {}, 0, 0, false
			-- v12: [k] stores with k inside the declared array size were predicted into the array part by the
			-- compiler (O1+: leading [1], [2], .. keys); they use no hash slot (regress R016)
			-- (only for constructors without positional items: with positional items the compiler sizes the array
			-- part from them and [k] keys are hash entries; regress R018)
			local hasPositional = false
			local mayHaveNumericKey = false
			do
				local q = i.pc + i.size
				while q < p.sizecode and not leaders[q] do
					local jj = p.code[q]
					if jj.op == OP.SETLIST and jj.a == r then
						hasPositional = true
						break
					elseif (jj.op == OP.SETTABLE or jj.op == OP.SETTABLEN) and jj.b == r then
						mayHaveNumericKey = true
					end
					q += jj.size
				end
			end
			-- Only numeric keys can advance idxSeen or seqIdx. Decide before the
			-- scan so records preceding the first numeric key are still tracked.
			local trackOverwrite = i.op == OP.NEWTABLE and mayHaveNumericKey and not hasPositional
			-- v16k fix_62127 (BU): `t.k = v` overwriting a key the literal already has stays a statement (it is not folded
			-- as a duplicate key) when the literal's size depends on the O level -- no positional items and the keys
			-- [1], [2], .. in order: Luau's O1+ compiler sizes those into the array part (NEWTABLE aux), O0 hashes them
			-- -- and the items so far already fill the declared hash size (the duplicate would be surplus here, but at
			-- the other O level it is one more hash item: 7 records + [1] + duplicate -> O0 B 5 instead of 4). O1+ input
			-- (aux > 0): only after every [k] item of the array part (a later one must still be an item). O0 input (aux
			-- 0): items are LOADK key + SETTABLE and `t.k = v` is SETTABLEKS, never an item: exact. New keys: unchanged.
			local function surplusOverwrite(j)
				-- v16k fix_62127 (BU2): off for the whole chunk when the first pass printed an input-anchored table
				if DI_CHUNK and DI_CHUNK.buOff then
					return false
				end
				if j.op ~= OP.SETTABLEKS or hashSeen < hashMin or hashSeen > hashMax then
					return false
				end
				local kk = p.k[j.aux]
				if not (kk and kk.type == "string" and ctorKeys[kk.value]) then
					return false
				end
				if (i.aux or 0) > 0 then
					return idxSeen == i.aux
				end
				return seqIdx > 0 and not otherItem
			end
			local function noteItem(j)
				local key, num = nil, nil
				if j.op == OP.SETTABLEKS then
					local kk = p.k[j.aux]
					key = kk and kk.type == "string" and kk.value or nil
				elseif j.op == OP.SETTABLEN then
					num = j.c + 1
					if ctorInArray(i, hasPositional, j) then
						idxSeen += 1
					end
				else
					key, num = regConst[j.c], regNum[j.c]
				end
				if key ~= nil then
					ctorKeys[key] = true
					-- printed as a record `name = v` (a reserved word counts as one here: refusing a fold is always safe)
					if not string.match(key, "^[A-Za-z_][A-Za-z0-9_]*$") then
						otherItem = true
					end
				elseif num == seqIdx + 1 then
					seqIdx += 1
				else
					otherItem = true
				end
			end
			local function fitsKeyed(j)
				if ctorInArray(i, hasPositional, j) then
					return true
				end
				if i.op == OP.NEWTABLE then
					-- v16k fix_62127 (BU): flagged for the Lifter / rejoinCtors (recomputed whenever the scan reaches j)
					j.ctorStop = trackOverwrite and surplusOverwrite(j) or nil
					if j.ctorStop then
						if DI_CHUNK then
							DI_CHUNK.buRefused = true -- v16k fix_62127 (BU2)
						end
						return false
					end
					return hashSeen < hashMax
				end
				if j.op == OP.SETTABLEKS then
					local kk = p.k[j.aux]
					return kk ~= nil and (tmplKeys[kk.value] or 0) > 0
				elseif j.op == OP.SETTABLE then
					-- unoptimized code loads the key into a register first (LOADK); unknown keys do not fit
					local kv = regConst[j.c]
					return kv ~= nil and (tmplKeys[kv] or 0) > 0
				end
				return false
			end
			local pc = i.pc + i.size
			-- v12: the SETLIST that writes the last positional item (or a multret one) ends the constructor in the
			-- bytecode: Luau emits every keyed item before it (regress R017)
			local finalDone = false
			-- v16k fix-r4a: tentative continuation past a `function t.name()`-like store (see below)
			local named = nil
			while pc < p.sizecode do
				if leaders[pc] then
					i.ctorCut = true
					break
				end
				local j = p.code[pc]
				local op = j.op
				if finalDone and (op == OP.SETTABLEKS or op == OP.SETTABLEN or op == OP.SETTABLE or op == OP.SETLIST) and j.b == r then
					break
				end
				if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
					local pid = op == OP.NEWCLOSURE and p.p[j.d] or (p.k[j.d] and p.k[j.d].proto)
					closureName[j.a] = pid and DI_CHUNK and DI_CHUNK.protos[pid] and DI_CHUNK.protos[pid].debugname or nil
				elseif op ~= OP.CAPTURE and op ~= OP.SETTABLEKS then
					for _, w in writesOf(j) do
						closureName[w] = nil
					end
				end
				-- v16: `function t.name()` (the stored function carries the field's name) is a definition, not
				-- a constructor field
				-- v16k fix-r4a: unless a SETLIST of this constructor follows it: SETLIST only comes from a constructor,
				-- and Luau emits every keyed item before the constructor's final SETLIST, so the store is then a field
				-- (`{q = function() end, F(4)}`; the stand-in for the cut SETLIST read the globals table / select).
				-- Decided when the scan ends: without such a SETLIST the scan is rolled back to here (regress R4A_E1)
				if op == OP.SETTABLEKS and j.b == r and closureName[j.a] and p.k[j.aux]
					and p.k[j.aux].value == closureName[j.a] then
					if not hasPositional then
						break
					end
					named = named or { ctorEnd = i.ctorEnd, ctorCut = i.ctorCut, marked = {} }
				end
				if op == OP.LOADK then
					local kk = p.k[j.d]
					regConst[j.a] = kk and kk.type == "string" and kk.value or nil
					regNum[j.a] = kk and kk.type == "number" and kk.value or nil -- v16k fix_62127 (BU)
				elseif op == OP.LOADKX then
					local kk = p.k[j.aux]
					regConst[j.a] = kk and kk.type == "string" and kk.value or nil
					regNum[j.a] = kk and kk.type == "number" and kk.value or nil -- v16k fix_62127 (BU)
				elseif op ~= OP.SETTABLEKS then
					for _, w in writesOf(j) do
						regConst[w] = nil
						regNum[w] = nil -- v16k fix_62127 (BU)
					end
					if op == OP.LOADN then
						regNum[j.a] = j.d -- v16k fix_62127 (BU)
					end
				end
				if (op == OP.SETTABLEKS or op == OP.SETTABLEN or op == OP.SETTABLE) and j.b == r and not fitsKeyed(j) then
					break
				elseif (op == OP.SETTABLEKS or op == OP.SETTABLEN) and j.b == r and j.a > r then
					j.ctor = true
					-- A computed key can fold to [1] at O1+. Track it even when
					-- an open SETLIST tail disables overwrite tracking.
					if op == OP.SETTABLEN and i.op == OP.NEWTABLE and i.aux == 0 and DI_CHUNK then
						DI_CHUNK.dgVariableKey = true
					end
					i.ctorEnd = j.pc
					if named then
						table.insert(named.marked, j)
					end
					-- v11: [n] = v entries occupy the constructor's hash part as well (regress R007)
					if not ctorInArray(i, hasPositional, j) then
						hashSeen += 1
					end
					if trackOverwrite then noteItem(j) end
				elseif op == OP.SETTABLE and j.b == r and j.a > r and j.c > r then
					j.ctor = true
					if not regConst[j.c] and i.op == OP.NEWTABLE and i.aux == 0 and DI_CHUNK then
						DI_CHUNK.dgVariableKey = true
					end
					i.ctorEnd = j.pc
					if named then
						table.insert(named.marked, j)
					end
					hashSeen += 1
					if trackOverwrite then noteItem(j) end
				elseif (op == OP.SETTABLEKS or op == OP.SETTABLEN or op == OP.SETTABLE) and j.b == r and j.a ~= r
					and (op ~= OP.SETTABLE or j.c ~= r) and (hashSeen < hashMin or tmplKeys ~= nil) then
					-- v11: SETTABLEN included ([n] = local; regress R009)
					-- key / value read from a local below the table register
					-- v16k read2: an unfilled DUPTABLE template key fits independently of value register (RD5).
					j.ctor = true
					if (op == OP.SETTABLEN or (op == OP.SETTABLE and not regConst[j.c]))
						and i.op == OP.NEWTABLE and i.aux == 0 and DI_CHUNK then
						DI_CHUNK.dgVariableKey = true
					end
					i.ctorEnd = j.pc
					if named then
						table.insert(named.marked, j)
					end
					if not ctorInArray(i, hasPositional, j) then
						hashSeen += 1
					end
					if trackOverwrite then noteItem(j) end
				elseif op == OP.SETLIST and j.a == r and j.b > r then
					j.ctor = true
					i.ctorEnd = j.pc
					named = nil -- v16k fix-r4a: the named stores before it were constructor fields
					-- only a multret SETLIST is necessarily the last item (Luau flushes positional items before later
					-- keyed items, so keyed stores may follow other SETLISTs; regress R020)
					if j.c == 0 then
						finalDone = true
					end
				elseif not IGNORED[op] then
					local reads, writes = readsWrites(j)
					local stop = endsBlock(j)
					if stop then
						i.ctorCut = true
					end
					for _, x in reads do
						if x == r then
							stop = true
						end
					end
					for _, x in writes do
						if x <= r then
							stop = true
						end
					end
					if stop then
						break
					end
				end
				-- v16k read2: consume one template occurrence; stores beyond its multiplicity are updates (R1).
				if tmplKeys and j.ctor and j.b == r then
					local key = op == OP.SETTABLEKS and p.k[j.aux] and p.k[j.aux].value
						or (op == OP.SETTABLE and regConst[j.c])
					if key ~= nil then
						tmplKeys[key] -= 1
					end
				end
				pc += j.size
			end
			if named then
				-- v16k fix-r4a: no SETLIST of this constructor after the named store: it is `function t.name()` after
				-- the constructor (v16 rule), as if the scan had stopped there
				for _, j in named.marked do
					j.ctor = nil
				end
				i.ctorEnd, i.ctorCut = named.ctorEnd, named.ctorCut
			end
			-- v16j: an array allocation can be predicted from an unrolled loop, not a keyed constructor.
			-- Luau predicts keyed array entries only for the complete ordered [1], [2], ... sequence; holes,
			-- duplicates or a short prefix turn them into hash entries. Keep uncertain stores as statements
			-- so the empty constructor can preserve both capacities with nil padding (regress CTOR_A01/A07).
			if i.op == OP.NEWTABLE and not hasPositional and (i.aux or 0) > 0 and i.ctorEnd then
				ctorValidateArray(p, i, r)
			end
		end
	end
end

-- v11: lowest register closed by CLOSEUPVALS in [from, to) (repeat-until puts the close of the body's
-- captured locals into the condition / back-edge blocks, outside the structured body)
local function closeRegIn(p, from, to)
	local m = nil
	for pc = from, to - 1 do
		local i = p.code[pc]
		if i and i.op == OP.CLOSEUPVALS then
			m = m and math.min(m, i.a) or i.a
		end
	end
	return m
end

local function computeLeaders(p)
	local leaders = { [0] = true }
	for i in eachInsn(p) do
		local t = jumpTarget(i)
		if t then
			leaders[t] = true
			leaders[i.pc + i.size] = true
		elseif i.op == OP.RETURN then
			leaders[i.pc + i.size] = true
		end
	end
	return leaders
end

-- computeDefUse's blocks (straight-line runs, by start pc) and block-level liveness, with the liveness pass's kill
-- sets and block predecessors (lazy mode)
local function duBlockFacts(p, knownLeaders, insns)
	local leaders = knownLeaders or computeLeaders(p)
	local blockAt = {}
	do
		local cur = nil
		for _, i in insns do
			if leaders[i.pc] or not cur then
				cur = { start = i.pc, insns = {}, sum = {} }
				blockAt[i.pc] = cur
			end
			table.insert(cur.insns, i)
			if jumpTarget(i) or i.op == OP.RETURN then
				cur = nil
			end
		end
	end
	-- block-level liveness: liveIn[b][r] = r may be read on some path from the start of b before being written
	local liveIn = {}
	-- v16k perf_c1: the least fixpoint of liveIn[b] = gen[b] + (liveIn[s] - kill[b]) over b's successor blocks s, by
	-- delta propagation: each register added to liveIn[b] (gen first) is pushed once along every edge into b
	-- (unless the predecessor kills it). Before: round-robin passes over all blocks re-scanning every successor's
	-- whole set until nothing changed. Same gen / kill, same fixpoint; liveIn is only used for membership.
	local kill, preds, delta, pending = {}, {}, {}, {}
	for _, b in blockAt do
		local g, k, d = {}, {}, {}
		for _, j in b.insns do
			for _, r in j.reads do
				if not k[r] and not g[r] then
					g[r] = true
					table.insert(d, r)
				end
			end
			for _, r in j.writes do
				k[r] = true
			end
		end
		kill[b] = k
		liveIn[b] = g
		for _, sp in b.insns[#b.insns].succ do
			local sb = blockAt[sp]
			if sb then
				local pl = preds[sb]
				if not pl then
					pl = {}
					preds[sb] = pl
				end
				table.insert(pl, b)
			end
		end
		if #d > 0 then
			delta[b] = d
			table.insert(pending, b)
		end
	end
	while #pending > 0 do
		local b = table.remove(pending)
		local d = delta[b]
		delta[b] = nil
		for _, pb in preds[b] or NO_REGS do
			local li, k = liveIn[pb], kill[pb]
			local pd = delta[pb]
			for _, r in d do
				if not li[r] and not k[r] then
					li[r] = true
					if not pd then
						pd = {}
						delta[pb] = pd
						table.insert(pending, pb)
					end
					table.insert(pd, r)
				end
			end
		end
	end
	return blockAt, liveIn, kill, preds
end

-- v16j perf: in a long block computeDefUse's chain jumps from one access of its register to the next instead of
-- stepping through every instruction (a value that stays live to the end of a long straight-line block -- e.g.
-- many locals that are never reassigned -- made the walk quadratic). Only regular blocks qualify: every
-- instruction but the last has the next one (at pc + size, same object in p.code) as its only successor, so
-- the step-by-step chain passes all of them in order, no liveness check or stamp applies inside the block
-- (walkDef only looks at block starts), and only instructions reading / writing the register act.
local function duLongIndex(blockAt, code)
	local longPos, longBlockOf, longEv = {}, {}, {}
	for _, b in blockAt do
		local ins = b.insns
		local n = #ins
		if n >= 16 then
			local regular = true
			for t = 1, n - 1 do
				local x, y = ins[t], ins[t + 1]
				local s = x.succ
				if #s ~= 1 or s[1] ~= y.pc or y.pc <= x.pc or code[y.pc] ~= y then
					regular = false
					break
				end
			end
			if regular then
				for t = 1, n do
					longPos[ins[t]] = t
					longBlockOf[ins[t]] = b
				end
			end
		end
	end
	-- register -> ascending indices of the block's instructions that read or write it (built on first use)
	local function accessesIn(b)
		local ev = longEv[b]
		if not ev then
			ev = {}
			for t, j in b.insns do
				for _, r in j.reads do
					local l = ev[r]
					if not l then
						l = {}
						ev[r] = l
					end
					if l[#l] ~= t then
						table.insert(l, t)
					end
				end
				for _, r in j.writes do
					local l = ev[r]
					if not l then
						l = {}
						ev[r] = l
					end
					if l[#l] ~= t then
						table.insert(l, t)
					end
				end
			end
			longEv[b] = ev
		end
		return ev
	end
	return longPos, longBlockOf, accessesIn
end

-- the lazy mode's guard (G1) - (G3), see computeDefUse
local function duAllowsLazy(blockAt, code, insns)
	for _, b in blockAt do
		local ins = b.insns
		local n = #ins
		for t = 1, n - 1 do
			local x, y = ins[t], ins[t + 1]
			local s = x.succ
			if #s ~= 1 or s[1] ~= y.pc or y.pc <= x.pc or code[y.pc] ~= y then
				return false
			end
		end
		for _, sp in ins[n].succ do
			local sb, o = blockAt[sp], code[sp]
			if (sb and o ~= sb.insns[1]) or (not sb and o and not o.dead) then
				return false
			end
		end
	end
	for _, x in insns do
		local w = x.writes
		for c = 1, #w do
			for d = c + 1, #w do
				if w[c] == w[d] then
					return false
				end
			end
		end
	end
	return true
end

-- computeDefUse's lazy-mode position index: live order (LIVE), block and position of each instruction (BLK / POS),
-- per-block read / write positions (posOf), the reads a definition sees in its own block (localUses) and the live
-- blocks of each register (liveBlocks)
local function duQueryIndex(insns, blockAt, liveIn)
	local LIVE, BLK, POS = {}, {}, {}
	for k, x in insns do
		LIVE[x] = k
	end
	for _, b in blockAt do
		for t, x in b.insns do
			BLK[x], POS[x] = b, t
		end
	end
	-- ascending positions in block b of the instructions reading (rd) / writing (wr) each register
	local rwPos = {}
	local function posOf(b)
		local m = rwPos[b]
		if not m then
			m = {}
			for t, x in b.insns do
				for _, r in x.reads do
					local e = m[r]
					if not e then
						e = { rd = {}, wr = {} }
						m[r] = e
					end
					local l = e.rd
					if l[#l] ~= t then
						l[#l + 1] = t
					end
				end
				for _, r in x.writes do
					local e = m[r]
					if not e then
						e = { rd = {}, wr = {} }
						m[r] = e
					end
					local l = e.wr
					if l[#l] ~= t then
						l[#l + 1] = t
					end
				end
			end
			rwPos[b] = m
		end
		return m
	end
	-- first index of ascending list a holding a value > t (#a + 1 if none)
	local function after(a, t)
		local lo, hi = 1, #a
		while lo <= hi do
			local mid = (lo + hi) // 2
			if a[mid] <= t then
				lo = mid + 1
			else
				hi = mid - 1
			end
		end
		return lo
	end
	-- the reads of r a definition at position t of block b sees before leaving b: rd[k1 .. k2] (positions after t up to
	-- and including the next instruction writing r); open = no later write in b (its value leaves through b's end)
	local function localUses(b, t, r)
		local e = posOf(b)[r]
		if not e then
			return nil, 1, 0, true
		end
		local rd, wr = e.rd, e.wr
		local nw = wr[after(wr, t)]
		local k2 = #rd
		if nw then
			k2 = after(rd, nw) - 1
		end
		return rd, after(rd, t), k2, nw == nil
	end
	-- registers -> live blocks (liveIn), built once
	local lbOf = nil
	local function liveBlocks()
		if not lbOf then
			lbOf = {}
			for _, b in blockAt do
				for r in liveIn[b] do
					local l = lbOf[r]
					if not l then
						l = {}
						lbOf[r] = l
					end
					l[#l + 1] = b
				end
			end
		end
		return lbOf
	end
	return LIVE, BLK, POS, posOf, after, localUses, liveBlocks
end

-- the lazy mode's run.span (see computeDefUse)
local function duInstallSpan(run, BLK, POS, blockAt, localUses, liveBlocks, summary, duPreds, duKill)
	-- per register: block -> min / max pc of the reads reachable from the block's start before a write of r (flood fill
	-- backwards from each prefix read, reads in ascending / descending pc order: the first mark is the min / max)
	local fMN, fMX = {}, {}
	local function flood(r)
		local MN = fMN[r]
		if MN then
			return MN, fMX[r]
		end
		MN = {}
		local MX = {}
		local pcs, blk = {}, {}
		for _, b in liveBlocks()[r] or NO_REGS do
			for _, j in summary(b, r).reads do
				pcs[#pcs + 1] = j.pc
				blk[j.pc] = b
			end
		end
		table.sort(pcs)
		local stack = {}
		local function fill(marks, k0, k1, step)
			for k = k0, k1, step do
				local v = pcs[k]
				local b = blk[v]
				if marks[b] == nil then
					marks[b] = v
					stack[1] = b
					local n = 1
					while n > 0 do
						local c = stack[n]
						stack[n] = nil
						n -= 1
						for _, pb in duPreds[c] or NO_REGS do
							if marks[pb] == nil and not duKill[pb][r] then
								marks[pb] = v
								n += 1
								stack[n] = pb
							end
						end
					end
				end
			end
		end
		fill(MN, 1, #pcs, 1)
		fill(MX, #pcs, 1, -1)
		fMN[r], fMX[r] = MN, MX
		return MN, MX
	end
	-- min / max pc of the uses of definition (i, r) (nil, nil without uses)
	run.span = function(i, r)
		local b, t = BLK[i], POS[i]
		local rd, k1, k2, open = localUses(b, t, r)
		local mn, mx = nil, nil
		if rd and k2 >= k1 then
			mn, mx = b.insns[rd[k1]].pc, b.insns[rd[k2]].pc
		end
		if open then
			local MN, MX = flood(r)
			for _, sp in b.insns[#b.insns].succ do
				local c = blockAt[sp]
				local v = c and MN[c]
				if v then
					if mn == nil or v < mn then
						mn = v
					end
					local w = MX[c]
					if mx == nil or w > mx then
						mx = w
					end
				end
			end
		end
		return mn, mx
	end
end

-- the lazy mode's run.webs, run.readWeb and run.paramLive (see computeDefUse)
local function duInstallWebs(run, BLK, POS, blockAt, liveIn, liveBlocks, posOf, after, b0, np, duPreds, duKill)
	-- variable webs: every live block s whose start some definition reaches (reached) gets a node X(s, r) (key
	-- -(r * 1048576 + s.start + 2), never a definition key) joined with what its predecessors pass on: a predecessor's
	-- last write of r, or the node of a predecessor that does not write r (if reached); the entry block's node also
	-- joins the parameter. All definitions reaching a live block's start reach one read together, and every read's
	-- definitions reach its block's start or are one write: the same partition as joining every useDefs list.
	local reachedOf = {}
	run.webs = function(parent, find)
		local succB = {}
		for r, blocks in liveBlocks() do
			local reached = {}
			local stack, n = {}, 0
			for _, s in blocks do
				local rch = s == b0 and r < np
				if not rch then
					for _, pb in duPreds[s] or NO_REGS do
						if duKill[pb][r] then
							rch = true
							break
						end
					end
				end
				if rch then
					reached[s] = true
					n += 1
					stack[n] = s
				end
			end
			while n > 0 do
				local s = stack[n]
				stack[n] = nil
				n -= 1
				if not duKill[s][r] then
					local sl = succB[s]
					if not sl then
						sl = {}
						for _, sp in s.insns[#s.insns].succ do
							local sb = blockAt[sp]
							if sb then
								sl[#sl + 1] = sb
							end
						end
						succB[s] = sl
					end
					for _, c in sl do
						if not reached[c] and liveIn[c][r] then
							reached[c] = true
							n += 1
							stack[n] = c
						end
					end
				end
			end
			reachedOf[r] = reached
			local base = r * 1048576
			for _, s in blocks do
				if reached[s] then
					local xs = -(base + s.start + 2)
					if s == b0 and r < np then
						local a, c = find(xs), find(base)
						if a ~= c then
							parent[a] = c
						end
					end
					for _, pb in duPreds[s] or NO_REGS do
						local k = nil
						if duKill[pb][r] then
							local pw = posOf(pb)[r].wr
							k = base + pb.insns[pw[#pw]].pc + 1
						elseif reached[pb] then
							k = -(base + pb.start + 2)
						end
						if k then
							local a, c = find(xs), find(k)
							if a ~= c then
								parent[a] = c
							end
						end
					end
				end
			end
		end
	end
	-- the web of read j of r's reaching definitions (nil if none reach it); after run.webs
	run.readWeb = function(j, r, find)
		local b, t = BLK[j], POS[j]
		local e = posOf(b)[r]
		local wr = e and e.wr
		if wr and #wr > 0 and wr[1] < t then
			return find(r * 1048576 + b.insns[wr[after(wr, t - 1) - 1]].pc + 1)
		end
		local reached = reachedOf[r]
		if reached and reached[b] then
			return find(-(r * 1048576 + b.start + 2))
		end
		return nil
	end
	-- the parameter r reaches some read (its -1 is in some useDefs list)
	run.paramLive = function(r)
		return r < np and b0 ~= nil and liveIn[b0][r] == true
	end
end

-- the lazy mode's defUses / useDefs metatables on every instruction (see computeDefUse)
local function duInstallLookups(insns, inList, single, defUsesOf, reachingDefs)
	-- the lazy tables: defUses[r] (r written) = defUsesOf without reverse appends; useDefs[r] (r read) = reachingDefs
	-- (nil when empty)
	local duOwner, udOwner, udNone = {}, {}, {}
	local DU_MT = {}
	DU_MT.__index = function(tb, r)
		-- Bind the query to this table's analysis, even if p.duLazy is replaced.
		if r == "single" then
			return single
		end
		local x = duOwner[tb]
		if x and inList(x.writes, r) then
			local uses = defUsesOf(x, r)
			tb[r] = uses
			return uses
		end
		return nil
	end
	local UD_MT = {}
	UD_MT.__index = function(tb, r)
		local j = udOwner[tb]
		if not (j and inList(j.reads, r)) then
			return nil
		end
		local none = udNone[tb]
		if none and none[r] then
			return nil
		end
		local lst = reachingDefs(j, r)
		if #lst == 0 then
			if not none then
				none = {}
				udNone[tb] = none
			end
			none[r] = true
			return nil
		end
		tb[r] = lst
		return lst
	end
	for _, x in insns do
		if x.defUses ~= NO_REGS then
			duOwner[x.defUses] = x
			setmetatable(x.defUses, DU_MT)
		end
		if x.useDefs ~= NO_REGS then
			udOwner[x.useDefs] = x
			setmetatable(x.useDefs, UD_MT)
		end
	end
end

-- computeDefUse's lazy mode: the query closures over the run's tables, published as p.duLazy
local function duFinishLazy(p, insns, blockAt, liveIn, duKill, duPreds, inList, summary, defUsesOf)
	local run = { insns = insns }
	local LIVE, BLK, POS, posOf, after, localUses, liveBlocks = duQueryIndex(insns, blockAt, liveIn)
	local b0 = blockAt[0]
	local np = p.numparams
	-- the definitions reaching read j of r (useDefs[r] of the eager mode): the last write of r before j in its block,
	-- else the last writes of the predecessor blocks reached backwards through blocks that do not write r, in insns
	-- order, then -1 if that search enters the entry block and r is a parameter
	local function reachingDefs(j, r)
		local b, t = BLK[j], POS[j]
		local e = posOf(b)[r]
		local wr = e and e.wr
		if wr and #wr > 0 and wr[1] < t then
			return { b.insns[wr[after(wr, t - 1) - 1]].pc }
		end
		local found, param = {}, false
		local seen = { [b] = true }
		local stack, n = { b }, 1
		while n > 0 do
			local c = stack[n]
			stack[n] = nil
			n -= 1
			if c == b0 and r < np then
				param = true
			end
			for _, pb in duPreds[c] or NO_REGS do
				if duKill[pb][r] then
					local pw = posOf(pb)[r].wr
					found[pb.insns[pw[#pw]]] = true
				elseif not seen[pb] then
					seen[pb] = true
					n += 1
					stack[n] = pb
				end
			end
		end
		local lst = {}
		for x in found do
			lst[#lst + 1] = x
		end
		table.sort(lst, function(a, c)
			return LIVE[a] < LIVE[c]
		end)
		for k, x in lst do
			lst[k] = x.pc
		end
		if param then
			lst[#lst + 1] = -1
		end
		return lst
	end
	-- Stop at the second use. Only zero- and one-use lists are complete enough to cache.
	local function single(i, r)
		if not inList(i.writes, r) then
			return nil
		end
		local b, t = BLK[i], POS[i]
		local rd, k1, k2, open = localUses(b, t, r)
		local n, u = 0, nil
		if rd and k2 >= k1 then
			n = k2 - k1 + 1
			u = b.insns[rd[k1]].pc
		end
		if n < 2 and open then
			local seen = {}
			local queue, qh = {}, 1
			for _, sp in b.insns[#b.insns].succ do
				queue[#queue + 1] = sp
			end
			while qh <= #queue and n < 2 do
				local c = blockAt[queue[qh]]
				qh += 1
				if c and not seen[c] then
					seen[c] = true
					if liveIn[c][r] then
						local sm = summary(c, r)
						local rs = sm.reads
						if #rs > 0 then
							n += #rs
							u = rs[1].pc
						end
						if not sm.writes then
							for _, sp in c.insns[#c.insns].succ do
								queue[#queue + 1] = sp
							end
						end
					end
				end
			end
		end
		if n >= 2 then
			return nil
		end
		i.defUses[r] = n == 1 and { u } or {}
		return n == 1 and u or nil
	end
	duInstallSpan(run, BLK, POS, blockAt, localUses, liveBlocks, summary, duPreds, duKill)
	duInstallWebs(run, BLK, POS, blockAt, liveIn, liveBlocks, posOf, after, b0, np, duPreds, duKill)
	duInstallLookups(insns, inList, single, defUsesOf, reachingDefs)
	p.duLazy = run
	p.insns = insns
end

-- reaching definitions / def-use chains at instruction granularity
local function computeDefUse(p, knownLeaders, lazyOk)
	local insns = {}
	local nIns = 0
	for i in eachInsn(p) do
		nIns += 1
		insns[nIns] = i
		local reads, writes = readsWrites(i)
		i.reads = reads
		i.writes = writes
		i.succ = successors(p, i)
		-- v16k perf: defUses[r] is only set for r in i.writes and useDefs[r] only for a register i reads (addUse and the
		-- parameter walk below act on readers only): without writes / reads the table stays empty -> shared NO_REGS
		i.defUses = #writes > 0 and {} or NO_REGS
		i.useDefs = #reads > 0 and {} or NO_REGS
	end
	-- The lazy mode's web keys pack (pc, r) and require pc + 2 < 1048576 for every instruction.
	local budget = (lazyOk and nIns >= 256 and insns[nIns].pc + 2 < 1048576) and 8 * nIns + 4096 or math.huge
	-- On a single fall-through path each read sees just the last write (or a parameter).
	-- Check the actual edges: collapsed regions can leave gaps between live instructions.
	if nIns > 0 and insns[1].pc == 0 and #insns[nIns].succ == 0 then
		local linear = true
		local reads = #insns[nIns].reads
		for n = 1, nIns - 1 do
			local i = insns[n]
			if #i.succ ~= 1 or i.succ[1] ~= insns[n + 1].pc then
				linear = false
				break
			end
			reads += #i.reads
		end
		-- Total operands bound the number of uses. Leave potentially lazy runs to the graph path.
		if linear and reads <= budget then
			local last = {}
			for _, i in insns do
				for _, r in i.reads do
					if not i.useDefs[r] then -- repeated operands count as one use per instruction
						local def = last[r]
						if def then
							i.useDefs[r] = { def.pc }
							table.insert(def.defUses[r], i.pc)
						elseif r >= 0 and r < p.numparams then
							i.useDefs[r] = { -1 }
						end
					end
				end
				for _, r in i.writes do
					last[r] = i
					i.defUses[r] = {}
				end
			end
			p.duLazy = nil
			p.insns = insns
			return
		end
	end
	-- Block-level version of the per-instruction search (finds exactly the same set of uses; callers only
	-- depend on the set, not the order). Blocks are straight-line runs, entered only at their first instruction.
	-- v16k perf_c1 (CB): duKill / duPreds are the liveness pass's kill sets and block predecessors (lazy mode)
	local blockAt, liveIn, duKill, duPreds = duBlockFacts(p, knownLeaders, insns)
	local code = p.code
	local longPos, longBlockOf, accessesIn = duLongIndex(blockAt, code)
	-- membership in an instruction's (tiny) read / write arrays
	local function inList(list, r)
		for k = 1, #list do
			if list[k] == r then
				return true
			end
		end
		return false
	end
	-- for register reg: instructions that read it before (and including) its first write, and whether it is written
	local function summary(b, reg)
		local sm = b.sum[reg]
		if sm then
			return sm
		end
		local reads, writes = {}, false
		local ins = b.insns
		if #ins >= 16 then
			-- v16k perf_c1: in a long block visit only the instructions that read or write reg (ascending positions,
			-- each once): the same reads in the same order and the same first write as the scan below
			local lst = accessesIn(b)[reg]
			if lst then
				for _, t in lst do
					local j = ins[t]
					if inList(j.reads, reg) then
						table.insert(reads, j)
					end
					if inList(j.writes, reg) then
						writes = true
						break
					end
				end
			end
		else
			for _, j in ins do
				if inList(j.reads, reg) then
					table.insert(reads, j)
				end
				if inList(j.writes, reg) then
					writes = true
					break
				end
			end
		end
		sm = { reads = reads, writes = writes }
		b.sum[reg] = sm
		return sm
	end
	local function walk(startPcs, reg, onUse, seen)
		local visited = {}
		local stack = table.clone(startPcs)
		while #stack > 0 do
			local pc = table.remove(stack)
			if not visited[pc] then
				visited[pc] = true
				local b = blockAt[pc]
				if b and not (seen and seen[pc]) then
					local sm = summary(b, reg)
					for _, j in sm.reads do
						onUse(j)
					end
					if not sm.writes then
						for _, sp in b.insns[#b.insns].succ do
							table.insert(stack, sp)
						end
					end
				end
			end
		end
	end
	-- Fast path, same result as walk(): follow the chain of single forward successors first. Most temporaries
	-- are used and overwritten inside one straight-line run, so the general graph walk is rarely needed.
	-- v16k perf_c1: addUse (append j.pc to uses, defPc to j.useDefs[r]) is inlined at its three call sites below
	-- stamps instead of per-definition tables: chainMark[pc] == defId means pc is on the current fast chain,
	-- visitMark[pc] == walkId means the current walk already visited pc
	local chainMark, visitMark = {}, {}
	local defId, walkId = 0, 0
	local stack = {}
	local function walkDef(startPcs, reg, defPc, uses, seenId, addUD)
		walkId += 1
		local wid = walkId
		local n = #startPcs
		for k = 1, n do
			stack[k] = startPcs[k]
		end
		while n > 0 do
			local pc = stack[n]
			stack[n] = nil
			n -= 1
			if visitMark[pc] ~= wid then
				visitMark[pc] = wid
				local b = blockAt[pc]
				if b and liveIn[b][reg] and not (seenId and chainMark[pc] == seenId) then
					local sm = summary(b, reg)
					for _, j in sm.reads do
						-- v16k perf_c1: addUse inlined
						uses[#uses + 1] = j.pc
						if addUD then -- v16k perf_c1 (CB): the reverse list only in the eager mode
							local ud = j.useDefs[reg]
							if not ud then
								ud = {}
								j.useDefs[reg] = ud
							end
							ud[#ud + 1] = defPc
						end
					end
					if not sm.writes then
						for _, sp in b.insns[#b.insns].succ do
							n += 1
							stack[n] = sp
						end
					end
				end
			end
		end
	end
	-- v16k perf_c1 (CB): the lazy mode needs (G1) every non-last instruction of a block has the next one as its only
	-- successor (at a higher pc, the same object in p.code), (G2) every successor pc of a block's last instruction
	-- starts a block (whose first instruction is p.code's object there) or holds no live instruction, (G3) no
	-- instruction writes a register twice. Then the chain steps exactly through the blocks' instruction sequences and
	-- block edges, so a definition's uses are the reads reachable from it without passing a write of the register
	-- (standard reaching definitions on the block graph; chainMark / visitMark / liveIn only dedup or prune), which
	-- the searches below compute. The eager loop (the old one) runs first and counts the uses it builds; past a budget
	-- of 8 per instruction + 4096 (functions of >= 256 instructions; one local updated conditionally N times has N^2/2
	-- uses) and with the guard holding, its partial lists are dropped and the lazy mode takes over.
	local lazy = false
	local nUses = 0
	for _, i in insns do
		local ipc = i.pc
		for _, r in i.writes do
			local uses = {}
			defId += 1
			local id = defId
			local chained = false
			local cur = i
			local rest = nil
			while true do
				-- v16j perf: through a long regular block in one jump (see longPos)
				local t = longPos[cur]
				if t then
					local b = longBlockOf[cur]
					local ins = b.insns
					local n = #ins
					if t < n then
						chained = true
						local lst = accessesIn(b)[r]
						local stop = false
						if lst then
							-- first access after position t
							local lo, hi = 1, #lst
							while lo <= hi do
								local mid = (lo + hi) // 2
								if lst[mid] <= t then
									lo = mid + 1
								else
									hi = mid - 1
								end
							end
							for e = lo, #lst do
								local j = ins[lst[e]]
								-- v16k perf_c1: inList / addUse inlined (as in the step below)
								local jr = j.reads
								for k = 1, #jr do
									if jr[k] == r then
										uses[#uses + 1] = j.pc
										local ud = j.useDefs[r]
										if not ud then
											ud = {}
											j.useDefs[r] = ud
										end
										ud[#ud + 1] = ipc
										break
									end
								end
								local jw = j.writes
								for k = 1, #jw do
									if jw[k] == r then
										stop = true
										break
									end
								end
								if stop then
									break
								end
							end
						end
						if stop then
							break
						end
						cur = ins[n]
					end
				end
				local succ = cur.succ
				if #succ ~= 1 then
					rest = succ
					break
				end
				local npc = succ[1]
				local j = code[npc]
				if npc <= cur.pc or not j or j.dead or chainMark[npc] == id then
					rest = succ
					break
				end
				local nb = blockAt[npc]
				if nb and not liveIn[nb][r] then
					-- dead from here on: no read of this value can follow
					rest = nil
					break
				end
				chained = true
				chainMark[npc] = id
				-- v16k perf_c1: inList / addUse inlined (same tests, same appends in the same order)
				local jr = j.reads
				for k = 1, #jr do
					if jr[k] == r then
						uses[#uses + 1] = j.pc
						local ud = j.useDefs[r]
						if not ud then
							ud = {}
							j.useDefs[r] = ud
						end
						ud[#ud + 1] = ipc
						break
					end
				end
				local jw, written = j.writes, false
				for k = 1, #jw do
					if jw[k] == r then
						written = true
						break
					end
				end
				if written then
					break
				end
				cur = j
			end
			if rest and #rest > 0 then
				walkDef(rest, r, ipc, uses, chained and id or nil, true)
			end
			i.defUses[r] = uses
			nUses += #uses -- v16k perf_c1 (CB): the use budget (see above)
		end
		if nUses > budget then
			if duAllowsLazy(blockAt, code, insns) then
				lazy = true
				break
			end
			budget = math.huge
		end
	end
	if not lazy then
		for r = 0, p.numparams - 1 do
			walk({ 0 }, r, function(j)
				j.useDefs[r] = j.useDefs[r] or {}
				table.insert(j.useDefs[r], -1)
			end)
		end
		p.duLazy = nil
		p.insns = insns
		return
	end
	-- v16k perf_c1 (CB): nothing has read the eager lists built so far: drop them (fresh tables as in the first loop)
	for _, x in insns do
		x.defUses = #x.writes > 0 and {} or NO_REGS
		x.useDefs = #x.reads > 0 and {} or NO_REGS
	end
	-- v16k perf_c1 (CB): LAZY mode. The searches read this snapshot of p.code and the run's own tables (blocks,
	-- liveIn, kill, preds, instruction fields set above, which nothing changes later in the pass)
	code = table.clone(code)
	-- v16k perf_c1 (CB): the lazy mode's search for one definition: a copy of the eager loop's body below without its
	-- reverse appends (the lazy mode builds useDefs by its own search); same uses in the same order. r17e: created only here, in the lazy mode (the eager mode never calls it; a closure
	-- per computeDefUse call cost it)
	local function defUsesOf(i, r)
		local ipc = i.pc
		do
			local uses = {}
			defId += 1
			local id = defId
			local chained = false
			local cur = i
			local rest = nil
			while true do
				-- v16j perf: through a long regular block in one jump (see longPos)
				local t = longPos[cur]
				if t then
					local b = longBlockOf[cur]
					local ins = b.insns
					local n = #ins
					if t < n then
						chained = true
						local lst = accessesIn(b)[r]
						local stop = false
						if lst then
							-- first access after position t
							local lo, hi = 1, #lst
							while lo <= hi do
								local mid = (lo + hi) // 2
								if lst[mid] <= t then
									lo = mid + 1
								else
									hi = mid - 1
								end
							end
							for e = lo, #lst do
								local j = ins[lst[e]]
								-- v16k perf_c1: inList / addUse inlined (as in the step below)
								local jr = j.reads
								for k = 1, #jr do
									if jr[k] == r then
										uses[#uses + 1] = j.pc
										break
									end
								end
								local jw = j.writes
								for k = 1, #jw do
									if jw[k] == r then
										stop = true
										break
									end
								end
								if stop then
									break
								end
							end
						end
						if stop then
							break
						end
						cur = ins[n]
					end
				end
				local succ = cur.succ
				if #succ ~= 1 then
					rest = succ
					break
				end
				local npc = succ[1]
				local j = code[npc]
				if npc <= cur.pc or not j or j.dead or chainMark[npc] == id then
					rest = succ
					break
				end
				local nb = blockAt[npc]
				if nb and not liveIn[nb][r] then
					-- dead from here on: no read of this value can follow
					rest = nil
					break
				end
				chained = true
				chainMark[npc] = id
				-- v16k perf_c1: inList / addUse inlined (same tests, same appends in the same order)
				local jr = j.reads
				for k = 1, #jr do
					if jr[k] == r then
						uses[#uses + 1] = j.pc
						break
					end
				end
				local jw, written = j.writes, false
				for k = 1, #jw do
					if jw[k] == r then
						written = true
						break
					end
				end
				if written then
					break
				end
				cur = j
			end
			if rest and #rest > 0 then
				walkDef(rest, r, ipc, uses, chained and id or nil, false)
			end
			return uses
		end
	end
	duFinishLazy(p, insns, blockAt, liveIn, duKill, duPreds, inList, summary, defUsesOf)
end


--[[local simplify: hoisted]] -- forward declaration (defined with the region code)

do (function(...) ----------------------------------------------------------------------------------------------------
-- Expression nodes
----------------------------------------------------------------------------------------------------
local function K(value, kind)
	return { t = "k", v = value, kind = kind or type(value) }
end
local function Reg(r)
	return { t = "reg", r = r }
end
local function Bin(op, l, r)
	return { t = "bin", op = op, l = l, r = r }
end
local function Un(op, e)
	return { t = "un", op = op, e = e }
end
local function Index(obj, key)
	return { t = "index", obj = obj, key = key }
end
local function IfE(c, a, b)
	return { t = "ife", c = c, a = a, b = b }
end

local function constExpr(p, idx)
	local k = p.k[idx]
	if not k or k.type == "nil" then
		return K(nil, "nil")
	elseif k.type == "boolean" then
		return K(k.value, "boolean")
	elseif k.type == "number" then
		return K(k.value, "number")
	elseif k.type == "string" then
		return K(k.value, "string")
	elseif k.type == "vector" then
		return { t = "k", kind = "vector", v = k.value }
	elseif k.type == "integer" then
		local mag = k.hi * 2 ^ 32 + k.lo
		return { t = "k", kind = "integer", v = k.negative and -mag or mag, exact = mag <= 2 ^ 53 }
	elseif k.type == "import" then
		local path = importPath(p, k.id)
		local e = { t = "global", name = path[1], import = true }
		for n = 2, #path do
			e = Index(e, K(path[n], "string"))
			e.import = true
		end
		return e
	end
	return K(nil, "nil")
end

-- registers of the function being lifted that closures capture by reference: reading them is reading
-- mutable state (any call may change them)
REF_CAPTURED = nil
-- v16k fix_k (AK): the registers of REF_CAPTURED whose shared cell a closure can WRITE (see closureWrittenSet): only
-- these can change while a call (or code run by a metamethod) runs
CLOSURE_WRITTEN = nil
-- v16k fix_k (AK): the block liftBlock is lifting (pending values never outlive it)
CUR_BLOCK = nil
-- v16i: the chunk can replace or modify its environment (it mentions getfenv / setfenv): then even imported
-- globals (GETIMPORT) are looked up through the environment's __index at run time, i.e. may run code (regress R057)
ENV_DYNAMIC = false
-- v16k fix-r4a Z: since fix-f CL-g (option B), an imported standard name or library member is summarized like any
-- other global / field read (its read can run a getter the program's own code installed); the former purity table
-- of Z changed no result any more and was removed (fix_r4a_cdeh cleanup, output-identical)

-- side = may call code, mem = reads mutable state, regs = registers read
-- v16k opt: `known` (optional) maps expression nodes to their exact summary (inlined pending values, see
-- Lifter:get); a known node is merged instead of walked again
local function summarize(e, s, known)
	s = s or { side = false, mem = false, regs = {} }
	if known then
		local c = known[e]
		if c then
			if c.side then
				s.side = true
			end
			if c.mem then
				s.mem = true
			end
			local regs = s.regs
			for r in c.regs do
				regs[r] = true
			end
			return s
		end
	end
	local t = e.t
	if t == "reg" or t == "regref" then
		s.regs[e.r] = true
		if REF_CAPTURED and REF_CAPTURED[e.r] then
			s.mem = true
		end
	elseif t == "call" or t == "rawcall" then
		s.side = true
		s.mem = true
		if e.fn then
			summarize(e.fn, s, known)
		end
		if e.obj then
			summarize(e.obj, s, known)
		end
		for _, a in e.args do
			summarize(a, s, known)
		end
	elseif t == "global" or t == "upval" then
		s.mem = true
		-- v16i: a global read can run the environment's __index (code) -- ordered like a call (regress R057); v16k
		-- fix-f CL-g: an imported standard name too -- the program's own code can remove it and give the environment an
		-- __index getter, which GETIMPORT runs outside a safe environment (regress CL01-CL05, CLG02-CLG04; R4A_O1)
		if t == "global" then
			s.side = true
		end
	elseif t == "index" then
		-- v16i: a field read can run __index or raise an error: ordered like a call (regress R057); v16k fix-f CL-g: a
		-- standard library member's imported read too (`math.ceil = nil; setmetatable(math, ...)`; CLG01, CLG04, R4A_Z6)
		s.mem = true
		s.side = true
		summarize(e.obj, s, known)
		summarize(e.key, s, known)
	elseif t == "bin" then
		summarize(e.l, s, known)
		summarize(e.r, s, known)
		-- v16i: arithmetic, concatenation and comparisons can run metamethods or raise errors, so they keep their
		-- order relative to other effects (only `and` / `or` and constant operands are pure; regress R057)
		-- (`==` / `~=` with a constant operand never runs __eq and never fails)
		local op, l, r = e.op, e.l, e.r
		local pure = op == "and" or op == "or" or ((op == "==" or op == "~=") and (l.t == "k" or r.t == "k"))
		if not pure and l.t == "k" and r.t == "k" then
			-- v16k fix-r4a V: constant operands run no metamethod, but the operation still raises for kinds it does
			-- not accept (`nil + 1`, `1 < "a"`, `nil .. "x"`; Luau folds only the valid ones): pure only when it
			-- cannot fail (regress R4A_M1)
			local lk, rk = l.kind, r.kind
			if op == ".." then
				pure = (lk == "string" or lk == "number") and (rk == "string" or rk == "number")
			elseif op == "<" or op == "<=" or op == ">" or op == ">=" then
				pure = (lk == "number" and rk == "number") or (lk == "string" and rk == "string")
			else
				pure = lk == "number" and rk == "number"
			end
		end
		if not pure then
			s.side = true
			s.mem = true
		end
	elseif t == "un" then
		summarize(e.e, s, known)
		-- v16i: `-x` / `#x` can run __unm / __len or fail (regress R057)
		-- v16k fix-r4a V: with a constant only `-number` and `#string` cannot fail (`-nil`, `#5` raise; R4A_M1)
		local x = e.e
		if e.op ~= "not" and not (x.t == "k" and ((e.op == "-" and x.kind == "number") or (e.op == "#" and x.kind == "string"))) then
			s.side = true
			s.mem = true
		end
	elseif t == "ife" then
		summarize(e.c, s, known)
		summarize(e.a, s, known)
		summarize(e.b, s, known)
	elseif t == "table" then
		for _, it in e.items do
			if it.k then
				summarize(it.k, s, known)
			end
			summarize(it.v, s, known)
		end
	elseif t == "closure" then
		for _, c in e.caps do
			if c.kind == "reg" then
				s.regs[c.r] = true
			end
		end
	elseif t == "method" then
		s.mem = true
		summarize(e.obj, s, known)
	elseif t == "iife" then
		s.side = true
		s.mem = true
		for _, st in e.stmts do
			if st.call then
				summarize(st.call, s, known)
			end
			for _, tg in st.targets or {} do
				if tg.t == "index" then
					summarize(tg.obj, s, known)
					summarize(tg.key, s, known)
				end
			end
			for _, v in st.values or {} do
				summarize(v, s, known)
			end
		end
		summarize(e.value, s, known)
	end
	return s
end

local function isSimple(e)
	return e.t == "k" or e.t == "reg" or e.t == "regref"
end

-- tag nested inlined expressions as belonging to an outer inlined definition
local function markOuter(e, seq)
	if type(e) ~= "table" or e.t == "closure" then
		return
	end
	if e.seq then
		e.outer = seq
	end
	for k, v in e do
		if type(v) == "table" and k ~= "caps" then
			if v.t then
				markOuter(v, seq)
			else
				for _, x in v do
					if type(x) == "table" then
						if x.t then
							markOuter(x, seq)
						else
							if x.k then
								markOuter(x.k, seq)
							end
							if x.v then
								markOuter(x.v, seq)
							end
						end
					end
				end
			end
		end
	end
end

do (function(...) ----------------------------------------------------------------------------------------------------
-- Lifter: straight-line instructions -> statements, keeping single-use temporaries pending so they
-- can be folded into the expression that consumes them.
----------------------------------------------------------------------------------------------------
local Lifter do --[[v16k integ (kH): open H2]] Lifter = {}
Lifter.__index = Lifter

-- mode = "main" (inline decisions from def-use) or "region" (everything inline, no statements allowed)
function Lifter.new(chunk, p, mode)
	local self = setmetatable({}, Lifter)
	self.chunk = chunk
	self.p = p
	self.mode = mode
	self.pending = {}
	self.seq = 0
	self.stmts = {}
	self.openBatch = nil
	self.seqInfo = {}
	return self
end

function Lifter:fail(msg)
	if self.mode == "region" then
		error({ regionFail = msg })
	end
	self.failed = msg
end

-- (v16j: e = the value written to r, sum = its summary when the caller has it already)
function Lifter:canInline(i, r, e, sum)
	if self.mode == "region" then
		return true
	end
	-- v16j: without debug info, a value computed from the register's own old value (`x = x or 1`, `x += 1`,
	-- `s = tostring(s)`, `node = node.next`) updates a variable: a temporary's old value would still be pending and
	-- folded into it (so the value would not read the register itself). Keep it an assignment instead of folding
	-- it into its only read (style_names SN002, SN006, SN008). Not for calls / closures (a call's result replaces
	-- the function value in its register, a closure may capture the register it is stored in), nor for an and/or
	-- region that continues a value already computed into its register (`local n = a:F() or b:F()` whose first
	-- part had to be written out first)
	if e and not self.p.locvars and i.op ~= OP.CALL and i.op ~= OP.NEWCLOSURE and i.op ~= OP.DUPCLOSURE
		and not (i.pseudo and i.preAssigned) and (sum or summarize(e, nil, self.known)).regs[r] then
		return false
	end
	return self.inlinable(i, r)
end

function Lifter:pushStmt(s)
	table.insert(self.stmts, s)
end

function Lifter:materializeOlder(seq, sum)
	if sum and not sum.side and not sum.mem then
		return
	end
	local list = nil
	for r, pe in self.pending do
		local conflict = true
		if sum then
			conflict = (pe.sum.side and (sum.side or sum.mem)) or (pe.sum.mem and sum.side)
		end
		if pe.seq < seq and conflict then
			list = list or {}
			table.insert(list, r)
		end
	end
	if not list then
		return
	end
	if #list > 1 then
		table.sort(list, function(a, b)
			return self.pending[a].seq < self.pending[b].seq
		end)
	end
	for _, r in list do
		self:materialize(r)
	end
end

function Lifter:materialize(r)
	local pe = self.pending[r]
	if not pe then
		return
	end
	if self.mode == "region" then
		self:fail("materialize in region")
	end
	self.pending[r] = nil
	self:materializeOlder(pe.seq, pe.sum)
	-- v16j: a written-out value keeps its evaluation position (seq) like a consumed one (see get), so the
	-- whole-block order check in liftBlock sees it: materializeOlder only orders it after OLDER pending values, but
	-- values it consumed can be older than a pending value that is written out first (fuzz_r3b B8; regress_names2
	-- RN010-RN013)
	if self.mode == "main" and (pe.sum.side or pe.sum.mem) and pe.e.t ~= "table" and pe.e.t ~= "closure" then
		self.seqInfo[pe.seq] = { pc = pe.pc, r = pe.reg or r }
		pe.e.seq = pe.seq
		pe.e.seqSide = pe.sum.side
		pe.e.outer = pe.seq
	end
	if pe.group then
		for _, gr in pe.group.regs do
			self.pending[gr] = nil
		end
		self:pushStmt({ t = "assign", targets = table.clone(pe.group.targets), values = { pe.e }, pc = pe.pc })
		return
	end
	if pe.e.multret and (pe.e.t == "call" or pe.e.t == "vararg") then
		-- v16k fix-r4a: helpers go through the chunk's runtime table (`__rt.pack` = table.pack captured when the chunk
		-- starts), never a global lookup in this function's environment (regress R4A_C1, R4A_E1)
		self.p.rtHelpers = true
		local pack = { t = "call", fn = { t = "helper", name = "pack" }, args = { pe.e } }
		self.packed = self.packed or {}
		self.packed[r] = true
		self:pushStmt({ t = "assign", targets = { Reg(r) }, values = { pack }, pc = pe.pc, materialized = true })
		return
	end
	self:pushStmt({ t = "assign", targets = { Reg(r) }, values = { pe.e }, pc = pe.pc, materialized = true })
	if pe.ctorBuf then
		for _, st in pe.ctorBuf do
			self:pushStmt(st)
		end
		pe.ctorBuf = nil
	end
end

-- v16k fix_k (CR): Luau folds `x ^ k` with pow() when both operands are compile-time constants (literals, operators
-- over constants, a local never written after a declaration with such an initializer), runs POWK when only the
-- exponent is one (VM fast paths ^2 -> x*x, ^0.5 -> sqrt(x), ^3 -> x*x*x) and POW (pow()) when the exponent is not.
-- The printed operands keep the constness the bytecode shows: a POWK base was no constant (else O1/O2 would have
-- folded the power), nor was a POW exponent at O1/O2 (else POWK). Printing one as a constant -- a constant load
-- folded into the operand, a never-written `local w = -1/0` -- changes the operation: sqrt(-inf) = nan vs
-- pow(-inf, 0.5) = inf, -0 vs +0, the last ulp of ^3 (gen_r5c R5C_NEW10, ledger CR).
-- mayFold: could the printed form of e be a compile-time constant? (literals, variables -- a local the printed
-- program never writes is a constant local -- and operators over them; not calls, globals, field reads)
function Lifter.mayFold(e)
	local t = e.t
	if t == "k" or t == "reg" or t == "regref" or t == "upval" then
		return true
	elseif t == "un" then
		return Lifter.mayFold(e.e)
	elseif t == "bin" then
		return Lifter.mayFold(e.l) and Lifter.mayFold(e.r)
	elseif t == "ife" then
		return Lifter.mayFold(e.c) and Lifter.mayFold(e.a) and Lifter.mayFold(e.b)
	end
	return false
end

-- constTree: is e a constant expression (number literals and operators over them)?
function Lifter.constTree(e)
	local t = e.t
	if t == "k" then
		return e.kind == "number"
	elseif t == "un" then
		return Lifter.constTree(e.e)
	elseif t == "bin" then
		return Lifter.constTree(e.l) and Lifter.constTree(e.r)
	end
	return false
end

-- constReg: may register r, as read by instruction i, be printed as a compile-time constant? Its only reaching
-- definition is a number constant, a copy of such a register or arithmetic over such operands (several definitions
-- reaching one read are one printed variable written twice: never a constant). Returns true and the number when
-- the definition is a constant load
function Lifter:constReg(i, r)
	local defs = i and i.useDefs and i.useDefs[r]
	if not defs or #defs ~= 1 or defs[1] < 0 then
		return false
	end
	local p = self.p
	local d = defs[1]
	local di = p.code[d]
	if not di or di.pseudo or Lifter.cqCaptured(p, r, d, i) then
		return false
	end
	local op = di.op
	if op == OP.LOADN then
		return true, di.d
	elseif op == OP.LOADK or op == OP.LOADKX then
		local k = p.k[op == OP.LOADK and di.d or di.aux]
		if k and k.type == "number" then
			return true, k.value
		end
		return false
	end
	return self:constValue(i, r) ~= nil
end

-- bindNonConst: keep register r, as read by instruction i, a run-time value in the printed program: its pending
-- value is written out instead of being folded into i's expression, and its definitions print as `local v` +
-- `v = value` (a local written after its declaration is no constant; Printer:assign, joinMultiAssign)
function Lifter:bindNonConst(i, r)
	local p = self.p
	local nc = p.nonConstDefs
	if not nc then
		nc = {}
		p.nonConstDefs = nc
	end
	for _, d in i.useDefs[r] do
		nc[d] = true
	end
	-- v16k fix_k (CR v3): and every definition the chain reaches (Lifter:constReg's walk): the printer can collapse a
	-- copy or fold a chain into the statement of an earlier definition (rev_fix_k A25CR06)
	local function chain(j, reg, depth)
		local defs = j and j.useDefs and j.useDefs[reg]
		if depth > 200 or not defs then
			return
		end
		for _, d in defs do
			local di = d >= 0 and p.code[d]
			if di and not di.pseudo and not nc[d] then
				nc[d] = true
				local op = di.op
				if op == OP.MOVE or op == OP.MINUS or (op >= OP.ADDK and op <= OP.POWK) or op == OP.IDIVK then
					chain(di, di.b, depth + 1)
				elseif (op >= OP.ADD and op <= OP.POW) or op == OP.IDIV then
					chain(di, di.b, depth + 1)
					chain(di, di.c, depth + 1)
				elseif op == OP.SUBRK or op == OP.DIVRK then
					chain(di, di.c, depth + 1)
				end
			elseif di and not di.pseudo then
				-- already marked (its chain was walked when it was marked)
			end
		end
	end
	for _, d in i.useDefs[r] do
		local di = d >= 0 and p.code[d]
		if di and not di.pseudo then
			local op = di.op
			if op == OP.MOVE or op == OP.MINUS or (op >= OP.ADDK and op <= OP.POWK) or op == OP.IDIVK then
				chain(di, di.b, 1)
			elseif (op >= OP.ADD and op <= OP.POW) or op == OP.IDIV then
				chain(di, di.b, 1)
				chain(di, di.c, 1)
			elseif op == OP.SUBRK or op == OP.DIVRK then
				chain(di, di.c, 1)
			end
		end
	end
	if self.pending[r] then
		self:materialize(r)
	end
end

-- o1Evidence: the chunk was compiled at O1 or O2. O0 emits no K-variant arithmetic, GETIMPORT, FASTCALL*,
-- GETTABLEN / SETTABLEN or DUPCLOSURE; at O0 every `x ^ k` is LOADK + POW (its literal exponent is printed as is)
function Lifter:o1Evidence()
	local chunk = self.chunk
	local ev = chunk.crO1Evidence
	if ev == nil then
		ev = false
		for id = 0, #chunk.protos do
			for _, j in chunk.protos[id].origCode or {} do
				local op = j.op
				if (op >= OP.ADDK and op <= OP.POWK) or op == OP.IDIVK or op == OP.SUBRK or op == OP.DIVRK
					or op == OP.GETIMPORT or op == OP.FASTCALL or op == OP.FASTCALL1 or op == OP.FASTCALL2
					or op == OP.FASTCALL2K or op == OP.FASTCALL3 or op == OP.GETTABLEN or op == OP.SETTABLEN
					or op == OP.DUPCLOSURE then
					ev = true
					break
				end
			end
			if ev then
				break
			end
		end
		chunk.crO1Evidence = ev
	end
	return ev
end

-- v16k fix_k (CS): a call the recompiler may compile as a builtin FASTCALL (a math / bit32 / string / table / vector /
-- buffer function or a builtin global, read through an import): FASTCALL reads arguments that are locals straight
-- from their registers when it runs, after the other arguments (evalOrder)
-- v16k fix_k (CS v4): exactly Luau's FASTCALL1/2/2K/3 forms (1-3 arguments; 4+ -> generic FASTCALL, arguments
-- copied in order); string / table: only these builtins; math: all but FASTCALL_NOT; select only as select(_, ...)
Lifter.FASTCALL_GLOBALS = { assert = true, type = true, typeof = true, rawset = true, rawget = true, rawequal = true,
	rawlen = true, getmetatable = true, setmetatable = true, tonumber = true, tostring = true, unpack = true }
Lifter.FASTCALL_LIBS = { math = true, bit32 = true, vector = true, buffer = true,
	string = { byte = true, char = true, len = true, sub = true }, table = { insert = true, unpack = true } }
Lifter.FASTCALL_NOT = { random = true, randomseed = true, noise = true }
function Lifter.fastcallLike(e)
	local n = #e.args
	if e.method or ENV_DYNAMIC or n < 1 or n > 3 then
		return false
	end
	local f = e.fn
	if not f or not f.import then
		return false
	end
	if f.t == "global" then
		return Lifter.FASTCALL_GLOBALS[f.name] == true
	end
	if f.t ~= "index" or f.obj.t ~= "global" or not f.key or f.key.t ~= "k" then
		return false
	end
	local lib = Lifter.FASTCALL_LIBS[f.obj.name]
	if lib == true then
		return not (f.obj.name == "math" and Lifter.FASTCALL_NOT[f.key.v])
	end
	return lib ~= nil and lib[f.key.v] == true
end

-- read register r. `conditional` = only evaluated on some paths (rhs of and/or)
function Lifter:get(r, conditional)
	local pe = self.pending[r]
	if pe then
		if pe.group then
			self.pending[r] = nil
			if pe.groupHead then
				return pe.e
			end
			return { t = "groupcont" }
		end
		if conditional and (pe.sum.side or pe.sum.mem) then
			self:materialize(r)
			return Reg(r)
		end
		self.pending[r] = nil
		-- v16k opt: the consumed value keeps its exact summary, so the expression that absorbs it is not walked again
		if pe.exact then
			local known = self.known
			if not known then
				known = {}
				self.known = known
			end
			known[pe.e] = pe.sum
		end
		if self.mode == "main" then
			self.seqInfo[pe.seq] = { pc = pe.pc, r = pe.reg or r }
			-- v16k read2: an order retry may need to write out the whole completed constructor,
			-- not a call item whose reused register would cut its DUPTABLE template (N).
			if pe.e.t == "table" and not pe.plainRecord and pe.ctorEnd and self.curPc and self.curPc > pe.ctorEnd then
				markOuter(pe.e, pe.seq)
			end
			-- table constructors / closures are created before their items run; that order is not observable
			if (pe.sum.side or pe.sum.mem) and pe.e.t ~= "table" and pe.e.t ~= "closure" then
				pe.e.seq = pe.seq
				pe.e.seqSide = pe.sum.side
				pe.e.outer = pe.seq
			elseif pe.e.t == "k" then
				-- v16k fix_close (DA): where a loaded constant was evaluated (not `seq`: it orders nothing), only for the
				-- orientation of a comparison (Lifter:cond; each load makes its own node; not a Lifter field, which
				-- would disable the resume points of buildBlocks, see RESUME_STATE)
				pe.e.kseq = pe.seq
			end
		end
		-- opt4: nesting depth carried by consumed values (cheap upper bound for the v13c depth limit)
		local pd = pe.depth or 1
		if pd > (self.consumedDepth or 0) then
			self.consumedDepth = pd
		end
		self.consumed = self.consumed or {}
		table.insert(self.consumed, pe.seq)
		self.consumedInfo = self.consumedInfo or {}
		self.consumedInfo[pe.seq] = { r = r, e = pe.e, sum = pe.sum, pc = pe.pc }
		return pe.e
	end
	if self.mode == "region" then
		return self.regionRead(r, conditional) -- v16k fix_k (BM): the region checks conditional reads of its target
	end
	if self.packed and self.packed[r] then
		self.packed[r] = nil
		self.p.rtHelpers = true -- v16k fix-r4a: `__rt.unpack` (see materialize)
		return { t = "call", fn = { t = "helper", name = "unpack" },
			args = { Reg(r), K(1, "number"), Index(Reg(r), K("n", "string")) }, multret = true }
	end
	return Reg(r)
end

-- replace one expression object (by identity) inside a statement/expression tree
local function replaceObj(e, obj, with)
	if type(e) ~= "table" then
		return e
	end
	for k, v in e do
		if v == obj then
			e[k] = with
		elseif type(v) == "table" then
			replaceObj(v, obj, with)
		end
	end
	return e
end

local function hasVararg(x, seen)
	if type(x) ~= "table" then
		return false
	end
	if x.t == "vararg" then
		return true
	end
	if x.t == "closure" then
		return false
	end
	seen = seen or {}
	if seen[x] then
		return false
	end
	seen[x] = true
	for _, v in x do
		if type(v) == "table" and hasVararg(v, seen) then
			return true
		end
	end
	return false
end
Lifter.hasVararg = hasVararg -- v16k integ (#56 CX x kH): for code outside kH block H2 (CX's iife branch in Printer:expr, block H7)
-- a statement produced while a table constructor is still being filled (inlined call inside the constructor)
-- can stay inside the constructor (see fix_ctor_inline_stmt.py) when nothing can be reordered
function Lifter:tryCtorBuffer(s, must, cinfo)
	if self.mode ~= "main" or #must ~= 1 then
		return false
	end
	local pe = self.pending[must[1]]
	if not (pe and pe.e.t == "table" and pe.ctorEnd and self.curPc and self.curPc < pe.ctorEnd) then
		return false
	end
	if s.t == "assign" then
		for _, tg in s.targets do
			if tg.t == "reg" then
				-- O2 still loads unused inlined arguments. A dead upvalue read
				-- has no effects, but a global lookup can run a getter or fail.
				local p = self.p
				local i = p.code[self.curPc]
				if not (i and not i.pseudo and (i.op == OP.GETUPVAL or i.op == OP.GETIMPORT) and i.a == tg.r
					and not REF_CAPTURED[tg.r] and i.defUses and i.defUses[tg.r] and #i.defUses[tg.r] == 0) then
					return false
				end
				if i.op == OP.GETUPVAL then
					return true -- Drop the dead upvalue read instead of buffering it.
				end
				local value = p.code[i.pc + i.size]
				local store = value and p.code[value.pc + value.size]
				if pe.ctorBuf or not (store and not store.dead and not value.dead and not value.pseudo
					and p.blockOf[value.pc] == p.blockOf[i.pc] and p.blockOf[store.pc] == p.blockOf[i.pc]
					and store.ctor and store.b == must[1] and store.a == value.a
					and (store.op == OP.SETTABLEN or store.op == OP.SETTABLEKS)
					and (value.op == OP.LOADN or value.op == OP.LOADK or value.op == OP.LOADKX
						or value.op == OP.LOADNIL or (value.op == OP.LOADB and value.c == 0))) then
					return false
				end
				s.ctorRead = true
			end
		end
	elseif s.t ~= "callstmt" then
		return false
	end
	for seq, info in cinfo do
		if seq < pe.seq and (info.sum.side or info.sum.mem) then
			return false
		end
	end
	if hasVararg(s) then
		return false
	end
	pe.ctorBuf = pe.ctorBuf or {}
	table.insert(pe.ctorBuf, s)
	if s.call then
		summarize(s.call, pe.sum, self.known)
	end
	for _, tg in s.targets or {} do
		if tg.t == "index" then
			summarize(tg.obj, pe.sum, self.known)
			summarize(tg.key, pe.sum, self.known)
		end
	end
	for _, v in s.values or {} do
		summarize(v, pe.sum, self.known)
	end
	pe.sum.side = true
	pe.sum.mem = true
	return true
end
-- emit a statement, materializing pendings it could interfere with
function Lifter:emit(s, effects)
	if self.mode == "region" then
		self:fail("statement in value region")
		return
	end
	self.consumed = nil
	if next(self.pending) == nil then
		-- nothing pending: nothing can conflict (same result as the scan below with an empty `must`)
		self.consumedInfo = nil
		table.insert(self.stmts, s)
		return
	end
	effects = effects or { side = true, writes = {} }

	local cinfo = self.consumedInfo or {}
	self.consumedInfo = nil

	local must = {}
	for r, pe in self.pending do
		local readsWritten = false
		for w in effects.writes do
			if pe.sum.regs[w] then
				readsWritten = true
			end
		end
		-- reads of tables/globals can run metamethods, so they keep their order relative to each other too
		local conflict = (effects.side and (pe.sum.side or pe.sum.mem)) or (effects.mem and (pe.sum.mem or pe.sum.side))
		if readsWritten or conflict then
			table.insert(must, r)
		end
	end
	if #must == 0 then
		table.insert(self.stmts, s)
		return
	end
	if self:tryCtorBuffer(s, must, cinfo) then
		return
	end
	-- Values that must be evaluated before this statement are written out in original order. Values this
	-- statement already consumed that come earlier in that order (and touch memory/calls) are hoisted too,
	-- so nothing is reordered: e.g. `t[i], t[j] = t[j], t[i]` keeps both reads before both writes.
	local maxMust = -1
	for _, r in must do
		maxMust = math.max(maxMust, self.pending[r].seq)
	end
	local items = {}
	for _, r in must do
		table.insert(items, { seq = self.pending[r].seq, r = r })
	end
	for seq, info in cinfo do
		if seq < maxMust and (info.sum.side or info.sum.mem) then
			table.insert(items, { seq = seq, consumed = info })
		end
	end
	table.sort(items, function(a, b)
		return a.seq < b.seq
	end)
	for _, it in items do
		if it.consumed then
			local tmp = Reg(it.consumed.r)
			-- v16j: the hoisted value's own definition pc (as for materialized values), not the statement's: names
			-- (initDebugName) and variable webs are looked up for the definition (`t[i], t[j] = t[j], t[i]` keeps
			-- both reads as temporaries since R057; with the statement's pc the next local of the register, `a` of
			-- `local a, b = 1, 2`, could not start a new variable and was printed as `v1 = 1`; style_names SN031)
			self:pushStmt({ t = "assign", targets = { tmp }, values = { it.consumed.e }, materialized = true,
				pc = it.consumed.pc or s.pc })
			replaceObj(s, it.consumed.e, tmp)
		elseif self.pending[it.r] then
			self:materialize(it.r)
		end
	end
	table.insert(self.stmts, s)
end

-- register r is about to get a new value: pending expressions that still read the old value of r must be
-- evaluated first (Luau reuses registers after their last use)
-- v16j: `keep` = the pending value that is being moved into r (MOVE): it becomes r's pending value and is still
-- evaluated before anything writes r, so its own read of r's old value is no conflict (`x = x or 1` at -O0
-- computes into a temporary and moves it into x; writing the temporary out printed `local v1 = x or 1` /
-- `local v2 = v1`; style_names SN001-SN008)
function Lifter:clobber(r, keep)
	if self.mode ~= "main" then
		-- v16j: overwritten region temporaries must not discard calls, metamethods, or a constructor
		-- whose keys can raise errors. Refuse the region and lift statements instead (regress CTOR_V01/V05).
		local pe = self.pending[r]
		if pe and (pe.sum.side or pe.e.t == "method" or pe.e.t == "table") then
			self:fail("discarded effect in region")
		end
		return
	end
	local list = nil
	for pr, pe in self.pending do
		if pr ~= r and pe ~= keep and pe.sum.regs and pe.sum.regs[r] then
			list = list or {}
			table.insert(list, pr)
		end
	end
	if not list then
		return
	end
	if #list > 1 then
		table.sort(list, function(a, b)
			return self.pending[a].seq < self.pending[b].seq
		end)
	end
	for _, pr in list do
		if self.pending[pr] then
			self:materialize(pr)
		end
	end
end

-- define register r (written by instruction i) with expression e
-- v13c: expression nesting depth (memoized in a weak side table). Luau's compiler needs about one register per
-- nesting level of an expression, so inlining a value chain (e.g. an accumulator updated 160 times) into one
-- expression can exceed the 255-register limit. Values deeper than MAX_INLINE_DEPTH are stored instead (that is
-- the original evaluation point, so behaviour is unchanged).
local MAX_INLINE_DEPTH = 40

-- A left-associated sum starts in R[n-1]. Each ADD consumes the previous result
-- and one fresh upvalue read, descending to R0. Printing the same tree needs
-- exactly the original n+1 registers, without moving reads across __add calls.
local function isUpvalueSum(p, insns)
	local n = p.maxstack - 1
	if n <= MAX_INLINE_DEPTH or n > 200 or p.numparams ~= 0 or p.isvararg or p.nups > 200
		or #insns ~= 2 * n or p.sizecode ~= #insns then
		return false
	end
	local ret = insns[#insns]
	if ret.pseudo or ret.op ~= OP.RETURN or ret.a ~= 0 or ret.b ~= 2 or ret.c ~= 0 then
		return false
	end
	local function read(i, r)
		return not i.pseudo and i.op == OP.GETUPVAL and i.a == r and i.b >= 0 and i.b < p.nups and i.c == 0
	end
	if not read(insns[1], n - 1) then
		return false
	end
	for k = 2, #insns - 2, 2 do
		local a = n - 1 - k // 2
		local add = insns[k + 1]
		if not read(insns[k], a + 2) or add.pseudo or add.op ~= OP.ADD
			or add.a ~= a or add.b ~= a + 1 or add.c ~= a + 2 then
			return false
		end
	end
	return true
end

function Lifter:checkInlineStack(insns)
	local p = self.p
	if p.maxstack <= MAX_INLINE_DEPTH or p.maxstack > 240 or (p.locvars and #p.locvars > 0) then
		return
	end
	if insns[1].op == OP.GETUPVAL then
		if not self.chunk.csDispatchAll and isUpvalueSum(p, insns) then
			self.inlineStack = "sum"
		end
		return
	end
	-- A returned chain of open calls can use its original register window: the loads push
	-- operands, then each call consumes the top of the stack and feeds the next call or
	-- RETURN directly. Splitting it at depth 40 would also spill every pending global
	-- lookup, since each may run an environment getter and must precede the first call.
	local top, open = p.numparams, false
	for _, i in insns do
		if i.pseudo then
			return
		elseif i.op == OP.PREPVARARGS and i.pc == 0 then
			continue
		elseif i.op == OP.RETURN then
			if open and i.b == 0 and i.a == p.numparams and top == i.a + 1 and i.mr == i.a then
				self.inlineStack = "calls"
			end
			return
		elseif i.op == OP.CALL then
			if i.c ~= 0 or i.a < p.numparams or i.a >= top
				or (open and (i.b ~= 0 or i.mr ~= top - 1 or i.a == i.mr))
				or (not open and i.a + i.b ~= top) then
				return
			end
			top, open = i.a + 1, true
		elseif not open and (i.op == OP.GETIMPORT or i.op == OP.GETGLOBAL) and i.a == top and top < p.maxstack then
			top += 1
		else
			return
		end
	end
end

local DEPTH = setmetatable({}, { __mode = "k" })
local function exprDepth(e)
	local d = DEPTH[e]
	if d then
		return d
	end
	d = 0
	for _, v in e do
		if type(v) == "table" then
			local c = exprDepth(v)
			if c > d then
				d = c
			end
		end
	end
	if e.t then
		d += 1
	end
	DEPTH[e] = d
	return d
end

function Lifter.overInlineDepth(e)
	return exprDepth(e) > MAX_INLINE_DEPTH
end

function Lifter:set(i, r, e)
	-- Until the first non-inlined value, the call stack contains no register reads.
	local inlineStack = self.inlineStack
	if inlineStack ~= "calls" then
		self:clobber(r)
	end
	if self.mode == "region" and self.regionSet and self.regionSet(r, e) then
		return
	end
	if self.packed then
		self.packed[r] = nil
	end
	-- opt4: depth bound from the inlined values this instruction consumed; the exact tree walk only runs when
	-- the bound is already high or the value comes from a collapsed region (arbitrary tree)
	local depth = (self.consumedDepth or 0) + 1
	if self.mode == "main" and not inlineStack and (depth > MAX_INLINE_DEPTH // 2 or i.pseudo) then
		depth = math.max(depth, exprDepth(e))
	end
	-- v16j: the value's summary is computed once (canInline reads it too, and it is also the strict-order
	-- summary); v16k opt: summaries of the consumed inlined values are merged from `known`
	local known = self.known
	local sum = summarize(e, nil, known)
	-- v16i: strict-order lifting (fallback, see liftBlock) keeps every value that runs code or reads memory a statement
	if self:canInline(i, r, e, sum) and (self.mode ~= "main" or depth <= MAX_INLINE_DEPTH or inlineStack)
		and not (self.strictOrder and (sum.side or sum.mem)) then
		self.seq += 1
		local et = e.t
		-- exact: the summary stays valid while pending (constructors get items / buffered statements added)
		self.pending[r] = { e = e, seq = self.seq, sum = sum, pc = i.pc, reg = r,
			ctorEnd = et == "table" and i.ctorEnd or nil, depth = depth, exact = et ~= "table" and et ~= "iife" }
		return
	end
	if inlineStack then
		self.inlineStack = nil
	end
	if e.t == "table" and i.ctorEnd and self.mode == "main" then
		-- keep the table open until its constructor stores are folded in, then declare it
		self.seq += 1
		self.emitAtPcs = self.emitAtPcs or {}
		self.emitAtPcs[i.ctorEnd] = true
		self.pending[r] = { e = e, seq = self.seq, sum = sum, pc = i.pc, reg = r, emitAt = i.ctorEnd,
			ctorEnd = i.ctorEnd }
		return
	end
	if e.multret and (e.t == "call" or e.t == "vararg") and self.mode == "main" then
		-- a multi-value result that is stored before use: keep every value
		self.p.rtHelpers = true -- v16k fix-r4a: `__rt.pack` (see materialize)
		local pack = { t = "call", fn = { t = "helper", name = "pack" }, args = { e } }
		self:emit({ t = "assign", targets = { Reg(r) }, values = { pack }, pc = i.pc },
			{ side = sum.side, mem = sum.mem, writes = { [r] = true } })
		self.packed = self.packed or {}
		self.packed[r] = true
		return
	end
	-- v16i: a store into a register captured by reference is visible to closures: pending values that may run
	-- code must not move past it (regress R057)
	local shared = REF_CAPTURED and REF_CAPTURED[r] or false
	self:emit({ t = "assign", targets = { Reg(r) }, values = { e }, pc = i.pc },
		{ side = sum.side or shared, mem = sum.mem or shared, writes = { [r] = true } })
end

function Lifter:setMulti(i, regs, e)
	if self.mode == "region" then
		self:fail("multi-value in region")
	end
	-- inline only when every result feeds the same generic-for prep
	local usePc = nil
	local ok = true
	for _, r in regs do
		if not self:canInline(i, r) then
			ok = false
			break
		end
		local u = i.defUses[r][1]
		if usePc == nil then
			usePc = u
		elseif usePc ~= u then
			ok = false
		end
	end
	local user = ok and usePc and self.p.code[usePc]
	if user and (user.op == OP.FORGPREP or user.op == OP.FORGPREP_INEXT or user.op == OP.FORGPREP_NEXT) then
		for _, r in regs do
			self:clobber(r)
		end
		self.seq += 1
		local group = { regs = regs, targets = {} }
		for n, r in regs do
			group.targets[n] = Reg(r)
			self.pending[r] = { e = e, seq = self.seq, sum = summarize(e, nil, self.known), pc = i.pc, group = group, groupHead = n == 1 }
		end
		return
	end
	local targets, writes = {}, {}
	for n, r in regs do
		targets[n] = Reg(r)
		writes[r] = true
	end
	self:emit({ t = "assign", targets = targets, values = { e }, pc = i.pc }, { side = true, writes = writes })
end end --[[v16k integ (kH): close H2]]

local ARITH = {
	[OP.ADD] = "+", [OP.SUB] = "-", [OP.MUL] = "*", [OP.DIV] = "/", [OP.MOD] = "%", [OP.POW] = "^",
	[OP.IDIV] = "//", [OP.AND] = "and", [OP.OR] = "or",
}
local ARITHK = {
	[OP.ADDK] = "+", [OP.SUBK] = "-", [OP.MULK] = "*", [OP.DIVK] = "/", [OP.MODK] = "%", [OP.POWK] = "^",
	[OP.IDIVK] = "//", [OP.ANDK] = "and", [OP.ORK] = "or",
}

-- v16k fix_close (DA): the earliest evaluation position (seq / kseq of a loaded constant, recorded by Lifter:get on
-- consumed values) among the parts of a lifted value; nil when none was recorded
function Lifter.firstSeq(e, depth)
	if type(e) ~= "table" or depth > 64 then
		return nil
	end
	local best = e.seq or e.kseq
	local t = e.t
	local kids
	if t == "bin" then
		kids = { e.l or false, e.r or false }
	elseif t == "un" then
		kids = { e.e or false }
	elseif t == "call" or t == "rawcall" then
		kids = { e.obj or false, e.fn or false }
		if e.args then
			for _, x in e.args do
				table.insert(kids, x)
			end
		end
	elseif t == "index" then
		kids = { e.obj or false, e.key or false }
	elseif t == "ife" then
		kids = { e.c or false, e.a or false, e.b or false }
	elseif t == "method" then
		kids = { e.obj or false }
	elseif t == "table" then
		kids = {}
		if e.items then
			for _, it in e.items do
				table.insert(kids, it.k or false)
				table.insert(kids, it.v or false)
			end
		end
	elseif t == "iife" then
		kids = { e.value or false }
		if e.stmts then
			for _, st in e.stmts do
				if st.values then
					for _, x in st.values do
						table.insert(kids, x)
					end
				end
				if st.call then
					table.insert(kids, st.call)
				end
			end
		end
	end
	if kids then
		for _, x in kids do
			local s = x and Lifter.firstSeq(x, depth + 1)
			if s and (not best or s < best) then
				best = s
			end
		end
	end
	return best
end

-- condition under which conditional jump i is taken
function Lifter:cond(i)
	local op, p = i.op, self.p
	if op == OP.JUMPIF then
		return self:get(i.a)
	elseif op == OP.JUMPIFNOT then
		return Un("not", self:get(i.a))
	elseif op >= OP.JUMPIFEQ and op <= OP.JUMPIFNOTLT then
		local a = self:get(i.a)
		local b = self:get(i.aux)
		if op == OP.JUMPIFEQ then
			return Bin("==", a, b)
		elseif op == OP.JUMPIFNOTEQ then
			return Bin("~=", a, b)
		end
		-- v16k fix_close (DA): Luau compiles `x >= y` / `x > y` as LE / LT with swapped registers (A = y, aux = x) after
		-- evaluating x first (`x <= y` / `x < y` keep A = x). When the aux operand's value ran first, print the source
		-- orientation `x >= y` / `x > y`: it compiles to the same bytecode and evaluates left to right. `y <= x` evaluated
		-- y first, so the order check wrote x out into a hoisted local, which also split condition chains (the block
		-- failed Structurer:isCondOnly; ledger DA). Metamethods get the same arguments (`x >= y` runs __le(y, x), as
		-- `y <= x` does) and the negations below stay unsimplified (NaN). Constants count by where they were loaded
		-- When both positions are known the orientation is the source's: srcOrder keeps the printer from turning
		-- `k <= x` into `x >= k` (Printer FLIP), which would evaluate x before the constant's load
		local le = op == OP.JUMPIFLE or op == OP.JUMPIFNOTLE
		local c
		local sa, sb = Lifter.firstSeq(a, 0), Lifter.firstSeq(b, 0)
		if sa and sb and sb < sa then
			c = Bin(le and ">=" or ">", b, a)
		else
			c = Bin(le and "<=" or "<", a, b)
		end
		if sa and sb then
			c.srcOrder = true
		end
		if op == OP.JUMPIFLE or op == OP.JUMPIFLT then
			return c
		end
		return Un("not", c)
	elseif op >= OP.JUMPXEQKNIL and op <= OP.JUMPXEQKS then
		local a = self:get(i.a)
		local k
		if op == OP.JUMPXEQKNIL then
			k = K(nil, "nil")
		elseif op == OP.JUMPXEQKB then
			k = K(bit32.band(i.aux, 1) == 1, "boolean")
		else
			k = constExpr(p, bit32.band(i.aux, 0xffffff))
		end
		return Bin(bit32.btest(i.aux, 0x80000000) and "~=" or "==", a, k)
	end
	error("not a conditional jump", 0)
end

function Lifter:args(from, to)
	local args = {}
	for r = from, to do
		local e = self:get(r)
		if e.t ~= "groupcont" then
			table.insert(args, e)
		end
	end
	return args
end

-- v16k fix_k: successors of instruction i of the current code (a collapsed region is its pseudo instruction):
-- up to two pcs, without allocating
local function succOf(p, i)
	local op = i.op
	local nx = i.pc + i.size
	if op == OP.RETURN then
		return nil, nil
	elseif op == OP.JUMP or op == OP.JUMPBACK or op == OP.JUMPX or op == OP.FORGPREP or op == OP.FORGPREP_INEXT
		or op == OP.FORGPREP_NEXT or (op == OP.LOADB and i.c ~= 0) then
		return jumpTarget(i), nil
	elseif COND_JUMPS[op] or op == OP.FORNPREP or op == OP.FORNLOOP or op == OP.FORGLOOP then
		return nx, jumpTarget(i)
	elseif nx < p.sizecode then
		return nx, nil
	end
	return nil, nil
end
-- v16k fix_k: the one path-sensitive question behind every "can this store still be seen" decision of fix_k:
-- search the control flow from pc on (each instruction once). visit(i) returns true (found: stop), false (this path
-- ends at i) or nil (go on to i's successors). Result true / false, or nil (unknown) when more than `limit`
-- instructions would be visited or a path reaches something that is not a live instruction start
-- Reuse seen only after a false result with the same visitor: true and nil leave paths unexplored.
local function flowSearch(p, pc, visit, limit, seen)
	seen = seen or {}
	local stack = { pc }
	local n = 0
	while #stack > 0 do
		local q = table.remove(stack)
		while q and not seen[q] do
			seen[q] = true
			local i = p.code[q]
			if not i or i.dead or i.pc ~= q then
				return nil
			end
			n += 1
			if limit and n > limit then
				return nil
			end
			local v = visit(i)
			if v == true then
				return true
			elseif v == false then
				break
			end
			local a, b = succOf(p, i)
			if b then
				table.insert(stack, b)
			end
			q = a
		end
	end
	return false
end
-- v16k fix_k: control-flow graph of the current code for the fix_k dataflows: the live instructions in pc order (a
-- collapsed region is its pseudo instruction), successors as list positions (0 = none, -1 = not an instruction
-- start of this code: unknown), NW = words per register set (bit r % 32 of word r // 32 + 1)
local function flowGraph(p)
	local list, idx = {}, {}
	local q = 0
	while q < p.sizecode do
		local i = p.code[q]
		if not i.dead then
			local k = #list + 1
			list[k] = i
			idx[q] = k
		end
		q += i.size
	end
	local n = #list
	local s1, s2 = table.create(n, 0), table.create(n, 0)
	for k, i in list do
		local a, b = succOf(p, i)
		if a then
			s1[k] = idx[a] or -1
		end
		if b then
			s2[k] = idx[b] or -1
		end
	end
	return { list = list, idx = idx, n = n, s1 = s1, s2 = s2, NW = (p.maxstack or 0) // 32 + 1 }
end
-- v16k fix_k: by-reference capture ranges over graph G (forward dataflow, the relation of buildBlocks'
-- captureOpenAt): bit r of instruction k = when k starts, a closure made by an executed CAPTURE REF / region capRefs
-- shares r's cell and no CLOSEUPVALS covering r ran since. CAPTURE instructions whose pc is in `skip` do not count
local function openSets(G, skip)
	local band, bor, bnot, lshift = bit32.band, bit32.bor, bit32.bnot, bit32.lshift
	local list, n, s1, s2, NW = G.list, G.n, G.s1, G.s2, G.NW
	local size = n * NW
	local cgen, ckill, openIn, openOut = table.create(size, 0), table.create(size, 0), table.create(size, 0),
		table.create(size, 0)
	local function setBit(arr, base, x)
		if x // 32 < NW then
			local w = base + x // 32 + 1
			arr[w] = bor(arr[w], lshift(1, x % 32))
		end
	end
	local preds = {}
	for k, i in list do
		local base = (k - 1) * NW
		if i.op == OP.CAPTURE then
			if i.a == 1 and not (skip and skip[i.pc]) then
				setBit(cgen, base, i.b)
			end
		elseif i.op == OP.CLOSEUPVALS then
			for w = 1, NW do
				local lo = (w - 1) * 32
				if lo >= i.a then
					ckill[base + w] = 0xFFFFFFFF
				elseif lo + 32 > i.a then
					ckill[base + w] = bnot(lshift(1, i.a - lo) - 1)
				end
			end
		elseif i.capRefs then
			for x in i.capRefs do
				setBit(cgen, base, x)
			end
		end
		for _, t in { s1[k], s2[k] } do
			if t > 0 then
				local pl = preds[t]
				if not pl then
					pl = {}
					preds[t] = pl
				end
				table.insert(pl, k)
			end
		end
	end
	local changed = true
	while changed do
		changed = false
		for k = 1, n do
			local base = (k - 1) * NW
			local pl = preds[k]
			for w = 1, NW do
				local v = 0
				if pl then
					for _, pk in pl do
						v = bor(v, openOut[(pk - 1) * NW + w])
					end
				end
				openIn[base + w] = v
				local o = bor(band(v, bnot(ckill[base + w])), cgen[base + w])
				if o ~= openOut[base + w] then
					openOut[base + w] = o
					changed = true
				end
			end
		end
	end
	return openIn
end
-- v16k fix_k: does register set `set` (of graph G) hold r when the instruction at pc starts?
local function setHas(p, G, set, pc, r)
	local k = G.idx[pc]
	if not k then
		return pc < p.sizecode -- past the end: nothing follows; not an instruction start: unknown
	end
	if r // 32 >= G.NW then
		return true -- outside the tracked registers: unknown
	end
	return bit32.btest(set[(k - 1) * G.NW + r // 32 + 1], bit32.lshift(1, r % 32))
end
-- v16k fix_k: captureOpenAt counting only captures by closures that can run. A closure is dead when its value is
-- never read except by the captures of dead closures and no capture of a live closure shares its register: it is
-- never called (lift1 elides it if nothing reads it at all), so its own CAPTURE REFs observe nothing. Leaving them
-- out can make more closures dead: repeat until the dead set stops growing. Built once per buildBlocks (keyed by
-- its captureOpenAt); when no dead closure captures by reference it is captureOpenAt itself
do --[[v16k integ (kH): open H3]] local function liveOpenAt(p, r, pc)
	local open = p.captureOpenAt
	if not (open and open(r, pc)) then
		return false
	end
	local L = p.liveCap
	if not L or L.open ~= open then
		L = { open = open }
		p.liveCap = L
		local cands = {}
		local q = 0
		while q < p.sizecode do
			local i = p.code[q]
			if not i.dead and (i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE) and i.defUses and i.defUses[i.a]
				and not (p.keepClosureDefs and p.keepClosureDefs[i.pc]) then
				table.insert(cands, i)
			end
			q += i.size
		end
		local dead, deadCap, skip, G, set = {}, {}, nil, nil, nil
		local changed = true
		while changed do
			changed = false
			local setChanged = false
			for _, c in cands do
				local unused = not dead[c]
				for _, u in (unused and c.defUses[c.a] or NO_REGS) do
					if not deadCap[u] then
						unused = false
						break
					end
				end
				if unused and not (set and setHas(p, G, set, c.pc, c.a) or (not set and open(c.a, c.pc))) then
					dead[c] = true
					changed = true
					local k = c.pc + c.size
					while p.code[k] and p.code[k].op == OP.CAPTURE do
						deadCap[k] = true
						if p.code[k].a == 1 then
							skip = skip or {}
							skip[k] = true
							setChanged = true
						end
						k += p.code[k].size
					end
				end
			end
			if setChanged then
				G = G or flowGraph(p)
				set = openSets(G, skip)
			end
		end
		L.G, L.set = G, set
	end
	if not L.set then
		return true -- no unused closure captures by reference: captureOpenAt
	end
	return setHas(p, L.G, L.set, pc, r)
end
-- v16k fix_k (AK): did a closure that can run share r's cell when some instruction of block b before instruction i
-- started (the values pending at i were all computed in b, after its start)?
local function sharedInBlockBefore(p, r, b, i)
	for _, j in b.insns do
		if j == i then
			break
		end
		if liveOpenAt(p, r, j.pc) then
			return true
		end
	end
	return false
end
-- v16k fix_k: is register r written after closure instruction i, on some path that no CLOSEUPVALS covering r ends
-- first, while a by-reference capture of r is open (into a cell that a closure shares: one made later, or one of
-- an earlier loop iteration)?
local function laterSharedStore(p, r, i)
	if not p.captureOpenAt then
		return false
	end
	return flowSearch(p, i.pc + i.size, function(j)
		if j.op == OP.CLOSEUPVALS and j.a <= r then
			return false
		end
		for _, w in writesOf(j) do
			if w == r and liveOpenAt(p, r, j.pc) then
				return true
			end
		end
		return nil
	end) ~= false
end

function Lifter:lift(i)
	-- values consumed by an earlier instruction that only produced a pending value must not leak into
	-- this instruction's statement bookkeeping
	self.consumed = nil
	self.consumedInfo = nil
	self.consumedDepth = 0
	self.curPc = i.pc
	local handled = self:lift1(i)
	local eap = self.emitAtPcs
	if eap and eap[i.pc] then
		for r, pe in self.pending do
			if pe.emitAt == i.pc then
				self:materialize(r)
			end
		end
	end
	return handled
end

-- v16k fix-r4a: is the CALL at pc the fallback of a FASTCALL / FASTCALL1 / FASTCALL2 / FASTCALL2K / FASTCALL3 (always at
-- pc + 1 + C; found in the original code, before de-inlining / value regions replace instructions)? Luau compiles such
-- a builtin call's arguments first and loads the function after them (regress R4A_C1). "n" = FASTCALL1/2/2K/3, which
-- read an argument that is a local straight from its register (regress R4A_C6); true = FASTCALL; nil = no builtin
function Lifter:fastcallKind(pc)
	local p = self.p
	local set = p.fastcallCalls
	if not set then
		set = {}
		local code = p.origCode or p.code
		for fpc, j in code do
			local op = j.op
			if op == OP.FASTCALL or op == OP.FASTCALL1 or op == OP.FASTCALL2 or op == OP.FASTCALL2K or op == OP.FASTCALL3 then
				local target = code[fpc + 1 + j.c]
				if target and target.op == OP.CALL then
					set[target.pc] = op == OP.FASTCALL or "n"
				end
			end
		end
		p.fastcallCalls = set
	end
	return set[pc]
end

-- FASTCALL2 can read a local directly after computing its second argument. Its
-- fallback copies the local at that same point, not before the argument call.
function Lifter:lateFastcallCopy(i, call)
	local a, b = call.args[1], call.args[2]
	if not a or a.t ~= "reg" or not a.seq or not REF_CAPTURED[a.r]
		or not b or b.t ~= "call" or not b.seq or b.seq >= a.seq or b.multret or b.fastcall
		or not b.fn or (b.fn.t ~= "reg" and b.fn.t ~= "upval") then
		return false
	end
	for _, arg in b.args do
		if not isSimple(arg) then
			return false
		end
	end
	local p, chunk = self.p, self.chunk
	local copy, result = self.seqInfo[a.seq], self.seqInfo[b.seq]
	if not copy or not result or #p.blocks ~= 1 or not p.blocks[1].term or p.blocks[1].term.op ~= OP.RETURN
		or chunk.inlineCallers[p.id] then
		return false
	end
	local code = p.origCode
	local inner, move = code[result.pc], code[copy.pc]
	local fast = inner and code[inner.pc + inner.size]
	if not inner or inner.op ~= OP.CALL or inner.c ~= 2 or inner.a ~= i.a + 2
		or not fast or fast.op ~= OP.FASTCALL2 or fast.b ~= a.r or fast.aux ~= inner.a or fast.pc + 1 + fast.c ~= i.pc
		or not move or move.pc ~= fast.pc + fast.size or move.op ~= OP.MOVE or move.b ~= a.r or move.a ~= i.a + 1 then
		return false
	end
	return true
end

local function stmtKey(p, op, i, self)
	if op == OP.SETTABLE then
		return self:get(i.c)
	elseif op == OP.SETTABLEKS then
		return K(p.k[i.aux].value, "string")
	end
	return K(i.c + 1, "number")
end

-- v16k fix_k (CR v7): the number register r holds as read by instruction i along Lifter:constReg's chain (a number
-- constant, a copy, MINUS, arithmetic over such operands), computed with Luau's operators as the original code computes
-- it at run time; nil when the chain is not constant. CR v5 / v6 saw only a constant loaded straight into the exponent
-- register (rev_fix_k R15 A32V03 / A32V04: one reached through a MOVE or arithmetic)
function Lifter.crArith(o, a, b)
	if o == "+" then
		return a + b
	elseif o == "-" then
		return a - b
	elseif o == "*" then
		return a * b
	elseif o == "/" then
		return a / b
	elseif o == "%" then
		return a % b
	elseif o == "^" then
		return a ^ b
	elseif o == "//" then
		return a // b
	end
	return nil
end

-- v16k fix_k (CR v7): the value of a constant tree (Lifter.constTree), nil when not computable
function Lifter.constNumber(e)
	local t = e.t
	if t == "k" then
		return e.kind == "number" and e.v or nil
	elseif t == "un" then
		local x = e.op == "-" and Lifter.constNumber(e.e) or nil
		return x and -x
	elseif t == "bin" then
		local a = Lifter.constNumber(e.l)
		local b = a and Lifter.constNumber(e.r)
		return b and Lifter.crArith(e.op, a, b)
	end
	return nil
end

-- Memoize by definition so a shared arithmetic DAG costs one visit per
-- instruction, not one per path. Match the expression proof's depth budget.
function Lifter:constValue(i, r, depth, memo)
	depth = depth or 0
	local defs = i and i.useDefs and i.useDefs[r]
	if depth > 200 or not defs or #defs ~= 1 or defs[1] < 0 then
		return nil
	end
	local p = self.p
	local di = p.code[defs[1]]
	if not di or di.pseudo or Lifter.cqCaptured(p, r, defs[1], i) then
		return nil
	end
	memo = memo or {}
	if memo[di] ~= nil then
		return memo[di] or nil
	end
	memo[di] = false
	local value = self:constantInstruction(di, depth + 1, memo)
	memo[di] = value or false
	return value
end

function Lifter:constantInstruction(di, depth, memo)
	local p = self.p
	local op = di.op
	if op == OP.LOADN then
		return di.d
	elseif op == OP.LOADK or op == OP.LOADKX then
		local k = p.k[op == OP.LOADK and di.d or di.aux]
		return k and k.type == "number" and k.value or nil
	elseif op == OP.MOVE then
		return self:constValue(di, di.b, depth, memo)
	elseif op == OP.MINUS then
		local x = self:constValue(di, di.b, depth, memo)
		return x and -x
	elseif (op >= OP.ADD and op <= OP.POW) or op == OP.IDIV then
		local a = self:constValue(di, di.b, depth, memo)
		local b = a and self:constValue(di, di.c, depth, memo)
		return b and Lifter.crArith(ARITH[op], a, b)
	elseif (op >= OP.ADDK and op <= OP.POWK) or op == OP.IDIVK then
		local a = self:constValue(di, di.b, depth, memo)
		local k = p.k[di.c]
		return a and k and k.type == "number" and Lifter.crArith(ARITHK[op], a, k.value) or nil
	elseif op == OP.SUBRK or op == OP.DIVRK then
		local k = p.k[di.b]
		local x = self:constValue(di, di.c, depth, memo)
		return x and k and k.type == "number" and Lifter.crArith(op == OP.SUBRK and "-" or "/", k.value, x) or nil
	end
	return nil
end

-- v16k fix_k (CR v7): does pc a dominate pc b (every path from the function's entry to b runs a)? On the unmodified
-- CFG; the pcs reachable without running a are cached per a in p.crReach (one walk per definition)
function Lifter.crDominates(p, a, b)
	if a == b then
		return true
	end
	local cache = p.crReach
	if not cache then
		cache = {}
		p.crReach = cache
	end
	local seen = cache[a]
	if not seen then
		seen = {}
		local stack = { 0 }
		while #stack > 0 do
			local pc = table.remove(stack)
			if pc ~= a and not seen[pc] then
				seen[pc] = true
				local i = p.origCode[pc]
				if i then
					for _, x in successors(p, i) do
						table.insert(stack, x)
					end
				end
			end
		end
		cache[a] = seen
	end
	return not seen[b]
end

-- v16k fix_k (CR v7): local r, defined at d, is never reassigned. With its debug local lv (-g2): d precedes lv's range
-- and nothing in the range writes r or captures it by reference. Without debug locals, by dominance (a local's scope
-- is dominated by its declaration): no write of r and no by-reference capture of r that d dominates (in d's possible
-- scope; one d does not dominate -- another branch, after the block -- belongs to another variable), and no earlier
-- write that dominates d and may be the same variable's declaration: one whose value is never read (`local e; e = 0.5`)
-- or is read as a variable (more than once, captured, or by an instruction writing a higher register: `local p = 2;
-- local y = x ^ p; p = 0.5`). An earlier write read once into registers at or below its own, by a call (function or
-- argument slot) is treated as a temporary of an earlier
-- statement (the next local takes the next free register, which earlier statements used for temporaries: `local m =
-- -0.5` = LOADK R2 0.5; MINUS R1 R2, then `local e = -m` in R2).
-- A write d dominates may still be a new variable after d's block ended (`do local e = 0.5 ... end local q = 3`): the
-- byte-identical reassignment twin is AMBIG, the reassignment is assumed. Conversely, without debug locals
-- `local e = 3; t.v = e; e = 0.5` and `do local e = 3; t.v = e end; local e = 0.5` can be identical,
-- as can the two forms with `if e > 2 then print("before") end` instead of the store. Do not assume
-- reuse for these earlier reads without a destination register. Memoized per analysis (p.insns).
function Lifter:crNeverReassigned(r, d, lv)
	local p = self.p
	local memo = p.crNR
	if not memo or memo.insns ~= p.insns then
		memo = { insns = p.insns }
		p.crNR = memo
	end
	local key = r * 1048576 + d
	local v = memo[key]
	if v ~= nil then
		return v
	end
	v = true
	local oc = p.origCode or p.code
	if lv then
		if d >= lv.startpc then
			v = false
		else
			for pc = lv.startpc, lv.endpc - 1 do
				local ins = oc[pc]
				if ins and ((ins.op == OP.CAPTURE and ins.a == 1 and ins.b == r)
					or (ins.op ~= OP.CAPTURE and table.find(writesOf(ins), r))) then
					v = false
					break
				end
			end
		end
	else
		local dom = Lifter.crDominates
		for pc, ins in oc do
			if ins.op == OP.CAPTURE and ins.a == 1 and ins.b == r and dom(p, d, pc) then
				v = false
				break
			end
		end
		for _, ins in p.insns do
			if not v then
				break
			end
			local pc = ins.pc
			if pc ~= d and table.find(ins.writes, r) then
				if dom(p, d, pc) then
					v = false
				elseif dom(p, pc, d) then
					local uses = ins.defUses and ins.defUses[r]
					local j = uses and #uses == 1 and p.code[uses[1]]
					if not j or j.op == OP.CAPTURE or (j.op ~= OP.CALL and #writesOf(j) == 0) then
						v = false
					elseif j.op ~= OP.CALL then
						-- a temporary flows into a register at or below its own (an expression's target is allocated
						-- before its operands' temporaries); a read into a higher register reads a variable
						for _, x in writesOf(j) do
							if x > r then
								v = false
							end
						end
					end
				end
			end
		end
	end
	memo[key] = v
	return v
end

-- v16k fix_k (CR v7): is register r, as read by instruction j, a compile-time constant of the SOURCE program (Luau
-- O1/O2 fold it): a constant chain (Lifter:constValue) whose locals are never reassigned (Lifter:crNeverReassigned)?
-- A local the program reassigns or captures by reference is a run-time value at every level. Locals vs temporaries:
-- with debug locals (-g2), a register is a local where a debug local of it covers the read; without them (kind 1) a
-- POW exponent is a temporary when it is a constant loaded right before into a register above the POW's target (the
-- literal operand `x ^ 0.5`: Luau allocates the target first; CR v5 / v6), (kind 2) a register read at a value
-- region's start is a local, (nil) a chain operand is a temporary when at or above its reader's target (an
-- expression's operands are allocated above it; a local's declaration writes the next free register)
function Lifter:crSourceConst(j, r, kind, depth, seen)
	depth = depth or 0
	local defs = j and j.useDefs and j.useDefs[r]
	if depth > 200 or not defs or #defs ~= 1 or defs[1] < 0 then
		return false
	end
	local p = self.p
	local d = defs[1]
	local di = p.code[d]
	if not di or di.pseudo then
		return false
	end
	local lvs = p.locvars
	local lv = nil
	local isLocal
	if lvs and #lvs > 0 and j.pc then
		for _, x in lvs do
			if x.reg == r and x.startpc <= j.pc and j.pc < x.endpc then
				lv = x
				break
			end
		end
		isLocal = lv ~= nil
	elseif kind == 1 then
		isLocal = not (d + (di.size or 1) == j.pc and r > j.a)
	elseif kind == 2 then
		isLocal = true
	else
		isLocal = r < j.a
	end
	if isLocal and not self:crNeverReassigned(r, d, lv) then
		return false
	end
	-- constValue already established an acyclic numeric chain. Check each
	-- read's local lifetime above, but only descend into its definition once.
	seen = seen or {}
	if seen[di] then
		return true
	end
	seen[di] = true
	local op = di.op
	if op == OP.LOADN or op == OP.LOADK or op == OP.LOADKX then
		return true
	elseif op == OP.MOVE or op == OP.MINUS or (op >= OP.ADDK and op <= OP.POWK) or op == OP.IDIVK then
		return self:crSourceConst(di, di.b, nil, depth + 1, seen)
	elseif (op >= OP.ADD and op <= OP.POW) or op == OP.IDIV then
		return self:crSourceConst(di, di.b, nil, depth + 1, seen) and self:crSourceConst(di, di.c, nil, depth + 1, seen)
	elseif op == OP.SUBRK or op == OP.DIVRK then
		return self:crSourceConst(di, di.c, nil, depth + 1, seen)
	end
	return false
end

-- v16k fix_k (CQ): the constant expression of register r as read by instruction i, when its only reaching definition
-- is a number constant, a copy of such a register or arithmetic over such operands (Lifter:constReg's chain), else nil
-- v16k fix_k (CQ v5): can register r, read by j with the only reaching definition d, have been rewritten through a
-- by-reference capture of d's variable? (rev_fix_k R12 / R14) Conservative when the data is missing
function Lifter.cqCaptured(p, r, d, j)
	if not (REF_CAPTURED and REF_CAPTURED[r]) then
		return false
	end
	local open, webOf = p.captureOpenAt, p.webOf
	if not (open and webOf) or open(r, d) or (j.pc and open(r, j.pc)) then
		return true
	end
	local w = webOf(d, r)
	if w == nil then
		return true
	end
	local caps = p.cqRefCaps
	if not caps then
		caps = {}
		local oc = p.origCode or p.code
		local pc = 0
		while pc < p.sizecode do
			local ins = oc[pc]
			if not ins then
				break
			end
			if ins.op == OP.CAPTURE and ins.a == 1 then
				local l = caps[ins.b]
				if not l then
					l = {}
					caps[ins.b] = l
				end
				table.insert(l, pc)
			end
			pc += ins.size
		end
		p.cqRefCaps = caps
	end
	local list = caps[r]
	if list then
		for _, c in list do
			local cj = p.code[c]
			local cdefs = cj and cj.op == OP.CAPTURE and cj.useDefs and cj.useDefs[r]
			if not cdefs then
				-- v16k fix_k (CQ v8): a capture without current def-use data (made inside a collapsed value region). No
				-- capture is open at d or at j (tested above): only a cell opened between d and j can have been written
				-- before j reads r; one closed before d belongs to an earlier lifetime of the register, one made after j
				-- to a later one (rev_fix_k R14 A32V08)
				if not j.pc or j.pc <= d or (c > d and c < j.pc) then
					return true
				end
			else
				for _, e in cdefs do
					local cw = e >= 0 and webOf(e, r)
					if cw == nil or cw == false or cw == w then
						return true
					end
				end
			end
		end
	end
	return false
end

function Lifter:constExprOf(i, r, depth, memo)
	depth = depth or 0
	-- v16k fix_k (CQ v6 -> CQ v7): deep chains are proven (depth 200); a proof is memoized per (reading instruction,
	-- register), so a shared dependency (`a1 = a0 + a0`) is proven once: the work is linear in the chain (rev_fix_k R15
	-- A32V06; CQ v6's 256-call budget refused it). The top call returns a fresh copy of the expanded tree, refused when
	-- it exceeds Lifter.CQ_MAX_NODES nodes
	if memo == nil then
		local m = {}
		local e = self:constExprOf(i, r, depth, m)
		return e and Lifter.cqExpand(e)
	end
	local defs = i and i.useDefs and i.useDefs[r]
	if depth > 200 or not defs or #defs ~= 1 or defs[1] < 0 then
		return nil
	end
	local mi = memo[i]
	if not mi then
		mi = {}
		memo[i] = mi
	elseif mi[r] ~= nil then
		return mi[r] or nil
	end
	-- A back edge or a previously failed proof cannot supply a constant.
	mi[r] = false
	-- v16k fix_k (CQ v5): not when a by-reference capture of this definition's variable can have rewritten it
	if Lifter.cqCaptured(self.p, r, defs[1], i) then
		return nil
	end
	local p = self.p
	local di = p.code[defs[1]]
	if not di or di.pseudo then
		return nil
	end
	local op = di.op
	local res = nil
	if op == OP.LOADN then
		res = K(di.d, "number")
	elseif op == OP.LOADK or op == OP.LOADKX then
		local k = p.k[op == OP.LOADK and di.d or di.aux]
		res = k and k.type == "number" and K(k.value, "number") or nil
	elseif op == OP.MOVE then
		res = self:constExprOf(di, di.b, depth + 1, memo)
	elseif op == OP.MINUS then
		local x = self:constExprOf(di, di.b, depth + 1, memo)
		res = x and Un("-", x) or nil
	elseif ARITH[op] and op ~= OP.AND and op ~= OP.OR then
		local a = self:constExprOf(di, di.b, depth + 1, memo)
		local b = a and self:constExprOf(di, di.c, depth + 1, memo)
		res = b and Bin(ARITH[op], a, b) or nil
	elseif ARITHK[op] and op ~= OP.ANDK and op ~= OP.ORK then
		local a = self:constExprOf(di, di.b, depth + 1, memo)
		local k = p.k[di.c]
		res = a and k and k.type == "number" and Bin(ARITHK[op], a, K(k.value, "number")) or nil
	elseif op == OP.SUBRK or op == OP.DIVRK then
		local b = self:constExprOf(di, di.c, depth + 1, memo)
		local k = p.k[di.b]
		res = b and k and k.type == "number" and Bin(op == OP.SUBRK and "-" or "/", K(k.value, "number"), b) or nil
	end
	mi[r] = res or false
	return res
end

-- v16k fix_k (CQ v7): a fresh copy of a proof's tree (shared dependencies expanded), nil above Lifter.CQ_MAX_NODES
-- nodes (sizes memoized per shared node: linear in the proof)
Lifter.CQ_MAX_NODES = 4096
function Lifter.cqExpand(e)
	local max = Lifter.CQ_MAX_NODES
	local sizes = {}
	local function size(x)
		local n = sizes[x]
		if n == nil then
			if x.t == "un" then
				n = 1 + size(x.e)
			elseif x.t == "bin" then
				n = 1 + size(x.l)
				if n <= max then
					n += size(x.r)
				end
			else
				n = 1
			end
			sizes[x] = n
		end
		return n
	end
	if size(e) > max then
		return nil
	end
	local function copy(x)
		if x.t == "un" then
			return Un(x.op, copy(x.e))
		elseif x.t == "bin" then
			return Bin(x.op, copy(x.l), copy(x.r))
		end
		return table.clone(x)
	end
	return copy(e)
end

-- Record incoming source extrema by target, including conditional jumps to fallthrough.
function Lifter.setlistEdges(p)
	local low, high = {}, {}
	-- buildBlocks ends a block at every jumpTarget, even when its target isn't a live instruction.
	for _, block in p.blocks do
		local j = block.term
		if j then
			local s1, s2 = succOf(p, j)
			local target = s2 or (s1 ~= j.pc + j.size and s1)
			if target then
				low[target] = math.min(low[target] or j.pc, j.pc)
				high[target] = math.max(high[target] or j.pc, j.pc)
			end
		end
	end
	return next(low) and low, high
end

-- Only count distinct keys once the number of stores no longer proves they fit. Replay the
-- already validated prefix once, then maintain the exact count for the rest of this table.
function Lifter.setlistKeysFit(p, state, pc, key)
	if not state.keys then
		state.keys = {}
		local q = state.nt.pc + state.nt.size
		while q < pc do
			local j = p.code[q]
			if j and not j.dead and j.op == OP.SETTABLEKS and j.b == state.nt.a then
				local k = p.k[j.aux].value
				if not state.keys[k] then
					state.keys[k] = true
					state.nkeys += 1
				end
			end
			q += j and j.size or 1
		end
	end
	if not state.keys[key] then
		state.keys[key] = true
		state.nkeys += 1
	end
	return state.nkeys <= state.cap
end

-- BT r5 (#8): a split SETLIST resizes the array part to `last` when last > sizearray (luaH_resizearray, which also
-- pulls following integer keys out of the hash); a plain `t[i] = v` or table.move replay does not. The plain replay is
-- kept only when the table provably still has the NEWTABLE's array size: its only definition is that NEWTABLE, no
-- path enters between them, every store has a constant string key (an integer key makes the printed prefix drop its
-- padding, R016, and can rehash the array) and their number fits the hash part (no rehash), earlier SETLISTs and this
-- one stay within aux, and nothing else can reach the table. Otherwise the faithful replay (setlistgrow) is needed.
function Lifter.setlistPrefixSafe(p, i, state, low, high)
	local nt, A = state.nt, i.a
	-- Targets in (nt, i] include AUX words and collapsed ranges. A later SETLIST can enclose a formerly
	-- external back edge, so retain its source, not the result of comparing it to the previous endpoint.
	if low then
		for target = state.pc + 1, i.pc do
			if low[target] then
				if low[target] < nt.pc then
					return false
				end
				state.maxFrom = math.max(state.maxFrom, high[target])
			end
		end
	end
	local pc = math.max(state.pc, nt.pc + nt.size)
	while pc < i.pc do
		local j = p.code[pc]
		if j and not j.dead then
			local op = j.op
			if (op == OP.SETTABLEKS or op == OP.SETTABLEN or op == OP.SETTABLE) and j.b == A then
				-- an integer key makes the printed prefix drop its array padding (R016) and can rehash the array, so
				-- the printed table need not have aux slots here even when the input's table does (131026)
				local kc = op == OP.SETTABLEKS and p.k[j.aux]
				local key = kc and type(kc.value) == "string" and kc.value
				if j.a == A or not key then
					return false
				end
				state.stores += 1
				if state.stores > state.cap and not Lifter.setlistKeysFit(p, state, pc, key) then
					return false
				end
			elseif op == OP.SETLIST and j.a == A then
				if j.c == 0 or j.aux + j.c - 2 > nt.aux then
					return false
				end
			elseif (op == OP.GETTABLE or op == OP.GETTABLEKS or op == OP.GETTABLEN or op == OP.LENGTH) and j.b == A then
				-- reads leave the layout alone
			elseif table.find(j.reads or NO_REGS, A) then
				return false
			end
		end
		pc += j and j.size or 1
	end
	state.pc = i.pc
	return true
end

-- Sweep in pc order regardless of block order or retries. Between successive writes of a register its
-- prefix advances only once over each word; Luau has a bounded register file. Keep only the answers.
function Lifter.computeSetlistLimits(p)
	local low, high = Lifter.setlistEdges(p)
	-- computeDefUse rebuilds this live-only list after de-inlining and value-region collapse.
	local active, limits = {}, { insns = p.insns }
	for _, j in p.insns do
		if j.op == OP.SETLIST and j.c ~= 0 then
			local state = active[j.a]
			if state then
				if not Lifter.setlistPrefixSafe(p, j, state, low, high) then
					active[j.a] = nil
				elseif state.maxFrom < j.pc then
					limits[j.pc] = state.nt.aux
				end
			end
		end
		for _, r in j.writes do
			active[r] = nil
		end
		if j.op == OP.NEWTABLE then
			active[j.a] = { nt = j, pc = j.pc, maxFrom = -1, stores = 0, nkeys = 0,
				cap = j.b == 0 and 0 or 2 ^ (j.b - 1) }
		end
	end
	return limits
end

function Lifter:setlistMayResize(i, last)
	-- Value regions run before def-use and reject any statement replay in emit.
	if self.mode == "region" then
		return true
	end
	local p = self.p
	if not p.setlistLimits or p.setlistLimits.insns ~= p.insns then
		p.setlistLimits = Lifter.computeSetlistLimits(p)
	end
	local limit = p.setlistLimits[i.pc]
	return not limit or last > limit
end

local function recordClosure(p, pc, proto, home)
	p.closureSites = p.closureSites or {}
	table.insert(p.closureSites, { pc = pc, proto = proto, home = home })
end

local function scanClosureCaptures(e, A, w, depth)
	if type(e) ~= "table" or depth > 40 then
		return
	end
	if e.t == "closure" and e.caps then
		for _, c in e.caps do
			if c.kind == "reg" and c.ref and c.r >= A then
				w[c.r] = true
			end
		end
	end
	for _, v in e do
		if type(v) == "table" then
			scanClosureCaptures(v, A, w, depth + 1)
		end
	end
end

local function liftCloseUpvals(self, i, A, p)
	-- v15: a pending closure that captures a register >= A by reference was created BEFORE this close; it must
	-- not move past it (the dispatch fallback turns the close into a new box; regress R038)
	local w = {}
	-- v16k read1 (survey item 2): a close directly followed by the function's RETURN in the same block only ends
	-- the captures of a returning function: the structured printer prints nothing for it and the dispatch printer
	-- does not rebox there (Printer:dispatchBody, regress_r1 R001-R003). When that RETURN consumes every pending
	-- value (all in its register range), nothing is printed between the close and the return, so no value has to
	-- be ordered before the close: they fold into the `return` as in the source (`return function() hits += 1
	-- ... end` printed as `local function fn1 ... return fn1`, `return run(function() ... end)` as table.pack /
	-- table.unpack)
	local ret = p.code[i.pc + i.size]
	local folds = ret and ret.op == OP.RETURN and p.blockOf and p.blockOf[ret.pc] == p.blockOf[i.pc]
	if folds then
		local hi = ret.b == 0 and math.huge or ret.a + ret.b - 2
		for r in self.pending do
			if r < ret.a or r > hi then
				folds = false
				break
			end
		end
	end
	if not folds then
		for _, pe in self.pending do
			scanClosureCaptures(pe.e, A, w, 0)
		end
	end
	-- v16k fix_close: the dispatch printer turns a close that is not directly followed by its return into a new
	-- box, so every value computed before the CLOSEUPVALS must be evaluated before it (a call printed after the
	-- rebox updated the old box, a read saw the new one; ledger AW). The structured printer prints nothing for a
	-- close, so its lift keeps them pending and only flags the close; buildBlocks lifts such a block again with
	-- closeBarrier for the dispatch printer, which writes them out here in their original order. Only a close
	-- that covers a register captured by reference somewhere in the function (a box) is reboxed.
	local close = { t = "close", r = A, pc = i.pc }
	local nx = self.mode == "main" and p.code[i.pc + i.size]
	local boxed = false
	if nx and REF_CAPTURED and not (nx.op == OP.RETURN and p.blockOf and p.blockOf[nx.pc] == p.blockOf[i.pc]) then
		for r in REF_CAPTURED do
			if r >= A then
				boxed = true
				break
			end
		end
	end
	if boxed then
		local list = nil
		for r, pe in self.pending do
			if pe.e.t ~= "self" and pe.e.t ~= "method" then
				list = list or {}
				table.insert(list, r)
			end
		end
		if list and self.closeBarrier then
			table.sort(list, function(x, y)
				return self.pending[x].seq < self.pending[y].seq
			end)
			for _, r in list do
				self:materialize(r)
			end
		elseif list then
			close.pendingValues = true
		end
	end
	self:emit(close, { side = false, writes = w })
end

local function liftClosure(self, i, A, op, p)
	-- an unused closure: nothing to print (and printing it would repeat the whole nested function body)
	-- v16j: retain the exact closure definition, not every web of its register (regress R3B_B1b, RDI04)
	local bindPc = p.keepClosureDefs and p.keepClosureDefs[i.pc] and i.pc
	local protoId = op == OP.NEWCLOSURE and p.p[i.d] or p.k[i.d].proto
	local unusedHome, keepBinding
	-- v16k fix_k: defUses only lists register reads of this function; while a by-reference capture of A is open
	-- (a closure created earlier shares the local), that closure reads the value later: the store is not unused.
	-- Captures by closures that are themselves unused (elided here, never called) do not count (liveOpenAt)
	if self.mode == "main" and i.defUses and i.defUses[A] and #i.defUses[A] == 0
		and not bindPc and not liveOpenAt(p, A, i.pc) then
		-- v16k fix_k: the value is dead, but when A is written later into a cell a closure shares (a closure of
		-- an earlier loop iteration, or one made after this point), this is where that variable is declared:
		-- without it the printer declares it at the later store, inside the loop / block (a new local there).
		-- Bind nil instead of printing the unused function body
		-- v16k read1 (U1): skip copies of closures: O2 inlining re-creates the nested functions
		-- of an inlined body in the caller (and unrolling repeats it). At the function's defining site -- the
		-- lowest function id referencing the prototype: Luau numbers a function after the functions nested in
		-- it, and an inliner can only follow the local it inlines -- an unused closure is a source function that
		-- nothing calls (or whose calls were all inlined). Keep it unless another printed copy has its body.
		local chunk = self.chunk
		local home = chunk.protoHome
		if not home then
			home = {}
			for id = 0, #chunk.protos do
				local q = chunk.protos[id]
				for _, child in q.p do
					home[child] = home[child] or id
				end
				for _, k in q.k do
					if k.type == "closure" then
						home[k.proto] = home[k.proto] or id
					end
				end
			end
			chunk.protoHome = home
		end
		-- Children are analyzed first. Don't restore a dead definition as a state machine
		-- when its calls have already been inlined (R112 BZW12).
		keepBinding = p.refCaptured and p.refCaptured[A] and laterSharedStore(p, A, i)
		local child = chunk.protos[protoId]
		-- With no debug names, avoid restoring an anonymous wrapper whose
		-- body was inlined here: the caller recreates its nested function.
		if home[protoId] == p.id and not child.lines and not p.inlinedChildren then
			local inlined = {}
			for _, id in p.p do
				if home[id] ~= p.id then
					inlined[home[id]] = true
				end
			end
			for _, k in p.k do
				if k.type == "closure" and home[k.proto] ~= p.id then
					inlined[home[k.proto]] = true
				end
			end
			p.inlinedChildren = inlined
		end
		if home[protoId] ~= p.id or (child.structErrors or 0) > 0
			or (not child.lines and p.inlinedChildren[protoId]) then
			if keepBinding then
				self:set(i, A, K(nil, "nil"))
			end
			return
		end
		unusedHome = true
		p.hasUnusedHome = true
		chunk.hasUnusedHome = true
	end
	if self.mode == "main" then
		recordClosure(p, i.pc, protoId, unusedHome)
	end
	local caps = {}
	local pc = i.pc + i.size
	while p.code[pc] and p.code[pc].op == OP.CAPTURE do
		local c = p.code[pc]
		if c.a == 2 then
			table.insert(caps, { kind = "up", i = c.b })
		else
			table.insert(caps, { kind = "reg", r = c.b, ref = c.a == 1 })
			if c.a ~= 1 then
				p.valueCaptured = p.valueCaptured or {}
				p.valueCaptured[c.b] = true
			end
		end
		pc += 1
	end
	-- v16k fix_k (AP): dest = the register the closure is made in (a capture of it is a self-capture)
	self:set(i, A, { t = "closure", proto = protoId, caps = caps, bindPc = bindPc, dest = A,
		unusedHome = unusedHome, keepBinding = keepBinding })
end

local function liftSetList(self, i, A, B, C)
	local pend = i.ctor and self.pending[A]
	if pend and pend.ctorBuf then
		self:materialize(A)
		pend = nil
	end
	local last = C == 0 and i.mr or (B + C - 2)
	local vals = self:args(B, last)
	if pend and pend.e.t == "table" then
		local tbl = pend.e
		local arrayCount = tbl.arrayCount
		if not arrayCount then
			arrayCount = 0
			for _, it in tbl.items do
				if it.positional then
					arrayCount += 1
				end
			end
		end
		for n, v in vals do
			local index = i.aux + n - 1
			if index == arrayCount + 1 then
				table.insert(tbl.items, { v = v, positional = true, storePc = i.pc })
				arrayCount += 1
			else
				table.insert(tbl.items, { k = K(index, "number"), v = v, storePc = i.pc })
			end
			summarize(v, pend.sum, self.known)
		end
		tbl.arrayCount = arrayCount
		pend.depth = math.max(pend.depth or 1, (self.consumedDepth or 0) + 1)
	else
		local tbl = self:get(A)
		local grow = C ~= 0 and self:setlistMayResize(i, i.aux + #vals - 1) -- BT r5 (#8)
		if C == 0 then
			-- v16k fix-r4a: `__rt.setlist(t, index, ...)` (a function of the chunk's runtime table: table.move and
			-- select captured when the chunk starts) instead of an inline function that read the globals table and
			-- select in this function's environment; an ordinary call, so evalOrder orders its arguments
			-- (regress R4A_E1, R4A_H1)
			self.p.rtHelpers = true
			local args = { tbl, K(i.aux, "number") }
			for _, v in vals do
				table.insert(args, v)
			end
			local call = { t = "call", fn = { t = "helper", name = "setlist" }, args = args,
				setlistMulti = { index = i.aux, vals = vals, multret = true } }
			self:emit({ t = "callstmt", call = call, pc = i.pc })
		elseif #vals == 1 and not grow then
			self:emit({ t = "assign", targets = { Index(tbl, K(i.aux, "number")) }, values = vals, pc = i.pc, setlist = true })
		else
			local canSplit = not grow
			if canSplit then
				-- v11: side-effect-free values that do not read the table can be stored one by one (same result),
				-- which lets the rejoin pass restore the original constructor shape (regress R010)
				-- only constants and plain (non-ref-captured) registers: no metamethods, no memory reads
				-- v12: registers hold already-evaluated values and the table is unreachable until its constructor
				-- ends, so ref-captured registers are fine too (regress R018)
				for _, v in vals do
					if not (v.t == "k" or (v.t == "reg" and v.r ~= A)) then
						canSplit = false
						break
					end
				end
			end
			if canSplit then
				for n, v in vals do
					self:emit({ t = "assign", targets = { Index(tbl, K(i.aux + n - 1, "number")) }, values = { v }, pc = i.pc,
						setlist = true })
				end
			else
				local items = {}
				for _, v in vals do
					table.insert(items, { v = v, positional = true })
				end
				-- v16k fix-r4a: `__rt.move` = table.move (see materialize; regress R4A_E1)
				self.p.rtHelpers = true
				local call = { t = "call", fn = { t = "helper", name = grow and "setlistgrow" or "move" },
					args = { { t = "table", items = items }, K(1, "number"), K(#vals, "number"), K(i.aux, "number"), tbl },
					setlistMulti = { index = i.aux, vals = vals, target = tbl } }
				self:emit({ t = "callstmt", call = call, pc = i.pc })
			end
		end
	end
end

local function liftCtorField(self, i, A, op, p, pend)
	local key = stmtKey(p, op, i, self)
	local child = self.pending[A]
	local v = self:get(A)
	if v.t == "closure" and #pend.e.items == 0 and pend.e.ntB and self.mode == "main" then
		-- The printer may need this store kept separate to preserve NEWTABLE allocation.
		v.ctorStore = i.pc
	end
	if pend.ctorBuf then
		local first = pend.ctorBuf[1]
		if first.ctorRead then
			-- Evaluate the import once in the original frame, then take
			-- the item value regardless of the lookup's truthiness.
			v = Bin("or", Bin("and", first.values[1], K(false)), v)
		else
			-- TableShape sees stores in this generated closure, but the
			-- printer's statement scan and the original CAPTUREs do not.
			for _, st in pend.ctorBuf do
				for _, target in st.targets or {} do
					if target.t == "index" and target.obj.r ~= nil then
						p.bufferedStores = p.bufferedStores or {}
						p.bufferedStores[target.obj.r] = true
					end
				end
			end
			v = { t = "iife", stmts = pend.ctorBuf, value = v }
		end
		pend.ctorBuf = nil
	end
	-- v16k read2 BT: retain store syntax evidence for same-config constructor prediction (R22).
	-- Keyed items never change the positional count cached by SETLIST.
	table.insert(pend.e.items, { k = key, v = v, storeOp = op, storePc = i.pc })
	pend.depth = math.max(pend.depth or 1, (self.consumedDepth or 0) + 1)
	summarize(key, pend.sum, self.known)
	summarize(v, pend.sum, self.known)
	-- A completed single string field with an unsequenced leaf has an exact
	-- summary and nothing for markOuter to tag, including through nested records.
	if i.pc == pend.ctorEnd and #pend.e.items == 1 and self.mode == "main" and op == OP.SETTABLEKS
		and pend.e.templateKeys and #pend.e.templateKeys == 1 and pend.e.templateKeys[1].kind == "string"
		and not v.seq and not v.cqConst
		and (v.t == "reg" or v.t == "vararg" or (child and child.plainRecord and child.e == v)) then
		pend.plainRecord, pend.exact = true, true
	end
	-- v16k fix_62127 (AR): inserting a key that may be nil / NaN raises right here: an observable effect, so later
	-- effects must not move before the constructor
	if key.t ~= "k" or not (key.kind == "string" or key.kind == "boolean" or (key.kind == "number" and key.v == key.v)) then
		pend.sum.side = true
	end
end

local function liftPower(self, i, A, B, C)
	local crExp = false -- v16k fix_k (CR v7): a fast exponent that is a constant of the source (O0)
	-- v16k fix_k (CR): a POW at O1/O2 had no constant exponent (else POWK): keep it a run-time value (printed
	-- as a constant it would become POWK with its fast paths); at O0 every literal exponent is a POW operand.
	-- A value region is lifted before def-use analysis: a constant exponent computed inside it refuses the
	-- region, one read at the region's start is bound by liftPseudo
	local o1Pow = self:o1Evidence()
	local cqCe = nil
	-- O0: a reassigned/captured constant base must stay non-constant before get(B) consumes pending[B],
	-- or recompiling O0 output at O1/O2 folds it with pow() while runtime bases use POWK.
	if not o1Pow and not self.chunk.csDispatchAll and self.mode ~= "region" then
		local kv = self:constValue(i, C)
		if (kv == 2 or kv == 0.5 or kv == 3) and self:constReg(i, B) and not self:crSourceConst(i, B, nil) then
			self:bindNonConst(i, B)
		end
	end
	local l = self:get(B)
	if o1Pow and self.mode ~= "region" then
		local isConst, kv = self:constReg(i, C)
		if isConst and (kv == nil or kv == 2 or kv == 0.5 or kv == 3) then
			self:bindNonConst(i, C)
		end
	elseif self.mode ~= "region" then
		-- v16k fix_k (CR v5 / v6 -> CR v7): O0 -- an exponent with a fast value (through copies and arithmetic too)
		-- that is no compile-time constant of the source (a local the program reassigns) is bound: run-time at every
		-- level, as in the original at every level; a constant of the source (a literal, a never-reassigned local)
		-- prints as a constant like the source (rev_fix_k R16: binding it next to an equivalent literal mixed the
		-- endpoints; R15: values through MOVE / arithmetic). Base and exponent both constant: folded with pow()
		-- Forced dispatch printing (every function a state machine, chunk.csDispatchAll): every fast exponent is
		-- bound -- O2 does not inline a state machine, so an exponent printed as a constant would run POWK where
		-- the original, inlined and folded with pow() at O2, does not; POW everywhere is the source endpoint at
		-- every level -- unless the base prints as a constant (a constant tree, or a register whose constant
		-- expression CQ prints below): folded with pow() at every level, the value POW computes
		local kv = self:constValue(i, C)
		if kv == 2 or kv == 0.5 or kv == 3 then
			if l.t == "reg" then
				cqCe = self:constExprOf(i, B)
			end
			if self.chunk.csDispatchAll then
				if not (Lifter.constTree(l) or cqCe) then
					self:bindNonConst(i, C)
				end
			elseif not (self:constReg(i, B) and self:crSourceConst(i, B, 1)) then
				if self:crSourceConst(i, C, 1) then
					crExp = true
				else
					self:bindNonConst(i, C)
				end
			end
		end
	end
	local r = self:get(C, false)
	-- v16k fix_k (CR v7): a constant-of-the-source exponent read from a variable: a dispatch function prints that
	-- variable as a predeclared register (no compile-time constant), so the node carries its constant expression
	-- (Printer:expr), as the source's constant (rev_fix_k R16 forced mode)
	if crExp and r.t == "reg" then
		r.cqConst = self:constExprOf(i, C)
	end
	-- v16k fix_k (CQ v3): only when the exponent prints as a constant (one printed as a dispatch variable is no
	-- compile-time constant: POW = pow() at every level, whatever the base)
	if cqCe and (Lifter.constTree(r) or r.cqConst) then
		l.cqConst = cqCe
	end
	if o1Pow and self.mode == "region" and Lifter.constTree(r) and not Lifter.constTree(l) then
		self:fail("pow constant exponent")
	end
	-- v16k fix_k (CR v7): O0, forced dispatch printing binds every fast exponent (Lifter:lift1): a fast constant
	-- exponent computed inside a value region refuses the region (lifted as statements, it is bound)
	if not o1Pow and self.mode == "region" and self.chunk.csDispatchAll and Lifter.constTree(r) then
		local v = Lifter.constNumber(r)
		if v == 2 or v == 0.5 or v == 3 then
			self:fail("pow constant exponent")
		end
	end
	self:set(i, A, Bin(ARITH[OP.POW], l, r))
end

function Lifter:lift1(i)
	local op, p = i.op, self.p
	local A, B, C = i.a, i.b, i.c
	if i.pseudo then
		return self:liftPseudo(i)
	end
	if IGNORED[op] or op == OP.CAPTURE then
		return true
	end
	if op == OP.LOADNIL then
		self:set(i, A, K(nil, "nil"))
	elseif op == OP.LOADB then
		self:set(i, A, K(B ~= 0, "boolean"))
	elseif op == OP.LOADN then
		self:set(i, A, K(i.d, "number"))
	elseif op == OP.LOADK then
		self:set(i, A, constExpr(p, i.d))
	elseif op == OP.LOADKX then
		self:set(i, A, constExpr(p, i.aux))
	elseif op == OP.MOVE then
		local pe = self.pending[B]
		-- v16j names: canInline gets the moved value (without debug info an update of a variable stays an
		-- assignment); clobber keeps it pending (it reads A's old value but runs before A is written)
		if self.mode == "main" and pe and not pe.group and pe.e.t ~= "self" and pe.e.t ~= "method" and self:canInline(i, A, pe.e) then
			-- moving a pending value keeps its identity (and evaluation position)
			self:clobber(A, pe)
			-- clobber may have had to write this very value out (v16j names: it is older than a value clobber
			-- wrote out, and their effects conflict): then it is a plain read now
			if self.pending[B] == pe then
				self.pending[B] = nil
				self.pending[A] = pe
				return true
			end
		end
		-- v16j dispatch: in a value region a register read through a MOVE is read at the MOVE, where the copy is used
		-- (an operand read directly is read by the instruction that uses it); the dispatch fallback needs to know
		-- which one a register leaf is (regress RD007)
		self.copyRead = true
		local v = self:get(B)
		self.copyRead = nil
		self:set(i, A, v)
	elseif op == OP.GETGLOBAL then
		self:set(i, A, { t = "global", name = p.k[i.aux].value })
	elseif op == OP.SETGLOBAL then
		local v = self:get(A)
		self:emit({ t = "assign", targets = { { t = "global", name = p.k[i.aux].value } }, values = { v }, pc = i.pc })
	elseif op == OP.GETUPVAL then
		self:set(i, A, { t = "upval", i = B })
	elseif op == OP.SETUPVAL then
		local v = self:get(A)
		self:emit({ t = "assign", targets = { { t = "upval", i = B } }, values = { v }, pc = i.pc })
	elseif op == OP.CLOSEUPVALS then
		liftCloseUpvals(self, i, A, p)
	elseif op == OP.GETIMPORT then
		self:set(i, A, constExpr(p, i.d))
	elseif op == OP.GETTABLE then
		local obj = self:get(B)
		self:set(i, A, Index(obj, self:get(C)))
	elseif op == OP.GETTABLEKS then
		self:set(i, A, Index(self:get(B), K(p.k[i.aux].value, "string")))
	elseif op == OP.GETTABLEN then
		self:set(i, A, Index(self:get(B), K(C + 1, "number")))
	elseif op == OP.SETTABLE or op == OP.SETTABLEKS or op == OP.SETTABLEN then
		local pend = i.ctor and self.pending[B]
		if pend and pend.e.t == "table" and pend.ctorBuf and op == OP.SETTABLE then
			-- statements must stay before the key: only allowed for keys without side effects / memory reads
			local kp = self.pending[i.c]
			if kp and (kp.sum.side or kp.sum.mem) then
				self:materialize(B)
				pend = nil
			end
		end
		if pend and pend.e.t == "table" then
			liftCtorField(self, i, A, op, p, pend)
		else
			local pb = self.pending[B]
			if pb and not pb.group then
				local et = pb.e.t
				if not (et == "reg" or et == "global" or et == "upval" or et == "outerlocal" or et == "index" or et == "call") then
					self:materialize(B)
				end
			end
			local obj = self:get(B)
			local key = stmtKey(p, op, i, self)
			local v = self:get(A)
			-- v16k fix_62127 (BU): ctorStop = an overwrite markConstructors kept out of the literal (rejoinCtors keeps it out)
			self:emit({ t = "assign", targets = { Index(obj, key) }, values = { v }, pc = i.pc, ctorStop = i.ctorStop })
		end
	elseif op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
		liftClosure(self, i, A, op, p)
	elseif op == OP.NAMECALL then
		local obj = self:get(B)
		local name = p.k[i.aux].value
		if self:canInline(i, A) and self:canInline(i, A + 1) then
			self:clobber(A)
			self:clobber(A + 1)
			self.seq += 1
			self.pending[A] = { e = { t = "method", obj = obj, name = name }, seq = self.seq, sum = summarize(obj, nil, self.known), pc = i.pc }
			self.pending[A + 1] = { e = { t = "self" }, seq = self.seq, sum = { regs = {} }, pc = i.pc }
		else
			self:set(i, A + 1, obj)
			self:set(i, A, Index(self:get(A + 1), K(name, "string")))
		end
	elseif op == OP.CALL then
		local fn = self:get(A)
		local call
		local last = B == 0 and i.mr or (A + B - 1)
		if fn.t == "method" then
			self:get(A + 1)
			call = { t = "call", obj = fn.obj, method = fn.name, args = self:args(A + 2, last) }
		else
			call = { t = "call", fn = fn, args = self:args(A + 1, last) }
			-- v16k fix-r4a: a builtin call (FASTCALL fallback): its function value is loaded after the arguments, in
			-- the original and when the printed call is recompiled (evalOrder; regress R4A_C1)
			call.fastcall = self:fastcallKind(i.pc)
			if call.fastcall == "n" and B == 3 and self.mode == "main" and Lifter.csLate and CLOSURE_WRITTEN then
				call.lateCopy = self:lateFastcallCopy(i, call)
			end
		end
		if C == 1 then
			self:emit({ t = "callstmt", call = call, pc = i.pc })
		elseif C == 0 then
			call.multret = true
			self:set(i, A, call)
		elseif C == 2 then
			self:set(i, A, call)
		else
			call.multret = true
			self:setMulti(i, range(A, A + C - 2), call)
		end
	elseif op == OP.RETURN then
		local last = B == 0 and i.mr or (A + B - 2)
		local values = self:args(A, last)
		-- v16k fix_k (AK): RETURN reads its registers in place, after every value computed before it. A register
		-- whose cell a closure can write (CLOSURE_WRITTEN), read here bare (no pending value), is printed in the
		-- return list, which the recompiled code evaluates left to right into fresh registers: a value printed after
		-- it that runs code (a call can change the variable through the closure) would run after the copy. The read
		-- gets the RETURN's own evaluation position (newer than every value consumed so far, no side effect), like
		-- a MOVE copy of the register (RD008), so liftBlock's order check writes out the values printed after it
		-- that run code, at their own definition points
		if self.mode == "main" and CLOSURE_WRITTEN and CUR_BLOCK then
			local pos = nil
			for _, e in values do
				if e.t == "reg" and not e.seq and CLOSURE_WRITTEN[e.r] and sharedInBlockBefore(p, e.r, CUR_BLOCK, i) then
					if not pos then
						self.seq += 1
						pos = self.seq
					end
					e.seq = pos
					e.seqSide = false
				end
			end
		end
		self:emit({ t = "return", values = values, pc = i.pc })
	elseif ARITH[op] then
		if op == OP.POW then
			liftPower(self, i, A, B, C)
		else
			local l = self:get(B)
			local r = self:get(C, op == OP.AND or op == OP.OR)
			self:set(i, A, Bin(ARITH[op], l, r))
		end
	elseif ARITHK[op] then
		-- v16k fix_k (CR): a POWK base was no constant (else the power would have been folded with pow()): with a
		-- fast-path exponent keep it a run-time value (in a value region: a constant base computed inside refuses
		-- the region, one read at the region's start is bound by liftPseudo)
		local l
		local k = op == OP.POWK and p.k[C]
		if k and k.type == "number" and (k.value == 2 or k.value == 0.5 or k.value == 3) then
			if self.mode == "region" then
				l = self:get(B)
				if Lifter.constTree(l) then
					self:fail("powk constant base")
				end
			else
				if self:constReg(i, B) then
					self:bindNonConst(i, B)
				end
				-- v16k fix_k (CR v4): a collapsed value region as the base (several source assignments) could fold once O2
				-- inlines the function with constant arguments: bind it (rev_fix_k R15 A25CQ05)
				local pe = self.pending[B]
				local pv = pe and pe.e
				if pv and (pv.t == "ife" or (pv.t == "bin" and (pv.op == "and" or pv.op == "or"))) and Lifter.mayFold(pv)
					and i.useDefs and i.useDefs[B] then
					self:bindNonConst(i, B)
				end
				l = self:get(B)
			end
		else
			l = self:get(B)
		end
		self:set(i, A, Bin(ARITHK[op], l, constExpr(p, C)))
	elseif op == OP.SUBRK then
		self:set(i, A, Bin("-", constExpr(p, B), self:get(C)))
	elseif op == OP.DIVRK then
		self:set(i, A, Bin("/", constExpr(p, B), self:get(C)))
	elseif op == OP.CONCAT then
		local parts = {}
		for r = B, C do
			table.insert(parts, self:get(r))
		end
		local e = parts[#parts]
		for n = #parts - 1, 1, -1 do
			e = Bin("..", parts[n], e)
		end
		self:set(i, A, e)
	elseif op == OP.NOT then
		self:set(i, A, Un("not", self:get(B)))
	elseif op == OP.MINUS then
		self:set(i, A, Un("-", self:get(B)))
	elseif op == OP.LENGTH then
		self:set(i, A, Un("#", self:get(B)))
	elseif op == OP.NEWTABLE then
		-- v16k read2 BT: original def-use links distinguish complete literals from split prefixes (R24).
		self:set(i, A, { t = "table", items = {}, ntB = B, ntAux = i.aux, ntCut = i.ctorCut,
			ntProto = p.id, ntPc = i.pc, ntReg = A })
	elseif op == OP.DUPTABLE then
		local tk = p.k[i.d]
		local items = {}
		-- v16k read2: cuts forced by real register writes still need the full template
		-- allocation, even when not all its fields can remain in the constructor (N/RD5).
		local templateKeys = {}
		for _, kidx in tk and tk.keys or {} do
			table.insert(templateKeys, constExpr(p, kidx))
		end
		if tk and tk.values then
			for n, kidx in tk.keys do
				if tk.values[n] >= 0 then
					table.insert(items, { k = constExpr(p, kidx), v = constExpr(p, tk.values[n]) })
				end
			end
		end
		self:set(i, A, { t = "table", items = items, templateKeys = templateKeys })
	elseif op == OP.SETLIST then
		liftSetList(self, i, A, B, C)
	elseif op == OP.GETVARARGS then
		if B == 0 then
			self:set(i, A, { t = "vararg", multret = true })
		elseif B == 2 then
			self:set(i, A, { t = "vararg" })
		else
			self:setMulti(i, range(A, A + B - 2), { t = "vararg", multret = true })
		end
	else
		return false
	end
	return true
end

-- resolve register references inside a collapsed value-region tree
function Lifter:liftPseudo(i)
	local counts = {}
	local hasPower = false
	local function count(e)
		if type(e) ~= "table" then
			return
		end
		if e.t == "regref" then
			counts[e.r] = (counts[e.r] or 0) + 1
			return
		elseif e.t == "bin" and e.op == "^" then
			hasPower = true
		elseif e.t == "closure" and self.mode == "main" and (i.target == nil
			or (i.defUses and i.defUses[i.target] and #i.defUses[i.target] > 0)) then
			-- A collapsed value region prints its closures at the pseudo-instruction.
			recordClosure(self.p, i.pc, e.proto)
		end
		for k, v in e do
			if k ~= "t" and type(v) == "table" then
				count(v)
			end
		end
	end
	count(i.tree)
	local crConstRegs = nil -- v16k fix_k (CR v7): exponent registers that are constants of the source (O0)
	-- v16k fix_k (CR): a power inside the region whose base (POWK: fast-path constant exponent) or O1/O2 exponent is
	-- a register read at the region's start: the region was lifted before def-use analysis, this pseudo
	-- instruction has the register's definitions -- bind it like Lifter:lift1 (before any read is resolved)
	if hasPower and self:o1Evidence() then
		local function scanPow(e)
			if e.t == "bin" and e.op == "^" then
				local l, r = e.l, e.r
				if l.t == "regref" and r.t == "k" and r.kind == "number" and (r.v == 2 or r.v == 0.5 or r.v == 3)
					and self:constReg(i, l.r) then
					self:bindNonConst(i, l.r)
				end
				if r.t == "regref" then
					local isConst, kv = self:constReg(i, r.r)
					if isConst and (kv == nil or kv == 2 or kv == 0.5 or kv == 3) then
						self:bindNonConst(i, r.r)
					end
				end
			end
			for k, v in e do
				if k ~= "t" and type(v) == "table" then
					scanPow(v)
				end
			end
		end
		scanPow(i.tree)
	elseif hasPower then
		-- v16k fix_k (CR v7): O0 -- an exponent register read at the region's start (a local) with a fast value that is
		-- no compile-time constant of the source is bound like Lifter:lift1 (rev_fix_k R15 A32V05); a constant one is
		-- noted for the dispatch printer (resolve below)
		local function scanPow0(e)
			if e.t == "bin" and e.op == "^" then
				local l, r = e.l, e.r
				local kv
				if r.t == "regref" then
					kv = self:constValue(i, r.r)
				elseif r.t == "k" and r.kind == "number" then
					kv = r.v
				end
				if (kv == 2 or kv == 0.5 or kv == 3) and not self.chunk.csDispatchAll
					and l.t == "regref" and self:constReg(i, l.r) and not self:crSourceConst(i, l.r, 2) then
					self:bindNonConst(i, l.r)
				end
				if r.t == "regref" and (kv == 2 or kv == 0.5 or kv == 3) then
					local reg = r.r
					if self.chunk.csDispatchAll then
						self:bindNonConst(i, reg)
					elseif not Lifter.constTree(l)
						and not (l.t == "regref" and self:constReg(i, l.r) and self:crSourceConst(i, l.r, 2)) then
						if self:crSourceConst(i, reg, 2) then
							crConstRegs = crConstRegs or {}
							crConstRegs[reg] = true
						else
							self:bindNonConst(i, reg)
						end
					end
				end
			end
			for k, v in e do
				if k ~= "t" and type(v) == "table" then
					scanPow0(v)
				end
			end
		end
		scanPow0(i.tree)
	end
	local cache = {}
	local function resolve(e, conditional)
		if e.t == "regref" then
			local c = cache[e.r]
			if not c then
				c = self:get(e.r, conditional)
				if counts[e.r] > 1 and not isSimple(c) then
					self:emit({ t = "assign", targets = { Reg(e.r) }, values = { c }, pc = i.pc },
						{ side = summarize(c, nil, self.known).side, writes = { [e.r] = true } })
					c = Reg(e.r)
				end
				cache[e.r] = c
			end
			-- v16j: a copy made inside the region keeps its evaluation position (regress RD007)
			if e.copied and c.t == "reg" and not c.seq then
				return { t = "reg", r = c.r, copied = true }
			end
			return c
		elseif e.t == "ife" then
			return IfE(resolve(e.c, conditional), resolve(e.a, true), resolve(e.b, true))
		elseif e.t == "bin" then
			local l = resolve(e.l, conditional)
			-- v16k fix_k (CQ): a constant `^` base read at the region's start (O0 code, see Lifter:lift1); on a copy of
			-- the resolved register node (it is shared by the region's other reads)
			local er = e.r
			-- v16k fix_k (CR v7): or an exponent register that is a constant of the source (scanPow0)
			local crR = e.op == "^" and er.t == "regref" and crConstRegs and crConstRegs[er.r]
			if e.op == "^" and e.l.t == "regref" and l.t == "reg" and (crR or (er.t == "k" and er.kind == "number"
				and (er.v == 2 or er.v == 0.5 or er.v == 3))) and not self:o1Evidence() then
				local ce = self:constExprOf(i, e.l.r)
				if ce then
					l = table.clone(l)
					l.cqConst = ce
				end
			end
			local rr = resolve(e.r, conditional or e.op == "and" or e.op == "or")
			-- v16k fix_k (CR v7): such an exponent printed as a dispatch variable prints its constant expression
			if crR and rr.t == "reg" then
				local ce = self:constExprOf(i, er.r)
				if ce then
					rr = table.clone(rr)
					rr.cqConst = ce
				end
			end
			-- v16k fix_close (DA): a value region's comparison (Lifter:cond, operands read as regrefs) is built before its
			-- operands have evaluation positions; they have them now: print the source orientation as Lifter:cond does
			if e.op == "<=" or e.op == "<" then
				local sl, sr = Lifter.firstSeq(l, 0), Lifter.firstSeq(rr, 0)
				if sl and sr then
					local c = sr < sl and Bin(e.op == "<=" and ">=" or ">", rr, l) or Bin(e.op, l, rr)
					c.srcOrder = true
					return c
				end
			end
			return Bin(e.op, l, rr)
		elseif e.t == "un" then
			return Un(e.op, resolve(e.e, conditional))
		end
		local copy = {}
		for k, v in e do
			if type(v) == "table" and k ~= "caps" then
				if v.t then
					copy[k] = resolve(v, conditional)
				else
					local arr = {}
					for n, x in v do
						if type(x) == "table" and x.t then
							arr[n] = resolve(x, conditional)
						elseif type(x) == "table" and (x.v or x.k) then
							arr[n] = { k = x.k and resolve(x.k, conditional), v = resolve(x.v, conditional), positional = x.positional }
						else
							arr[n] = x
						end
					end
					copy[k] = arr
				end
			else
				copy[k] = v
			end
		end
		return copy
	end
	if i.target == nil then
		-- v16: de-inlined call whose result is not used
		self:emit({ t = "callstmt", call = resolve(i.tree, false), pc = i.pc })
		return true
	end
	self:set(i, i.target, simplify(resolve(i.tree, false), false))
	return true
end end --[[v16k integ (kH): close H3]]

do (function(...) ----------------------------------------------------------------------------------------------------
-- Evaluation-order verification: inlined impure expressions must be evaluated in original order.
----------------------------------------------------------------------------------------------------
local STMT_ORDER -- stmtOrder, assigned below
-- v16j: operators whose operands Luau's compiler reads straight from a local's register when the instruction runs
local LATE_OPS = { ["+"] = true, ["-"] = true, ["*"] = true, ["/"] = true, ["//"] = true, ["%"] = true, ["^"] = true,
	["=="] = true, ["~="] = true, ["<"] = true, ["<="] = true, [">"] = true, [">="] = true }
-- v16j: a register value with an evaluation position of its own (`seq`: a MOVE of a register captured by
-- reference, read at the MOVE) is printed as that local. Where the local is an operand that Luau reads straight
-- from its register -- arithmetic / comparison operands, index object and key, a constructor key (stored after its
-- value), the object of a method call (NAMECALL is emitted after the arguments), the object and key of a store --
-- the printed code reads it only when that instruction runs, after the other operands: it is ordered there, so a
-- call among them that changes the variable makes the copy a statement (regress RD008)
local function isCopyLeaf(x, store)
	if type(x) ~= "table" or x.seq == nil then
		return false
	end
	if x.t == "reg" then
		return true
	end
	-- v16k fix_k (CS): in the second order check (Lifter.csLateMode, liftBlock) an upvalue read that another closure
	-- can write is read late as well: recompiled at O2 the printed function may be inlined into the upvalue's owner,
	-- where the upvalue is a register read in place (gen_r5b R5B_NEW6)
	local cs = Lifter.csLate
	if x.t == "upval" and cs ~= nil and Lifter.upvalShared(cs, x.i) then
		if Lifter.csLateMode ~= true then
			Lifter.csMaybe = true -- v16k fix_k (CS v8): the late pass can differ here
			return false
		end
		if store and #store.targets == 1 and #store.values == 1 then
			local tg = store.targets[1]
			if x == tg.obj and tg.key.t == "k" and type(tg.key.v) == "string"
				and Lifter.directFieldReceiver(cs, x.i) then
				return false
			end
		end
		Lifter.csLateLeaves[x] = true -- v16k fix_k (CS v5): moved late (findLateViolation)
		return true
	end
	return false
end
-- closureWrittenSet follows transitive SETUPVALs. Also require a completed,
-- structured analysis for each capturing child; decline forwarded cells and
-- restored inline bodies rather than relying on incomplete write information.
local function readOnlyFastcallCopy(a)
	local cs = Lifter.csLate
	if not cs or not CLOSURE_WRITTEN or a.t ~= "reg" or not a.seq or CLOSURE_WRITTEN[a.r] then
		return false
	end
	if not cs.knownCaptors then
		local chunk = cs.chunk
		local sites = Lifter.closureSites(chunk).byParent
		local known = {}
		for _, site in sites[cs.p.id] do
			local q = chunk.protos[site.child]
			for _, cap in site.caps do
				if cap.a == 1 then
					known[cap.b] = known[cap.b] ~= false and q ~= nil and not q.failed and q.structErrors == 0
						and #site.caps == q.nups and not chunk.inlineCallers[q.id] and #sites[q.id] == 0
				end
			end
		end
		cs.knownCaptors = known
	end
	return cs.knownCaptors[a.r] == true
end

-- v16i: `parent` = nearest enclosing value that has an evaluation order (seq); recorded as e.orderParent so a
-- violation can write out the outermost late value instead of a piece of it (findOrderViolation)
local function evalOrder(e, list, parent)
	if type(e) ~= "table" then
		return
	end
	local t = e.t
	local me = e.seq and e or parent
	-- v16k fix-r4a: also the SETLIST stand-in (rawcall): its arguments run in order like any call's; they were never
	-- order-checked (regress R4A_H1)
	if t == "call" or t == "rawcall" then
		local lateObj = e.obj and e.method and isCopyLeaf(e.obj)
		if e.obj and not lateObj then
			evalOrder(e.obj, list, me)
		end
		if e.fn and not e.fastcall then
			evalOrder(e.fn, list, me)
		end
		-- v16k fix_k (CS): in the second order check a builtin FASTCALL reads arguments that are locals from their
		-- registers when it runs (once O2 inlining removed a call among them)
		-- v16k fix_k (CS v9): outside the late pass the arguments are walked in order exactly as before
		if Lifter.csLateMode ~= true then
			if Lifter.csLate and Lifter.fastcallLike(e) then
				Lifter.csMaybe = true -- v16k fix_k (CS v8): the late pass can reorder these arguments
			end
			if e.lateCopy and readOnlyFastcallCopy(e.args[1]) then
				-- The first argument is a read-only REF copy. Keep its real
				-- position in the FASTCALL replay below, not a second, earlier read.
				evalOrder(e.args[2], list, me)
			else
				for _, a in e.args do
					evalOrder(a, list, me)
				end
			end
		elseif not Lifter.fastcallLike(e) then
			for _, a in e.args do
				evalOrder(a, list, me)
			end
		else
			-- (a register copy only when a closure can write the register's cell: CLOSURE_WRITTEN)
			local late = nil
			for _, a in e.args do
				if isCopyLeaf(a) and (a.t ~= "reg" or (CLOSURE_WRITTEN ~= nil and CLOSURE_WRITTEN[a.r] == true)) then
					Lifter.csLateLeaves[a] = true -- v16k fix_k (CS v5): moved late (findLateViolation)
					late = late or {}
					table.insert(late, a)
				else
					evalOrder(a, list, me)
				end
			end
			if late then
				for _, a in late do
					evalOrder(a, list, me)
				end
			end
		end
		-- v16k fix-r4a: FASTCALL1/2/2K/3 read an argument that is a local straight from its register when they run,
		-- after every argument was evaluated; the printed call (same builtin, same arguments) compiles the same way,
		-- while the state-machine fallback reads a register captured by reference (`box.v`) in argument order. A copy
		-- (MOVE of such a register) is ordered at both positions: nothing between them may run code (regress R4A_C6)
		if e.fastcall == "n" then
			for _, a in e.args do
				if isCopyLeaf(a) then
					evalOrder(a, list, me)
				end
			end
		end
		-- v16k fix-r4a: a builtin call (FASTCALL) loads its function after the arguments, in the original and in the
		-- recompiled printed call; with getfenv/setfenv that load is an environment lookup and must not be ordered
		-- before them (it forced the arguments into statements / table.pack; regress R4A_C1)
		if e.fn and e.fastcall then
			evalOrder(e.fn, list, me)
		end
		if lateObj then
			evalOrder(e.obj, list, me)
		end
	elseif t == "index" or (t == "bin" and LATE_OPS[e.op]) then
		local a, b = e.obj, e.key
		if t == "bin" then
			a, b = e.l, e.r
		end
		local la, lb = isCopyLeaf(a), isCopyLeaf(b)
		if not la then
			evalOrder(a, list, me)
		end
		if not lb then
			evalOrder(b, list, me)
		end
		if la then
			evalOrder(a, list, me)
		end
		if lb then
			evalOrder(b, list, me)
		end
	elseif t == "bin" then
		evalOrder(e.l, list, me)
		evalOrder(e.r, list, me)
	elseif t == "un" then
		evalOrder(e.e, list, me)
	elseif t == "ife" then
		evalOrder(e.c, list, me)
		evalOrder(e.a, list, me)
		evalOrder(e.b, list, me)
	elseif t == "table" then
		for _, it in e.items do
			local lk = it.k and isCopyLeaf(it.k)
			if it.k and not lk then
				evalOrder(it.k, list, me)
			end
			evalOrder(it.v, list, me)
			if lk then
				evalOrder(it.k, list, me)
			end
		end
	elseif t == "method" then
		evalOrder(e.obj, list, me)
	elseif t == "iife" then
		for _, st in e.stmts do
			for _, x in STMT_ORDER(st) do
				table.insert(list, x)
			end
		end
		evalOrder(e.value, list, me)
	end
	if e.seq then
		e.orderParent = parent
		table.insert(list, e)
	end
end

local function stmtOrder(s)
	local list = {}
	if s.t == "assign" then
		local late = {}
		for _, tg in s.targets do
			if tg.t == "index" then
				for _, x in { tg.obj, tg.key } do
					if isCopyLeaf(x, s) then
						table.insert(late, x) -- v16j: read by the store (regress RD008)
					else
						evalOrder(x, list)
					end
				end
			end
		end
		for _, v in s.values do
			evalOrder(v, list)
		end
		for _, x in late do
			evalOrder(x, list)
		end
	elseif s.t == "callstmt" then
		evalOrder(s.call, list)
	elseif s.t == "return" then
		for _, v in s.values do
			evalOrder(v, list)
		end
	end
	return list
end

STMT_ORDER = stmtOrder
local function findOrderViolation(list)
	-- v16j: one pass (the whole-block check in liftBlock passes long lists): the first j that has an earlier
	-- element i with a larger seq where one of the two has side effects, then the first such i -- the same pair
	-- the former all-pairs scan found (same results). maxAll / maxSide = largest seq so far of any / of a
	-- side-effecting element
	local maxAll, maxSide = -math.huge, -math.huge
	for j = 1, #list do
		local b = list[j]
		local bs = b.seq
		if maxSide > bs or (b.seqSide and maxAll > bs) then
			for i = 1, j - 1 do
				local a = list[i]
				if a.seq > bs and (a.seqSide or b.seqSide) then
					-- write out the value that ran too late at its own position (its definition point); falling back to
					-- the enclosing value only if that definition is unknown
					-- v16i: rather the outermost enclosing value that still ran before a (it contains b, so b is then
					-- evaluated in time too): `local v = math.floor(x / 2)` instead of splitting the call apart
					local x, guard = b, 0
					while x.orderParent and x.orderParent.seq and x.orderParent.seq < a.seq and guard < 64 do
						x = x.orderParent
						guard += 1
					end
					return x.seq, x.outer, x -- v16k fix_close: + the value itself (findOrderViolations)
				end
			end
		end
		if bs > maxAll then
			maxAll = bs
		end
		if b.seqSide and bs > maxSide then
			maxSide = bs
		end
	end
	return nil
end

-- v16k fix_k (CS v5): does evaluating e run a call (a call, a raw call or an inlined function body anywhere in it)?
-- Metamethods do not count (see findLateViolation); unknown node kinds do
Lifter.CS_NO_CALL = { k = true, reg = true, regref = true, upval = true, global = true, closure = true, vararg = true,
	self = true, outerlocal = true } -- v16k fix_k (CS v10): a Lifter field, no chunk-level local
function Lifter.hasCall(e)
	if type(e) ~= "table" then
		return false
	end
	local t = e.t
	if Lifter.CS_NO_CALL[t] then
		return false
	elseif t == "bin" then
		return Lifter.hasCall(e.l) or Lifter.hasCall(e.r)
	elseif t == "un" then
		return Lifter.hasCall(e.e)
	elseif t == "index" then
		return Lifter.hasCall(e.obj) or Lifter.hasCall(e.key)
	elseif t == "ife" then
		return Lifter.hasCall(e.c) or Lifter.hasCall(e.a) or Lifter.hasCall(e.b)
	elseif t == "method" then
		return Lifter.hasCall(e.obj)
	elseif t == "table" then
		for _, it in e.items do
			if Lifter.hasCall(it.k) or Lifter.hasCall(it.v) then
				return true
			end
		end
		return false
	end
	return true -- call, rawcall, iife, anything else
end
Lifter.csLateLeaves = {}
-- v16k fix_k (CS v5): the second order check's violation (list = the late order of a statement or of the block's
-- extra values): a late leaf b (Lifter.csLateLeaves) evaluated after an element a that started after b's original
-- read (a.seq > b.seq) and contains a call -- a call that can write b's cell then runs before b is read. Only the
-- leaves move between the two orders, so every new inversion pairs a leaf with an element it moved past; inversions
-- against metamethod-only effects are not cross-O call hazards. Same write-out choice as findOrderViolation
function Lifter.findLateViolation(list)
	local leaves = Lifter.csLateLeaves
	for j = 2, #list do
		local b = list[j]
		if leaves[b] then
			local bs = b.seq
			for i = 1, j - 1 do
				local a = list[i]
				if a.seq > bs and Lifter.hasCall(a) then
					local x, guard = b, 0
					while x.orderParent and x.orderParent.seq and x.orderParent.seq < a.seq and guard < 64 do
						x = x.orderParent
						guard += 1
					end
					return x.seq, x.outer
				end
			end
		end
	end
	return nil
end


do (function(...) ----------------------------------------------------------------------------------------------------
-- Boolean / conditional expression simplification (exact semantics)
-- condCtx = the result is only used for its truthiness
----------------------------------------------------------------------------------------------------
local COMPARE = { ["=="] = true, ["~="] = true, ["<"] = true, ["<="] = true, [">"] = true, [">="] = true }

local function isBoolExpr(e)
	if e.t == "k" then
		return e.kind == "boolean"
	elseif e.t == "un" then
		return e.op == "not"
	elseif e.t == "bin" then
		if COMPARE[e.op] then
			return true
		end
		if e.op == "and" or e.op == "or" then
			return isBoolExpr(e.l) and isBoolExpr(e.r)
		end
	end
	return false
end

local function isTrueK(e)
	return e.t == "k" and e.kind == "boolean" and e.v == true
end
local function isFalseK(e)
	return e.t == "k" and e.kind == "boolean" and e.v == false
end

local function eqExpr(a, b)
	if a == b then
		return true
	end
	if type(a) ~= "table" or type(b) ~= "table" or a.t ~= b.t then
		return false
	end
	for k, v in a do
		if k ~= "seq" and k ~= "outer" and k ~= "seqSide" and k ~= "orderParent" and k ~= "copied" and k ~= "srcOrder"
			and k ~= "kseq" then -- v16k fix_close (DA): orientation marks, not values
			local w = b[k]
			if type(v) == "table" then
				if not eqExpr(v, w) then
					return false
				end
			elseif v ~= w then
				return false
			end
		end
	end
	for k in b do
		if a[k] == nil and k ~= "seq" and k ~= "outer" and k ~= "seqSide" and k ~= "orderParent" and k ~= "copied"
			and k ~= "srcOrder" and k ~= "kseq" then -- v16k fix_close (DA): both directions (review R8)
			return false
		end
	end
	return true
end

-- v16k fix_k (BI): negate, its helpers, constTruth, foldCompare and the simplify rules are used only here: one block
-- keeps them out of the chunk's locals (Luau allows 200; the composed build is at the limit). simplify is declared above
do
	-- v16k fix_k (BI): `negate` is the wrapper defined after negateCore (it keeps evaluation positions)
	local negate
	local function negateCore(e, condCtx)
		if e.t == "k" and e.kind == "boolean" then
			return K(not e.v, "boolean")
		elseif e.t == "un" and e.op == "not" then
			if condCtx or isBoolExpr(e.e) then
				return e.e
			end
		elseif e.t == "bin" then
			if e.op == "==" then
				return Bin("~=", e.l, e.r)
			elseif e.op == "~=" then
				return Bin("==", e.l, e.r)
			elseif condCtx and (e.op == "and" or e.op == "or") then
				local nl, nr = negate(e.l, true), negate(e.r, true)
				local function cost(x)
					return (x.t == "un" and x.op == "not") and 1 or 0
				end
				if cost(nl) + cost(nr) < 2 then
					return Bin(e.op == "and" and "or" or "and", nl, nr)
				end
			end
		end
		return Un("not", e)
	end

	-- v16k fix_k (BI): r replaces e (it stands for e's value and evaluates e's code). Lifter:get stamped an evaluation
	-- position (seq / seqSide / outer) on e when it consumed e as a pending value; findOrderViolation only orders
	-- nodes that carry one, so a rebuilt node without it would let e's code (a call absorbed by a value region, an
	-- __eq comparison) move after a later call (BI). Returns r with e's position (on a copy: r may be one of e's own
	-- operands). r is returned as it is when nothing is lost: e has no position, r is e or still contains e as an
	-- operand, r is a constant (no code runs), or r carries a position of its own (it is a consumed value whose code
	-- ran there; the rules only drop pure wrappers around it: `not`, and / or, if-expression, constants)
	local function carrySeq(e, r)
		if not e.seq or r == e or r.seq ~= nil or r.t == "k" then
			return r
		end
		if r.e == e or r.l == e or r.r == e or r.c == e or r.a == e or r.b == e then
			return r
		end
		local c = table.clone(r)
		c.seq, c.seqSide, c.outer = e.seq, e.seqSide, e.outer
		return c
	end
	negate = function(e, condCtx)
		return carrySeq(e, negateCore(e, condCtx))
	end

	-- constant truthiness: true / false, nil if unknown
	local function constTruth(e)
		if e.t == "k" then
			if e.kind == "nil" then
				return false
			elseif e.kind == "boolean" then
				return e.v
			end
			return true
		end
		return nil
	end

	local function foldCompare(e)
		if e.t ~= "bin" or not COMPARE[e.op] or e.l.t ~= "k" or e.r.t ~= "k" then
			return nil
		end
		local a, b = e.l, e.r
		if e.op == "==" or e.op == "~=" then
			if a.kind == "vector" or b.kind == "vector" then
				return nil
			end
			local eq = a.kind == b.kind and a.v == b.v
			if e.op == "==" then
				return eq
			end
			return not eq
		end
		if a.kind == "number" and b.kind == "number" then
			if e.op == "<" then
				return a.v < b.v
			elseif e.op == "<=" then
				return a.v <= b.v
			elseif e.op == ">" then
				return a.v > b.v
			end
			return a.v >= b.v
		end
		return nil
	end

	local simp
	-- v16k fix_k (BI): the rules; `simplify` (the wrapper below) keeps evaluation positions (carrySeq)
	local function simplifyCore(e, condCtx)
		local folded = foldCompare(e)
		if folded ~= nil then
			return K(folded, "boolean")
		end
		if e.t == "un" and e.op == "not" then
			local inner = simp(e.e, true)
			local ct = constTruth(inner)
			if ct ~= nil then
				return K(not ct, "boolean")
			end
			return negate(inner, condCtx)
		end
		if e.t == "bin" and (e.op == "and" or e.op == "or") then
			-- the left operand may itself become the result, so it keeps value semantics unless condCtx
			local l = simp(e.l, condCtx)
			local ct = constTruth(l)
			if ct ~= nil then
				if e.op == "and" then
					if ct then
						return simp(e.r, condCtx)
					end
					return l
				end
				if ct then
					return l
				end
				return simp(e.r, condCtx)
			end
			return Bin(e.op, l, simp(e.r, condCtx))
		end
		if e.t ~= "ife" then
			return e
		end
		local c = simp(e.c, true)
		local ct = constTruth(c)
		if ct ~= nil then
			return simp(ct and e.a or e.b, condCtx)
		end
		local a = simp(e.a, condCtx)
		local b = simp(e.b, condCtx)
		-- v16k fix_k (BI): the swapped condition keeps the position of a consumed `not` / `~=` value (an __eq comparison
		-- runs code itself)
		if c.t == "un" and c.op == "not" then
			c, a, b = carrySeq(c, c.e), b, a
		elseif c.t == "bin" and c.op == "~=" then
			c, a, b = carrySeq(c, Bin("==", c.l, c.r)), b, a
		end
		if a.t == "ife" and eqExpr(a.b, b) then
			return simp(IfE(Bin("and", c, a.c), a.a, b), condCtx)
		end
		if b.t == "ife" and eqExpr(b.a, a) then
			return simp(IfE(Bin("or", c, b.c), a, b.b), condCtx)
		end
		if isTrueK(a) and isFalseK(b) then
			if condCtx or isBoolExpr(c) then
				return c
			end
			return Un("not", negate(c, false))
		end
		if isFalseK(a) and isTrueK(b) then
			return negate(c, condCtx)
		end
		if isFalseK(a) then
			return Bin("and", negate(c, condCtx), b)
		end
		if isTrueK(b) then
			return Bin("or", negate(c, condCtx), a)
		end
		if isFalseK(b) and (condCtx or isBoolExpr(c)) then
			return Bin("and", c, a)
		end
		if isTrueK(a) and (condCtx or isBoolExpr(c)) then
			return Bin("or", c, b)
		end
		-- if c then (x or y) else y  ==>  c and x or y
		if a.t == "bin" and a.op == "or" and eqExpr(a.r, b) then
			return Bin("or", Bin("and", c, a.l), b)
		end
		return IfE(c, a, b)
	end
	simp = function(e, condCtx)
		return carrySeq(e, simplifyCore(e, condCtx)) -- v16k fix_k (BI)
	end

	-- #232: simplifyCore normalizes a surviving if-expression to `==` (Luau compiles `if x ~= nil then A else B` with
	-- the `== nil` edge taken), so a nil guard prints with its arms reversed. Only the outermost value-context result
	-- is restored to `x ~= nil` when the nil outcome is a constant and the other a non-constant, non-chained value.
	-- Nested if-expressions keep `==`, so the and / or / elseif folds above always compare the normalized arms.
	-- The operands keep their order and the condition keeps its evaluation position (carrySeq)
	local function preferNilGuard(r)
		local c, a, b = r.c, r.a, r.b
		if c.t ~= "bin" or c.op ~= "==" or a.t ~= "k" or b.t == "k" or b.t == "ife" or eqExpr(a, b) then
			return r
		end
		local l, rr = c.l, c.r
		local lNil, rNil = l.t == "k" and l.kind == "nil", rr.t == "k" and rr.kind == "nil"
		if not ((lNil and rr.t ~= "k") or (rNil and l.t ~= "k")) then
			return r
		end
		return carrySeq(r, IfE(carrySeq(c, Bin("~=", l, rr)), b, a))
	end
	simplify = function(e, condCtx)
		local r = simp(e, condCtx)
		if not condCtx and r.t == "ife" then
			return preferNilGuard(r)
		end
		return r
	end
end

do (function(...) ----------------------------------------------------------------------------------------------------
-- Value regions: a forward-only DAG of blocks that computes a single register T and merges at M.
-- They come from `a and b or c`, comparisons used as values, and if-expressions.
----------------------------------------------------------------------------------------------------
local REGION_OK_OPS = {}
for _, n in { "LOADNIL", "LOADB", "LOADN", "LOADK", "LOADKX", "MOVE", "GETGLOBAL", "GETUPVAL", "GETIMPORT",
	"GETTABLE", "GETTABLEKS", "GETTABLEN", "NEWCLOSURE", "DUPCLOSURE", "CAPTURE", "NAMECALL", "CALL", "ADD", "SUB",
	"MUL", "DIV", "MOD", "POW", "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK", "AND", "OR", "ANDK", "ORK", "CONCAT",
	"NOT", "MINUS", "LENGTH", "NEWTABLE", "DUPTABLE", "SETTABLE", "SETTABLEKS", "SETTABLEN", "SETLIST", "GETVARARGS",
	"SUBRK", "DIVRK", "IDIV", "IDIVK", "JUMP", "JUMPX", "JUMPIF", "JUMPIFNOT", "JUMPIFEQ", "JUMPIFLE", "JUMPIFLT",
	"JUMPIFNOTEQ", "JUMPIFNOTLE", "JUMPIFNOTLT", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS", "NOP",
	"BREAK", "COVERAGE", "FASTCALL", "FASTCALL1", "FASTCALL2", "FASTCALL2K", "FASTCALL3", "NATIVECALL" } do
	REGION_OK_OPS[OP[n]] = true
end

local MARK = { t = "mark" }

-- v16j: registers captured by reference anywhere in p (CAPTURE instructions stay in p.code when regions collapse)
local function refCapAll(p)
	local set = p.refCapAll
	if not set then
		set = {}
		for _, i in p.code do
			if i.op == OP.CAPTURE and i.a == 1 then
				set[i.b] = true
			end
			if i.capRefs then
				for r in i.capRefs do
					set[r] = true
				end
			end
		end
		p.refCapAll = set
	end
	return set
end
-- v16k fix_k: per-instruction register sets of the code as collapseValueRegions sees it (a collapsed region is its
-- pseudo instruction), bit r % 32 of word r // 32 + 1. live = r is read on some path from the instruction start
-- before it is written (backward); open = a closure made by an executed CAPTURE REF / region capRefs shares r's
-- cell and no CLOSEUPVALS covering r ran since (forward; buildBlocks' captureOpenAt relation, which does not exist
-- yet). Each is built on first use and kept for the whole collapseValueRegions call (p.regionFlow is reset there):
-- collapsing a region afterwards only removes reads of its temporaries, which were dead after it, and moves the
-- captures of its closures to its pseudo instruction (same state after it), so the sets stay over-approximations
local tryValueRegion do --[[v16k integ (kH): open H4]] local function regionFlow(p, which)
	local F = p.regionFlow
	if not F then
		F = flowGraph(p)
		p.regionFlow = F
	end
	local set = F[which]
	if set then
		return F, set
	end
	if which == "live" then
		local band, bor, bnot, lshift = bit32.band, bit32.bor, bit32.bnot, bit32.lshift
		local list, n, s1, s2, NW = F.list, F.n, F.s1, F.s2, F.NW
		local size = n * NW
		local function setBit(arr, base, x)
			if x // 32 < NW then
				local w = base + x // 32 + 1
				arr[w] = bor(arr[w], lshift(1, x % 32))
			end
		end
		local gen, kill, live = table.create(size, 0), table.create(size, 0), table.create(size, 0)
		for k, i in list do
			local base = (k - 1) * NW
			local reads, writes = readsWrites(i)
			for _, x in writes do
				setBit(kill, base, x)
			end
			for _, x in reads do
				setBit(gen, base, x)
			end
		end
		local changed = true
		while changed do
			changed = false
			for k = n, 1, -1 do
				local base, a, b = (k - 1) * NW, s1[k], s2[k]
				for w = 1, NW do
					local out = 0
					if a < 0 or b < 0 then
						out = 0xFFFFFFFF
					else
						if a > 0 then
							out = live[(a - 1) * NW + w]
						end
						if b > 0 then
							out = bor(out, live[(b - 1) * NW + w])
						end
					end
					local v = bor(gen[base + w], band(out, bnot(kill[base + w])))
					if v ~= live[base + w] then
						live[base + w] = v
						changed = true
					end
				end
			end
		end
		set = live
	else
		set = openSets(F)
	end
	F[which] = set
	return F, set
end
local function flowHas(p, which, pc, r)
	local F, set = regionFlow(p, which)
	return setHas(p, F, set, pc, r)
end
-- r is read on some path from pc (pc included) before it is written
local function liveAt(p, pc, r)
	return flowHas(p, "live", pc, r)
end
-- a closure that shares r's cell can exist when the instruction at pc starts
local function openAt(p, pc, r)
	return refCapAll(p)[r] == true and flowHas(p, "open", pc, r)
end
-- v16j: a value region would print a copy (MOVE, e.g. an inlined argument) of a register captured by reference as
-- the local itself, in an operand that Luau reads from the local's register only when the instruction runs (after
-- the other operands; see LATE_OPS): if another operand can run code, that code could change the variable first.
-- Such regions stay statements, where the copy is ordered (regress RD008)
local runsShared local function lateCopyHazard(p, tree) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k perf_c1: no by-reference capture in p -> no operand is a copy -> false (the walk below has no effects)
	if next(refCapAll(p)) == nil then
		return false
	end
	local function copy(x)
		return type(x) == "table" and x.t == "regref" and x.copied and refCapAll(p)[x.r] == true
	end
	local runs = runsShared if not runs then function runs(x)
		return summarize(x).side
	end runsShared = runs end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	local seen = {}
	local function walk(e)
		if type(e) ~= "table" or e.t == "closure" or seen[e] then
			return false
		end
		seen[e] = true
		local t = e.t
		if (t == "bin" and LATE_OPS[e.op]) or t == "index" then
			local a, b = e.obj, e.key
			if t == "bin" then
				a, b = e.l, e.r
			end
			if (copy(a) and runs(b)) or (copy(b) and runs(a)) then
				return true
			end
		elseif t == "call" and e.obj and e.method and copy(e.obj) then
			for _, x in e.args do
				if runs(x) then
					return true
				end
			end
		elseif t == "call" and e.fastcall == "n" then
			-- v16k fix-r4a: FASTCALL1/2/2K/3 read a local argument when they run, after the later arguments (see
			-- evalOrder; regress R4A_C6)
			for n, a in e.args do
				if copy(a) then
					for m = n + 1, #e.args do
						if runs(e.args[m]) then
							return true
						end
					end
				end
			end
		elseif t == "table" then
			for _, it in e.items do
				if it.k and copy(it.k) and runs(it.v) then
					return true
				end
			end
		end
		for _, v in e do
			if type(v) == "table" and walk(v) then
				return true
			end
		end
		return false
	end
	return walk(tree)
end

local function containsNode(e, node, seen)
	if e == node then
		return true
	end
	if type(e) ~= "table" then
		return false
	end
	seen = seen or {}
	if seen[e] then
		return false
	end
	seen[e] = true
	for _, v in e do
		if type(v) == "table" and containsNode(v, node, seen) then
			return true
		end
	end
	return false
end

-- containsNode(e, MARK) with a memo of MARK-free nodes for one tryValueRegion call (#99: a long and / or chain checks
-- every suffix, which was quadratic). Expression trees are immutable once built, except table constructors and
-- iife nodes, which gain items after creation; so neither those nor any node containing one is memoized (plain lists
-- such as args are walked but not memoized themselves). Returns found, cacheable.
local function hasMark(e, memo, seen)
	if e == MARK then
		return true, true
	end
	if memo[e] then
		return false, true
	end
	if seen[e] then
		return false, false
	end
	seen[e] = true
	local cacheable = e.t ~= "table" and e.t ~= "iife"
	for _, v in e do
		if type(v) == "table" then
			local found, c = hasMark(v, memo, seen)
			if found then
				return true, true
			end
			if not c then
				cacheable = false
			end
		end
	end
	if cacheable and e.t then
		memo[e] = true
	end
	return false, cacheable
end

-- Counts an embedding of x into a tree the region returns (see the dup checks in walkFrom).
local function hand(handed, x)
	handed[x] = (handed[x] or 0) + 1
	return x
end

local function replaceNode(e, node, with, memo)
	if e == node then
		return with
	end
	if type(e) ~= "table" then
		return e
	end
	memo = memo or {}
	if memo[e] then
		return memo[e]
	end
	local copy = {}
	memo[e] = copy
	for k, v in e do
		copy[k] = type(v) == "table" and replaceNode(v, node, with, memo) or v
	end
	return copy
end

local function treeSize(e, limit)
	local nodes = 0
	local function walk(x)
		nodes += 1
		if nodes > limit then
			return
		end
		for _, v in x do
			if type(v) == "table" then
				if v.t then
					walk(v)
				else
					for _, y in v do
						if type(y) == "table" and y.t then
							walk(y)
						end
					end
				end
			end
		end
	end
	walk(e)
	return nodes
end

local function regionReadFirst(p, M, w)
	local F = p.regionFlow
	if F and F.live then
		return liveAt(p, M, w) -- already built for this call: a lookup
	end
	local found = flowSearch(p, M, function(i)
		local reads, writes = readsWrites(i)
		for _, x in reads do
			if x == w then
				return true
			end
		end
		for _, x in writes do
			if x == w then
				return false
			end
		end
		return nil
	end, 256)
	if found == nil then
		return liveAt(p, M, w) -- long or unusual paths: the liveness sets of this collapseValueRegions call
	end
	return found
end

local function regionCommit(p, j, f, M, T, written, preAssigned, tree)
	local reads, seen = {}, {}
	local capRefs, capVals = nil, nil
	local function collect(e)
		if type(e) ~= "table" then
			return
		end
		if e.t == "regref" then
			if not seen[e.r] then
				seen[e.r] = true
				table.insert(reads, e.r)
			end
			return
		end
		-- v16i: a closure created inside the region captures registers: that is a read (like CAPTURE), and a
		-- by-reference capture makes the register visible to the closure from here on (regress R056)
		if e.t == "closure" then
			for _, c in e.caps do
				if c.kind == "reg" then
					if not seen[c.r] then
						seen[c.r] = true
						table.insert(reads, c.r)
					end
					if c.ref then
						capRefs = capRefs or {}
						capRefs[c.r] = true
					else
						capVals = capVals or {}
						capVals[c.r] = true
					end
				end
			end
		end
		for _, v in e do
			if type(v) == "table" then
				collect(v)
			end
		end
	end
	collect(tree)
	-- v16k deinline2: a captured definition needs a binding, not a value consumed inside this expression.
	for r in written do
		if (capRefs and capRefs[r]) or (capVals and capVals[r]) then
			return false
		end
	end
	local pc2 = f
	while pc2 < M do
		local i = p.code[pc2]
		i.dead = true
		pc2 += i.size
	end
	p.code[j.pc] = { op = -1, pseudo = true, pc = j.pc, size = M - j.pc, target = T, tree = tree, reads = reads,
		capRefs = capRefs, capVals = capVals, a = T, b = 0, c = 0, d = 0, e = 0, preAssigned = preAssigned }
	return true
end

local function regionFinish(p, j, f, M, T, written, unsure, preAssigned, sharedCell, liveTarget, tree)
	if containsNode(tree, MARK) then
		return false
	end
	do
		local span0 = 0
		local q0 = j.pc
		while q0 < M do
			span0 += 1
			q0 += p.code[q0].size
		end
		local limit0 = span0 * 8 + 40
		if treeSize(tree, limit0 + 1) > limit0 then
			return false
		end
	end
	tree = simplify(tree, false)
	-- v16j dispatch: a copy of a ref-captured local read late next to code that can change it (regress RD008)
	if lateCopyHazard(p, tree) then
		return false
	end
	-- v16j merge: the live-target refusal (names) comes after the dispatch check: a region refused for correctness
	-- anyway does not mark p.liveRegionRefused (which only re-runs the analysis, where it would be refused again)
	if liveTarget then
		local function keepsOld(e)
			if e.t == "regref" then
				return e.r == T
			elseif e.t == "ife" then
				return keepsOld(e.a) or keepsOld(e.b)
			elseif e.t == "bin" and (e.op == "and" or e.op == "or") then
				return keepsOld(e.l) or keepsOld(e.r)
			end
			return false
		end
		if not keepsOld(tree) then
			p.liveRegionRefused = true
			return false
		end
	end
	-- reject trees that blew up through duplication (statements are better then)
	local span = 0
	local q = j.pc
	while q < M do
		span += 1
		q += p.code[q].size
	end
	if treeSize(tree, span * 3 + 13) > span * 3 + 12 then
		return false
	end
	-- v16k fix_k: region lifting folds every write above T into the read that consumes it (canInline is always true
	-- in region mode): the store itself disappears, so such a register must be a dead temporary at M. Not when a
	-- closure shares its cell (`if c then y = 5; x = y + 1 else x = 2 end` with y captured by reference: bug K
	-- family), nor when some path from M reads it before writing it (AD: the "temporaries above T" scan stops at
	-- the end of M's block and after 64 instructions, so `... end; if d then return x, y end` was missed): search
	-- every path. Checked last, for regions that are otherwise accepted
	for w in written do
		if w ~= T and (sharedCell(w) or (unsure[w] and regionReadFirst(p, M, w))) then
			return false
		end
	end
	return regionCommit(p, j, f, M, T, written, preAssigned, tree)
end

local function regionOrderChecker()
	-- v16j: consuming every effect is not enough: an inlined callee can reverse its arguments.
	-- Keep instruction-order identities outside the AST, and refuse a value whose evaluation reverses
	-- or duplicates them. Nested pseudo regions were checked before this one (regress CTOR_V12/V13).
	local effectPc = {}
	-- v16k fix-f DB: the effect-order check is incremental. orderLo[x] / orderHi[x] = first / last effect pc of x's
	-- children in evaluation order (orderLo[x] = false: none), computed once per node; x's own pc is read when x is
	-- visited (a value gets its pc after its children were checked). The post-order pc sequence is strictly
	-- increasing exactly when each next part starts after the running last pc -- the decision of the former full
	-- walk, which made a region of N stores into one accumulator O(N^2) (`if c then acc = acc + T.a ... end`). Not
	-- cached: subtrees with a table constructor or an IIFE (items are added after the node exists; the Lifter's
	-- `exact` rule). A value that gets its pc although it is cached already (it was checked inside another value: a
	-- copied initial target) drops every cache.
	local orderLo, orderHi = {}, {}
	local regionKnown = {} -- v16k fix-f DB: exact summaries of the region's values (summarize's `known`)
	local function span(x)
		if not x then
			return nil, nil, false
		end
		local c = orderLo[x]
		local lo, hi, mut = nil, nil, false
		if c then
			lo, hi = c, orderHi[x]
		elseif c == nil then
			local function add(y)
				if not y then
					return
				end
				local l2, h2, m2 = span(y)
				if m2 then
					mut = true
				end
				if l2 then
					if hi and l2 <= hi then
						error({ regionFail = "effect order" })
					end
					lo = lo or l2
					hi = h2
				end
			end
			local t = x.t
			if t == "call" or t == "rawcall" then
				add(x.obj)
				-- v16k fix-r4a: a builtin call (FASTCALL) loads its function after the arguments (see evalOrder)
				if not x.fastcall then
					add(x.fn)
				end
				for _, a in x.args do
					add(a)
				end
				if x.fastcall then
					add(x.fn)
				end
			elseif t == "index" then
				add(x.obj)
				add(x.key)
			elseif t == "bin" then
				add(x.l)
				add(x.r)
			elseif t == "un" then
				add(x.e)
			elseif t == "ife" then
				add(x.c)
				add(x.a)
				add(x.b)
			elseif t == "table" then
				mut = true
				for _, it in x.items do
					add(it.k)
					add(it.v)
				end
			elseif t == "method" then
				add(x.obj)
			elseif t == "iife" then
				mut = true
			end
			if not mut then
				orderLo[x], orderHi[x] = lo or false, hi
			end
		end
		local at = effectPc[x]
		if at then
			if hi and at <= hi then
				error({ regionFail = "effect order" })
			end
			lo = lo or at
			hi = at
		end
		return lo, hi, mut
	end
	local function ordered(e, pc)
		local cached = orderLo[e] ~= nil
		local _, _, mut = span(e)
		local sum = summarize(e, nil, regionKnown)
		if not mut then
			regionKnown[e] = sum
		end
		if (sum.side or sum.mem) and not effectPc[e] then
			effectPc[e] = pc
			if cached then
				orderLo, orderHi = {}, {}
			end
		end
		return sum
	end
	return ordered, regionKnown
end

local function regionWalk(chunk, p, j, leaders, M, T, written, preAssigned, sharedCell, budget, markFree, handed)
	local ordered, regionKnown = regionOrderChecker()
	local function walkFrom(startPc, cur, assigned, tested)
		budget -= 1
		if budget < 0 then
			error({ regionFail = "budget" })
		end
		if startPc == M then
			if not assigned and not preAssigned then
				error({ regionFail = "unassigned path" })
			end
			return hand(handed, cur)
		end
		local L = Lifter.new(chunk, p, "region")
		L.known = regionKnown -- v16k fix-f DB: the region's exact summaries (Lifter:set, Lifter:get)
		local state = { cur = cur, assigned = assigned, uses = 0, sum = summarize(cur, nil, regionKnown) }
		state.tested = tested
		L.regionRead = function(r, conditional)
			if r == T then
				-- v16k fix_k (BM): T's current value is kept outside `pending`, so a read that only some paths
				-- evaluate (an if-expression arm or and / or operand of a nested region, the right operand of
				-- AND / OR) would move its code behind that test: `if F(a) then elseif F(b) and false then elseif
				-- x ~= 3 or F("c") then end` printed F(b) in one arm of `if x == 3 then F("c") else F(b)`. Main mode
				-- writes such a value out first (Lifter:get); a region cannot, so it is refused
				if conditional and (state.sum.side or state.sum.mem) then
					error({ regionFail = "conditional target effect" })
				end
				state.uses += 1
				if state.uses > 1 and not isSimple(state.cur) then
					error({ regionFail = "dup" })
				end
				return hand(handed, state.cur)
			end
			if written[r] and r > T and startPc ~= j.pc then
				error({ regionFail = "temp read before write" })
			end
			-- v16j dispatch: tag a read made through a MOVE (Lifter:lift1 sets copyRead; regress RD007)
			return { t = "regref", r = r, copied = L.copyRead }
		end
		L.regionSet = function(r, e)
			local sum = ordered(e, L.curPc)
			if r == T then
				-- v16j: T is kept outside pending; its old value needs the same dead-effect guard
				-- as an overwritten temporary (regress CTOR_V11/V12).
				if state.uses == 0 and not state.tested and (state.sum.side or state.cur.t == "table") then
					error({ regionFail = "discarded target effect" })
				end
				-- v16k fix_k: a store into a register whose cell a closure shares (sharedCell) is visible to that
				-- closure (it can run before the next store): a path that writes T again would drop the earlier
				-- store from the value. Recompiling never re-creates it: `x = a or f()` into an existing local is
				-- computed in a temporary and moved at the end, constant operands are folded (`x = false or f()`)
				if state.assigned and sharedCell(T) then
					error({ regionFail = "captured target store" })
				end
				-- A region keeps T outside pending, so repeated updates can grow past
				-- the main lifter's register budget. Keep the branch as statements instead.
				if state.assigned and state.uses > 0 and Lifter.overInlineDepth(e) then
					error({ regionFail = "target depth" })
				end
				state.cur = e
				state.sum = sum
				state.assigned = true
				state.uses = 0
				state.tested = nil
				return true
			end
			if r < T then
				error({ regionFail = "write below T" })
			end
			return false
		end
		local q = startPc
		local term = nil
		while q < M do
			local i = p.code[q]
			if (jumpTarget(i) and i.op ~= OP.LOADB) or i.op == OP.RETURN then
				term = i
				break
			end
			if i.op == OP.LOADB and i.c ~= 0 then
				L:lift(i)
				term = i
				break
			end
			if not L:lift(i) then
				error({ regionFail = "op" })
			end
			q += i.size
			if leaders[q] then
				break
			end
		end
		local function noPending()
			for _, pe in L.pending do
				if pe.e.t ~= "self" then
					error({ regionFail = "leftover" })
				end
			end
		end
		if not term then
			noPending()
			return walkFrom(q, state.cur, state.assigned)
		end
		local op = term.op
		if op == OP.JUMP or op == OP.JUMPX or op == OP.LOADB then
			noPending()
			return walkFrom(jumpTarget(term), state.cur, state.assigned)
		end
		if op == OP.RETURN then
			error({ regionFail = "return" })
		end
		local taken, fall = jumpTarget(term), term.pc + term.size
		if (op == OP.JUMPIF or op == OP.JUMPIFNOT) and term.a == T and not L.pending[T] then
			noPending()
			local v = state.cur
			local truthyPc, falsyPc = taken, fall
			if op == OP.JUMPIFNOT then
				truthyPc, falsyPc = fall, taken
			end
			-- #99: the continuing path starts with the tested value v (tested): every return of this block below puts v
			-- into the tree (as the and / or left operand, the if-expression condition, or the value itself), so a
			-- write of T on that path does not discard v's effect. A sub-walk's tree can contain v only through an
			-- embedding counted by hand (regionRead, the value at M, this block's results), so when a walk added
			-- none, its tree has no v and the dup search is skipped
			local h0 = handed[v] or 0
			local tr = walkFrom(truthyPc, v, state.assigned, true)
			local h1 = handed[v] or 0
			local fa = walkFrom(falsyPc, MARK, state.assigned)
			local h2 = handed[v] or 0
			if fa == MARK then
				fa = v
			end
			if tr == v and not hasMark(fa, markFree, {}) then
				if fa == v then
					return hand(handed, v)
				end
				if h2 > h1 and containsNode(fa, v) and not isSimple(v) then
					error({ regionFail = "dup" })
				end
				return Bin("or", hand(handed, v), fa)
			end
			if fa == v and not hasMark(tr, markFree, {}) then
				if h1 > h0 and containsNode(tr, v) and not isSimple(v) then
					error({ regionFail = "dup" })
				end
				return Bin("and", hand(handed, v), tr)
			end
			if not isSimple(v) then
				error({ regionFail = "dup" })
			end
			-- v16k fix_k: an if-expression evaluates its condition into a temporary, not into a shared T
			if sharedCell(T) then
				error({ regionFail = "captured target store" })
			end
			hand(handed, v)
			return IfE(v, replaceNode(tr, MARK, hand(handed, v)), replaceNode(fa, MARK, hand(handed, v)))
		end
		local c = L:cond(term)
		ordered(c, term.pc)
		noPending()
		if not isSimple(state.cur) and state.cur ~= MARK then
			error({ regionFail = "order" })
		end
		local a = walkFrom(taken, state.cur, state.assigned)
		local b = walkFrom(fall, state.cur, state.assigned)
		return IfE(c, a, b)
	end
	return walkFrom(j.pc, { t = "regref", r = T }, false)
end

--[[v16k integ (kH): local ASSIGNS_LOCAL declared at H4]] -- v16j: (p, r, pc) -> the write assigns a live debug local (defined with the block code)
function tryValueRegion(chunk, p, j, leaders, badPc, budgetPc, budgetEnd, budget0)
	local f = j.pc + j.size
	local t = jumpTarget(j)
	if not t or t <= f or (badPc and badPc < t) then
		return false
	end
	-- Only report unconditional blockers; openMulti depends on the preceding instructions.
	local M = t
	local pc = f
	local openMulti = false
	local direct = true
	while pc < M do
		local i = p.code[pc]
		if not i or i.dead then
			return false, pc
		end
		if not REGION_OK_OPS[i.op] and not i.pseudo then
			return false, pc
		end
		-- v16j: an enclosing function used by a nested de-inlined call needs a declaration, not a value
		-- hidden inside the region (regress RDI09_definition_inside_branch)
		if p.keepClosureDefs and p.keepClosureDefs[pc] then
			return false, pc
		end
		-- variable-result values are allowed only when produced and consumed inside the region
		local consumesMulti = (i.op == OP.CALL and i.b == 0) or (i.op == OP.SETLIST and i.c == 0)
		if consumesMulti then
			if not openMulti then
				return false
			end
			openMulti = false
		elseif openMulti then
			return false -- anything between producer and consumer other than argument setup is unexpected
		end
		if i.op == OP.CALL and (i.c == 1 or i.c > 2) then
			return false, pc
		end
		if i.op == OP.GETVARARGS and i.b ~= 2 and i.b ~= 0 then
			return false, pc
		end
		if (i.op == OP.CALL and i.c == 0) or (i.op == OP.GETVARARGS and i.b == 0) then
			openMulti = true
		end
		if (i.op == OP.SETTABLE or i.op == OP.SETTABLEKS or i.op == OP.SETTABLEN or i.op == OP.SETLIST) and not i.ctor then
			return false, pc
		end
		if pc == t then
			direct = true
		end
		local tt = jumpTarget(i)
		if tt then
			if tt <= pc or tt < f then
				return false, pc
			end
			-- With the same merge, the first jump reached straight from f or t
			-- contributes at least its suffix's call count, even within a block.
			if direct and pc == budgetPc and M == budgetEnd then
				return false, nil, M
			end
			direct = false
			if tt > M then
				M = tt
				-- calls(j.pc) includes calls(t). Extending a valid forward DAG cannot
				-- reduce that count, so propagate the suffix's budget failure up the chain.
				if t == budgetPc and M >= budgetEnd then
					return false, nil, M
				end
			end
		end
		pc += i.size
	end
	if M > p.sizecode or pc ~= M or openMulti then
		return false
	end
	-- no outside jumps into the region (only jumps that target [f, M) can matter)
	local byTarget = p.jumpByTarget
	for tt = f, M - 1 do
		local lst = byTarget[tt]
		if lst then
			for _, i in lst do
				if not i.dead and p.code[i.pc] == i and (i.pc < j.pc or i.pc >= M) then
					return false
				end
			end
		end
	end
	-- target register = lowest register written
	local T = math.huge
	local written = {}
	pc = f
	while pc < M do
		local i = p.code[pc]
		for _, w in writesOf(i) do
			written[w] = true
			if w < T then
				T = w
			end
		end
		pc += i.size
	end
	if T == math.huge then
		return false
	end
	-- v16j: with debug info, a region whose target is a live debug local assigns that local on every path, most
	-- likely the source's `if c then x = a else x = b end` (the same bytecode as `x = if c then a else b`): keep the
	-- statements, unless a path keeps / copies the old value (`x = if c then x else y` would print `x = x`), see
	-- regionFinish (style_names SN021, SN028)
	local liveTarget = not p.noLiveRegionRefusal and ASSIGNS_LOCAL and ASSIGNS_LOCAL(p, T, j.pc)
	-- temporaries above T must be dead at M
	local unsure = {} -- v16k fix_k: temporaries this scan does not see overwritten on every path (see regionFinish)
	for w in written do
		if w ~= T then
			local q = M
			local steps = 0
			unsure[w] = true
			while q < p.sizecode and steps < 64 do
				local i = p.code[q]
				if i.dead then
					break
				end
				local reads, writes = readsWrites(i)
				for _, r in reads do
					if r == w then
						return false
					end
				end
				local isWritten = false
				for _, r in writes do
					if r == w then
						isWritten = true
					end
				end
				if isWritten or endsBlock(i) then
					if isWritten and not endsBlock(i) then
						unsure[w] = nil -- v16k fix_k: M's straight-line code overwrites it before any read
					end
					break
				end
				q += i.size
				steps += 1
			end
		end
	end
	-- v16k fix_k: a register whose cell a closure can share while the region runs: captured by reference and still
	-- open when it starts, or captured by reference inside it (no CLOSEUPVALS in regions). Its stores are visible
	-- to that closure, so the region must keep each of them
	local shared = nil
	local function sharedCell(r)
		if not refCapAll(p)[r] then
			return false -- never captured by reference
		end
		if not shared then
			shared = {}
			local q = f
			while q < M do
				local i = p.code[q]
				if i.op == OP.CAPTURE and i.a == 1 then
					shared[i.b] = true
				elseif i.capRefs then
					for x in i.capRefs do
						shared[x] = true
					end
				end
				q += i.size
			end
		end
		return shared[r] == true or openAt(p, j.pc, r)
	end
	-- is T assigned at the tail of the head block (before the first jump)?
	local preAssigned = false
	do
		local s = j.pc
		while s > 0 and not leaders[s] do
			s -= 1
		end
		local list = {}
		local k = s
		while k < j.pc do
			table.insert(list, p.code[k])
			k += p.code[k].size
		end
		for n = #list, 1, -1 do
			local i = list[n]
			if not IGNORED[i.op] then
				local writes = writesOf(i)
				local writesT, allAbove = false, #writes > 0
				for _, w in writes do
					if w == T then
						writesT = true
					elseif w < T then
						allAbove = false
					end
				end
				if writesT then
					preAssigned = true
					break
				elseif not allAbove then
					break
				end
			end
		end
	end

	local budget = budget0 or 120
	local markFree, handed = {}, {} -- #99: hasMark memo; embeddings of each value into returned trees (hand)
	do
		-- number of walkFrom calls needed to enumerate every path (mirrors walkFrom's segmentation)
		local memoCalls = {}
		local function calls(startPc)
			if startPc == M then
				return 1
			end
			local c = memoCalls[startPc]
			if c then
				return c
			end
			local q = startPc
			local term = nil
			while q < M do
				local i = p.code[q]
				if (jumpTarget(i) and i.op ~= OP.LOADB) or i.op == OP.RETURN then
					term = i
					break
				end
				if i.op == OP.LOADB and i.c ~= 0 then
					term = i
					break
				end
				q += i.size
				if leaders[q] then
					break
				end
			end
			local n
			if not term then
				n = 1 + calls(q)
			elseif term.op == OP.RETURN then
				n = 1
			elseif term.op == OP.JUMP or term.op == OP.JUMPX or term.op == OP.LOADB then
				n = 1 + calls(jumpTarget(term))
			else
				n = 1 + calls(jumpTarget(term)) + calls(term.pc + term.size)
			end
			if n > 1000000 then
				n = 1000000
			end
			memoCalls[startPc] = n
			return n
		end
		if calls(j.pc) > budget then
			return false, nil, M
		end
	end
	local ok, tree = pcall(regionWalk, chunk, p, j, leaders, M, T, written, preAssigned, sharedCell, budget, markFree, handed)
	if not ok then
		if type(tree) == "table" and tree.regionFail then
			return false
		end
		error(tree, 0)
	end
	return regionFinish(p, j, f, M, T, written, unsure, preAssigned, sharedCell, liveTarget, tree)
end end --[[v16k integ (kH): close H4]]

do (function(...) ----------------------------------------------------------------------------------------------------
-- v16: de-inlining. With -O2 Luau inlines calls to small local functions: the callee's body is compiled again
-- inside the caller (registers shifted, every `return x` becomes "store into the call's result register and jump
-- to the end", upvalues of the callee become the caller's registers). The local function still exists (its
-- closure instruction). A region that matches the callee's own bytecode instruction by instruction -- registers
-- mapped consistently, same constants, same jump structure -- is replaced by a pseudo instruction `f(args)`.
-- Safety checks: nothing outside jumps into the region, no register written inside it is read after it (except
-- the call's result), the function register is written exactly once (by the closure), argument registers are
-- not overwritten before the callee reads them.
-- Left inlined: calls whose constant arguments were folded into the body (the code differs), callees with
-- nested closures, varargs or multiple live results.
-- v16k deinline2: register-captured stores require a directly matched write immediately before SETUPVAL.
----------------------------------------------------------------------------------------------------
local function constKey(p, idx)
	local k = p.k[idx]
	if not k then
		return "?"
	end
	local t = k.type
	if t == "number" then
		local v = k.value
		if v ~= v then
			-- v16k fix_f (AV): the same constant only with the same bits (sign and payload): a region with `-(0/0)`
			-- must not match a callee body with `0/0` (regress AV08, AV10)
			return "n:nan:" .. string.pack(">d", v)
		elseif v == 0 and 1 / v < 0 then
			return "n:-0"
		end
		return "n:" .. string.format("%.17g", v)
	elseif t == "string" then
		return "s:" .. #k.value .. ":" .. k.value
	elseif t == "boolean" then
		return "b:" .. tostring(k.value)
	elseif t == "nil" then
		return "nil"
	elseif t == "import" then
		return "i:" .. table.concat(importPath(p, k.id), ".")
	elseif t == "table" then
		local parts = {}
		for n, kidx in k.keys or {} do
			local vi = k.values and k.values[n]
			parts[n] = constKey(p, kidx) .. "=" .. ((vi and vi >= 0) and constKey(p, vi) or "-")
		end
		return "t:{" .. table.concat(parts, ",") .. "}"
	elseif t == "vector" then
		return "v:" .. tostring(k.value)
	elseif t == "integer" then
		return "I:" .. tostring(k.negative) .. ":" .. tostring(k.hi) .. ":" .. tostring(k.lo)
	end
	return "?" .. tostring(t)
end

local DI_ALLOWED = {}
for _, n in { "LOADNIL", "LOADB", "LOADN", "LOADK", "LOADKX", "MOVE", "GETGLOBAL", "SETGLOBAL", "GETIMPORT",
	"GETTABLE", "SETTABLE", "GETTABLEKS", "SETTABLEKS", "GETTABLEN", "SETTABLEN", "NAMECALL", "CALL", "JUMP",
	"JUMPBACK", "JUMPX", "JUMPIF", "JUMPIFNOT", "JUMPIFEQ", "JUMPIFLE", "JUMPIFLT", "JUMPIFNOTEQ", "JUMPIFNOTLE",
	"JUMPIFNOTLT", "ADD", "SUB", "MUL", "DIV", "MOD", "POW", "IDIV", "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK",
	"IDIVK", "AND", "OR", "ANDK", "ORK", "SUBRK", "DIVRK", "CONCAT", "NOT", "MINUS", "LENGTH", "NEWTABLE", "DUPTABLE",
	"SETLIST", "FORNPREP", "FORNLOOP", "FORGPREP", "FORGPREP_INEXT", "FORGPREP_NEXT", "FORGLOOP", "FASTCALL",
	"FASTCALL1", "FASTCALL2", "FASTCALL2K", "FASTCALL3", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS" } do
	if OP[n] then
		DI_ALLOWED[OP[n]] = true
	end
end
local DI_K_C = {}
for _, n in { "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK", "IDIVK", "ANDK", "ORK" } do
	DI_K_C[OP[n]] = true
end
local DI_FAST = {}
for _, n in { "FASTCALL", "FASTCALL1", "FASTCALL2", "FASTCALL2K", "FASTCALL3" } do
	DI_FAST[OP[n]] = true
end

-- everything about an instruction except its registers and jump targets
local function insnShape(p, i)
	local op = i.op
	-- CALLFB is CALL with a feedback slot (same semantics; the aux word only changes the size)
	local raw = i.rawop
	if raw == OP.CALLFB then
		raw = nil
	end
	local s = op .. "/" .. tostring(raw)
	if op == OP.LOADB then
		return s .. "/" .. i.b
	elseif op == OP.LOADN then
		return s .. "/" .. i.d
	elseif op == OP.LOADK or op == OP.GETIMPORT or op == OP.DUPTABLE then
		return s .. "/" .. constKey(p, i.d)
	elseif op == OP.LOADKX or op == OP.GETGLOBAL or op == OP.SETGLOBAL or op == OP.GETTABLEKS or op == OP.SETTABLEKS
		or op == OP.NAMECALL then
		return s .. "/" .. constKey(p, i.aux)
	elseif op == OP.GETTABLEN or op == OP.SETTABLEN then
		return s .. "/" .. i.c
	elseif op == OP.CALL then
		return s .. "/" .. i.b .. "/" .. i.c
	elseif DI_K_C[op] then
		return s .. "/" .. constKey(p, i.c)
	elseif op == OP.SUBRK or op == OP.DIVRK then
		return s .. "/" .. constKey(p, i.b)
	elseif op == OP.JUMPXEQKNIL or op == OP.JUMPXEQKB then
		return s .. "/" .. i.aux
	elseif op == OP.JUMPXEQKN or op == OP.JUMPXEQKS then
		return s .. "/" .. constKey(p, bit32.band(i.aux, 0xffffff)) .. "/" .. tostring(bit32.btest(i.aux, 0x80000000))
	elseif op == OP.NEWTABLE then
		return s .. "/" .. i.b .. "/" .. i.aux
	elseif op == OP.SETLIST then
		return s .. "/" .. i.c .. "/" .. i.aux
	elseif op == OP.FORGLOOP then
		return s .. "/" .. i.aux
	elseif DI_FAST[op] then
		return s .. "/" .. i.a .. "/" .. i.c
	end
	return s
end

-- cached per instruction (instructions belong to one function; operands never change)
local function shapeOf(p, i)
	local sh = i.diShape
	if not sh then
		sh = insnShape(p, i)
		i.diShape = sh
	end
	return sh
end

local function rawRW(i)
	if DI_FAST[i.op] then
		return NO_REGS, NO_REGS -- v16k perf: shared empty lists (read only)
	end
	local saved = i.ctor
	i.ctor = nil
	local r, w = readsWrites(i)
	i.ctor = saved
	return r, w
end

-- v16j perf: the write side of rawRW(i) as counts (wc[r] += 1 for every register in its write list) without
-- building the lists; the same cases as readsWrites. A FORGLOOP without its aux word raises readsWrites' own
-- error, through rawRW.
local WRITES_A = {}
for _, n in { "LOADNIL", "LOADB", "LOADN", "LOADK", "LOADKX", "GETGLOBAL", "GETUPVAL", "GETIMPORT", "NEWCLOSURE",
	"DUPCLOSURE", "NEWTABLE", "DUPTABLE", "MOVE", "NOT", "MINUS", "LENGTH", "GETTABLE", "GETTABLEKS", "GETTABLEN",
	"ADD", "SUB", "MUL", "DIV", "MOD", "POW", "AND", "OR", "IDIV", "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK",
	"ANDK", "ORK", "IDIVK", "SUBRK", "DIVRK", "CONCAT" } do
	WRITES_A[OP[n]] = true
end
local function countWrites(i, wc)
	local op = i.op
	if DI_FAST[op] then
		return
	end
	if i.pseudo then
		local t = i.target
		if t ~= nil then
			wc[t] = (wc[t] or 0) + 1
		end
		return
	end
	local A = i.a
	local lo, hi
	if WRITES_A[op] then
		lo, hi = A, A
	elseif op == OP.NAMECALL then
		lo, hi = A, A + 1
	elseif op == OP.CALL then
		lo, hi = A, i.c == 0 and A or A + i.c - 2
	elseif op == OP.FORNPREP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
		lo, hi = A, A + 2
	elseif op == OP.FORNLOOP then
		lo, hi = A + 2, A + 2
	elseif op == OP.FORGLOOP then
		if i.aux == nil then
			rawRW(i)
		end
		lo, hi = A + 3, A + 2 + bit32.band(i.aux, 0xff)
	elseif op == OP.GETVARARGS then
		lo, hi = A, i.b == 0 and A or A + i.b - 2
	else
		return
	end
	for r = lo, hi do
		wc[r] = (wc[r] or 0) + 1
	end
end

-- v16j perf: the registers rawRW(i) writes as an inclusive range lo, hi (nil: none); the same cases as countWrites
-- (every write list of readsWrites is a contiguous range or a pseudo instruction's single target).
local function writeRange(i)
	local op = i.op
	if DI_FAST[op] then
		return nil
	end
	if i.pseudo then
		local t = i.target
		if t ~= nil then
			return t, t
		end
		return nil
	end
	local A = i.a
	if WRITES_A[op] then
		return A, A
	elseif op == OP.NAMECALL then
		return A, A + 1
	elseif op == OP.CALL then
		return A, i.c == 0 and A or A + i.c - 2
	elseif op == OP.FORNPREP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
		return A, A + 2
	elseif op == OP.FORNLOOP then
		return A + 2, A + 2
	elseif op == OP.FORGLOOP then
		if i.aux == nil then
			rawRW(i)
		end
		return A + 3, A + 2 + bit32.band(i.aux, 0xff)
	elseif op == OP.GETVARARGS then
		return A, i.b == 0 and A or A + i.b - 2
	end
	return nil
end

-- v17 DD1: cold matchInlined tails live outside the hot per-instruction loop.
local function diOwnTemplateOf(P, PC)
	if P.diOwnTemplate == nil then
		for pc, i in PC do
			if i.op ~= OP.GETUPVAL and i.op ~= OP.SETUPVAL and i.op ~= OP.RETURN then
				local line = P.lines[pc]
				if not line or line <= 0 or not DI_CHUNK.inlineOwnLine(P, line) then
					P.diOwnTemplate = false
					return false
				end
			end
		end
		P.diOwnTemplate = true
	end
	return P.diOwnTemplate
end

local function diFinishMatch(P, PC, caps, q, qs, E, T, consumed, lineProven, lineSame, lineChecked, literalProtos,
	jumpChecks, endJumps, pcMap, captureWrites, storePcs, args, written, creationPc)
	if not E or E <= qs or consumed < 2 then
		return nil
	end
	if not lineProven or lineSame * 10 < lineChecked * 6 then
		return nil
	end
	-- v16k deinline2 DH: nested bodies can be supplied by separate calls, even with exact source lines.
	if literalProtos or P.diOwnTemplate == false then
		return nil
	end
	-- v16k deinline2 DH: inspect only viable matches; original template provenance is immutable within this chunk.
	if P.diOwnTemplate == nil and not diOwnTemplateOf(P, PC) then
		return nil
	end
	-- without line info: a region that is the caller's whole body is a copy of the function, not a call site
	if not q.lines then
		local first = 0
		while q.code[first] and (q.code[first].op == OP.PREPVARARGS or q.code[first].dead) do
			first += q.code[first].size
		end
		local ei = q.code[E]
		if qs <= first and (E >= q.sizecode or (ei and ei.op == OP.RETURN and E + ei.size >= q.sizecode)) then
			return nil
		end
	end
	for _, jc in jumpChecks do
		if pcMap[jc[1]] ~= jc[2] then
			return nil
		end
	end
	for _, t in endJumps do
		if t ~= E then
			return nil
		end
	end
	-- v16k deinline2: no other write may change a captured cell while the restored call is running.
	if captureWrites then
		local capRegs = {}
		for _, c in caps do
			if c.kind == "reg" then
				capRegs[c.r] = true
			end
		end
		local pc = qs
		while pc < E do
			local i = q.code[pc]
			local _, writes = rawRW(i)
			for _, r in writes do
				if capRegs[r] and not (storePcs[pc] and storePcs[pc][r]) then
					return nil
				end
			end
			pc += i.size
		end
	end
	-- v16k deinline2 CD/R20: prove bindings after matching, so failed candidate sites stay cheap.
	if creationPc and not DI_CHUNK.inlineBindingSafe(q, P, creationPc, caps, qs) then
		return nil
	end
	return { E = E, T = T or nil, args = args, written = written, captureWrites = captureWrites,
		literalProtos = literalProtos } -- v16k deinline2 BQ: printer refusal follows an accepted literal match.
end

-- the callee calls one of its parameters that the caller bound to a function literal: Luau inlined
-- that literal's body too. P: MOVE A, param; MOVE A+k, y_k ...; CALL A (n+1) C
-- returns the next callee pc, the next caller pc and the literal's proto id when a literal body matched
local function diMatchLiteralCall(matchFn, PC, q, qp, pp, pi, qs0lits, map, owner, args, written, pcMap, rd, wr)
	local A = pi.a
	local q2 = pp + pi.size
	local ys = {}
	while PC[q2] and PC[q2].op == OP.MOVE and PC[q2].a == A + #ys + 1 do
		table.insert(ys, PC[q2].b)
		q2 += PC[q2].size
	end
	local ci = PC[q2]
	if ci and ci.op == OP.CALL and ci.a == A and ci.b == #ys + 1 and (ci.c == 1 or ci.c == 2) then
		for _, lit in qs0lits do
			if args[pi.b] == nil and owner[lit.r] == nil then
				local inner = matchFn(lit.P, lit.P.origCode, lit.caps, q, qp, nil, nil, lit.pc)
				-- v16k deinline2: nested literal matches do not yet propagate captured-register stores.
				if inner and not inner.captureWrites and (ci.c == 1) == (inner.T == nil) then
					local ok = true
					for j, r in inner.args do
						if not ys[j + 1] or not rd(ys[j + 1], r) then
							ok = false
						end
					end
					if ok then
						map[pi.b], owner[lit.r], args[pi.b] = lit.r, pi.b, lit.r
						for y in inner.written do
							local o = owner[y]
							if o ~= nil then
								map[o] = nil
								owner[y] = nil
							end
							written[y] = true
						end
						if ci.c == 2 then
							wr(A, inner.T)
						end
						local x = pp
						while x <= q2 do
							pcMap[x] = qp
							x += PC[x].size
						end
						return q2 + ci.size, inner.E, lit.P.id
					end
				end
			end
		end
	end
	return nil
end

-- try to match callee P (original code PC, captures caps) inlined in q starting at qs
local function matchInlined(P, PC, caps, q, qs, feedsCall, qs0lits, creationPc)
	-- v16k deinline2 BQ/R13: without source lines a hand-written duplicate is indistinguishable from inlining.
	if not P.lines or not q.lines or not P.diAmbiguousLines then
		return nil
	end
	local map, owner, alias, written, args, pcMap = {}, {}, {}, {}, {}, {}
	-- v16k deinline2: only a matched captured store can refresh an alias after its caller register changes.
	local writeStamp = 0
	local capVersions, captureWrites, storePcs, pendingStore = nil, nil, nil, nil
	local jumpChecks, endJumps, retOverride = {}, {}, {}
	local lineChecked, lineSame, lineProven = 0, 0, false -- v16k deinline2 BQ: boundary lines can contain unrelated code.
	local literalProtos = nil -- v16k deinline2 BQ: restored literal bodies also depend on their printed form.
	local T = nil -- nil = undecided, false = call used as a statement, number = result register
	local np = P.numparams
	local function rd(x, y)
		local m = map[x]
		if m == nil then
			if x < np and args[x] == nil and not written[y] and owner[y] == nil then
				map[x], owner[y], args[x] = y, x, y
				return true
			end
			return false
		end
		if m ~= y then
			return false
		end
		if alias[x] then
			return alias[x] == (written[y] or 0) -- v16k deinline2: compare the captured value's write stamp.
		end
		return owner[y] == x
	end
	local function wr(x, y)
		local old = map[x]
		if old ~= nil and owner[old] == x then
			owner[old] = nil
		end
		local prev = owner[y]
		if prev ~= nil and prev ~= x then
			map[prev] = nil
		end
		-- v16k deinline2: stamps retain the old truthy written-set behavior and distinguish successive stores.
		writeStamp += 1
		map[x], owner[y], alias[x], written[y] = y, x, nil, writeStamp
	end
	local function setT(v)
		if T == nil then
			T = v
			return true
		end
		return T == v
	end
	local pp, qp, E = 0, qs, nil
	local consumed = 0
	while pp < P.sizecode do
		local pi = PC[pp]
		if not pi then
			return nil
		end
		local qi = q.code[qp]
		pcMap[pp] = qp
		local op = pi.op
		if op == OP.GETUPVAL then
			local c = caps[pi.b + 1]
			if not c then
				return nil
			end
			if c.kind == "up" then
				if not (qi and qi.op == OP.GETUPVAL and qi.b == c.i) then
					return nil
				end
				wr(pi.a, qi.a)
				qp += qi.size
				consumed += 1
			else
				-- the captured local is used directly by the inlined code
				local old = map[pi.a]
				if old ~= nil and owner[old] == pi.a then
					owner[old] = nil
				end
				-- v16k deinline2: an unpaired register overwrite still invalidates every captured read.
				map[pi.a], alias[pi.a] = c.r, capVersions and capVersions[c.r] or 0
			end
			pp += 1
			continue
		elseif op == OP.SETUPVAL then
			-- v16k deinline2: match the same cell, or a direct caller-register write paired with this store.
			local c = caps[pi.b + 1]
			if not c then
				return nil
			end
			if c.kind == "up" then
				if not (qi and not qi.dead and not qi.pseudo and qi.op == OP.SETUPVAL and qi.b == c.i and rd(pi.a, qi.a)) then
					return nil
				end
				qp += qi.size
				consumed += 1
			elseif c.ref and pendingStore and pendingStore.at == pp and pendingStore.r == c.r
				and pendingStore.stamp == written[c.r] and map[pi.a] == c.r and owner[c.r] == pi.a then
				capVersions = capVersions or {}
				capVersions[c.r] = written[c.r]
				captureWrites = captureWrites or {}
				captureWrites[c.r] = true
				storePcs = storePcs or {}
				storePcs[pendingStore.pc] = storePcs[pendingStore.pc] or {}
				storePcs[pendingStore.pc][c.r] = true
			else
				return nil
			end
			pp += pi.size
			continue
		elseif op == OP.RETURN then
			local rb = pi.b
			local ov = retOverride[pp]
			if ov == 0 then
				-- tail call compiled as a statement call: the call result is discarded
				if not setT(false) then
					return nil
				end
				rb = -1
			elseif ov == 2 then
				rb = 2
			elseif rb > 2 then
				-- v16k deinline2: retain one fixed result only when the region escape check proves the rest dead.
				rb = 2
			end
			if rb ~= 1 and rb ~= 2 and rb ~= -1 then
				return nil
			end
			local last = pp + pi.size >= P.sizecode
			if rb == -1 then
				-- nothing to store
			elseif rb == 2 then
				local src = map[pi.a]
				-- `f(x)` as a statement followed by an argument copy for the next inlined call looks exactly like
				-- `local y = f(x)` when f returns x: the copy belongs to the following call then
				local ambiguous = T == nil and last and qi and qi.op == OP.MOVE and not written[qi.b]
					and feedsCall and feedsCall(qp + qi.size, qi.a)
				if not ambiguous and qi and qi.op == OP.MOVE and rd(pi.a, qi.b) and not (T == false) and (T == nil or T == qi.a) then
					if not setT(qi.a) then
						return nil
					end
					written[qi.a] = true
					qp += qi.size
					consumed += 1
				elseif src ~= nil and written[src] then
					if not setT(src) then
						return nil
					end
				else
					if not setT(false) then
						return nil
					end
				end
			else
				if T ~= nil and T ~= false then
					if not (qi and qi.op == OP.LOADNIL and qi.a == T) then
						return nil
					end
					qp += qi.size
					consumed += 1
				elseif not setT(false) then
					return nil
				end
			end
			if last then
				-- v16k deinline2: a final inlined branch can retain a jump to its immediate successor.
				local qj = q.code[qp]
				if qj and (qj.op == OP.JUMP or qj.op == OP.JUMPX) and jumpTarget(qj) == qp + qj.size
					and endJumps[1] == qp + qj.size then
					qp += qj.size
					consumed += 1
				end
				E = qp
			else
				local qj = q.code[qp]
				if not (qj and (qj.op == OP.JUMP or qj.op == OP.JUMPX)) then
					return nil
				end
				table.insert(endJumps, jumpTarget(qj))
				qp += qj.size
				consumed += 1
			end
			pp += pi.size
			continue
		end
		-- the callee calls one of its parameters that the caller bound to a function literal (diMatchLiteralCall)
		if op == OP.MOVE and pi.b < np and map[pi.b] == nil and qs0lits then
			local newPp, newQp, litId = diMatchLiteralCall(matchInlined, PC, q, qp, pp, pi, qs0lits, map, owner, args,
				written, pcMap, rd, wr)
			if newPp then
				literalProtos = literalProtos or {}
				literalProtos[litId] = true
				pp = newPp
				qp = newQp
				consumed += 2
				continue
			end
		end
		if not qi or qi.dead or qi.pseudo or not DI_ALLOWED[op] or qi.op ~= op then
			return nil
		end
		-- `return f(...)` (all results) inlined where one result / none is needed: Q keeps C = 2 / 1
		if op == OP.CALL and pi.c == 0 and pi.b ~= 0 then
			local nx = PC[pp + pi.size]
			if nx and nx.op == OP.RETURN and nx.a == pi.a and nx.b == 0 and qi.b == pi.b and (qi.c == 1 or qi.c == 2) then
				pi = table.clone(pi)
				pi.c = qi.c
				retOverride[pp + pi.size] = qi.c == 2 and 2 or 0
			else
				return nil
			end
		end
		if (op == OP.CALL and (pi.b == 0 or pi.c == 0)) or (op == OP.SETLIST and pi.c == 0) then
			return nil
		end
		if (pi.diShape and shapeOf(P, pi) or insnShape(P, pi)) ~= shapeOf(q, qi) then
			return nil
		end
		-- inlined code keeps the callee's source lines (compilers differ around nested inlined calls): with line
		-- info, most matched instructions must carry the callee's line -- identical code elsewhere has none
		if P.lines and q.lines then
			lineChecked += 1
			local line = P.lines[pp]
			local qline = q.lines[qp]
			if line == qline then
				lineSame += 1
				-- v16k deinline2 R17: an inlined inner callee's lines cannot prove a call of this callee.
				if line and line > 0 and not P.diAmbiguousLines[line] and DI_CHUNK.inlineOwnLine(P, line) then
					lineProven = true
				end
			-- v16k deinline2 DH: a folded-away callee head cannot be replaced with caller-authored instructions.
			elseif not (line and qline and line > 0 and qline > 0 and qline < line
				and DI_CHUNK.inlineOwnLine(P, line) and DI_CHUNK.inlineOwnLine(P, qline)) then
				return nil
			end
		end
		local pr, pw = rawRW(pi)
		local qr, qw = rawRW(qi)
		if #pr ~= #qr or #pw ~= #qw then
			return nil
		end
		for k = 1, #pr do
			if not rd(pr[k], qr[k]) then
				return nil
			end
		end
		for k = 1, #pw do
			wr(pw[k], qw[k])
		end
		-- v16k deinline2: the caller store must coincide with the immediately preceding callee computation.
		pendingStore = nil
		local nx = PC[pp + pi.size]
		if nx and nx.op == OP.SETUPVAL then
			local c = caps[nx.b + 1]
			if c and c.kind == "reg" and c.ref and map[nx.a] == c.r and owner[c.r] == nx.a
				and table.find(qw, c.r) then
				pendingStore = { at = pp + pi.size, r = c.r, pc = qp, stamp = written[c.r] }
			end
		end
		local pt = jumpTarget(pi)
		if pt then
			table.insert(jumpChecks, { pt, jumpTarget(qi) })
		end
		pp += pi.size
		qp += qi.size
		consumed += 1
	end
	return diFinishMatch(P, PC, caps, q, qs, E, T, consumed, lineProven, lineSame, lineChecked, literalProtos,
		jumpChecks, endJumps, pcMap, captureWrites, storePcs, args, written, creationPc)
end

-- register r keeps the value written at pc for the rest of the function: no later write, and pc is not inside a
-- loop (no backward jump spans it)
local function keepsValueFrom(p, pc, r)
	-- cached per function: last pc writing each register, and the backward jumps
	local info = p.kvInfo
	if not info then
		local lastW, back, refs = {}, {}, {}
		for q, i in p.code do
			-- v16j perf: rawRW(i)'s write list as a range (writeRange; lastW is a max, order does not matter)
			local lo, hi = writeRange(i)
			if lo then
				for x = lo, hi do
					if not lastW[x] or q > lastW[x] then
						lastW[x] = q
					end
				end
			end
			local t = jumpTarget(i)
			if t and t <= q then
				table.insert(back, { t, q })
			end
			-- v16j: SETUPVAL can replace a captured register without a local write. The rule must cover
			-- local, upvalue and outerlocal candidates alike (regress RDI12, RDI18, RDI19).
			if i.op == OP.CAPTURE and i.a == 1 then
				refs[i.b] = true
			end
			local cr = i.capRefs -- v16j perf: no empty table per instruction
			if cr then
				for x in cr do
					refs[x] = true
				end
			end
		end
		info = { lastW = lastW, back = back, refs = refs }
		p.kvInfo = info
	end
	if info.refs[r] or (info.lastW[r] or -1) > pc then
		return false
	end
	for _, b in info.back do
		if b[1] <= pc and b[2] > pc then
			return false
		end
	end
	return true
end

-- v16j: source order is not availability. A callee definition must dominate the nested closure's creation;
-- cache pcs reachable without executing it, using the unmodified CFG (regress RDI10, RDI18).
local function dominatesCreation(p, defpc, createPc)
	if defpc >= createPc then
		return false
	end
	local cache = p.closureWithout
	if not cache then
		cache = {}
		p.closureWithout = cache
	end
	local seen = cache[defpc]
	if not seen then
		-- v16k perf_c1 (r11): one search per definition pc as before (same visited set), but the successor lists of
		-- p are computed once per pc and shared by all its searches (p.origCode / p.sizecode never change after
		-- snapshotCode; successors() reads nothing else that changes), and the stack is an integer-indexed array
		-- (the search used to allocate a successor list per visited pc: quadratic in the inline family)
		local succ = p.closureSucc
		if not succ then
			succ = {}
			p.closureSucc = succ
		end
		local code = p.origCode
		seen = {}
		local stack, n = { 0 }, 1
		while n > 0 do
			local pc = stack[n]
			n -= 1
			if pc ~= defpc and not seen[pc] then
				seen[pc] = true
				local sl = succ[pc]
				if sl == nil then
					local i = code[pc]
					sl = i and successors(p, i) or false
					succ[pc] = sl
				end
				if sl then
					for _, s in sl do
						n += 1
						stack[n] = s
					end
				end
			end
		end
		cache[defpc] = seen
	end
	return not seen[createPc]
end

local function snapshotCode(p)
	local oc = {}
	for pc, i in p.code do
		oc[pc] = table.clone(i)
	end
	p.origCode = oc
end

-- v16j perf: the need shapes of callee P (moved out of deinline's cannotMatch, unchanged): every callee instruction
-- that matchInlined compares by shape on its generic path (DI_ALLOWED, not MOVE / CALL; each one is reached, in
-- order, by any successful match). false = never filtered: the call-a-parameter pattern (nested literal matches,
-- matchInlined's MOVE / CALL path), or some shape raised an error (shapes are cached; pcall keeps the error out).
local deinline, collapseValueRegions do --[[v16k integ (kH): open H5]] local function diNeedOf(P)
	local need = P.diNeed
	if need == nil then
		need = false
		local PC, np = P.origCode, P.numparams
		local paramCall = false
		for pc, pi in PC do
			if pi.op == OP.MOVE and pi.b < np then
				local A = pi.a
				local q2 = pc + pi.size
				local n = 0
				while PC[q2] and PC[q2].op == OP.MOVE and PC[q2].a == A + n + 1 do
					n += 1
					q2 += PC[q2].size
				end
				local ci = PC[q2]
				if ci and ci.op == OP.CALL and ci.a == A and ci.b == n + 1 and (ci.c == 1 or ci.c == 2) then
					paramCall = true
				end
			end
		end
		if not paramCall then
			local list, seen = {}, {}
			local ok = true
			for _, pi in PC do
				if DI_ALLOWED[pi.op] and pi.op ~= OP.MOVE and pi.op ~= OP.CALL then
					local fine, sh = pcall(shapeOf, P, pi)
					if not fine then
						ok = false
						break
					end
					if not seen[sh] then
						seen[sh] = true
						table.insert(list, sh)
					end
				end
			end
			if ok then
				need = list
			end
		end
		P.diNeed = need
	end
	return need
end

-- v16j perf: deinline's plainPrefixKey (moved here unchanged, same cache P.diKey2): the shapes of the callee's first
-- two instructions when both are plain, else false. Not protected: a shape error is raised to the caller.
local plainShared local function diKey2Of(P) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	local key = P.diKey2
	if key == nil then
		key = false
		local a = P.origCode[0]
		local b = a and P.origCode[a.size]
		local plain = plainShared if not plain then function plain(x)
			return x and DI_ALLOWED[x.op] and x.op ~= OP.MOVE and x.op ~= OP.CALL and x.op ~= OP.GETUPVAL
		end plainShared = plain end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
		if plain(a) and plain(b) then
			key = shapeOf(P, a) .. "|" .. shapeOf(P, b)
		end
		P.diKey2 = key
	end
	return key
end

-- v16j perf: can callee P match anywhere in a function whose instructions have the shapes `here` (a set)?
-- false only if a need shape is missing (see diNeedOf).
local function diPlausible(P, here)
	local need = diNeedOf(P)
	if not need then
		return true
	end
	for _, sh in need do
		if not here[sh] then
			return false
		end
	end
	return true
end

-- v16j perf: index of an enclosing function's local functions (the list localFuncs(X), never modified once built) by
-- one need shape each (the one shared by the fewest of these functions): a caller only visits the functions whose
-- anchor shape it contains, plus `always` (need false or empty: never filtered). Functions deinline would drop
-- anyway (vararg, no code, size outside 2..600) are left out. Cached on X per list.
local function diOuterIndex(X, funcs)
	local idx = X.diOuterIdx
	if idx and idx.funcs == funcs then
		return idx
	end
	local count, needs = {}, {}
	for n, lf in funcs do
		local P = lf.P
		if not P.isvararg and P.origCode and P.sizecode >= 2 and P.sizecode <= 600 then
			local need = diNeedOf(P)
			needs[n] = need
			if need then
				for _, sh in need do
					count[sh] = (count[sh] or 0) + 1
				end
			end
		end
	end
	local byAnchor, always, nAnchors = {}, {}, 0
	for n in funcs do
		local need = needs[n]
		if need == false or (need and #need == 0) then
			table.insert(always, n)
		elseif need then
			local best, bc = nil, math.huge
			for _, sh in need do
				if count[sh] < bc then
					best, bc = sh, count[sh]
				end
			end
			local l = byAnchor[best]
			if not l then
				l = {}
				byAnchor[best] = l
				nAnchors += 1
			end
			table.insert(l, n)
		end
	end
	-- indexed entries by definition pc (dominatesCreation(X, pc, createPc) is false unless pc < createPc)
	local byPc = {}
	for n in funcs do
		if needs[n] ~= nil then
			table.insert(byPc, n)
		end
	end
	table.sort(byPc, function(a, b)
		return funcs[a].pc < funcs[b].pc
	end)
	idx = { funcs = funcs, byAnchor = byAnchor, always = always, nAnchors = nAnchors, n = #byPc, byPc = byPc }
	X.diOuterIdx = idx
	return idx
end

-- v16j perf: exact fast path for deinline's candidate list (it used to cost O(callers x callees) per chunk: every
-- function listed, filtered and sorted every local function of its enclosing functions). Returns the candidates
-- that can match somewhere in p (unsorted: deinline's sort then puts them in the order its loop would reach them), or
-- nil when that cannot be shown cheaply (deinline then builds the full list as before). `cands` = local closure +
-- upvalue candidates.
-- Why the result is exact:
--  * A callee that is not diPlausible(P, here) (here = shapes of p's instructions at entry) never matches in p:
--    instructions only die or become pseudo (shape "-1/nil", never a need shape) during deinline, so every later
--    shape set is a subset of `here` (the opt4 argument). Trying it is a no-op: a failed matchInlined has no
--    effect (caches only), so neither the main loop nor feedsCall (an existence test over the candidates) changes
--    without it. Its filters there have no effect either: plainPrefixKey / diNeed / shape caches are pure, and
--    pairsHere / hereShapes / allPcs are local, monotone prefilters; keepsValueFrom(p, ...) can build p.kvInfo, whose
--    contents depend on when it is built -> if a local candidate may build it, only a complete list (below) is used.
--  * table.sort is not stable: the relative order of the remaining candidates equals the full list's order if their
--    sizecodes are pairwise distinct, or if nothing was left out (then this list, built in the same order as the full
--    one, IS the full list's key sequence, and the same sort gives the same permutation); otherwise nil (fallback).
--  * Outer candidates: the same walk as chunk.outerFuncs (chunk.outerLevels; localFuncs(X) built at the same moment),
--    the same conditions (lf.P ~= p, dominatesCreation), in the same order (level, then position), then the same
--    first-occurrence dedupe against all local / upvalue candidates; plausibility depends on P only, so dropping
--    implausible P keeps every plausible P's first occurrence.
--  * Errors: shapes of p are computed under pcall (any error -> fallback, which raises / handles it as before);
--    an erroring callee shape gives need = false, so that callee stays in the list and raises at the same point.
local function diShapeSet(p)
	local here, n = {}, 0
	for i in eachInsn(p) do
		local sh = shapeOf(p, i)
		if not here[sh] then
			here[sh] = true
			n += 1
		end
	end
	return here, n
end

-- v16j perf: number of X's local functions (list `funcs`) defined before pc (sorted pcs cached on X per list)
local function diCountBefore(X, funcs, pc)
	local c = X.diPcs
	if not c or c.funcs ~= funcs then
		local pcs = {}
		for _, lf in funcs do
			table.insert(pcs, lf.pc)
		end
		table.sort(pcs)
		c = { funcs = funcs, pcs = pcs }
		X.diPcs = c
	end
	local pcs = c.pcs
	local lo, hi = 1, #pcs + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if pcs[mid] < pc then
			lo = mid + 1
		else
			hi = mid
		end
	end
	return lo - 1
end

local function diFastCands(chunk, p, cands)
	if not chunk.outerLevels then
		return nil
	end
	local levels = chunk.outerLevels(p)
	-- outer functions that can be candidates at all: dominatesCreation(X, pc, createPc) is false unless pc < createPc
	local E = 0
	for _, L in levels do
		if #L.funcs > 0 then
			L.before = diCountBefore(L.X, L.funcs, L.createPc)
			E += L.before
		end
	end
	if E == 0 and #cands == 0 then
		-- no candidate at all: deinline returns false at once
		return {}
	end
	E += #cands
	-- few candidates for p's size: the full list is cheaper than the index (both ways are exact)
	if E < 16 + p.sizecode // 2 then
		return nil
	end
	-- a local candidate whose register does not keep the closure is skipped by deinline's loop before it is ever
	-- tried (feedsCall only runs inside a tried match): if every candidate is such, deinline changes nothing
	-- (keepsValueFrom is a pure lookup once p.kvInfo exists)
	local any = false
	for _, c in cands do
		if not c.R or p.kvInfo == nil or keepsValueFrom(p, c.pc, c.R) then
			any = true
			break
		end
	end
	for _, L in levels do
		if L.before and L.before > 0 then
			local idx = diOuterIndex(L.X, L.funcs)
			L.idx = idx
			if not any then
				for _, n in idx.byPc do
					local lf = L.funcs[n]
					if lf.pc >= L.createPc then
						break
					end
					if lf.P ~= p then
						any = true
						break
					end
				end
			end
		end
	end
	if not any and #cands > 0 then
		-- only such skipped local candidates: before skipping one, deinline's loop computes its plainPrefixKey (callee
		-- shapes, unprotected) and, for a key, builds pairsHere (all of p's shapes, unprotected); returning early is
		-- the same only if no key exists and computing them raises nothing (else take the general path below)
		for _, c in cands do
			local fine, k2 = pcall(diKey2Of, c.P)
			if not fine or k2 then
				any = true
				break
			end
		end
	end
	if not any then
		-- nothing deinline could try: every local candidate is skipped (above), and every outer function is p itself
		-- or defined at or after p's creation (dominatesCreation false): deinline returns false at once
		return {}
	end
	local needKv = false
	for _, c in cands do
		if c.R and p.kvInfo == nil then
			needKv = true
		end
	end
	local fine, here, nHere = pcall(diShapeSet, p)
	if not fine then
		return nil
	end
	local active, seenP, sizes = {}, {}, {}
	local complete = true -- nothing left out: active is the full list
	for _, c in cands do
		seenP[c.P] = true
		if diPlausible(c.P, here) then
			table.insert(active, c)
		else
			complete = false
		end
	end
	for _, L in levels do
		local funcs, idx = L.funcs, L.idx
		if idx then
			local ns = table.clone(idx.always)
			if idx.nAnchors < nHere then
				for sh, l in idx.byAnchor do
					if here[sh] then
						table.move(l, 1, #l, #ns + 1, ns)
					end
				end
			else
				for sh in here do
					local l = idx.byAnchor[sh]
					if l then
						table.move(l, 1, #l, #ns + 1, ns)
					end
				end
			end
			if #ns < idx.n then
				complete = false
			end
			table.sort(ns)
			for _, n in ns do
				local lf = funcs[n]
				local P = lf.P
				if P ~= p and not seenP[P] then
					if not diPlausible(P, here) then
						complete = false
					elseif dominatesCreation(L.X, lf.pc, L.createPc) then
						-- v16k deinline2: enclosing callees may use the caller's proven corresponding upvalues.
						local caps = chunk.outerCaps(p, P)
						if caps then
							seenP[P] = true
							table.insert(active, { outer = { X = L.X, pc = lf.pc, r = lf.r, P = P }, P = P, caps = caps, pc = -1,
								after = 0 })
						end
					end
				end
			end
		end
	end
	if not complete then
		if needKv then
			return nil
		end
		for _, c in active do
			local s = c.P.sizecode
			if sizes[s] then
				return nil
			end
			sizes[s] = true
		end
	end
	-- not sorted here: deinline's own sort (exactly once, as before) orders it
	return active
end

local feedsCall
local beginsParamCallShared function deinline(chunk, p) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- local functions defined in this function: closure register -> callee
	local cands = {}
	for i in eachInsn(p) do
		if i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE then
			local pid = i.op == OP.NEWCLOSURE and p.p[i.d] or (p.k[i.d] and p.k[i.d].proto)
			local P = pid and chunk.protos[pid]
			if P and not P.isvararg and P.origCode and P.sizecode >= 2 and P.sizecode <= 600 then
				local caps = {}
				local pc = i.pc + i.size
				while p.code[pc] and p.code[pc].op == OP.CAPTURE do
					local c = p.code[pc]
					-- v16k deinline2: a restored captured-register store requires a by-reference binding.
					table.insert(caps, c.a == 2 and { kind = "up", i = c.b } or { kind = "reg", r = c.b, ref = c.a == 1 })
					pc += 1
				end
				table.insert(cands, { R = i.a, P = P, caps = caps, pc = i.pc, after = pc })
			end
		end
	end
	-- local functions of enclosing functions, reached through an upvalue (callee without upvalues only)
	if chunk.upFunc then
		for u = 0, (p.nups or 0) - 1 do
			local P = chunk.upFunc(p, u)
			if P and P.nups == 0 and not P.isvararg and P.origCode and P.sizecode >= 2 and P.sizecode <= 600 then
				table.insert(cands, { up = u, P = P, caps = {}, pc = -1, after = 0 })
			end
		end
	end
	-- v16j perf: exact fast path (diFastCands: only the candidates that can match; the sort below orders them as it
	-- ordered the full list); nil = build the full list as before
	local fast = diFastCands(chunk, p, cands)
	if fast then
		cands = fast
	elseif chunk.outerFuncs then
		local seenP = {}
		for _, c in cands do
			seenP[c.P] = true
		end
		for _, o in chunk.outerFuncs(p) do
			local P = o.P
			if not seenP[P] and not P.isvararg and P.origCode and P.sizecode >= 2 and P.sizecode <= 600 then
				seenP[P] = true
				-- v16k deinline2: the enclosing-function lookup already proved each used capture.
				table.insert(cands, { outer = o, P = P, caps = o.caps, pc = -1, after = 0 })
			end
		end
	end
	if #cands == 0 then
		return false
	end
	-- v16j perf: the per-register write counts computed here were never read (keepsValueFrom checks the closure
	-- register); the loop is gone. It had no other effect: rawRW restores i.ctor, and any readsWrites error
	-- (FORGLOOP without its aux word) is already raised by the write counting in Decompiler.decompile.
	-- v16k deinline2: preserve legacy candidate order/choices before trying newly eligible outer captures.
	local extraCands, legacyCount, ncands = nil, 0, #cands
	for n = 1, ncands do
		local c = cands[n]
		if c.outer and c.P.nups > 0 then
			extraCands = extraCands or {}
			table.insert(extraCands, c)
		else
			legacyCount += 1
			cands[legacyCount] = c
		end
	end
	for n = legacyCount + 1, ncands do
		cands[n] = nil
	end
	local function larger(a, b)
		return a.P.sizecode > b.P.sizecode
	end
	table.sort(cands, larger)
	if extraCands then
		table.sort(extraCands, larger)
		table.move(extraCands, 1, #extraCands, legacyCount + 1, cands)
	end
	local extensionPhase = false
	-- does an inlined call (or an already de-inlined one) that reads register r start at pc?
	local depth = 0
	function feedsCall(pc, r)
		local j = p.code[pc]
		if not j then
			return false
		end
		if j.pseudo and j.deinlined then
			return table.find(j.reads, r) ~= nil
		end
		if depth > 2 then
			return false
		end
		depth += 1
		local found = false
		for n, c2 in cands do
			-- v16k deinline2: new candidates must not change an old call's return/argument ambiguity decision.
			if not extensionPhase and n > legacyCount then
				break
			end
			local m2 = matchInlined(c2.P, c2.P.origCode, c2.caps, p, pc, nil, nil, c2.R and c2.pc or nil)
			if m2 then
				for _, a in m2.args do
					if a == r then
						found = true
					end
				end
			end
			if found then
				break
			end
		end
		depth -= 1
		return found
	end
	local du = false
	-- v16k perf_c1: du-time live instructions (pc -> instruction) and their read / write lists (see duEscapes)
	local duLive, duRW = nil, {}
	local duCode = nil -- v16k perf_c1: p.code at du time (pc -> instruction), for the error path below
	local changed = false
	local captureGraph, captureOpen = nil, nil -- v16k deinline2: shared fix_k flow, built only for a captured write.
	-- v16k deinline2: a captured result store cannot move past code that can observe it before the call returns.
	local function finalResultStore(i, finish)
		local pc, branch = succOf(p, i)
		if branch then
			return false
		end
		while pc and pc < finish do
			local q = p.code[pc]
			if not q or q.dead or q.pseudo then
				return false
			end
			local op = q.op
			if op ~= OP.JUMP and op ~= OP.JUMPX and op ~= OP.MOVE and op ~= OP.LOADNIL
				and op ~= OP.LOADB and op ~= OP.LOADN and op ~= OP.LOADK and op ~= OP.LOADKX then
				return false
			end
			local nextPc, other = succOf(p, q)
			if other or (nextPc and nextPc <= pc) then
				return false
			end
			pc = nextPc
		end
		return pc == finish or (pc == nil and finish == p.sizecode)
	end
	-- start positions: only pcs whose opcode equals the callee's first instruction that the caller must contain
	-- (GETUPVAL of a register capture and a literal-call MOVE have no counterpart -> try every pc then)
	local byOp = {}
	for i in eachInsn(p) do
		local l = byOp[i.op]
		if not l then
			l = {}
			byOp[i.op] = l
		end
		table.insert(l, i.pc)
	end
	local allPcs = nil
	local jumps = nil
	local lastClosure = nil -- pc -> last NEWCLOSURE / DUPCLOSURE pc at or before it (see move0 below)
	-- v16j perf: every callee instruction that matchInlined compares by shape on its generic path (DI_ALLOWED, not
	-- MOVE / CALL; each one is reached, in order, by any successful match) needs a caller instruction of the same
	-- shape. A callee with a shape that occurs nowhere in this function cannot match at any start: its start loop is
	-- skipped. Those calls could have had no other effect: every shape involved was computed without error
	-- beforehand (pcall; shapes are cached anyway), callees with the call-a-parameter pattern (nested literal
	-- matches, matchInlined's MOVE / CALL path) are never filtered, and feedsCall only runs at the callee's last
	-- RETURN, after all of its compared instructions. Instructions only die or become pseudo later in this loop,
	-- so the shape set computed once stays a superset of the shapes that can still be matched.
	local hereShapes = nil -- shape -> true for this function's instructions; false: some shape raised an error
	local function cannotMatch(P)
		local need = diNeedOf(P) -- v16j perf: shared with the fast path (same computation)
		if not need then
			return false
		end
		if hereShapes == nil then
			hereShapes = {}
			for i in eachInsn(p) do
				local fine, sh = pcall(shapeOf, p, i)
				if not fine then
					hereShapes = false
					break
				end
				hereShapes[sh] = true
			end
		end
		if not hereShapes then
			return false
		end
		for _, sh in need do
			if not hereShapes[sh] then
				return true
			end
		end
		return false
	end
	-- v16k perf_c1: does the definition of r at du-time instruction j reach a read of r at a pc outside [lo, hi)?
	-- Depth-first over du-time instructions along successors(), stopping at writes of r: the set of reads found is
	-- the set computeDefUse put into j.defUses[r] on the same code (see `if not du` below).
	-- v16k deinline2: compose perf_c1's frozen r8 helper for dense coverage matches, with its owner's approval.
	-- v16k perf_c1 (r8): successor lists of du-time instructions cached for this deinline call, visit stamps on one
	-- table and one reused stack (the search used to allocate a successor list per visit and a `seen` table per call)
	local duSucc, duMark, duStamp, duStack = {}, {}, 0, {}
	-- v16k deinline2: dense matches share suffix searches. On a forward-only du-time graph, the extrema of
	-- reachable reads suffice for every [lo, hi) query; a write kills the incoming value after its own reads.
	-- Keep the existing DFS for cyclic graphs and registers whose short searches do not justify a summary.
	local duForward, duRanges = nil, {}
	-- v16k deinline2: pay for a register's full summary only after its DFS visits have cost a full code pass (R8).
	local duWork = {}
	local function duRangeFor(r)
		if duForward == nil then
			local order = {}
			for pc = 0, p.sizecode - 1 do
				local x = duLive[pc]
				if x then
					local sl = duSucc[x]
					if not sl then
						sl = successors(p, x)
						duSucc[x] = sl
					end
					for _, s in sl do
						if duLive[s] and s <= pc then
							duForward = false
							return nil
						end
					end
					table.insert(order, pc)
				end
			end
			duForward = order
		end
		if not duForward then
			return nil
		end
		local range = duRanges[r]
		if not range then
			local low, high = {}, {}
			for n = #duForward, 1, -1 do
				local pc = duForward[n]
				local x = duLive[pc]
				local rw = duRW[x]
				if not rw then
					local rd, wr = readsWrites(x)
					rw = { rd, wr }
					duRW[x] = rw
				end
				local first, last = math.huge, -math.huge
				if table.find(rw[1], r) then
					first, last = pc, pc
				end
				if not table.find(rw[2], r) then
					for _, s in duSucc[x] do
						if duLive[s] then
							first = math.min(first, low[s])
							last = math.max(last, high[s])
						end
					end
				end
				low[pc], high[pc] = first, last
			end
			range = { low, high }
			duRanges[r] = range
		end
		return range
	end
	local function duEscapes(j, r, lo, hi)
		duStamp += 1
		-- v16k deinline2: all du-time successors are cached when a forward summary becomes available.
		if duForward ~= false and (duRanges[r] or (duWork[r] or 0) >= p.sizecode) then
			local range = duRangeFor(r)
			if range then
				for _, s in duSucc[j] do
					if duLive[s] and (range[1][s] < lo or range[2][s] >= hi) then
						return true
					end
				end
				return false
			end
		end
		local stamp = duStamp
		local stack, n = duStack, 0
		local visits = 0
		local sl = duSucc[j]
		if not sl then
			sl = successors(p, j)
			duSucc[j] = sl
		end
		for _, s in sl do
			n += 1
			stack[n] = s
		end
		while n > 0 do
			local pc = stack[n]
			n -= 1
			if duMark[pc] ~= stamp then
				duMark[pc] = stamp
				visits += 1
				local x = duLive[pc]
				if x then
					local rw = duRW[x]
					if not rw then
						local rd, wr = readsWrites(x)
						rw = { rd, wr }
						duRW[x] = rw
					end
					if table.find(rw[1], r) and (pc < lo or pc >= hi) then
						duWork[r] = (duWork[r] or 0) + visits
						return true
					end
					if not table.find(rw[2], r) then
						local xs = duSucc[x]
						if not xs then
							xs = successors(p, x)
							duSucc[x] = xs
						end
						for _, s in xs do
							n += 1
							stack[n] = s
						end
					end
				end
			end
		end
		duWork[r] = (duWork[r] or 0) + visits
		return false
	end
	-- pairs of consecutive instruction shapes present in this function (prefilter for candidates)
	local pairsHere = nil
	local plainPrefixKey = diKey2Of -- v16j perf: moved to module level (unchanged), shared with diFastCands
	-- v16k perf_c1: does callee P's MOVE at pc `at` begin the call-a-parameter pattern (MOVE A, param; MOVE A+1.. ;
	-- CALL A n+1 1|2)? The structural test of matchInlined's literal path (same as move0 below)
	local beginsParamCall = beginsParamCallShared if not beginsParamCall then function beginsParamCall(P, at)
		local PC = P.origCode
		local mv = PC[at]
		local A = mv.a
		local q2 = at + mv.size
		local n = 0
		while PC[q2] and PC[q2].op == OP.MOVE and PC[q2].a == A + n + 1 do
			n += 1
			q2 += PC[q2].size
		end
		local ci = PC[q2]
		return mv.b < P.numparams and ci ~= nil and ci.op == OP.CALL and ci.a == A and ci.b == n + 1
			and (ci.c == 1 or ci.c == 2)
	end beginsParamCallShared = beginsParamCall end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k perf_c1: the candidate loop runs under pcall only to restore the old error-path state (see below)
	local loopOk, loopErr = pcall(function()
	for candidateIndex, c in cands do
		extensionPhase = candidateIndex > legacyCount -- v16k deinline2: only new outer calls see the extended set.
		local k2 = plainPrefixKey(c.P)
		if k2 then
			if not pairsHere then
				pairsHere = {}
				local prev = nil
				for i in eachInsn(p) do
					if prev then
						pairsHere[shapeOf(p, prev) .. "|" .. shapeOf(p, i)] = true
					end
					prev = i
				end
			end
			if not pairsHere[k2] then
				continue
			end
		end
		if c.R and not keepsValueFrom(p, c.pc, c.R) then
			continue
		end
		if cannotMatch(c.P) then
			continue
		end
		local first = c.P.origCode[0]
		-- v16k perf_c1: GETUPVALs of captured caller registers at the start of the callee consume no caller
		-- instruction (matchInlined only aliases them, pp += 1): the first instruction it compares with the start is
		-- `lead`. A GETUPVAL-first callee used to be tried at every pc (quadratic: inline family O1g2, main's local
		-- functions calling other local functions); its starts now follow lead like other callees' follow `first`:
		-- a generic lead, the GETUPVAL of an "up" capture or a MOVE that cannot begin the call-a-parameter pattern
		-- needs that opcode at the start. At every start left out matchInlined returns nil at lead before computing
		-- anything (GETUPVAL check / generic `qi.op ~= op`, both before any shape), the literal scan skipped with it
		-- has no effect (rawRW cannot raise here), and the remaining starts keep their order.
		local lead, leadPc = first, 0
		while lead and lead.op == OP.GETUPVAL do
			local cap = c.caps[lead.b + 1]
			if not cap or cap.kind ~= "reg" then
				break
			end
			leadPc += 1
			lead = c.P.origCode[leadPc]
		end
		local starts
		if first and first.op ~= OP.GETUPVAL and first.op ~= OP.MOVE and first.op ~= OP.RETURN then
			starts = byOp[first.op] or {}
		elseif first and first.op == OP.GETUPVAL and lead and lead.op ~= OP.RETURN
			and (lead.op ~= OP.GETUPVAL or c.caps[lead.b + 1] ~= nil)
			and (lead.op ~= OP.MOVE or not beginsParamCall(c.P, leadPc)) then
			starts = byOp[lead.op] or {}
		else
			if not allPcs then
				allPcs = {}
				for i in eachInsn(p) do
					table.insert(allPcs, i.pc)
				end
			end
			starts = allPcs
		end
		-- v16j perf: a callee whose first instruction is a MOVE (tried at every pc) fails right there unless the
		-- caller has a MOVE at the start too, or that MOVE begins the callee's call-a-parameter pattern (MOVE A, param;
		-- MOVE A+1.. ; CALL A) and a function literal can be bound: the literal list (below) is non-empty only with a
		-- NEWCLOSURE / DUPCLOSURE among the 12 code entries before the start, i.e. at most 24 pcs back. Skipping such
		-- starts skips only failing matchInlined calls (no shape is computed before that failure) and literal scans.
		local move0 = nil -- nil: not applicable; false / true: callee's first MOVE (does not) begin the pattern
		if first and first.op == OP.MOVE then
			move0 = c.P.diMove0
			if move0 == nil then
				local PC = c.P.origCode
				local A = first.a
				local q2 = first.size
				local n = 0
				while PC[q2] and PC[q2].op == OP.MOVE and PC[q2].a == A + n + 1 do
					n += 1
					q2 += PC[q2].size
				end
				local ci = PC[q2]
				move0 = first.b < c.P.numparams and ci ~= nil and ci.op == OP.CALL and ci.a == A and ci.b == n + 1
					and (ci.c == 1 or ci.c == 2)
				c.P.diMove0 = move0
			end
			if move0 and not lastClosure then
				-- closures only disappear later (dead / replaced by pseudo instructions): a superset stays valid
				lastClosure = {}
				local cur = nil
				for pc = 0, p.sizecode - 1 do
					local x = p.code[pc]
					if x and (x.op == OP.NEWCLOSURE or x.op == OP.DUPCLOSURE) then
						cur = pc
					end
					lastClosure[pc] = cur
				end
			end
		end
		-- v16k perf_c1: for GETUPVAL- / MOVE-first callees, the opcodes the caller must hold from the start on for the
		-- callee's first compared instructions, in matchInlined's order: a GETUPVAL of a captured register consumes
		-- nothing; the GETUPVAL of an "up" capture needs a GETUPVAL with that index (matchInlined checks only op and
		-- b, not dead; kept as -1 - index); a MOVE that cannot begin the call-a-parameter pattern takes the generic
		-- path (live, not pseudo, same op). The prefix goes on past MOVEs only (their shapes and rawRW cannot raise;
		-- rd / wr are local) and ends with the next instruction's opcode (generic path, DI_ALLOWED) or stops at a
		-- RETURN / possible parameter call / missing capture. At a start failing it matchInlined returns nil at that
		-- instruction; the skipped literal scan has no effect.
		local opPre = nil
		if first and (first.op == OP.GETUPVAL or first.op == OP.MOVE) then
			local pp = 0
			while not opPre or #opPre < 4 do
				local pi = c.P.origCode[pp]
				if not pi or pi.op == OP.RETURN then
					break
				end
				if pi.op == OP.GETUPVAL then
					local cap = c.caps[pi.b + 1]
					if not cap then
						break
					end
					if cap.kind ~= "reg" then
						opPre = opPre or {}
						table.insert(opPre, -1 - cap.i)
					end
					pp += 1
				elseif pi.op == OP.MOVE then
					if beginsParamCall(c.P, pp) then
						break
					end
					opPre = opPre or {}
					table.insert(opPre, OP.MOVE)
					pp += pi.size
				else
					if DI_ALLOWED[pi.op] then
						opPre = opPre or {}
						table.insert(opPre, pi.op)
					end
					break
				end
			end
		end
		local si = 1
		local nextFree = c.after
		while si <= #starts do
			local qs = starts[si]
			si += 1
			local qi = p.code[qs]
			if qs < nextFree or not qi or qi.dead or qi.pseudo then
				continue
			end
			if move0 ~= nil and qi.op ~= OP.MOVE then
				if not move0 then
					continue
				end
				local lc = lastClosure[qs - 1]
				if not lc or lc < qs - 24 then
					continue
				end
			end
			-- v16j: printing can discover a lost lexical scope; retry only that site's original inline body
			-- rather than emitting a missing/stale enclosing name (regress RDI11_definition_outside_printed_scope)
			-- v16k deinline2 BQ: retain the original body when this site's printed call would add a frame.
			if (chunk.outerSkip.inline[p.id] and chunk.outerSkip.inline[p.id][qs])
				or (c.outer and chunk.outerSkip[p.id] and chunk.outerSkip[p.id][qs]) then
				continue
			end
			-- cheap rejection on the callee's first plain instructions (they map 1:1, no allocation)
			if starts ~= allPcs then
				local pre = c.P.diPrefix
				if not pre then
					pre = {}
					local pp = 0
					while #pre < 4 do
						local pi = c.P.origCode[pp]
						if not pi or pi.op == OP.GETUPVAL or pi.op == OP.RETURN or pi.op == OP.MOVE or pi.op == OP.CALL
							or not DI_ALLOWED[pi.op] then
							break
						end
						table.insert(pre, shapeOf(c.P, pi))
						pp += pi.size
					end
					c.P.diPrefix = pre
				end
				local qq, rej = qs, false
				for _, sh in pre do
					local x = p.code[qq]
					if not x or x.dead or shapeOf(p, x) ~= sh then
						rej = true
						break
					end
					qq += x.size
				end
				if rej then
					continue
				end
			end
			-- v16k perf_c1: opcode prefix of GETUPVAL- / MOVE-first callees (opPre above)
			if opPre then
				local qq, rej = qs, false
				for _, o in opPre do
					local x = p.code[qq]
					if o < 0 then
						if not (x and x.op == OP.GETUPVAL and x.b == -1 - o) then
							rej = true
							break
						end
					elseif not x or x.dead or x.pseudo or x.op ~= o then
						rej = true
						break
					end
					qq += x.size
				end
				if rej then
					continue
				end
			end
			-- function literals created right before this point (arguments of the call)
			local lits = nil
			do
				local back = qs - 1
				local n = 0
				while back >= 0 and n < 12 do
					local bi = p.code[back]
					if bi and not bi.dead and (bi.op == OP.NEWCLOSURE or bi.op == OP.DUPCLOSURE) then
						local pid = bi.op == OP.NEWCLOSURE and p.p[bi.d] or (p.k[bi.d] and p.k[bi.d].proto)
						local LP = pid and chunk.protos[pid]
						local clean = true
						for x = bi.pc + bi.size, qs - 1 do
							local xi = p.code[x]
							if xi and not xi.dead and xi.op ~= OP.CAPTURE then
								local _, w = rawRW(xi)
								if table.find(w, bi.a) then
									clean = false
								end
							end
						end
						if LP and LP.origCode and not LP.isvararg and clean then
							local lcaps = {}
							local x = bi.pc + bi.size
							while p.code[x] and p.code[x].op == OP.CAPTURE do
								local cc = p.code[x]
								-- v16k deinline2: retain the literal's capture kind for store matching.
								table.insert(lcaps, cc.a == 2 and { kind = "up", i = cc.b } or { kind = "reg", r = cc.b, ref = cc.a == 1 })
								x += 1
							end
							lits = lits or {}
							table.insert(lits, { r = bi.a, P = LP, caps = lcaps, pc = bi.pc }) -- v16k deinline2 CD.
						end
					end
					if bi then
						n += 1
					end
					back -= 1
				end
			end
			local m = matchInlined(c.P, c.P.origCode, c.caps, p, qs, feedsCall, lits, c.R and c.pc or nil)
			if m then
				-- def-use on the current code (computed once, recomputed after every rewrite)
				-- def-use of the original code (computed once: replacing a region only removes reads elsewhere)
				if not du then
					linkMultret(p)
					-- v16k perf_c1: no computeDefUse of the whole function here (it was ~10% of result.txt): the check
					-- below needs only the uses of the region's own definitions, found by duEscapes on the code as it is
					-- now (duLive). Exact: at this point (first match of the call; deinline runs first in analyzeProto on
					-- fresh code) p.code holds no dead or pseudo instruction, so computeDefUse's defUses are exactly the
					-- reads reachable from the definition through successors() without passing a write of the register
					-- (chain / walkDef / liveIn / long-block paths only prune or batch that search). Nothing in deinline
					-- changes the fields readsWrites / successors use (op, a-e, aux, size, ctor, mr) of these
					-- instructions afterwards (rewrites only set .dead and put new pseudo tables into p.code), and
					-- readsWrites cannot raise here (decompileOnce's countWrites already did for every instruction).
					-- Without a rewrite the same computeDefUse still runs at the end (identical state as before);
					-- with one, its results were dropped anyway: p.insns = nil, and the fields left on now-dead
					-- instructions are never read (readers use p.insns / blocks / `not dead` guards).
					du = true
					duLive = {}
					duCode = table.clone(p.code)
					jumps = {}
					for j in eachInsn(p) do
						duLive[j.pc] = j
						local t = jumpTarget(j)
						if t then
							table.insert(jumps, { j.pc, t })
						end
					end
				end
				local ok = true
				-- nothing outside the region jumps into it
				for _, jt in jumps do
					if (jt[1] < qs or jt[1] >= m.E) and jt[2] > qs and jt[2] < m.E then
						ok = false
						break
					end
				end
				-- registers written inside the region (other than the result) are not read after it
				if ok then
					local pc = qs
					while pc < m.E and ok do
						local j = p.code[pc]
						-- v16k perf_c1: the instructions that had defUses (du-time live ones, keys = their writes);
						-- pseudo instructions made after du had none. j.defUses is always nil now: indexing it first
						-- keeps the old error for a nil j.
						if j.defUses == nil and duLive[j.pc] == j then
							local _, w = readsWrites(j)
							for _, r in w do
								-- v16k deinline2: paired SETUPVAL stores are reproduced; check other du-time writes.
								if not (m.captureWrites and m.captureWrites[r]) then
									-- v16k deinline2: direct def-use misses reads through an open reference capture.
									if refCapAll(p)[r] then
										if not captureGraph then
											captureGraph = flowGraph(p)
											captureOpen = openSets(captureGraph)
										end
										if setHas(p, captureGraph, captureOpen, j.pc, r)
											and not (r == m.T and finalResultStore(j, m.E)) then
											ok = false
											break
										end
									end
									if r ~= m.T and duEscapes(j, r, qs, m.E) then
										ok = false
									end
								end
							end
						end
						pc += j.size
					end
				end
				if ok then
					local argRegs, reads = {}, { c.R }
					if not c.R then
						reads = {}
					end
					local nargs = 0
					for n = 0, c.P.numparams - 1 do
						if m.args[n] ~= nil then
							nargs = n + 1
						end
					end
					local argExprs = {}
					for n = 0, nargs - 1 do
						local r = m.args[n]
						if r ~= nil then
							argExprs[n + 1] = { t = "regref", r = r }
							table.insert(reads, r)
							argRegs[r] = true
						else
							argExprs[n + 1] = K(nil, "nil")
						end
					end
					-- debug locals of the inlined callee's parameters / locals disappear with its body
					if p.locvars then
						local keep = {}
						for _, lv in p.locvars do
							local inner = lv.startpc >= qs - 2 * c.P.numparams - 1 and lv.startpc <= m.E and lv.endpc <= m.E
								and (m.written[lv.reg] or argRegs[lv.reg]) and lv.reg ~= m.T
							if not inner then
								table.insert(keep, lv)
							end
						end
						p.locvars = keep
						p.locvarsByReg = nil
					end
					local pc = qs
					while pc < m.E do
						local j = p.code[pc]
						j.dead = true
						pc += j.size
					end
					p.code[qs] = { op = -1, pseudo = true, deinlined = true, pc = qs, size = m.E - qs, target = m.T,
						tree = { t = "call", fn = c.R and { t = "regref", r = c.R }
							-- v16j: scalar definition identity survives tree copying without traversing the
							-- enclosing proto's code/AST (regress R3B_B1b, RDI06_three_enclosing_levels)
							or (c.outer and { t = "outerlocal", owner = c.outer.X.id, defpc = c.outer.pc,
								r = c.outer.r, caller = p.id, callpc = qs }) or { t = "upval", i = c.up },
							args = argExprs },
						reads = reads,
						a = m.T or 0, b = 0, c = 0, d = 0, e = 0 }
					if c.outer then
						-- v16j: keep the actual definition for every nested user (regress R3B_B1a, RDI07)
						c.outer.X.keepClosureDefs = c.outer.X.keepClosureDefs or {}
						c.outer.X.keepClosureDefs[c.outer.pc] = c.outer.r
					end
					-- v16k deinline2 BQ: print-time checks refuse only sites whose actual binding/body is unsafe.
					local site = { caller = p.id, pc = qs, endpc = m.E, callee = c.P.id, target = m.T } -- #192 callee/target; v16k deinline2 BQ4.1: original-code coverage.
					chunk.inlineUsers[c.P.id] = chunk.inlineUsers[c.P.id] or {}
					table.insert(chunk.inlineUsers[c.P.id], site)
					chunk.inlineCallers[p.id] = chunk.inlineCallers[p.id] or {}
					table.insert(chunk.inlineCallers[p.id], site)
					if m.literalProtos then
						for pid in m.literalProtos do
							chunk.inlineLiterals[pid] = chunk.inlineLiterals[pid] or {}
							table.insert(chunk.inlineLiterals[pid], site)
						end
					end
					changed = true
					nextFree = m.E
					continue
				end
			end
		end
	end
	end)
	if not loopOk then
		-- v16k perf_c1: an error after du: the old build had run computeDefUse at du time and the error left that state
		-- (p.insns, instruction fields; its reset below was never reached). Rebuild exactly that state on the du-time
		-- code (no entry was dead then; rewrites since only set .dead and replaced entries of p.code), then re-raise
		-- the same error value.
		if du then
			local cur, revive = p.code, {}
			for _, x in duCode do
				if x.dead then
					revive[x] = x.dead
					x.dead = nil
				end
			end
			p.code = duCode
			computeDefUse(p, computeLeaders(p))
			p.code = cur
			for x, d in revive do
				x.dead = d
			end
		end
		error(loopErr, 0)
	end
	-- v16k perf_c1: matches were found but none rewritten: leave the state the old du step left (computeDefUse on
	-- this unchanged code gives the same p.insns / fields)
	if du and not changed then
		computeDefUse(p, computeLeaders(p))
	end
	if changed then
		p.insns = nil
	end
	return changed
end

-- #99: an and / or chain into one register (`x = a and b and c`) is a run of JUMPIF / JUMPIFNOT candidates on that
-- register with one target and only straight-line code between them. Collapsing it from the innermost jump makes
-- each try see the collapsed tail as one instruction, so the size check refuses it after a few operands and every
-- outer try then walks the whole tail again (superlinear). chainRuns maps the last candidate of a run of 3 or more
-- to its first, which collapseValueRegions tries over the whole chain before the rest of the run
-- #159: a chain of comparisons into one register (`return x ~= 0 and x ~= 1 ...`) does not test the register; it sets
-- it to the short-circuit result (one LOADB T, k without a jump) before each comparison jump. Returns the key of such
-- a link (nil when the straight-line code between the jumps is anything else)
local function loadbLinkKey(p, from, to)
	local T = nil
	local q = from
	while q < to do
		local i = p.code[q]
		if jumpTarget(i) or i.op == OP.RETURN then
			return nil
		end
		if i.op == OP.LOADB then
			if T ~= nil then
				return nil
			end
			T = i.a
		end
		q += i.size
	end
	if T == nil then
		return nil
	end
	q = from
	while q < to do
		local i = p.code[q]
		if i.op ~= OP.LOADB then
			for _, w in writesOf(i) do
				if w == T then
					return nil
				end
			end
		end
		q += i.size
	end
	return "loadb " .. T
end

local function chainRuns(p, cands)
	local runHead = {}
	local first, runKey = 1, nil
	for n = 2, #cands + 1 do
		local j, prev = cands[n], cands[n - 1]
		local key = nil
		if j ~= nil and jumpTarget(j) == jumpTarget(prev) and jumpTarget(j) > j.pc then
			if (j.op == OP.JUMPIF or j.op == OP.JUMPIFNOT) and (prev.op == OP.JUMPIF or prev.op == OP.JUMPIFNOT)
				and j.a == prev.a then
				key = j.a
				local q = prev.pc + prev.size
				while q < j.pc do
					local i = p.code[q]
					if jumpTarget(i) or i.op == OP.RETURN then
						key = nil
						break
					end
					q += i.size
				end
			else
				key = loadbLinkKey(p, prev.pc + prev.size, j.pc)
			end
		end
		-- a run is one key throughout: a link with another key starts a new run at its first candidate
		if key == nil or (runKey ~= nil and key ~= runKey) then
			if n - 1 - first >= 2 then
				runHead[n - 1] = first
			end
			first = if key == nil then n else n - 1
		end
		runKey = key
	end
	return runHead
end

-- Fields of p a failed try can fill in (caches built from the current code, flags read later). The chain head is
-- tried before today's order, so a failure must leave them as they were: the fallback then runs exactly as before
local CHAIN_STATE = { "liveRegionRefused", "regionFlow", "refCapAll", "rtHelpers", "nonConstDefs", "bufferedStores",
	"valueCaptured", "liveCap", "fastcallCalls", "crReach", "crNR", "cqRefCaps" }

local function tryChainHead(chunk, p, head, leaders, badPc, members)
	local saved = {}
	for k, name in CHAIN_STATE do
		local v = p[name]
		saved[k] = if type(v) == "table" then table.clone(v) else v
	end
	-- each member adds about two walks (its exit to the target and the path that continues the chain), so the path
	-- count is linear in members; the budget / blocker shortcuts of later candidates assume the default budget
	if tryValueRegion(chunk, p, head, leaders, badPc, nil, nil, 120 + 2 * members) then
		return true
	end
	for k, name in CHAIN_STATE do
		p[name] = saved[k]
	end
	return false
end

-- returns the leaders of the final instruction stream when they are known (last iteration changed nothing)
function collapseValueRegions(chunk, p, leaders0)
	local stable = nil
	p.regionFlow = nil -- v16k fix_k: flow sets of this call (see regionFlow)
	for _ = 1, 4 do
		local leaders = leaders0 or computeLeaders(p)
		leaders0 = nil
		local cands = {}
		local byTarget = {}
		for i in eachInsn(p) do
			local t = jumpTarget(i)
			if t then
				local lst = byTarget[t]
				if not lst then
					lst = {}
					byTarget[t] = lst
				end
				table.insert(lst, i)
			end
			if COND_JUMPS[i.op] then
				table.insert(cands, i)
			end
		end
		p.jumpByTarget = byTarget
		local changed = false
		-- Reverse order puts every remembered blocker after the next jump.
		-- A collapse changes the instruction stream, invalidating both shortcuts.
		local badPc, budgetPc, budgetEnd
		local runHead = chainRuns(p, cands)
		for n = #cands, 1, -1 do
			local h = runHead[n]
			local head = h and cands[h]
			if head and not head.dead and p.code[head.pc] == head and tryChainHead(chunk, p, head, leaders, badPc, n - h) then
				changed = true
				badPc, budgetPc, budgetEnd = nil, nil, nil
			end
			local j = cands[n]
			if not j.dead and p.code[j.pc] == j then
				local ok, bad, limit = tryValueRegion(chunk, p, j, leaders, badPc, budgetPc, budgetEnd)
				if ok then
					changed = true
					badPc, budgetPc, budgetEnd = nil, nil, nil
				elseif bad then
					badPc = bad
				elseif limit then
					budgetPc, budgetEnd = j.pc, limit
				end
			end
		end
		if not changed then
			stable = leaders
			break
		end
	end
	p.jumpByTarget = nil
	p.regionFlow = nil -- v16k fix_k
	return stable
end end --[[v16k integ (kH): close H5]]


do (function(...) ----------------------------------------------------------------------------------------------------
-- Blocks + per-block lifting
----------------------------------------------------------------------------------------------------
-- debug locals grouped by register (original order kept within each register)
local EMPTY_LIST = table.freeze({})
local EMPTY_LOCVAR_INDEX = table.freeze({ lvs = EMPTY_LIST, orig = EMPTY_LIST, maxEnd = EMPTY_LIST, from = function() return 1 end })
-- v16k perf: sorted = true returns the sorted index of register r instead: rec.lvs = r's debug locals ordered by
-- (startpc, position in the original list), rec.orig[n] = that position, rec.maxEnd[n] = the largest endpc of
-- lvs[1..n], rec.from(x) = the first n with lvs[n].startpc >= x (#lvs + 1 if none). Built once per register and
-- per grouping (a new p.locvarsByReg, e.g. after p.locvars is replaced, gets a new index). The helpers below used
-- to test every debug local of the register on each call (quadratic when a register holds many locals, e.g. one
-- local per loop in a long function: closures family at -g2); they now visit only the locals whose startpc lies in
-- their window and pick the same local (lowest startpc, then first in the original order) or the same truth value.
-- startpc / endpc / pcs are integers, so `startpc > x` is `startpc >= x + 1`.
local function locvarsOf(p, r, sorted)
	local by = p.locvarsByReg
	if not by then
		by = {}
		for _, lv in p.locvars do
			local l = by[lv.reg]
			if not l then
				l = {}
				by[lv.reg] = l
			end
			table.insert(l, lv)
		end
		p.locvarsByReg = by
	end
	if sorted then
		local l = by[r]
		if not l then
			return EMPTY_LOCVAR_INDEX
		end
		local idx = p.locvarsSorted
		if not idx or idx.by ~= by then
			idx = { by = by, regs = {} }
			p.locvarsSorted = idx
		end
		local rec = idx.regs[r]
		if not rec and #l == 1 then
			local lv = l[1]
			rec = { lvs = l, orig = { 1 }, maxEnd = { lv.endpc } }
			function rec.from(x)
				return if lv.startpc < x then 2 else 1
			end
			idx.regs[r] = rec
		end
		if not rec then
			local order = table.create(#l)
			for n = 1, #l do
				order[n] = n
			end
			table.sort(order, function(a, b)
				local x, y = l[a].startpc, l[b].startpc
				if x ~= y then
					return x < y
				end
				return a < b
			end)
			local lvs, orig, maxEnd = table.create(#l), table.create(#l), table.create(#l)
			local m = -math.huge
			for n, k in order do
				local lv = l[k]
				lvs[n], orig[n] = lv, k
				if lv.endpc > m then
					m = lv.endpc
				end
				maxEnd[n] = m
			end
			rec = { lvs = lvs, orig = orig, maxEnd = maxEnd }
			function rec.from(x)
				local lo, hi = 1, #lvs + 1
				while lo < hi do
					local mid = (lo + hi) // 2
					if lvs[mid].startpc < x then
						lo = mid + 1
					else
						hi = mid
					end
				end
				return lo
			end
			idx.regs[r] = rec
		end
		return rec
	end
	return by[r] or EMPTY_LIST
end
local function isLocalDef(p, defPc, r, firstUse)
	if not p.locvars then
		return false
	end
	-- v16k perf: only the locals with defPc < startpc <= firstUse (sorted index, see locvarsOf)
	local rec = locvarsOf(p, r, true)
	local lvs = rec.lvs
	for n = rec.from(defPc + 1), #lvs do
		local lv = lvs[n]
		if lv.startpc > firstUse then
			break
		end
		if lv.endpc > firstUse then
			return true
		end
	end
	return false
end

-- v16j: a debug local of register r that is live at pc (startpc <= pc < endpc): a write to r at pc assigns that
-- local in the source (Luau never uses the register of a live local as a temporary)
local function liveLocvar(p, r, pc)
	if not (p.locvars and pc) then
		return nil
	end
	-- v16k perf: the locals with startpc <= pc, from the last one back while some local up to there still ends
	-- after pc (maxEnd); of those live at pc, the first one in the original order (sorted index, see locvarsOf)
	local rec = locvarsOf(p, r, true)
	local lvs, orig, maxEnd = rec.lvs, rec.orig, rec.maxEnd
	local best, bestK = nil, nil
	for n = rec.from(pc + 1) - 1, 1, -1 do
		if maxEnd[n] <= pc then
			break
		end
		local lv = lvs[n]
		if pc < lv.endpc and (not bestK or orig[n] < bestK) then
			best, bestK = lv, orig[n]
		end
	end
	return best
end
-- Among locals that have started, only the latest end matters for existence.
local function hasLiveLocvar(p, r, pc)
	local rec = locvarsOf(p, r, true)
	local n = rec.from(pc + 1) - 1
	return n > 0 and pc < rec.maxEnd[n]
end

local function addPrep(preps, r, pc, target)
	local rec = preps[r]
	if not rec then
		rec = { starts = {}, maxTarget = {} }
		preps[r] = rec
	end
	local n = #rec.starts + 1
	rec.starts[n] = pc
	rec.maxTarget[n] = math.max(rec.maxTarget[n - 1] or target, target)
end
local function prepBefore(x, y)
	return x.pc < y.pc
end
local function indexPreps(p)
	local ordered = {}
	for _, i in p.code do
		local op = i.op
		if not i.dead and (op == OP.FORNPREP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT) then
			table.insert(ordered, i)
		end
	end
	table.sort(ordered, prepBefore)
	local preps = {}
	for _, i in ordered do
		local t = jumpTarget(i)
		if t then
			addPrep(preps, i.a, i.pc, t)
			addPrep(preps, i.a + 1, i.pc, t)
			-- A numeric loop keeps its hidden index here when the body writes the visible variable.
			addPrep(preps, i.a + 2, i.pc, t)
			-- Generic loops reserve two result slots even when only the key has a debug local.
			if i.op ~= OP.FORNPREP then
				addPrep(preps, i.a + 4, i.pc, t)
			end
		end
	end
	return preps
end
local function hasPrepAt(preps, r, pc)
	local rec = preps[r]
	if not rec then
		return false
	end
	local starts = rec.starts
	local lo, hi = 1, #starts + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if starts[mid] <= pc then
			lo = mid + 1
		else
			hi = mid
		end
	end
	-- Unlike a debug local, a loop covers its target pc too.
	return lo > 1 and pc <= rec.maxTarget[lo - 1]
end
-- v16j: debug locals of an O2-inlined function body start inside an expression of the caller: a register below
-- them holds a temporary (no live debug local, no for-loop control register). Their assignments are still folded
-- like temporaries, so an inlined body stays as compact as before
local function inlinedLocvar(p, lv)
	local cache = p.inlinedLvCache
	if not cache then
		cache = {}
		p.inlinedLvCache = cache
	end
	local v = cache[lv]
	if v == nil then
		if lv.reg == 0 then
			cache[lv] = false
			return false
		end
		local preps = p.inlinedLvPreps
		if not preps then
			preps = indexPreps(p)
			p.inlinedLvPreps = preps
		end
		local pc = lv.startpc
		v = false
		for q = 0, lv.reg - 1 do
			if not hasLiveLocvar(p, q, pc) and not hasPrepAt(preps, q, pc) then
				v = true
				break
			end
		end
		cache[lv] = v
	end
	return v
end
-- DX (#51): relax only the debug-local veto when every match in isLocalDef belongs to an inlined body.
-- Table constructors and pseudo readers keep their bindings; the no-debug self-update guard is unchanged.
local function inlinedOnlyLocalDef(p, defPc, r, firstUse)
	if not p.locvars then
		return false
	end
	local rec = locvarsOf(p, r, true)
	local lvs = rec.lvs
	local found = false
	for n = rec.from(defPc + 1), #lvs do
		local lv = lvs[n]
		if lv.startpc > firstUse then
			break
		end
		if lv.endpc > firstUse then
			if not inlinedLocvar(p, lv) then
				return false
			end
			found = true
		end
	end
	return found
end
-- v16j: a write to r at pc assigns a debug local of the source (live there, not part of an inlined body)
local function assignsLocal(p, r, pc)
	if not (p.locvars and pc) then
		return false
	end
	-- v16k perf: only the locals live at pc, found as in liveLocvar (sorted index, see locvarsOf); inlinedLocvar
	-- only caches its answers, so testing them in another order gives the same result
	local rec = locvarsOf(p, r, true)
	local lvs, maxEnd = rec.lvs, rec.maxEnd
	for n = rec.from(pc + 1) - 1, 1, -1 do
		if maxEnd[n] <= pc then
			break
		end
		local lv = lvs[n]
		if pc < lv.endpc and not inlinedLocvar(p, lv) then
			return true
		end
	end
	return false
end
ASSIGNS_LOCAL = assignsLocal

-- v16i: registers instruction i captures by reference: a CAPTURE REF, or closures inside a collapsed value region
-- (whose own CAPTURE instructions are dead; regress R056)
-- v16j perf: the list is cached on the instruction (CAPTURE operands never change; capRefs is never modified after
-- tryValueRegion creates it); callers only read it
local function refCapsOf(i)
	if i.op == OP.CAPTURE then
		if i.a ~= 1 then
			return nil
		end
		local l = i.refCapList
		if not l then
			l = { i.b }
			i.refCapList = l
		end
		return l
	end
	local cr = i.capRefs
	if cr then
		local l = i.refCapList
		if not l then
			l = {}
			for r in cr do
				table.insert(l, r)
			end
			table.sort(l)
			i.refCapList = l
		end
		return l
	end
	return nil
end
-- every register captured by reference anywhere in p (also by dead instructions: conservative)
local function refCapturedSet(p)
	local set = {}
	local OP_CAPTURE = OP.CAPTURE
	for _, i in p.code do
		-- v16j perf: refCapsOf's registers without the call (a set: order does not matter)
		if i.op == OP_CAPTURE then
			if i.a == 1 then
				set[i.b] = true
			end
		else
			local cr = i.capRefs
			if cr then
				for r in cr do
					set[r] = true
				end
			end
		end
	end
	return set
end

-- v16k fix_k (AK): does closure proto pid write its upvalue u (SETUPVAL), itself or through a closure nested in it
-- that captures the same cell again (CAPTURE UPVAL)? Dead instructions (collapsed value regions) are scanned too
-- (conservative); an unknown proto counts as writing. Memoized per chunk (SETUPVAL / CAPTURE never change)
local function upvalWritten(chunk, pid, u, depth)
	local memo = chunk.upvalWrittenMemo
	if not memo then
		memo = {}
		chunk.upvalWrittenMemo = memo
	end
	local key = pid * 256 + u
	local m = memo[key]
	if m ~= nil then
		return m
	end
	local q = chunk.protos[pid]
	if not q or depth > 64 then
		return true
	end
	memo[key] = false -- (protos cannot nest cyclically; guard only)
	local res = false
	for _, j in q.code do
		local op = j.op
		if op == OP.SETUPVAL and j.b == u then
			res = true
		elseif op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
			local cpid = nil
			if op == OP.NEWCLOSURE then
				cpid = q.p[j.d]
			elseif q.k[j.d] then
				cpid = q.k[j.d].proto
			end
			local pc, n = j.pc + j.size, 0
			while q.code[pc] and q.code[pc].op == OP.CAPTURE do
				local c = q.code[pc]
				if c.a == 2 and c.b == u and (not cpid or upvalWritten(chunk, cpid, n, depth + 1)) then
					res = true
					break
				end
				pc += 1
				n += 1
			end
		end
		if res then
			break
		end
	end
	memo[key] = res
	return res
end
-- v16k fix_k (CS): closure creation sites of the chunk, from the original code (snapshotted before any analysis):
-- byChild[pid] = the sites making proto pid, byParent[id] = the sites inside proto id; a site = { X = the creating
-- proto, child = pid (nil if unknown), caps = its CAPTURE instructions in order }
function Lifter.closureSites(chunk)
	local sites = chunk.csClosureSites
	if sites then
		return sites
	end
	sites = { byChild = {}, byParent = {} }
	for id = 0, #chunk.protos do
		local X = chunk.protos[id]
		local oc = X.origCode or X.code
		local list = {}
		local pc = 0
		while pc < X.sizecode do
			local i = oc[pc]
			if not i then
				break
			end
			if i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE then
				local cpid = nil
				if i.op == OP.NEWCLOSURE then
					cpid = X.p[i.d]
				elseif X.k[i.d] then
					cpid = X.k[i.d].proto
				end
				local caps, x = {}, pc + i.size
				while oc[x] and oc[x].op == OP.CAPTURE do
					table.insert(caps, oc[x])
					x += 1
				end
				local site = { X = X, child = cpid, caps = caps, reg = i.a, pc = pc }
				table.insert(list, site)
				if cpid then
					local l = sites.byChild[cpid]
					if not l then
						l = {}
						sites.byChild[cpid] = l
					end
					table.insert(l, site)
				end
			end
			pc += i.size
		end
		sites.byParent[id] = list
	end
	chunk.csClosureSites = sites
	return sites
end

-- v16k fix_k (CS): can a closure other than proto excl write the cell that upvalue u of proto pid refers to? Writers:
-- closures made inside pid that capture u again, closures the creator of pid makes over the same register (by
-- reference) or upvalue, and so on up the chain of upvalue captures; a by-value capture is a cell of its own
-- (Luau captures by value only a local that is never written again). Unknown -> true
function Lifter.cellWrittenByOthers(chunk, pid, u, excl, depth)
	if depth > 8 then
		return true
	end
	local sites = Lifter.closureSites(chunk)
	for _, o in sites.byParent[pid] or {} do
		if o.child ~= excl then
			for n, c in o.caps do
				if c.a == 2 and c.b == u and (not o.child or upvalWritten(chunk, o.child, n - 1, 0)) then
					return true
				end
			end
		end
	end
	for _, s in sites.byChild[pid] or {} do
		local cap = s.caps[u + 1]
		if not cap then
			return true
		end
		-- A local recursive function captures its own destination. A nested
		-- invocation can update this cell even without a sibling writer.
		if pid == excl then
			for _, c in s.caps do
				if c.a ~= 2 and c.b == s.reg and upvalWritten(chunk, pid, u, 0) then
					return true
				end
			end
		end
		if cap.a == 1 or cap.a == 2 then
			for _, o in sites.byParent[s.X.id] or {} do
				if o.child ~= excl and o.child ~= pid then
					for n, c in o.caps do
						if c.a == cap.a and c.b == cap.b and (not o.child or upvalWritten(chunk, o.child, n - 1, 0)) then
							return true
						end
					end
				end
			end
			if cap.a == 2 and Lifter.cellWrittenByOthers(chunk, s.X.id, cap.b, excl, depth + 1) then
				return true
			end
		end
	end
	return false
end

-- v16k fix_k (CS v6): can the printed program call proto pid's closure directly, so that Luau's O2 inliner may put
-- its body into the caller? Only through a CALL whose function register can hold the closure (its register in the
-- creator or a MOVE copy of it) or through a closure capturing such a register; a closure that is only stored,
-- passed or returned is never inlined. Unknown creation sites -> true. Memoized per chunk
function Lifter.protoCallable(chunk, pid)
	local memo = chunk.csCallable
	if not memo then
		memo = {}
		chunk.csCallable = memo
	end
	local m = memo[pid]
	if m ~= nil then
		return m
	end
	local list = Lifter.closureSites(chunk).byChild[pid]
	m = list == nil or #list == 0
	for _, s in list or EMPTY_LIST do
		local bad = Lifter.callableRegs(chunk, s.X) -- v16k fix_k (CS v7): linear, once per creating proto
		if bad.unknown or bad[s.reg] then
			m = true
			break
		end
	end
	memo[pid] = m
	return m
end

-- At the cell owner, capturing a reader only matters if the capturing
-- closure itself can be called there. Follow even captures it never calls.
local function ownerCaptureEdges(chunk, X, srcOf, bad)
	local sites = Lifter.closureSites(chunk)
	for _, s in sites.byParent[X.id] do
		local child = chunk.protos[s.child]
		if not child or #sites.byChild[s.child] ~= 1 or #s.caps ~= child.nups then
			bad.unknown = true
			return
		end
		for _, c in s.caps do
			if c.a == 0 or c.a == 1 then
				if c.b == s.reg or c.b >= X.maxstack then
					bad.unknown = true
					return
				end
				srcOf[s.reg] = srcOf[s.reg] or {}
				table.insert(srcOf[s.reg], c.b)
			elseif c.a ~= 2 or c.b >= X.nups then
				bad.unknown = true
				return
			end
		end
	end
end

-- Creators may not have been analyzed yet. Only a setup/return suffix
-- rules out a restored call without consulting the eventual inline sites.
local function ownerInstruction(X, i, bad, work)
	local op = i.op
	if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE or op == OP.CAPTURE
		or op == OP.MOVE or op == OP.CLOSEUPVALS or op == OP.RETURN then
		return
	end
	local target = jumpTarget(i)
	if target and target <= i.pc then
		bad.unknown = true
	end
	if X.deinlineOn then
		bad.lastEffect = i.pc
	end
	-- Other uses may pass the closure through an alias we don't model.
	if (op == OP.CALL and i.b == 0) or (op == OP.SETLIST and i.c == 0) then
		bad.unknown = true
		return
	end
	local reads = readsWrites(i)
	for _, r in reads do
		if not bad[r] then
			bad[r] = true
			table.insert(work, r)
		end
	end
end

-- v16k fix_k (CS v7): registers of proto X whose value can reach a CALL's function register or a register a closure
-- captures (by value or reference) through MOVE copies: the backward closure of those registers over the MOVE edges
-- of X's original code (flow-insensitive). Memoized per chunk; unreadable code -> { unknown = true }
function Lifter.callableRegs(chunk, X, owner)
	local key = if owner then "csOwnerRegs" else "csCallableRegs"
	local all = chunk[key]
	if not all then
		all = {}
		chunk[key] = all
	end
	local bad = all[X]
	if bad then
		return bad
	end
	bad = {}
	local srcOf = {} -- MOVE A B: srcOf[A] = the registers copied into A
	local work = {}
	if owner then
		ownerCaptureEdges(chunk, X, srcOf, bad)
	end
	local oc = X.origCode or X.code
	local pc = 0
	while pc < X.sizecode do
		local i = oc[pc]
		if not i then
			bad.unknown = true
			break
		end
		local op = i.op
		if op == OP.MOVE then
			local l = srcOf[i.a]
			if not l then
				l = {}
				srcOf[i.a] = l
			end
			table.insert(l, i.b)
		elseif owner then
			ownerInstruction(X, i, bad, work)
		elseif op == OP.CALL or (op == OP.CAPTURE and i.a ~= 2) then
			local r = op == OP.CALL and i.a or i.b
			if not bad[r] then
				bad[r] = true
				table.insert(work, r)
			end
		end
		pc += i.size
	end
	while #work > 0 do
		local r = table.remove(work)
		for _, b in srcOf[r] or EMPTY_LIST do
			if not bad[b] then
				bad[b] = true
				table.insert(work, b)
			end
		end
	end
	all[X] = bad
	return bad
end

-- A call below the REF boundary still reads an upvalue, not a local.
-- Test the outermost containing closure, not the innermost reader.
local function receiverStaysUpvalue(chunk, p, u)
	local sites = Lifter.closureSites(chunk)
	for _ = 1, 8 do
		local list = sites.byChild[p.id]
		if not list or #list ~= 1 then
			return false
		end
		local s = list[1]
		local cap = s.caps[u + 1]
		if not cap or cap.a == 0 then
			return false
		end
		local bad = Lifter.callableRegs(chunk, s.X, true)
		if bad.unknown then
			return false
		end
		if cap.a == 1 then
			return not bad[s.reg] and (not bad.lastEffect or bad.lastEffect < s.pc)
		end
		p, u = s.X, cap.b
	end
	return false
end

function Lifter.directFieldReceiver(cs, u)
	local p = cs.p
	p.csDirectReceiver = p.csDirectReceiver or {}
	if p.csDirectReceiver[u] == nil then
		p.csDirectReceiver[u] = receiverStaysUpvalue(cs.chunk, p, u)
	end
	return p.csDirectReceiver[u]
end

-- v16k fix_k (CS): cs = Lifter.csLate (the proto being lifted): may a call write upvalue u of it? (memoized)
function Lifter.upvalShared(cs, u)
	local m = cs.memo[u]
	if m == nil then
		m = Lifter.cellWrittenByOthers(cs.chunk, cs.p.id, u, cs.p.id, 0)
			and Lifter.protoCallable(cs.chunk, cs.p.id)
		cs.memo[u] = m
	end
	return m
end

-- v16k fix_k (AK): registers of p captured by reference into a closure that can write that upvalue (upvalWritten);
-- captures inside collapsed value regions (capRefs) count as written
local function closureWrittenSet(chunk, p)
	local set = {}
	for _, i in p.code do
		local op = i.op
		if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
			local pid = nil
			if op == OP.NEWCLOSURE then
				pid = p.p[i.d]
			elseif p.k[i.d] then
				pid = p.k[i.d].proto
			end
			local pc, n = i.pc + i.size, 0
			while p.code[pc] and p.code[pc].op == OP.CAPTURE do
				local c = p.code[pc]
				if c.a == 1 and not set[c.b] and (not pid or upvalWritten(chunk, pid, n, 0)) then
					set[c.b] = true
				end
				pc += 1
				n += 1
			end
		elseif i.capRefs then
			for r in i.capRefs do
				set[r] = true
			end
		end
	end
	return set
end

local function liftEmptyReturn(L, insns, term)
	if not term or insns[1] ~= term or term.dead or term.pseudo or term.op ~= OP.RETURN or term.b ~= 1
		or next(L.pending) ~= nil then
		return nil
	end
	-- No operands or pending values: the statement and block order lists are both empty.
	Lifter.csMaybe = nil
	return { stmts = { { t = "return", values = {}, pc = term.pc } } }
end

local findOrderViolationsShared local function buildBlocks(chunk, p, knownLeaders) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	local leaders = knownLeaders or computeLeaders(p)
	local blocks, blockAt, blockOf = {}, {}, {}
	local cur = nil
	-- v16k perf_c1 (r14): eachInsn's walk inline (same pcs, same order, same dead skip), local counts instead of
	-- table.insert, jumpTarget directly (endsBlock(i) = jumpTarget(i) ~= nil or i.op == OP.RETURN)
	local code, sizecode, OP_RETURN = p.code, p.sizecode, OP.RETURN
	local nBlocks, nCur, cins = 0, 0, nil
	local mayCall = false
	local wpc = 0
	while wpc < sizecode do
		local i = code[wpc]
		wpc += i.size
		if i and not i.dead then
			if not mayCall and (i.op == OP.CALL or i.pseudo) then
				mayCall = true
			end
			local ipc = i.pc
			if leaders[ipc] or not cur then
				cins = {}
				cur = { start = ipc, insns = cins }
				nBlocks += 1
				blocks[nBlocks] = cur
				blockAt[ipc] = cur
				nCur = 0
			end
			nCur += 1
			cins[nCur] = i
			blockOf[ipc] = cur
			cur.endPc = ipc + i.size
			if jumpTarget(i) ~= nil or i.op == OP_RETURN then
				cur.term = i
				cur = nil
			end
		end
	end
	for _, b in blocks do
		b.succ = {}
		b.preds = {}
	end
	for _, b in blocks do
		for _, s in successors(p, b.insns[#b.insns]) do
			local sb = blockAt[s]
			if sb then
				table.insert(b.succ, sb)
				table.insert(sb.preds, b)
			end
		end
	end
	p.blocks, p.blockAt, p.blockOf = blocks, blockAt, blockOf

	local function inlinable(i, r, pending)
		-- v16j: even a single use inside a collapsed value region must not absorb a closure referenced
		-- by another function (regress R3B_B1a_deinlined_outer_local_function_not_declared)
		if p.keepClosureDefs and p.keepClosureDefs[i.pc] == r then
			return false
		end
		local du = i.defUses
		local single = p.duLazy and du and du.single
		local u
		if single then
			u = single(i, r)
			if not u then
				return false
			end
		else
			local uses = du and du[r]
			if not uses or #uses ~= 1 then
				return false
			end
			u = uses[1]
		end
		if u <= i.pc or blockOf[u] ~= blockOf[i.pc] then
			return false
		end
		local ui = p.code[u]
		if ui.op == OP.CAPTURE or (ui.capRefs and ui.capRefs[r]) or (ui.capVals and ui.capVals[r]) then
			return false
		end
		local cnt = 0
		for _, x in ui.reads do
			if x == r then
				cnt += 1
			end
		end
		if cnt ~= 1 then
			return false
		end
		local ud = ui.useDefs[r]
		if not ud or #ud ~= 1 or ud[1] ~= i.pc then
			return false
		end
		-- Keep named table arguments separate when successive calls reuse a register (SN030).
		if isLocalDef(p, i.pc, r, u) and (ui.pseudo or i.op == OP.NEWTABLE or i.op == OP.DUPTABLE
			or not inlinedOnlyLocalDef(p, i.pc, r, u)) then
			-- O2g2 names an inlined parameter even when its only use is returning
			-- it straight into a constructor item (sometimes through a MOVE).
			if i.op ~= OP.GETUPVAL or u ~= i.pc + i.size then
				return false
			end
			local store = if ui.op == OP.MOVE then p.code[u + ui.size] else ui
			local tbl = store and store.ctor and blockOf[store.pc] == blockOf[i.pc] and pending[store.b]
			if not (tbl and tbl.e.t == "table" and tbl.pc < i.pc and not store.dead
				and (store.op == OP.SETTABLEN or store.op == OP.SETTABLEKS)
				and store.a == (ui.op == OP.MOVE and ui.a or r)) then
				return false
			end
		end
		-- v16j: a write while a debug local of r is live assigns that local (`x = x or 1`, `s = tostring(s)`, `y = x`
		-- in a swap): an assignment of the source, never a temporary to fold into its only read (style_names
		-- SN001-SN010)
		if assignsLocal(p, r, i.pc) then
			return false
		end
		if i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE then
			local pid = i.op == OP.NEWCLOSURE and p.p[i.d] or p.k[i.d].proto
			local cp = chunk.protos[pid]
			-- v16: a function value that is only called (directly or by a de-inlined call) was a local function
			if (ui.op == OP.CALL and ui.a == r) or (ui.pseudo and ui.deinlined and ui.tree.fn.t == "regref" and ui.tree.fn.r == r) then
				return false
			end
			if ui.op == OP.MOVE and ui.defUses then
				local uu = ui.defUses[ui.a]
				local ci = uu and #uu == 1 and p.code[uu[1]]
				if ci and ci.op == OP.CALL and ci.a == ui.a then
					return false
				end
			end
			if cp and cp.debugname then
				-- A NEWTABLE prefix made entirely of named functions needs one separate binding.
				if p.ctorSkip and p.ctorSkip[ui.pc] then
					return false
				end
				-- v16: `function name()` / `function t.name()`: the only use stores it under its own name
				local kname = nil
				if (ui.op == OP.SETGLOBAL or ui.op == OP.SETTABLEKS) and p.k[ui.aux] then
					kname = p.k[ui.aux].value
				elseif ui.op == OP.SETTABLE and ui.ctor and ui.c ~= r then
					-- DK: only a literal record field names the closure. Check this lift's actual pending
					-- operands (including capture and order-retry refusals), not just the key's definition.
					local tbl, key = pending[ui.b], pending[ui.c]
					local kd = ui.useDefs[ui.c]
					local ki = kd and #kd == 1 and p.code[kd[1]]
					if tbl and tbl.e.t == "table" and not tbl.ctorBuf and key and ki and key.pc == ki.pc
						and (ki.op == OP.LOADK or ki.op == OP.LOADKX) and key.e.t == "k" and isIdent(key.e.v)
						and ui.pc == i.pc + i.size + cp.nups then
						kname = key.e.v
					end
				end
				if not (kname == cp.debugname and ui.a == r and (ui.op == OP.SETGLOBAL or ui.b ~= r)) then
					return false -- named local functions stay named locals
				end
			end
		end
		return true
	end

	-- registers captured by reference: assignments are visible to closures, never inline them
	local refCaptured = p.refCaptured
	REF_CAPTURED = refCaptured
	local hasRefs = next(refCaptured) ~= nil
	CLOSURE_WRITTEN = hasRefs and closureWrittenSet(chunk, p) or nil -- v16k fix_k (AK)
	-- Dispatch reads boxed captures in order. Otherwise defer the closure
	-- graph walk until an operand actually needs a shared-cell check.
	Lifter.csLate = nil
	if mayCall and not chunk.csDispatchAll and (CLOSURE_WRITTEN or (p.nups or 0) > 0) then
		Lifter.csLate = { chunk = chunk, p = p, memo = {} }
	end
	-- a by-reference capture of register r is open from the CAPTURE until a CLOSEUPVALS covering r
	-- (or the end of the function); outside these ranges the register is an ordinary temporary
	-- register r is open at pc when pc is reachable from a by-reference CAPTURE of r without passing a
	-- CLOSEUPVALS that covers r
	-- by-reference capture ranges as a forward dataflow over tracked registers (see opt_openflow.py)
	local OP_CAPTURE, OP_CLOSE = OP.CAPTURE, OP.CLOSEUPVALS
	local capIdx, capRegs = {}, {}
	if hasRefs then
		for i in eachInsn(p) do
			for _, r in refCapsOf(i) or EMPTY_LIST do
				if not capIdx[r] then
					table.insert(capRegs, r)
					capIdx[r] = #capRegs - 1
				end
			end
		end
	end
	local openIn = {}
	local nWords = (#capRegs + 31) // 32
	local band, bor, bnot, lshift = bit32.band, bit32.bor, bit32.bnot, bit32.lshift
	if #capRegs > 0 then
		-- mask (per word) of tracked registers >= a, cached per close operand
		local killCache = {}
		local function killMask(aReg)
			local m = killCache[aReg]
			if not m then
				m = table.create(nWords, 0)
				for r, k in capIdx do
					if r >= aReg then
						local w = k // 32 + 1
						m[w] = bor(m[w], lshift(1, k % 32))
					end
				end
				killCache[aReg] = m
			end
			return m
		end
		local keep, gen = {}, {}
		for _, blk in blocks do
			local K = table.create(nWords, 0xFFFFFFFF)
			local G = table.create(nWords, 0)
			for _, j in blk.insns do
				local rc = (j.op == OP_CAPTURE or j.capRefs) and refCapsOf(j)
				if rc then
					for _, r in rc do
						local k = capIdx[r]
						local w = k // 32 + 1
						G[w] = bor(G[w], lshift(1, k % 32))
					end
				elseif j.op == OP_CLOSE then
					local m = killMask(j.a)
					for w = 1, nWords do
						local nm = bnot(m[w])
						K[w] = band(K[w], nm)
						G[w] = band(G[w], nm)
					end
				end
			end
			keep[blk], gen[blk] = K, G
			openIn[blk] = table.create(nWords, 0)
		end
		local outOf = {}
		for _, blk in blocks do
			outOf[blk] = table.clone(gen[blk])
		end
		local changed = true
		while changed do
			changed = false
			for _, blk in blocks do
				local inW = openIn[blk]
				for _, pb in blk.preds do
					local o = outOf[pb]
					for w = 1, nWords do
						local v = bor(inW[w], o[w])
						if v ~= inW[w] then
							inW[w] = v
							changed = true
						end
					end
				end
				local o, K, G = outOf[blk], keep[blk], gen[blk]
				for w = 1, nWords do
					o[w] = bor(band(inW[w], K[w]), G[w])
				end
			end
		end
	end
	-- v16k perf: the state at pc was found by scanning the block from its start on every call (quadratic in the size
	-- of long blocks: closures family at -O2, a 2.5k-instruction main block). Now each block keeps, per register r
	-- (built on first use), the instructions that change r's state, in block order: a capture of r by reference
	-- (sets it; tested first, as in the scan) or else a CLOSEUPVALS covering r (clears it). The scan applied each of
	-- them at pcs < pc and a capture at pc itself (a close at pc does not count) to the block's entry state, so the
	-- state is that of the last such change (pcs within a block are distinct and increasing), else the entry state.
	local capEvents = {}
	local function captureOpenAt(r, pc)
		local k = capIdx[r]
		if not k then
			return false
		end
		local B = blockOf[pc]
		if not B then
			return false
		end
		local byReg = capEvents[B]
		if not byReg then
			byReg = {}
			capEvents[B] = byReg
		end
		local ev = byReg[r]
		if not ev then
			local pcs, sets = {}, {}
			for _, j in B.insns do
				if (j.op == OP_CAPTURE and j.a == 1 and j.b == r) or (j.capRefs and j.capRefs[r]) then
					table.insert(pcs, j.pc)
					table.insert(sets, true)
				elseif j.op == OP_CLOSE and j.a <= r then
					table.insert(pcs, j.pc)
					table.insert(sets, false)
				end
			end
			ev = { pcs, sets }
			byReg[r] = ev
		end
		local pcs, sets = ev[1], ev[2]
		-- n = number of changes at pcs <= pc
		local n, hi = 0, #pcs
		while n < hi do
			local mid = (n + hi + 1) // 2
			if pcs[mid] <= pc then
				n = mid
			else
				hi = mid - 1
			end
		end
		if n > 0 and pcs[n] == pc and not sets[n] then
			n -= 1
		end
		if n > 0 then
			return sets[n]
		end
		return band(openIn[B][k // 32 + 1], lshift(1, k % 32)) ~= 0
	end
	-- v16k fix-57698: also for joinMultiAssign, which runs after structuring (regress R57698_*)
	p.captureOpenAt = captureOpenAt
	-- v16k fix-f: for the printer (otherWeb): may a closure share register r at pc? An unknown pc or a register whose
	-- captures are not tracked here (only dead CAPTURE instructions) counts as shared
	p.capOpenAt = function(r, pc)
		if not (blockOf[pc] and capIdx[r]) then
			return true
		end
		return captureOpenAt(r, pc)
	end

	-- v16k perf: early stop of failing attempts (R059 at -O0: 64 attempts on a 924-instruction block whose first
	-- violating statement is pushed at its instruction 77..231; each attempt lifted the whole block). An attempt
	-- returns the violation of the FIRST statement (in output order) whose own order list has one; only without such
	-- a statement do the condition / loop header list and the whole-block list decide. Statements are only appended
	-- and never change once pushed (their expressions' seq / seqSide / outer are set when the values are consumed or
	-- written out, before the statement is built; nothing pending is part of a pushed statement), so checking each
	-- statement right after the instruction that pushed it computes the same order lists, in the same order, and
	-- finds the same first violating statement. Its result seqInfo[v] (or seqInfo[vo]) can still change only through
	-- a pending value with that seq (seqInfo is written when a pending value is consumed or written out; new values
	-- get larger seqs): when none is pending the rest of the lift cannot change the result, and the attempt stops.
	-- Otherwise (and always in the strict lift) it continues as before and returns that violation with the final
	-- seqInfo; without one, the condition / header and whole-block checks follow on the same lists as before.
	-- Lifting raises errors only for malformed operands, independently of what is pending: an error in the part a
	-- stopped attempt skips is raised by the final full lift (a successful attempt has no violation, so it never
	-- stops; the strict lift never stops early), as before.
	-- v16k perf: resume. Attempt n+1 differs from attempt n only in the value newly written out (noInline gains
	-- bad.pc:bad.r; noInline is only consulted for the instruction being lifted), so it lifts every instruction before
	-- bad.pc exactly as attempt n did. From the second attempt of a block on (`from` ~= nil), an attempt records its
	-- quiescent points: before lifting insns[k], while nothing is pending and every statement so far was checked
	-- without a violation. The lifter state there is the statement prefix, the seq counter, the seqInfo entries up to
	-- it (final: nothing pending), packed, emitAtPcs and failed; pending values, consumed / consumedInfo / curPc
	-- (reset per instruction) are empty, and `known` only describes values consumed before, which nothing later reads
	-- (they are inside pushed statements). The checks so far are the order lists of those statements (`all`, passing).
	-- The next attempt starts at the last point at or before bad.pc (from = { rec = previous record, m = point })
	-- with that state, the same statement objects, and the points before it; everything after is lifted as in a
	-- fresh attempt. The skipped prefix was lifted without error before, as it would be again. A point is only
	-- recorded while the lifter holds no other field than those listed in RESUME_STATE (a field added to the Lifter
	-- later is not restored, so its presence disables the points after it is set until it is listed and handled).
	local RESUME_STATE = { chunk = true, p = true, mode = true, strictOrder = true, inlinable = true, pending = true,
		seq = true, stmts = true, seqInfo = true, known = true, consumed = true, consumedInfo = true, consumedDepth = true,
		curPc = true, copyRead = true, packed = true, emitAtPcs = true, failed = true, openBatch = true,
		closeBarrier = true } -- v16k fix_close: closeBarrier is set by liftBlock on every attempt (not restored)
	-- v16k fix_close: every late value of one order list at once (AO-e: the batch attempts below; local to buildBlocks,
	-- so no new chunk-level local). It repeats findOrderViolation on the list without the value found and the values
	-- inside it -- a written-out value leaves the expression, and so do the values it consumed -- until the list has no
	-- violation: the values that one-at-a-time attempts would write out for this list, in the same order. evalOrder
	-- appends a value right after the values inside it (post-order), so those are the elements just before it whose
	-- orderParent is removed too. Only a choice of values to write out: the next attempt re-checks every order list of
	-- the block as before.
	local findOrderViolations = findOrderViolationsShared if not findOrderViolations then function findOrderViolations(list)
		local out = {}
		for _ = 1, #list do
			local v, vo, x = findOrderViolation(list)
			if not v then
				break
			end
			table.insert(out, { v, vo })
			local k = table.find(list, x)
			if not k then
				break
			end
			local gone = { [x] = true }
			for j = k - 1, 1, -1 do
				local e = list[j]
				if not (e.orderParent and gone[e.orderParent]) then
					break
				end
				gone[e] = true
			end
			local rest = {}
			for _, e in list do
				if not gone[e] then
					table.insert(rest, e)
				end
			end
			list = rest
		end
		return out
	end findOrderViolationsShared = findOrderViolations end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k read2: preserve a complete constructor on the first order retry (N). It has no
	-- allocation-time seq: only its children point to it. Internal violations still retry a
	-- child once the constructor is already materialized, so this cannot stall convergence.
	local function orderFailure(s, v, vo)
		local outer = vo and s.L.seqInfo[vo]
		local i = outer and p.code[outer.pc]
		if i and (i.op == OP.NEWTABLE or i.op == OP.DUPTABLE) and i.ctorEnd
			and not s.noInline[outer.pc .. ":" .. outer.r] then
			return outer
		end
		return s.L.seqInfo[v] or outer
	end
	local function record(s)
		return s.snaps and { stmts = s.L.stmts, seqInfo = s.L.seqInfo, all = s.all, snaps = s.snaps } or nil
	end
	-- v16k fix_close: a batch attempt (see the caller) lifts the block from its start and checks the statements as
	-- check does, but from the first violating statement on it goes on: it also takes every later violating
	-- statement whose order-list values are all newer (seq) than every value of the statements since that first
	-- one -- writing out the values chosen before it (each at its own position, with the older pending values it
	-- orders) cannot change such a statement. Each taken statement adds every late value of its order list
	-- (findOrderViolations). The round ends at the first other violating statement (lateStop): the lift stops
	-- there. -> false when the round ends
	local function batchStmt(s, ol, v)
		if not s.found then
			if not v then
				table.move(ol, 1, #ol, #s.all + 1, s.all)
				return true
			end
			s.found = true
		elseif v then
			for _, e in ol do
				if e.seq <= s.lateMax then
					s.lateStop = true
					return false
				end
			end
		end
		if v then
			for _, w in findOrderViolations(ol) do
				table.insert(s.late, w)
			end
		end
		for _, e in ol do
			if e.seq > s.lateMax then
				s.lateMax = e.seq
			end
		end
		return true
	end
	-- v16k fix_close: the late values of a batch attempt as seqInfo entries ({ pc, r }: the caller's noInline keys)
	local function lateInfo(s, ws)
		local bads = {}
		for _, w in ws do
			local info = orderFailure(s, w[1], w[2])
			if info then
				table.insert(bads, info)
			end
		end
		return bads
	end
	local function check(s)
		local stmts = s.L.stmts
		for n = s.checked + 1, #stmts do
			Lifter.csMaybe = nil -- v16k fix_k (CS v8)
			local ol = stmtOrder(stmts[n])
			local v, vo = findOrderViolation(ol)
			if s.batch and (v or not Lifter.csMaybe or s.found) then
				if not batchStmt(s, ol, v) then
					break
				end
				continue
			end
			-- v16k fix_k (CS): the order the printed statement has once O2 inlining turns shared upvalues into
			-- registers and drops calls between builtin arguments (late leaves); both orders must agree
			if not v and Lifter.csLate and Lifter.csMaybe then -- v16k fix_k (CS v8): only with a candidate leaf
				table.clear(Lifter.csLateLeaves) -- v16k fix_k (CS v5)
				Lifter.csLateMode = true
				local ol2 = stmtOrder(stmts[n])
				Lifter.csLateMode = nil
				-- v16k fix_k (CS v5): only inversions of moved leaves against calls
				if next(Lifter.csLateLeaves) ~= nil then
					v, vo = Lifter.findLateViolation(ol2)
					table.clear(Lifter.csLateLeaves)
				end
			end
			if v then
				if s.batch then
					table.insert(s.late, { v, vo })
					s.found, s.lateStop = true, true
					break
				end
				s.found, s.fv, s.fvo = true, v, vo
				break
			end
			table.move(ol, 1, #ol, #s.all + 1, s.all)
		end
		s.checked = #stmts
	end
	local function liftBlock(b, noInline, strictOrder, from, barrier, batch)
		CUR_BLOCK = b -- v16k fix_k (AK)
		local L = Lifter.new(chunk, p, "main")
		L.strictOrder = strictOrder
		L.closeBarrier = barrier or nil -- v16k fix_close: the dispatch printer's lift (see Lifter:lift1 CLOSEUPVALS)
		-- v16k perf_c1 (r14): noInline only changes between attempts; without entries no key string is built
		local anyNoInline = next(noInline) ~= nil
		L.inlinable = function(i, r)
			if captureOpenAt(r, i.pc) or (anyNoInline and noInline[i.pc .. ":" .. r]) then
				return false
			end
			return inlinable(i, r, L.pending)
		end
		local term = b.term
		local insns = b.insns
		if #blocks == 1 and not from and not strictOrder then
			L:checkInlineStack(insns)
			if #insns == 1 and from == nil and L.inlineStack == nil and not batch and not barrier and not anyNoInline then
				local res = liftEmptyReturn(L, insns, term)
				if res then
					return res
				end
			end
		end
		local all = {}
		local late = {} -- v16k fix_close: batch attempts (batchStmt)
		local snaps, k0 = from and {} or nil, 1
		local s = {
			L = L, noInline = noInline, batch = batch,
			all = all, late = late, snaps = snaps,
			checked = 0, found = false, fv = nil, fvo = nil,
			lateMax = -math.huge, lateStop = false,
		}
		if type(from) == "table" then
			local R, m = from.rec, from.m
			local q = R.snaps[m]
			k0 = q.k
			L.seq = q.seq
			table.move(R.stmts, 1, q.n, 1, L.stmts)
			local si, rsi = L.seqInfo, R.seqInfo
			for sq = 1, q.seq do
				si[sq] = rsi[sq]
			end
			if q.x then
				L.packed = q.x.packed and table.clone(q.x.packed)
				L.emitAtPcs = q.x.emitAtPcs and table.clone(q.x.emitAtPcs)
				L.failed = q.x.failed
			end
			table.move(R.all, 1, q.nall, 1, all)
			s.checked = q.n
			table.move(R.snaps, 1, m - 1, 1, snaps)
		end
		for k = k0, #insns do
			local i = insns[k]
			local quiet = snaps and not s.found and next(L.pending) == nil
			if quiet then
				for key in L do
					if not RESUME_STATE[key] then
						quiet = false
						break
					end
				end
			end
			if quiet then
				local x = false
				if L.packed or L.emitAtPcs or L.failed then
					x = { packed = L.packed and table.clone(L.packed), emitAtPcs = L.emitAtPcs and table.clone(L.emitAtPcs),
						failed = L.failed }
				end
				table.insert(snaps, { k = k, pc = i.pc, seq = L.seq, n = #L.stmts, nall = #all, x = x })
			end
			if i ~= term or i.op == OP.RETURN or i.op == OP.LOADB then
				if not L:lift(i) then
					L:emit({ t = "comment", text = "unsupported opcode " .. tostring(OPNAMES[i.op] or i.op), pc = i.pc })
				end
				if not s.found or (batch and not s.lateStop) then -- v16k fix_close: a batch attempt checks on (batchStmt)
					check(s)
					if s.lateStop then
						return nil, lateInfo(s, late)
					end
					if s.found and not strictOrder and not batch then
						local final = true
						for _, pe in L.pending do
							if pe.seq == s.fv or pe.seq == s.fvo then
								final = false
								break
							end
						end
						if final then
							return nil, orderFailure(s, s.fv, s.fvo), record(s)
						end
					end
				end
			end
		end
		local res, extra = {}, {}
		if term then
			local op = term.op
			if COND_JUMPS[op] then
				res.cond = L:cond(term)
				table.insert(extra, res.cond)
			elseif op == OP.FORNPREP then
				local start = L:get(term.a + 2)
				local limit = L:get(term.a)
				local step = L:get(term.a + 1)
				res.forn = { start = start, limit = limit, step = step }
				table.insert(extra, start)
				table.insert(extra, limit)
				table.insert(extra, step)
			elseif op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
				local exprs = {}
				for r = term.a, term.a + 2 do
					local e = L:get(r)
					if e.t ~= "groupcont" then
						table.insert(exprs, e)
					end
				end
				while #exprs > 1 and exprs[#exprs].t == "k" and exprs[#exprs].kind == "nil" do
					table.remove(exprs)
				end
				res.forg = { exprs = exprs }
				for _, e in exprs do
					table.insert(extra, e)
				end
			end
		end
		local rest = {}
		for r, pe in L.pending do
			if pe.e.t ~= "self" then
				table.insert(rest, r)
			end
		end
		table.sort(rest, function(x, y)
			return L.pending[x].seq < L.pending[y].seq
		end)
		for _, r in rest do
			if L.pending[r] then
				L:materialize(r)
			end
		end
		res.stmts = L.stmts
		-- v16j: the order lists of all statements and then of the block's condition / loop header, in output order:
		-- each statement on its own is checked first (as before); then the whole block. Statements are emitted in
		-- an order the lifter derives from the pending values' own seq, but a written-out value can contain older
		-- values it consumed: `c *= f(1); c, a = f(2), c + a` at -O0 wrote `local v1 = f(2)` before
		-- `a = c * f(1) + a` (fuzz_r3b B8; regress_names2 RN010-RN013)
		-- v16k perf: statements are checked as they are pushed (see above); here the ones pushed since
		if not s.found or (batch and not s.lateStop) then -- v16k fix_close: (batchStmt)
			check(s)
		end
		if s.found then
			if batch then -- v16k fix_close
				return nil, lateInfo(s, late)
			end
			return nil, orderFailure(s, s.fv, s.fvo), record(s)
		end
		local list = {}
		Lifter.csMaybe = nil -- v16k fix_k (CS v8)
		for _, e in extra do
			evalOrder(e, list)
		end
		local v, vo = findOrderViolation(list)
		if not v and Lifter.csLate and Lifter.csMaybe then -- v16k fix_k (CS): the second order check (see check above)
			table.clear(Lifter.csLateLeaves) -- v16k fix_k (CS v5)
			Lifter.csLateMode = true
			local list2 = {}
			for _, e in extra do
				evalOrder(e, list2)
			end
			Lifter.csLateMode = nil
			if next(Lifter.csLateLeaves) ~= nil then -- v16k fix_k (CS v5): see check above
				v, vo = Lifter.findLateViolation(list2)
				table.clear(Lifter.csLateLeaves)
			end
		end
		if v then
			if batch then -- v16k fix_close
				local violations = findOrderViolations(list)
				if #violations == 0 then
					table.insert(violations, { v, vo })
				end
				return nil, lateInfo(s, violations)
			end
			return nil, orderFailure(s, v, vo), record(s)
		end
		table.move(list, 1, #list, #all + 1, all)
		v, vo = findOrderViolation(all)
		if v then
			if batch then -- v16k fix_close
				return nil, lateInfo(s, findOrderViolations(all))
			end
			-- (the next attempt copies `all` only up to a quiescent point, never the header's part appended here)
			return nil, orderFailure(s, v, vo), record(s)
		end
		return res
	end

	-- v16k fix_close: one block's lift with the evaluation-order retries; `barrier` = the copy for the dispatch printer
	-- (Lifter.closeBarrier, see Lifter:lift1 CLOSEUPVALS)
	local function liftRetrying(b, barrier)
		local noInline = {}
		local res
		local from = nil -- v16k perf: resume point for the next attempt (see liftBlock)
		for _ = 1, 64 do
			local bad, rec
			res, bad, rec = liftBlock(b, noInline, nil, from, barrier)
			if res or not bad then
				break
			end
			noInline[bad.pc .. ":" .. bad.r] = true
			from = true
			if rec then
				for m = #rec.snaps, 1, -1 do
					if rec.snaps[m].pc <= bad.pc then
						from = { rec = rec, m = m }
						break
					end
				end
			end
		end
		-- v16k fix_close: one value per attempt did not converge in 64 attempts (AO-e: an 887-instruction block whose
		-- three sums read about 150 inlined loads, each after the sum's previous `+`, needs 77). Batch attempts (see
		-- batchStmt): each writes out every late value of the first violating statement and of the later independent
		-- ones at once, then lifts the block again -- at most 64 attempts, and only while each one adds a value. An
		-- accepted result passed every order check of the block, as with any attempt. Blocks that converged in the 64
		-- attempts never get here (output unchanged); without convergence the strict lift below follows as before
		-- (it writes out every value that runs code or reads memory: 613 locals in that block, over the limit of 200)
		if not res then
			for _ = 1, 64 do
				local bads
				res, bads = liftBlock(b, noInline, nil, nil, barrier, true)
				if res or not bads then
					break
				end
				local added = false
				for _, bad in bads do
					local key = bad.pc .. ":" .. bad.r
					if not noInline[key] then
						noInline[key] = true
						added = true
					end
				end
				if not added then
					break
				end
			end
		end
		if not res then
			-- v16i: writing out one value per attempt did not converge (large blocks with many ordered values):
			-- lift once more without inlining any value that runs code or reads memory -- every such value is
			-- then a statement at its original position, so the order holds by construction (regress R057)
			local bad
			res, bad = liftBlock(b, noInline, true, nil, barrier)
		end
		if not res then
			error("could not establish evaluation order in block at pc " .. b.start, 0)
		end
		return res
	end
	for _, b in blocks do
		local res = liftRetrying(b)
		b.cond, b.forn, b.forg, b.stmts = res.cond, res.forn, res.forg, res.stmts
		-- v16k read2: a pure table load used only by one adjacent read/modify/write can feed
		-- the compound assignment directly. Do this after lifting so no multi-use pending
		-- expression is consumed twice, and require the key/RHS to be side-effect-free (RD6).
		for n = #b.stmts - 1, 1, -1 do
			local from, update = b.stmts[n], b.stmts[n + 1]
			-- v16k perf_c1 (P2): the tests below need an assign of a GETUPVAL / GETIMPORT value followed by an assign;
			-- checked first (same verdict: what the conjunction reads before failing has no effect)
			local di = from.pc and p.code[from.pc]
			if not (di and (di.op == OP.GETUPVAL or di.op == OP.GETIMPORT)) or from.t ~= "assign" or update.t ~= "assign" then
				continue
			end
			local dst = from.t == "assign" and #from.targets == 1 and #from.values == 1 and from.targets[1]
			local tg = update.t == "assign" and #update.targets == 1 and #update.values == 1 and update.targets[1]
			local v = update.values and update.values[1]
			if not (dst and dst.t == "reg" and tg and tg.t == "index" and tg.obj.t == "reg"
				and tg.obj.r == dst.r and v and v.t == "bin" and eqExpr(v.l, tg)
				and di and (di.op == OP.GETUPVAL or di.op == OP.GETIMPORT) and di.a == dst.r) then
				continue
			end
			local compound = v.op == "+" or v.op == "-" or v.op == "*" or v.op == "/" or v.op == "//"
				or v.op == "%" or v.op == "^" or v.op == ".."
			local r = dst.r
			local uses = di.defUses and di.defUses[r]
			if not compound or not uses or #uses ~= 2 or not table.find(uses, update.pc)
				or isLocalDef(p, di.pc, r, math.min(uses[1], uses[2])) or assignsLocal(p, r, di.pc)
				or captureOpenAt(r, di.pc) then
				continue
			end
			local readPc = uses[1] == update.pc and uses[2] or uses[1]
			local read = p.code[readPc]
			local defs = read and read.useDefs[r]
			if not (read and (read.op == OP.GETTABLEKS or read.op == OP.GETTABLEN or read.op == OP.GETTABLE)
				and read.b == r and defs and #defs == 1 and defs[1] == di.pc) then
				continue
			end
			local keySum, rhsSum = summarize(tg.key), summarize(v.r)
			-- v16k fix-f CL-g: the object's own read (one GETIMPORT / GETUPVAL) may run code -- an __index getter, for
			-- a standard name too since CL-g -- but both forms evaluate it exactly once and first (`math.n += d`
			-- compiles to the same GETIMPORT, GETTABLEKS, op, SETTABLEKS): only the key and the right operand must
			-- be pure (style S016_RD6; regress CLG05, CLG06)
			if keySum.side or keySum.mem or rhsSum.side or rhsSum.mem
				or keySum.regs[r] or rhsSum.regs[r] then
				continue
			end
			tg.obj, v.l.obj = from.values[1], from.values[1]
			table.remove(b.stmts, n)
		end
		-- v16k fix_close: a close with values still pending (Lifter:lift1 CLOSEUPVALS): the dispatch printer gets its
		-- own lift of the block, which writes them out before the close (Printer:dispatchBody)
		for _, st in res.stmts do
			if st.t == "close" and st.pendingValues then
				b.dispatchLift = liftRetrying(b, true)
				break
			end
		end
	end
	REF_CAPTURED = nil
	CLOSURE_WRITTEN = nil -- v16k fix_k (AK)
	Lifter.csLate = nil -- v16k fix_k (CS)
	CUR_BLOCK = nil
	return blocks
end

do (function(...) ----------------------------------------------------------------------------------------------------
-- Structuring
----------------------------------------------------------------------------------------------------
local Structurer = {}
Structurer.__index = Structurer

function Structurer.new(chunk, p)
	-- dupBudget limits how many instructions may be copied into two branches (prevents exponential output)
	local self = setmetatable({ chunk = chunk, p = p, errors = 0, dupBudget = 200 }, Structurer)
	self.backSrc = {}
	for i in eachInsn(p) do
		local op = i.op
		if op == OP.JUMP or op == OP.JUMPBACK or op == OP.JUMPX or COND_JUMPS[op] then
			local t = jumpTarget(i)
			if t <= i.pc then
				self.backSrc[t] = self.backSrc[t] or {}
				table.insert(self.backSrc[t], i.pc)
			end
		end
	end
	self.reachable = {}
	local stack = { p.blockAt[0] }
	while #stack > 0 do
		local b = table.remove(stack)
		if b and not self.reachable[b] then
			self.reachable[b] = true
			for _, sb in b.succ do
				table.insert(stack, sb)
			end
		end
	end
	return self
end

-- a small block that only computes and returns: safe to duplicate
function Structurer:exitBlockStmts(pc)
	local b = self.p.blockAt[pc]
	if not b or not b.term or b.term.op ~= OP.RETURN or #b.stmts > 30 then
		return nil
	end
	return b.stmts
end

-- follow empty blocks that only jump forward
-- v16k fix_gij: query = only look (no routedThrough marks): the callers passing `true` (breakSeq, conditionalBody's
-- v14/v15 checks) ask a question, but the parameter did not exist, so they marked e.g. a merge `break` block that is
-- still reached (R4A_J6); also used for chains that are still growing or reverted (Structurer:chain)
function Structurer:resolveTrivial(pc, keep, query)
	local guard = 0
	while pc ~= keep and guard < 50 do
		guard += 1
		local b = self.p.blockAt[pc]
		if b and #b.stmts == 0 and b.term and (b.term.op == OP.JUMP or b.term.op == OP.JUMPX) and #b.insns == 1 then
			local t = jumpTarget(b.term)
			if t <= pc then
				break
			end
			-- conditions jump *through* this block; it must not be printed again as its own statement
			if not query then
				self.routedThrough = self.routedThrough or {}
				self.routedThrough[pc] = true
			end
			pc = t
		else
			break
		end
	end
	return pc
end

-- v16k fix_gij: the block at pc is entered by an edge the structure being built prints as "continue here" (the
-- then-branch's end jump to the merge, a reverted chain's own jump): a routed-through mark left -- before or after this
-- call -- by a chain whose condition resolved OTHER edges through that block must not hide it from Structurer:range
-- (printing a jump block is harmless: its jump becomes break / continue / nothing, as for any jump block)
function Structurer:entered(pc)
	local b = self.p.blockAt[pc]
	if b and self.reachable[b] then
		self.forceVisit = self.forceVisit or {}
		self.forceVisit[pc] = true
	end
end

-- v16k fix_gij: Structurer:range continues at pc after a construct it just printed (an if, a loop, a for loop): every path
-- that leaves the construct normally runs on there, so the block at pc is entered -- whatever routed-through marks it
-- carries (a mark only says that SOME edges were printed by resolving through the block). One rule for every merge /
-- exit a construct hands back: R4A_NEW8 = bug AZ (an if-chain's merge `break`, marked by the resolution of a dead loop
-- exit, entered only by an elseif arm's end jump), R5B_NEW2 = bug BC (the dup-else path marks its own merge `break`
-- through chainCond and returns it); v4's then-branch end jumps (F6/F7) and v4k's jump over dead code (R4A_J7) record
-- entries of the same kind where they happen. Except a block that a sub-region's past-region edge was accepted to skip
-- (Structurer:relySkipped): then the construct's paths run on past it -- in R4A_NEW11 (= bug BK) the if's merge is a
-- return block printed as a copy for its only live edge, and the if's other exit (`continue` = the one-shot loop's
-- exit) was accepted past it; entering it printed the return again in sequence, on that path
function Structurer:continueAt(pc, e)
	if pc < e and not (self.reliedSkip and self.reliedSkip[pc]) then
		self:entered(pc)
	end
	return pc
end

-- v16k fix_gij: a back jump into pc from a reachable block, i.e. pc heads a loop that can iterate. backSrc holds every
-- backward jump, also dead ones (the until-test of `repeat return until c`): a copied RETURN block that only such a jump
-- re-enters is no live loop header, and printing it again let the arm before it fall into it (R4A_NEW14 = bug BN)
function Structurer:liveBack(pc)
	for _, src in self.backSrc[pc] or {} do
		local sb = self.p.blockOf[src]
		if not sb or self.reachable[sb] then
			return true
		end
	end
	return false
end

-- v16k fix_gij: a block conditions route through (routedThrough) that nothing falls into is not printed by
-- Structurer:range (moved here from range: the JUMP case below also jumps over such blocks)
function Structurer:routedSkip(b)
	local routed = self.routedThrough and self.routedThrough[b.start]
	local copied = self.copiedFrom and self.copiedFrom[b.start]
	if not (routed or copied) or self:liveBack(b.start) or (self.forceVisit and self.forceVisit[b.start]) then
		return false
	end
	-- v16k fix_gij: a return block whose statements were copied for some of its incoming edges (Structurer:copied) is
	-- printed again in sequence only if another reachable edge enters it: one not printed as a copy and not through a
	-- skipped jump block (R4A_NEW6 / NEW6b = bug AJ: the then-path fell into the else-branch's copied `return x`)
	if copied and not routed then
		for _, pb in b.preds do
			local jumpOnly = #pb.stmts == 0 and #pb.insns == 1 and pb.term and (pb.term.op == OP.JUMP or pb.term.op == OP.JUMPX)
			-- v16k fix_gij: a jump-only predecessor registered as copied covers only the path that reaches its printed
			-- jump; a condition that routed its exit THROUGH it (Structurer:resolveTrivial) went on to b as its merge, and
			-- that edge is no copy (R4A_NEW20 = bug CT, a regression of v4j's AJ rule: at O0 the inner then-arm falls into
			-- `JUMP -> b`, printed as a copy of b, while the inner condition's false exit was routed through the same block,
			-- so b was skipped and the false path missed the return)
			local routedPb = jumpOnly and self.routedThrough and self.routedThrough[pb.start]
			if self.reachable[pb] and (not copied[pb.start] or routedPb) and not (jumpOnly and self:routedSkip(pb)) then
				return false
			end
		end
	end
	-- only skip if nothing falls through into it (every predecessor reaches it by an explicit jump)
	for _, pb in b.preds do
		-- v16k fix_gij: ... nothing that runs: a dead block (not reachable, not force-visited) is not printed, so it falls
		-- into nothing (the same dead-edge rule as liveBack above, bug BN)
		if not (self.reachable[pb] or (self.forceVisit and self.forceVisit[pb.start])) then
			continue
		elseif pb.endPc == b.start and pb.term and jumpTarget(pb.term) ~= b.start
			and not (pb.term.op == OP.JUMP or pb.term.op == OP.JUMPX or pb.term.op == OP.JUMPBACK
				or pb.term.op == OP.RETURN or (pb.term.op == OP.LOADB and pb.term.c ~= 0)) then
			return false
		elseif pb.endPc == b.start and not pb.term then
			return false
		elseif pb.endPc == b.start and jumpTarget(pb.term) == b.start then
			-- v16k fix_gij: a jump to the very next instruction (D = 0: O0 `if c then end`, an empty else) enters the
			-- block in sequence like a fall-through (R4A_J1 = bug J)
			return false
		end
	end
	return true
end

-- v16k fix_gij: the exit block at x was printed as a copy for the edges from the blocks in `from` (see routedSkip)
function Structurer:copied(x, from)
	self.copiedFrom = self.copiedFrom or {}
	local m = self.copiedFrom[x] or {}
	self.copiedFrom[x] = m
	for _, b in from do
		m[b.start] = true
	end
end

-- v16k fix_gij: the span [start, exit) of a loop range / Structurer:loop prints, by its natural exit (bug CN)
function Structurer:loopSpanAt(exit, start)
	self.loopSpan = self.loopSpan or {}
	self.loopSpan[exit] = start
end

-- v16k fix_gij: a copy of the exit block at x printed where a loop over [from, to) continues also prints every reachable
-- edge into x whose jump lies in [from, to): Luau threads the loop's exits -- FORNPREP's zero-trip skip, the body's
-- breaks, a while / repeat condition's exit -- past the jump-only block after the loop straight to x, and the printed
-- loop leads each of them to the end of the loop statement, i.e. to this copy. Unregistered, they kept routedSkip(x)
-- false, so x was also printed in sequence and another path (an else arm's `continue`) fell into it (R4A_NEW19 = bug
-- CN, family AJ)
function Structurer:copiedSpan(x, from, to)
	local xb = self.p.blockAt[x]
	if not xb then
		return
	end
	local edges = {}
	for _, pb in xb.preds do
		if pb.term and pb.term.pc >= from and pb.term.pc < to and self.reachable[pb] then
			table.insert(edges, pb)
		end
	end
	self:copied(x, edges)
end

-- v16k fix_gij: Structurer:range would print nothing in [from, to): every block there is dead or routed through
function Structurer:allSkipped(from, to)
	for _, b in self.p.blocks do
		if b.start >= from and b.start < to and (self.reachable[b] or (self.forceVisit and self.forceVisit[b.start]))
			and not self:routedSkip(b) then
			return false
		end
	end
	return true
end

function Structurer:allUnreachable(from, to)
	for _, b in self.p.blocks do
		if b.start >= from and b.start < to and self.reachable[b] then
			return false
		end
	end
	return true
end

-- the block that ends exactly at pc (instructions can be two words long, so pc - 1 is not reliable)
function Structurer:blockEndingAt(pc)
	if not self.endAt then
		self.endAt = {}
		for _, b in self.p.blocks do
			self.endAt[b.endPc] = b
		end
	end
	return self.endAt[pc]
end

-- Luau rejects `repeat ... continue ... until x` when x is a local declared in the body after the continue.
-- If the until-condition reads registers written inside the loop and the body uses continue, use the exact
-- state-machine output for this function instead.
function Structurer:checkRepeatContinue(body, cond, s, e)
	local function hasContinue(list)
		for _, st in list do
			if st.t == "continue" then
				return true
			elseif st.t == "if" and (hasContinue(st.thenB) or (st.elseB and hasContinue(st.elseB))) then
				return true
			end
		end
		return false
	end
	if not hasContinue(body) then
		return
	end
	-- v14: the printer declares condition variables that the body writes before the loop (see Printer:stmt
	-- "repeat"), which is only unsafe when a closure in the loop captures one of them (it must see a fresh
	-- local per iteration). Only that case still needs the fallback.
	local regs = summarize(cond).regs
	local written = {}
	for _, i in self.p.insns do
		if i.pc >= s and i.pc < e and not i.dead then
			for _, w in i.writes do
				if regs[w] then
					written[w] = true
				end
			end
		end
	end
	-- a captured variable is declared (fresh) at its first write in the body; Luau only rejects the loop when
	-- that declaration comes after a continue (regress R034)
	local firstCont = math.huge
	local function scan(list, pcHint)
		for _, st in list do
			local here = st.pc or pcHint
			if st.t == "continue" then
				firstCont = math.min(firstCont, here or s)
			end
			for _, k in { "thenB", "elseB" } do
				if st[k] then
					scan(st[k], here)
				end
			end
		end
	end
	scan(body, s)
	local firstWrite = {}
	for _, i in self.p.insns do
		if i.pc >= s and i.pc < e and not i.dead then
			for _, w in i.writes do
				if written[w] and (not firstWrite[w] or i.pc < firstWrite[w]) then
					firstWrite[w] = i.pc
				end
			end
		end
	end
	for _, i in self.p.insns do
		if i.pc >= s and i.pc < e and not i.dead and i.op == OP.CAPTURE and written[i.b] and firstWrite[i.b] > firstCont then
			self.errors += 1
			return
		end
		-- v16i: captures inside value regions (regress R056)
		if i.pc >= s and i.pc < e and not i.dead and (i.capRefs or i.capVals) then
			for w in written do
				if ((i.capRefs and i.capRefs[w]) or (i.capVals and i.capVals[w])) and firstWrite[w] > firstCont then
					self.errors += 1
					return
				end
			end
		end
	end
end

-- L is a plain back-jump to the loop header: jumping to it is the same as `continue`
function Structurer:latchOf(L, header)
	local b = self.p.blockAt[L]
	if b and #b.stmts == 0 and #b.insns == 1 and b.term and (b.term.op == OP.JUMPBACK or b.term.op == OP.JUMP)
		and jumpTarget(b.term) == header then
		return L
	end
	return nil
end

function Structurer:isCondOnly(b)
	return b and b.cond ~= nil and #b.stmts == 0
end

do --[[v16k integ (kH): open H6]] local function isJumpOnly(b)
	return b and #b.stmts == 0 and #b.insns == 1 and b.term and (b.term.op == OP.JUMP or b.term.op == OP.JUMPX)
end

-- Structurer:chain's exits: the targets of the edges of `nodes` that leave the chain (inChain), resolved through jump
-- blocks unless they enter the chain (ex = set, list = in edge order), and whether a new resolution moved an edge
-- resolveTrivial(s0) does not depend on the chain, only the inChain test does: cache the resolved targets
-- v16k fix_gij: resolved without marking; only the exits of the chain returned with two exits are marked (chain)
-- v17 perf (#208): a function of its own, not two closures per chain (same calls, same order)
local function chainExits(self, nodes, inChain, resolved)
	local ex, list = {}, {}
	local moved = false
	for _, n in nodes do
		local t = n.term
		for k = 1, 2 do
			local s0 = k == 1 and (t.pc + t.size) or jumpTarget(t)
			local s = s0
			if not inChain[s] then
				s = resolved[s0]
				if s == nil then
					s = self:resolveTrivial(s0, nil, true)
					resolved[s0] = s
					moved = moved or s ~= s0
				end
			end
			if not inChain[s] and not ex[s] then
				ex[s] = true
				table.insert(list, s)
			end
		end
	end
	return ex, list, moved
end

-- condition chain starting at block b (short-circuit condition with exactly two exits)
-- v16k fix_gij: limit = end of the region being structured: blocks from there on belong to the enclosing construct
function Structurer:chain(b, limit)
	local nodes = { b }
	local inChain = { [b.start] = true }
	local resolved = {} -- chainExits' cache
	local moved = false -- some edge resolved past its start (through a jump block)
	local best = 1
	while true do
		local last = nodes[#nodes]
		local cand = self.p.blockAt[last.endPc]
		if isJumpOnly(cand) then
			local after = self.p.blockAt[cand.endPc]
			if self:isCondOnly(after) then
				cand = after
			end
		end
		if not self:isCondOnly(cand) then
			break
		end
		-- v16k fix_gij: never take a block of the enclosing construct into a chain of this region: a repeat body ending in
		-- a condition (an empty `if`, or until-operands left in the body by Structurer:loop's until-walk, which stops at
		-- a jump block such as `not x and true`'s JUMP to the exit) whose chain ran on into the until-condition printed
		-- that condition twice: in the body's `if .. then break end` and as the until (R4A_NEW3 = bug AA)
		if limit and cand.start >= limit then
			break
		end
		local ex, _, mv = chainExits(self, nodes, inChain, resolved)
		moved = moved or mv
		if not ex[cand.start] then
			break
		end
		local predsOk = true
		for _, pb in cand.preds do
			if not inChain[pb.start] then
				predsOk = false
			end
		end
		if not predsOk then
			break
		end
		table.insert(nodes, cand)
		inChain[cand.start] = true
		local _, list, mv2 = chainExits(self, nodes, inChain, resolved)
		moved = moved or mv2
		if #list == 2 then
			best = #nodes
		end
	end
	while #nodes > best do
		inChain[nodes[#nodes].start] = nil
		table.remove(nodes)
	end
	local _, list, mv = chainExits(self, nodes, inChain, resolved)
	moved = moved or mv
	-- v16k fix_gij: mark the jump blocks this chain's exits route through only when it is used as a two-exit chain.
	-- Marks of nodes tried and dropped again, or of a chain whose exits all resolve to one place (the caller reverts it
	-- to its raw edges, whose targets are then printed as branches), hid those blocks' break / continue from
	-- Structurer:range (`if a then break else break end`, `elseif 1 then else break end break`: R4A_NEW5 = bug AE, J1 f5)
	if #list == 2 and moved then
		for _, n in nodes do
			local t = n.term
			for k = 1, 2 do
				local s0 = k == 1 and (t.pc + t.size) or jumpTarget(t)
				-- chainExits resolved every such edge with the final inChain: one that stays at s0 passes no jump block
				if not inChain[s0] and resolved[s0] ~= s0 then
					self:resolveTrivial(s0, nil)
				end
			end
		end
	end
	local last = nodes[#nodes]
	return { nodes = nodes, exits = list, ft = last.term.pc + last.term.size, inChain = inChain }
end

-- truthiness condition under which the chain reaches `target`
function Structurer:chainCond(ch, target)
	-- v17 perf (#208): a chain of one test (an if arm's) is the tree `sub` below builds for it, IfE(cond, <jump edge>,
	-- <fall-through edge>) with both edges resolved as there, in the same order, without its tables and closure. An
	-- edge that leads back to the test itself is left to the general code
	local nodes = ch.nodes
	if #nodes == 1 then
		local n = nodes[1]
		local t = n.term
		local a = jumpTarget(t)
		if a ~= n.start then
			a = self:resolveTrivial(a, ch.keepFt, ch.raw)
			local f = t.pc + t.size
			if a ~= n.start and f ~= n.start then
				f = self:resolveTrivial(f, ch.keepFt, ch.raw)
				if f ~= n.start then
					return simplify(IfE(n.cond, K(a == target, "boolean"), K(f == target, "boolean")), true)
				end
			end
		end
	end
	local byStart = {}
	for _, n in ch.nodes do
		byStart[n.start] = n
	end
	local memo = {}
	local shared = false -- v16k fix_close (DF d3): a test reached on a second path (memo hit), see below
	local function sub(pc)
		local n = byStart[pc]
		if not n then
			-- v16k fix_gij: a chain reverted to its raw edges (Structurer:conditionalBody) routes through nothing: its
			-- targets are printed as its branches, so only look (the printed condition stays as it was)
			pc = self:resolveTrivial(pc, ch.keepFt, ch.raw)
			n = byStart[pc]
		end
		if not n then
			return K(pc == target, "boolean")
		end
		if memo[pc] then
			shared = true
			return memo[pc]
		end
		local tr = IfE(n.cond, sub(jumpTarget(n.term)), sub(n.term.pc + n.term.size))
		memo[pc] = tr
		return tr
	end
	local tree = sub(ch.nodes[1].start)
	-- v16k fix_close (DF d3): a chain without a shared test keeps this tree (as before; most chains, speed)
	if not shared then
		return simplify(tree, true)
	end
	-- v16k fix_close (DF): the chain's tests form a graph: a test that two paths reach (`(c or d) and s`: s follows both
	-- c and d) is ONE node, but the tree built from it copies that test into both outcomes of c, where simplify cannot
	-- see it is shared (`if if c then s else d and s then`). So the graph is reduced first, the classic way (compound
	-- conditions): a test x and a successor y whose ONLY predecessor is x, when y's other successor is x's other one,
	-- become one test -- x and y / x or y / not x or y / not x and y (x runs first, y on one outcome of x only: the
	-- same tests in the same order) -- bottom-up until nothing merges. A chain compiled from one and / or / not
	-- expression reduces to a single test; anything else keeps its remaining shared tests as before. The merged
	-- condition is an IfE (`x and y` = IfE(x, y, false), ...), so simplify prints it as it prints the tree
	-- (d3: only chains with a shared test get here; their edges are resolved again, resolveTrivial is a query plus
	-- idempotent marks)
	local function dest(pc)
		if not byStart[pc] then
			-- v16k fix_gij: a chain reverted to its raw edges (Structurer:conditionalBody) routes through nothing: its
			-- targets are printed as its branches, so only look (the printed condition stays as it was)
			pc = self:resolveTrivial(pc, ch.keepFt, ch.raw)
		end
		if byStart[pc] then
			return pc
		end
		return pc == target
	end
	local g, preds, order, made = {}, {}, {}, {}
	local function visit(pc)
		if g[pc] then
			return
		end
		local n = byStart[pc]
		local x = { c = n.cond, t = dest(jumpTarget(n.term)), f = dest(n.term.pc + n.term.size) }
		g[pc] = x
		local d = x.t
		if type(d) == "number" then
			preds[d] = (preds[d] or 0) + 1
			visit(d)
		end
		d = x.f
		if type(d) == "number" then
			preds[d] = (preds[d] or 0) + 1
			visit(d)
		end
		-- both outcomes the same test: x still runs (`x or true`), then that test
		if x.t == x.f and type(x.t) == "number" then
			x.c, x.f = Bin("or", x.c, K(true, "boolean")), false
			preds[x.t] -= 1
		end
		table.insert(order, pc)
	end
	visit(ch.nodes[1].start)
	for _, pc in order do
		local x = g[pc]
		local again = true
		while again do
			again = false
			for k = 1, 2 do -- x.t, then x.f (x changes only on a merge, which leaves this loop)
				local yp = x.f
				if k == 1 then
					yp = x.t
				end
				local y = type(yp) == "number" and preds[yp] == 1 and g[yp]
				if y and y.t ~= y.f then
					local c
					-- (the merged condition's IfE nodes are recorded in made: flip below walks only those)
					if x.t == yp and x.f == y.f then
						c = IfE(x.c, y.c, K(false, "boolean"))
					elseif x.f == yp and x.t == y.t then
						c = IfE(x.c, K(true, "boolean"), y.c)
					elseif x.t == yp and x.f == y.t then
						c = IfE(x.c, y.c, K(true, "boolean"))
					elseif x.f == yp and x.t == y.f then
						c = IfE(x.c, K(false, "boolean"), y.c)
					end
					if c then
						made[c] = true
						local other = x.t == yp and x.f or x.t
						if type(other) == "number" then
							preds[other] -= 1
						end
						x.c, x.t, x.f, g[yp] = c, y.t, y.f, nil
						again = true
						break
					end
				end
			end
		end
	end
	-- the negation of a merged condition, pushed through its merge-built IfE nodes to their results (the tests stay):
	-- a merged test whose true outcome is the other exit (or whose false outcome is the target) is printed in the
	-- target's orientation, `not a and not c` as written, not `not (a or c)`
	local function flip(e)
		if made[e] then
			local r = IfE(e.c, flip(e.a), flip(e.b))
			made[r] = true
			return r
		elseif e.t == "k" then
			return K(not e.v, "boolean")
		end
		return IfE(e, K(false, "boolean"), K(true, "boolean"))
	end
	local function reduced(d)
		if type(d) ~= "number" then
			return K(d, "boolean")
		end
		local x = g[d]
		local tr = x.tree -- memoized in the node's own entry
		if not tr then
			if made[x.c] and (x.t == false or x.f == true) then
				tr = IfE(flip(x.c), reduced(x.f), reduced(x.t))
			else
				tr = IfE(x.c, reduced(x.t), reduced(x.f))
			end
			x.tree = tr
		end
		return tr
	end
	return simplify(reduced(ch.nodes[1].start), true)
end

-- registers defined in [s, m) and used outside: must be declared before the construct
-- v16j perf: the definitions of the function (p.insns order, then write order; only those with uses) with the min /
-- max pc of their uses, and a segment tree over them holding the min of the mins / max of the maxes. p.insns and
-- every instruction's writes / defUses are fixed once computeDefUse ran (structuring only reads them); the table
-- is rebuilt if p.insns is replaced.
local function hoistDefs(p)
	local hd = p.hoistDefs
	local insns = p.insns
	if hd and hd.insns == insns then
		return hd
	end
	local DI, DW, DPC, DMN, DMX = {}, {}, {}, {}, {}
	local n = 0
	-- v16k perf_c1 (CB): a lazily analyzed function gives each definition's min / max use pc without its use list
	local run = p.duLazy
	if run and run.insns ~= insns then
		run = nil
	end
	for idx, i in insns do
		for _, w in i.writes do
			local uses = nil
			if run then
				local mn, mx = run.span(i, w)
				if mn ~= nil then
					n += 1
					DI[n], DW[n], DPC[n], DMN[n], DMX[n] = idx, w, i.pc, mn, mx
				end
			else
				uses = i.defUses[w]
			end
			if uses and #uses > 0 then
				local mn, mx = uses[1], uses[1]
				for k = 2, #uses do
					local u = uses[k]
					if u < mn then
						mn = u
					end
					if u > mx then
						mx = u
					end
				end
				n += 1
				DI[n], DW[n], DPC[n], DMN[n], DMX[n] = idx, w, i.pc, mn, mx
			end
		end
	end
	local size = 1
	while size < n do
		size *= 2
	end
	local TMN, TMX = table.create(2 * size, math.huge), table.create(2 * size, -math.huge)
	for j = 1, n do
		TMN[size + j - 1], TMX[size + j - 1] = DMN[j], DMX[j]
	end
	for x = size - 1, 1, -1 do
		local a, b = 2 * x, 2 * x + 1
		TMN[x] = math.min(TMN[a], TMN[b])
		TMX[x] = math.max(TMX[a], TMX[b])
	end
	hd = { insns = insns, n = n, size = size, DI = DI, DW = DW, DPC = DPC, TMN = TMN, TMX = TMX }
	p.hoistDefs = hd
	return hd
end

-- v17 perf (#208): up to this many definitions in [s, m), hoistInfo tests their leaves directly
local HOIST_SCAN = 32

-- hoistInfo: the definition at position j escapes [s, m); register w, written by instruction i
-- v16k fix_gij: a write in an unreachable block never runs, so it defines nothing that is read outside [s, m):
-- not a register to declare before the construct. Structurer:loop's continuation (v13e) can lie past dead
-- blocks of the ENCLOSING loop, e.g. its FORNLOOP, whose write of the loop variable (read by the body, before
-- s) was hoisted as a fresh nil local hiding the captured loop variable (R4A_NEW12 = bug BL)
local function hoistLeaf(self, hoist, seen, i, w)
	local ib = self.p.blockOf[i.pc]
	if not i.dead and not seen[w] and not (ib and not self.reachable[ib]) then
		seen[w] = true
		table.insert(hoist, { r = w, pc = i.pc })
	end
end

-- registers written in [s, m) whose value is read outside it (with the first such definition's pc), by register
-- v16j perf: same result as scanning every instruction of [s, m) and every use of its writes: a definition in
-- [s, m) escapes iff its uses' min pc < s or max pc >= m; the segment tree visits only subtrees holding an escaping
-- definition, left to right (= p.insns order, then write order), so the first one seen per register is the one the
-- scan finds first. Dead instructions are skipped as before.
function Structurer:hoistInfo(s, m)
	local hoist = {}
	local insns = self.p.insns
	local hd = hoistDefs(self.p)
	local DPC = hd.DPC
	local n = hd.n
	-- definitions with pc in [s, m): positions jlo .. jhi - 1 (DPC is ascending)
	local lo, hi = 1, n + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if DPC[mid] < s then
			lo = mid + 1
		else
			hi = mid
		end
	end
	local jlo = lo
	hi = n + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if DPC[mid] < m then
			lo = mid + 1
		else
			hi = mid
		end
	end
	local jhi = lo
	if jlo < jhi then
		local size, TMN, TMX, DI, DW = hd.size, hd.TMN, hd.TMX, hd.DI, hd.DW
		if jhi - jlo <= HOIST_SCAN then
			-- v17 perf (#208): few definitions: test their leaves left to right -- the escaping leaves the walk below
			-- reaches, in the same order -- without the walk; seen only once needed
			local seen = nil
			for j = jlo, jhi - 1 do
				local x = size + j - 1
				if TMN[x] < s or TMX[x] >= m then
					seen = seen or {}
					hoistLeaf(self, hoist, seen, insns[DI[j]], DW[j])
				end
			end
		else
			local seen = {}
			local function visit(x, nl, nr)
				-- node x covers positions nl .. nr
				if nr < jlo or nl >= jhi or not (TMN[x] < s or TMX[x] >= m) then
					return
				end
				if x >= size then
					hoistLeaf(self, hoist, seen, insns[DI[nl]], DW[nl])
					return
				end
				local mid = (nl + nr) // 2
				visit(2 * x, nl, mid)
				visit(2 * x + 1, mid + 1, nr)
			end
			visit(1, 1, size)
		end
	end
	if #hoist > 1 then -- v17 perf (#208): a list of 0 or 1 is already sorted
		table.sort(hoist, function(a, b)
			return a.r < b.r
		end)
	end
	return hoist
end

function Structurer:unstructured(out, msg, pc)
	self.errors += 1
	table.insert(out, { t = "comment", text = ("decompiler: %s at pc %d"):format(msg, pc), pc = pc })
end

-- v13e: statements that leave the current loop through x: the loop's break-tail blocks (straight-line code after
-- the loop that only the loop reaches, see Structurer:loop) followed by break. nil if x is not a break target.
function Structurer:breakSeq(x, ctx)
	local tails = self.brkTails and ctx.brk and self.brkTails[ctx.brk]
	if not (x == ctx.brk or (ctx.brk2 and x == ctx.brk2) or (tails and tails[x])) then
		-- v14: the loop's exit block may be a bare jump; a condition chain resolves its target through it, so a
		-- jump to where that block leads is the same as `break` (regress R031)
		local xb = ctx.brk and self.p.blockAt[ctx.brk]
		if not (xb and isJumpOnly(xb) and x ~= ctx.brk and self:resolveTrivial(ctx.brk, nil, true) == x) then
			-- v16k fix_s22: a jump past the for loop's skipped tail (Structurer:skippedTail) sets the loop's exit flag
			local fl = self.brkFlags and ctx.brk and self.brkFlags[ctx.brk]
			if fl and fl.x == x then
				return { { t = "assign", targets = { Reg(fl.r) }, values = { K(true, "boolean") } }, { t = "break" } }
			end
			return nil
		end
	end
	local seq = {}
	local guard = 0
	while tails and tails[x] and guard < 16 do
		guard += 1
		self:appendStmts(seq, tails[x].stmts)
		x = tails[x].endPc
	end
	table.insert(seq, { t = "break" })
	return seq
end

-- v16j: an optimized break may bypass the loop's CLOSEUPVALS + JUMP exit block. Only accept the
-- exact same close immediately before the break's jump; no close, call or store is moved or dropped
-- (regress RF07-RF08). The natural exit remains in the enclosing range for the non-break path.
function Structurer:isClosedBreak(b, target, ctx)
	if not self.loopExitRecovery then
		return false
	end
	local exit = ctx.brk and self.p.blockAt[ctx.brk]
	if not (exit and #exit.insns == 2 and exit.insns[1].op == OP.CLOSEUPVALS and exit.term
		and (exit.term.op == OP.JUMP or exit.term.op == OP.JUMPX) and jumpTarget(exit.term) == target
		and target >= exit.endPc) then
		return false
	end
	local close = b.insns[#b.insns - 1]
	return close and close.op == OP.CLOSEUPVALS and close.a == exit.insns[1].a
end

-- v16k fix_s22: -O2 inlines a function whose `return` sits in a for loop as "store the result, jump to the end of the
-- inlined body": the jump leaves the loop PAST the code after it (the callee's trailing `return x`), which only the
-- loop's natural exit reaches. Unlike a while loop (Structurer:loop, R030), a for loop's natural exit cannot carry
-- that code, so it was an unexpected jump: the function was printed as a state machine, or -- when too large for
-- one -- with the jump dropped (the code after the loop also ran on the early exit; fuzz_r4b seed 22, regress
-- S22_*). Last structuring recovery only: the loop body (prep block prepB, body [first, exit)) jumps to a single
-- x past the exit, and [exit, x) is entered only by the loop's exit and leaves only to x. Then each such jump sets a
-- flag and breaks (Structurer:breakSeq) and the skipped code runs under `if not flag` (Structurer:flagExit). A for
-- loop nested in such a loop whose body jumps to the same x (a `return` from nested loops) sets the same flag and
-- breaks, and the enclosing loop breaks right after it. A close would end the synthetic flag: refuse it unless
-- the final recovery can factor it out of both paths. Returns { x, r, outer, close } or nil.
function Structurer:skippedTail(prepB, first, exit, e, ctx)
	if self.brkFlags then
		self.brkFlags[exit] = nil -- a stale flag of an earlier copy of this loop (duplicated region)
	end
	if not self.tailExitRecovery then
		return nil
	end
	local p = self.p
	local x = nil
	local close, bareExit
	local q = first
	while q < exit do
		local bb = p.blockAt[q]
		if not bb then
			return nil
		end
		if bb.term and self.reachable[bb] then
			local t = jumpTarget(bb.term)
			if t and t > exit then
				if x and t ~= x then
					return nil
				end
				x = t
				bareExit = bareExit or isJumpOnly(bb)
			end
		end
		for _, i in bb.insns do
			if i.op == OP.CLOSEUPVALS and not i.dead then
				-- An inlined return may close a pre-loop capture on both paths.
				-- Only factor the close across a jump and a synthetic flag, never a user operation.
				if not (bb.term and (bb.term.op == OP.JUMP or bb.term.op == OP.JUMPX)
					and bb.insns[#bb.insns - 1] == i and jumpTarget(bb.term) == x
					and (not close or close == i.a)) then
					return nil
				end
				close = i.a
			end
		end
		q = bb.endPc
	end
	if not x then
		return nil
	end
	local xb = p.blockAt[exit]
	if close then
		if not (xb and xb.endPc == x and #xb.insns == 2 and xb.insns[1].op == OP.MOVE
			and xb.insns[2].op == OP.CLOSEUPVALS and xb.insns[2].a == close
			and xb.insns[1].a < close and x <= e and p.blockAt[x]) then
			return nil
		end
		if not self.earlyExitRecovery then
			self.earlyExitWanted = true
			return nil
		end
		for _, pred in p.blockAt[x].preds do
			if pred ~= xb and self.reachable[pred] then
				local prev = pred.insns[#pred.insns - 1]
				if pred.start < first or pred.start >= exit or not prev or prev.op ~= OP.CLOSEUPVALS or prev.a ~= close then
					return nil
				end
			end
		end
	end
	local outer = self.brkFlags and ctx.brk and self.brkFlags[ctx.brk]
	if outer and outer.x == x then
		if close then
			return nil
		end
		local fl = { x = x, r = outer.r, outer = true }
		self.brkFlags[exit] = fl
		return fl
	end
	-- v16k fix_gij: the body jumps to where the enclosing loop's plain `break` leads (an inlined `return` from a for loop
	-- nested in a while loop: x = that loop's continuation, Structurer:loop v13e): break this loop with a fresh flag and
	-- the enclosing loop right after it (fix_s22's known gap, Q01_for_in_while_big)
	if x > e and x == ctx.brk then
		local plain = self:breakSeq(x, ctx)
		if plain and #plain == 1 and plain[1].t == "break" then
			local fl = { x = x, r = p.nextTemp(), outer = true, declare = true }
			self.brkFlags = self.brkFlags or {}
			self.brkFlags[exit] = fl
			return fl
		end
	end
	if x > e or not (xb and self.reachable[xb]) or self:breakSeq(x, { brk = exit }) then
		return nil
	end
	if self:exitBlockStmts(x) then
		-- A chain can resolve through a bare jump, leaving no block in
		-- which to copy the caller's return. Use the skipped-tail flag instead.
		if not bareExit then
			return nil
		end
		if not self.earlyExitRecovery then
			self.earlyExitWanted = true
			return nil
		end
	end
	q = exit
	while q < x do
		local bb = p.blockAt[q]
		if not bb then
			return nil
		end
		if self.reachable[bb] then
			for _, pb in bb.preds do
				if self.reachable[pb] and not ((pb.start >= exit and pb.start < x)
					or (q == exit and ((pb.start >= first and pb.start < exit) or pb == prepB))) then
					return nil
				end
			end
			for _, sb in bb.succ do
				if sb.start < exit or sb.start > x then
					return nil
				end
			end
		end
		q = bb.endPc
	end
	local fl = { x = x, r = p.nextTemp(), close = close }
	self.brkFlags = self.brkFlags or {}
	self.brkFlags[exit] = fl
	return fl
end

-- v16k fix_s22: after a flagged for loop (Structurer:skippedTail): a nested one leaves the enclosing loop too when its
-- flag is set; otherwise the skipped code [exit, x) runs only when the loop ended without setting it. The flag is
-- declared right before the outermost flagged loop (fresh nil on every entry). Returns where the range continues.
function Structurer:flagExit(out, loopSt, fl, exit, ctx)
	if fl.declare then
		table.insert(loopSt.hoist, { r = fl.r, pc = loopSt.pc, name = "exited" }) -- v16k fix_gij: see skippedTail
	end
	if fl.outer then
		table.insert(out, { t = "if", cond = Reg(fl.r), thenB = { { t = "break" } }, pc = exit, s = exit, m = exit, hoist = {} })
		return exit
	end
	table.insert(loopSt.hoist, { r = fl.r, pc = loopSt.pc, name = "exited" })
	local tail = self:range(exit, fl.x, { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2,
		guards = ctx.guards, depth = (ctx.depth or 0) + 1 })
	local close
	if fl.close then
		-- The lifter can materialize the MOVE after the close marker.
		for n, st in tail do
			if st.t == "close" and st.r == fl.close then
				close = table.remove(tail, n)
				break
			end
		end
		if not close then
			self:unstructured(out, "missing common close", exit)
			return fl.x
		end
	end
	table.insert(out, { t = "if", cond = Un("not", Reg(fl.r)), thenB = tail, pc = exit, s = exit, m = fl.x,
		hoist = self:hoistInfo(exit, fl.x) })
	if close then
		table.insert(out, close)
	end
	return fl.x
end

function Structurer:appendStmts(out, stmts)
	for _, s in stmts do
		table.insert(out, s)
	end
end

-- v16k fix_gij: Luau threads a loop's exit edges (and a for loop's continue edge) through jump-only blocks, and from -O1
-- on replaces a jump to a RETURN by a copy of it; the block the layout assumes (a for body's start, the loop's natural
-- exit) can then be dead while control really goes to t. Emit what an explicit jump at `at` (a dead position) to t
-- means in this region, as the JUMP case of Structurer:range does; returns the pc where the range continues.
function Structurer:jumpTo(out, t, at, e, ctx, regFrom, regTo)
	local bseq = self:breakSeq(t, ctx)
	if bseq then
		self:appendStmts(out, bseq)
		return at
	elseif t == ctx.cont or (ctx.cont2 and t == ctx.cont2 and (t > e or (t == e and at < e and not self:allUnreachable(at, e)
		and not self:allSkipped(at, e)))) then
		-- v16k fix_gij: the latch case as in Structurer:range's JUMP case
		if not (t == e and self:allUnreachable(at, e)) then
			table.insert(out, { t = "continue", pc = at })
		end
		return at
	elseif t == e or (t > e and ctx.follows and ctx.follows[t] and self:allUnreachable(at, e)) then
		-- v16k fix_gij: falling to the region end is only that when range prints nothing in between (bug CN; loud check)
		if t == e and at < e and not self:allUnreachable(at, e) and not self:allSkipped(at, e) then
			self:unstructured(out, "jump to the region end over printed code", at)
		end
		return at
	elseif t >= at and t < e and self:allUnreachable(at, t) then
		return t
	end
	local exitStmts = not (t >= at and t < e) and self:exitBlockStmts(t)
	if exitStmts then
		self:appendStmts(out, table.clone(exitStmts))
		-- v16k fix_gij: the caller's loop exits that Luau threaded to t are printed by this copy (bug CN)
		if regFrom then
			self:copiedSpan(t, regFrom, regTo or at)
		end
	else
		self:unstructured(out, "unexpected jump to pc " .. t, at)
	end
	return at
end

-- v16i: tail guards (see Structurer:conditional): `if c then <rest of the loop body> end` and
-- `if not c then continue end <rest>` compile to the same code
local MAX_TAIL_GUARDS, MAX_GUARD_RUN = 4, 2
-- and only while the structure on the current path is less than MAX_GUARD_DEPTH blocks deep: the per-loop cap
-- restarts in every nested loop, so deep loop nests could still exceed Luau's nesting limit (regress R054d)
local MAX_GUARD_DEPTH = 48
-- A run of more than MAX_GUARD_RUN nested tail guards in a for / while body reads better -- and was most likely
-- written -- as guard clauses. Not used for repeat bodies: a `continue` there can be invalid (checkRepeatContinue).
local function flattenGuardRuns(list)
	-- count the whole chain first (top-down): its suffixes inside the branches are never longer
	local n, l = 0, list
	while true do
		local last = l[#l]
		if not (last and last.t == "if" and last.guard and not last.elseB) then
			break
		end
		n += 1
		l = last.thenB
	end
	if n > MAX_GUARD_RUN then
		for _ = 1, n do
			local g = table.remove(list)
			-- v16k fix_gij: a guard whose cond was replaced after markTailGuard (e.g. a re-oriented staged flag) continues
			-- exactly when its current cond is false (bug BF)
			local contCond = g.contFor == g.cond and g.contCond or Un("not", g.cond)
			table.insert(list, { t = "if", cond = contCond, thenB = { { t = "continue" } }, pc = g.pc, s = g.s, m = g.ft,
				hoist = g.hoist })
			for _, x in g.thenB do
				table.insert(list, x)
			end
		end
	end
	for _, st in list do
		if st.t == "if" then
			flattenGuardRuns(st.thenB)
			if st.elseB then
				flattenGuardRuns(st.elseB)
			end
		end
	end
end

function Structurer:range(s, e, ctx)
	if ctx.follows and ctx.followsFor ~= e then
		local keep = ctx.elseFor == e
		ctx = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, guards = ctx.guards, depth = ctx.depth,
			elseStart = keep and ctx.elseStart or nil, elseEnd = keep and ctx.elseEnd or nil, elseFor = keep and ctx.elseFor or nil }
	end
	local p = self.p
	local out = {}
	local pc = s
	local guard = 0
	while pc < e do
		guard += 1
		if guard > 100000 then
			self:unstructured(out, "structuring did not converge", pc)
			break
		end
		local b = p.blockAt[pc]
		if not b then
			local i = p.code[pc]
			pc += i and i.size or 1
			continue
		end
		local forced = self.forceVisit and self.forceVisit[b.start]
		if not self.reachable[b] and not forced then
			pc = b.endPc
			continue
		end
		-- v17 perf (#208): routedSkip(b) is false unless b's start is routed through or copied (its first test)
		local rt, cf = self.routedThrough, self.copiedFrom
		if ((rt and rt[b.start]) or (cf and cf[b.start])) and self:routedSkip(b) then -- v16k fix_gij: the routed-through test moved to Structurer:routedSkip (JUMP case uses it too)
			pc = b.endPc
			continue
		end

		local srcs = self.backSrc[pc]
		local L = nil
		if srcs and pc ~= ctx.cont then
			for _, sp in srcs do
				if sp >= pc and sp < e and (not L or sp > L) then
					L = sp
				end
			end
		end
		if L then
			pc = self:continueAt(self:loop(out, b, L, e, ctx), e) -- v16k fix_gij: the loop's exit is entered
			continue
		end

		self:appendStmts(out, b.stmts)
		local term = b.term
		if not term or term.pc >= e then
			pc = b.endPc
			continue
		end
		local op = term.op
		if op == OP.FORNPREP then
			local skipTo = jumpTarget(term)
			local loopPc = skipTo - 1
			local ownFound = false -- v16k fix_gij: the loop's FORNLOOP found by its back edge (bug BJ, below)
			for q = term.pc + 1, skipTo - 1 do
				local li = p.code[q]
				if li and not li.dead and li.op == OP.FORNLOOP and li.a == term.a and jumpTarget(li) == term.pc + 1 then
					loopPc = q
					ownFound = true
					break
				end
			end
			-- v16k fix_gij: when the body starts with a jump (`break`), Luau threads FORNLOOP's back jump through it, so its
			-- target is not the body start (R4A_NEW1 = bug O); the loop's own FORNLOOP is still the first one of its register
			-- (its registers stay live in the body, so no loop inside it reuses them). Also when skipTo - 1 holds a FORNLOOP
			-- of the same register: skipTo can be threaded past the loop (to the enclosing loop's continue point) and that
			-- FORNLOOP then belongs to a LATER sibling loop (`if A then for j = 1, 2 do break end else .. for k = .. end end`
			-- as a loop body's last statement: R4A_NEW10 / NEW10b = bug BJ, the loop swallowed the rest of the if)
			if not ownFound then
				for q = term.pc + 1, skipTo - 1 do
					local li = p.code[q]
					if li and not li.dead and li.op == OP.FORNLOOP and li.a == term.a then
						loopPc = q
						-- its back edge must lead where the body start leads (dead FORNLOOP: never taken; a `continue`-only body
						-- threads it onto FORNLOOP itself)
						-- v16k fix_gij: ... or through a jump-only body start (the `continue` of `repeat continue until c` as the
						-- body: fuzz_r4d2 seed 117); since bug BJ's fix this check runs for every loop whose back edge is not the
						-- body start, and comparing with q alone turned such loops into state machines
						local lb = p.blockOf[q]
						if lb and self.reachable[lb] and jumpTarget(li) ~= q
							and jumpTarget(li) ~= self:resolveTrivial(term.pc + 1, nil, true) then
							self:unstructured(out, "threaded loop back edge", q)
						end
						break
					end
				end
			end
			local exit = loopPc + 1
			self:loopSpanAt(exit, term.pc) -- v16k fix_gij: bug CN
			local brk2 = skipTo ~= exit and skipTo or nil
			-- v16k fix_s22: a jump past the code after the loop (inlined `return`; regress S22_*)
			local fl = nil
			if not brk2 then
				fl = self:skippedTail(b, term.pc + 1, exit, e, ctx)
			end
			local body = self:range(term.pc + 1, loopPc, { brk = exit, brk2 = brk2, cont = loopPc,
				depth = (ctx.depth or 0) + 1 })
			flattenGuardRuns(body)
			local st = { t = "fornum", reg = term.a + 2, start = b.forn.start, limit = b.forn.limit,
				step = b.forn.step, body = body, pc = term.pc, s = term.pc, m = exit, hoist = self:hoistInfo(term.pc, exit) }
			table.insert(out, st)
			pc = fl and self:flagExit(out, st, fl, exit, ctx) or exit
			-- v16k fix_gij: the natural exit is dead (every path through the body leaves it) and Luau threaded the skip jump
			-- and the breaks to skipTo, e.g. the enclosing loop's exit: that edge is the loop's real exit (R4A_I1 = bug I)
			local xb = p.blockAt[exit]
			if not fl and brk2 and not (xb and (self.reachable[xb] or (self.forceVisit and self.forceVisit[exit]))) then
				pc = self:jumpTo(out, skipTo, exit, e, ctx, term.pc, exit) -- v16k fix_gij: + bug CN's registration
			end
			pc = self:continueAt(pc, e) -- v16k fix_gij: the loop's exit is entered
		elseif op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
			local loopPc = jumpTarget(term)
			local li = p.code[loopPc]
			local exit = loopPc + li.size
			self:loopSpanAt(exit, term.pc) -- v16k fix_gij: bug CN
			local fl = self:skippedTail(b, term.pc + 1, exit, e, ctx) -- v16k fix_s22 (regress S22_*)
			local body = self:range(term.pc + 1, loopPc, { brk = exit, cont = loopPc, depth = (ctx.depth or 0) + 1 })
			-- v16k fix_gij: a body that only jumps (`break`) makes Luau thread FORGLOOP's continue edge to where that jump
			-- leads; the body start is then dead and the body printed empty, i.e. the loop ran on (R4A_G1/G2 = bug G)
			local back = jumpTarget(li)
			if back ~= term.pc + 1 and back > loopPc and #body == 0 and self:allUnreachable(term.pc + 1, loopPc) then
				-- v16k fix_gij: term.pc, exit = the loop's span: a copy jumpTo prints also prints FORGLOOP's threaded edge (bug CN)
				self:jumpTo(body, back, loopPc, loopPc, { brk = exit, cont = loopPc, depth = (ctx.depth or 0) + 1 }, term.pc, exit)
			end
			flattenGuardRuns(body)
			local regs = {}
			for r = li.a + 3, li.a + 2 + bit32.band(li.aux, 0xff) do
				table.insert(regs, r)
			end
			local st = { t = "forin", regs = regs, exprs = b.forg.exprs, body = body, pc = term.pc,
				loopPc = loopPc, prep = op, s = term.pc, m = exit, hoist = self:hoistInfo(term.pc, exit) }
			table.insert(out, st)
			pc = self:continueAt(fl and self:flagExit(out, st, fl, exit, ctx) or exit, e) -- v16k fix_gij: the loop's exit is entered
		elseif COND_JUMPS[op] then
			pc = self:continueAt(self:conditional(out, b, e, ctx), e) -- v16k fix_gij: the if's merge is entered (AZ, BC)
		elseif op == OP.JUMP or op == OP.JUMPX or op == OP.JUMPBACK then
			local t = jumpTarget(term)
			local bseq = self:breakSeq(t, ctx)
			if not bseq and self:isClosedBreak(b, t, ctx) then
				bseq = { { t = "break" } }
			end
			if bseq then
				local fl = self.brkFlags and ctx.brk and self.brkFlags[ctx.brk]
				if fl and fl.close and t == fl.x then
					local found = false
					for n = #out, #out - #b.stmts + 1, -1 do
						if out[n].t == "close" and out[n].r == fl.close then
							table.remove(out, n)
							found = true
							break
						end
					end
					if not found then
						self:unstructured(out, "missing early close", term.pc)
					end
				end
				bseq[#bseq].pc = term.pc
				self:appendStmts(out, bseq)
			elseif t == ctx.cont or (ctx.cont2 and t == ctx.cont2 and (t > e or (t == e and b.endPc < e
				and not self:allUnreachable(b.endPc, e) and not self:allSkipped(b.endPc, e)))) then
				-- v16k fix_gij: ... also a jump to the while loop's latch when the region ends there but range still prints
				-- code in between: it skips that code, i.e. `continue` (it fell into the next printed statement -- the
				-- merge's `return` -- at O1: R4A-style LATCH cases, found by the loud check below; pre-existing on k5)
				if not (b.endPc >= e and t == e) then
					table.insert(out, { t = "continue", pc = term.pc })
				end
			elseif t == e or (t > e and ctx.follows and ctx.follows[t] and (b.endPc >= e or self:allUnreachable(b.endPc, e))) then
				-- falls to the end of the region (or jumps exactly where the region's end leads; v15: also when only
				-- dead code -- e.g. an inlined function's implicit `return nil` -- lies in between, regress R037)
				-- v16k fix_gij: ... only when range prints nothing in between: a block it still prints would run on this path
				-- (R4A_NEW19 = bug CN: an else arm's `continue` fell into a copied RETURN tail). A loud check: report it
				if t == e and b.endPc < e and not self:allUnreachable(b.endPc, e) and not self:allSkipped(b.endPc, e) then
					self:unstructured(out, "jump to the region end over printed code", term.pc)
				end
			elseif t > term.pc and t < e and (self:allUnreachable(b.endPc, t) or self:allSkipped(b.endPc, t)) then
				-- jump over dead code left behind by the optimizer (e.g. inlined functions)
				-- v16k fix_gij: ... or over blocks range skips anyway (Structurer:allSkipped: dead, or routed through / copied
				-- with no live fall-in): e.g. at O0 the jump-only `else break` block, which the if's chain resolved through and
				-- printed as the guard `if not c then break end`, stepped over by the then-arm's end jump; that jump was
				-- `unexpected` and the function a state machine (hunt_r4a readability report, RD11 trigger #2)
				-- v16k fix_gij: this jump enters t: a routed-through mark must not hide it (R4A_J7: the repeat's `break` after a
				-- while sharing its header, reached by the while body's `break` over the dead back jump)
				self:entered(t)
				pc = t
				continue
			elseif t > term.pc and t < e then
				self:unstructured(out, "unexpected jump to pc " .. t, term.pc)
			else
				local exitStmts = self:exitBlockStmts(t)
				if exitStmts then
					self:appendStmts(out, exitStmts)
					self:copied(t, { b }) -- v16k fix_gij: this edge into t is printed (R4A_NEW6b = bug AJ)
					-- v16k fix_gij: ... and so are the exits Luau threaded to t of the loop whose natural exit is b (bug CN)
					local ls = self.loopSpan and self.loopSpan[b.start]
					if ls then
						self:copiedSpan(t, ls, b.start)
					end
				else
					self:unstructured(out, "unexpected jump to pc " .. t, term.pc)
				end
			end
			pc = b.endPc
		elseif op == OP.LOADB then
			if jumpTarget(term) ~= e then
				self:unstructured(out, "boolean jump", term.pc)
			end
			pc = b.endPc
		else
			pc = b.endPc
		end
	end
	return out
end

-- An inlined short-circuit operand can contain its own diamonds before the final test.
-- Only move a forward, single-entry region whose paths all reach that test (issue 86).
function Structurer:conditionPrefix(ch, ft, tail)
	local pc = ft
	while pc <= tail.start do
		local b = self.p.blockAt[pc]
		if not b or #b.succ == 0 then
			return false
		end
		for _, pred in b.preds do
			if pc == ft then
				if not ch.inChain[pred.start] then
					return false
				end
			elseif pred.start < ft or pred.start >= pc then
				return false
			end
		end
		if b ~= tail then
			for _, dest in b.succ do
				if dest.start <= pc or dest.start > tail.start then
					return false
				end
			end
		end
		for _, i in b.insns do
			if i.deinlined or i.capRefs or i.capVals or i.op == OP.CLOSEUPVALS or i.op == OP.NEWCLOSURE
				or i.op == OP.DUPCLOSURE or i.op == OP.CAPTURE then
				return false
			end
		end
		pc = b.endPc
	end
	return pc == tail.endPc
end

-- v16i: an effectful short-circuit block cannot join a condition-only chain. Instead of duplicating its
-- shared then/else body, evaluate the condition into a fresh boolean and structure its two exits normally
-- (regress FB001-FB007). Keep stores/calls and both conditions in their original order.
function Structurer:stageCondition(out, ch, ft, other, e, s, ctx)
	-- v16j: leave unrelated successful conditions alone on the first recovery attempt (regress RF12).
	if not self.conditionTemps or (self.stageAt and not self.stageAt[s]) then
		return nil
	end
	local tail = self.p.blockAt[ft]
	-- A large shared else starts after the operand, not necessarily at its
	-- fall-through: one edge may run through a jump-only block (issue 86).
	local shared = self.sharedElse and self.sharedElse[other]
	local boundary = shared or (self.boundaries and self.boundaries[other] and self:blockEndingAt(other))
	if boundary and ch.inChain and s < ft and ft <= boundary.start and other <= e and boundary.cond
		and (shared or boundary.term.pc == self.boundaries[other]) and self:conditionPrefix(ch, ft, boundary) then
		tail = boundary
	else
		shared = nil
		boundary = nil
	end
	if not (tail and tail.cond and (#tail.stmts > 0 or tail.start > ft)) then
		return nil
	end
	local taken, fall = jumpTarget(tail.term), tail.endPc
	-- A branch may skip the enclosing else to the region's known continuation (regress FB007).
	local follows = ctx.followsFor == e and ctx.follows and ctx.follows[taken]
	local viaJump = shared and isJumpOnly(self.p.blockAt[fall]) and self:resolveTrivial(fall, nil, true) == other
	if taken <= ft or (taken > e and not follows) or fall > e or (other ~= taken and other ~= fall and not viaJump) then
		return nil
	end
	local hoist = self:hoistInfo(ft, fall)
	if #hoist > 0 and not boundary then
		return nil
	end
	if not boundary then
		for _, b in tail.preds do
			if not (ch.inChain and ch.inChain[b.start] or b.start == ch.nodes[1].start) then
				return nil
			end
		end
	end
	for _, i in tail.insns do
		-- v16k fix_s22: the last recovery attempt also stages a tail holding a collapsed value region (no de-inlined
		-- call, no closure captures): at -g2 an O2-inlined call in a condition chain (`elseif a or toggle(b)`) keeps its
		-- argument as a debug local computed by such a region (fuzz_r4b seed 925, regress S22_V12-V13)
		local valueRegion = i.pseudo and self.valueTailStaging and not i.deinlined and not i.capRefs and not i.capVals
		if (i.pseudo and not valueRegion) or i.op == OP.CLOSEUPVALS or i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE
			or i.op == OP.CAPTURE then
			return nil
		end
	end
	-- v16i: one condition temporary per function: each is dead once the following `if` has read it, and a fresh
	-- local per staged condition can exceed Luau's 200-local limit in long elseif ladders (regress R058)
	local r = self.condTemp or self.p.nextTemp()
	self.condTemp = r
	local thenB = tail.start > ft and self:range(ft, tail.start, { depth = (ctx.depth or 0) + 1 }) or {}
	self:appendStmts(thenB, tail.stmts)
	local branch = table.clone(tail)
	branch.cond, branch.stmts = Reg(r), {}
	if self.forwardRecovery then
		branch.prefixPreds = ch.inChain
	end
	local rest = {}
	local nextPc = self:conditional(rest, branch, e, ctx)
	-- v16j: orient a staged flag toward its actual consumer, not the bytecode's taken edge (regress R047-R053).
	-- Only the synthetic flag changes polarity; both original conditions still run once, on the same paths.
	local first = rest[1]
	local invert = first and first.t == "if" and first.cond.t == "un" and first.cond.op == "not"
		and first.cond.e.t == "reg" and first.cond.e.r == r
	if invert then
		first.cond = Reg(r)
		-- v16k fix_gij: a tail guard's continue condition flips with the flag: `if r then <rest> end` continues
		-- when not r (flattenGuardRuns printed the stale `if r then continue end`: R5B_NEW3 = bug BF)
		if first.guard then
			first.contCond, first.contFor = Un("not", Reg(r)), first.cond
		end
	end
	-- v16j: simplify in value context: constants/comparisons are already booleans, arbitrary values still
	-- need truth conversion. Never complement ordered comparisons (NaN and metamethods; regress R050-R051).
	local value = simplify(invert and Un("not", tail.cond) or Un("not", Un("not", tail.cond)), false)
	table.insert(thenB, { t = "assign", targets = { Reg(r) }, values = { value }, pc = tail.term.pc })
	local skipped = other == taken
	if invert then
		skipped = not skipped
	end
	local elseB = { { t = "assign", targets = { Reg(r) }, values = { K(skipped, "boolean") }, pc = s } }
	table.insert(hoist, { r = r, pc = s, name = "cond" })
	table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = thenB, elseB = elseB, pc = s,
		s = s, m = fall, hoist = hoist })
	self:appendStmts(out, rest)
	return nextPc
end

function Structurer:conditional(out, b, e, ctx)
	-- v16j: record failing regions, including their enclosing conditions: the error can occur inside an
	-- effectful short-circuit tail rather than at its original branch. Do not change context budgets (regress RF12).
	local before = self.errors
	local pc = self:conditionalBody(out, b, e, ctx)
	if self.errors > before then
		self.failedConditions = self.failedConditions or {}
		self.failedConditions[b.term.pc] = true
	end
	-- v16k fix_gij: the fall-through exit was resolved through jump-only blocks to a loop exit past the region (e.g.
	-- `if a then if b then else return end end break`: the empty then-branch's jump and the break): the if statement
	-- printed only the other exit, so leave the loop here (R4A_U1 = bug U); likewise a resolved continue edge
	-- (`else if not b then continue else return end end`, U's continue variant: review R1, RG07)
	if pc > e then
		if self.relocatedJoin and pc ~= self.relocatedJoin then
			self:unstructured(out, "unexpected relocated arm exit to " .. pc, b.term.pc)
			return pc
		end
		local last = out[#out]
		if not (last and (last.t == "break" or last.t == "continue" or last.t == "return")) then
			local seq = self:breakSeq(pc, ctx)
			if seq then
				self:appendStmts(out, seq)
			elseif pc == ctx.cont or (ctx.cont2 and pc == ctx.cont2) then
				table.insert(out, { t = "continue", pc = b.term.pc })
			elseif not ((ctx.follows and ctx.follows[pc]) or self:skippedTo(e, pc, ctx)) then
				-- v16k fix_gij: no loop to leave and code between the region end and pc that this path must skip (a one-shot
				-- loop `repeat .. until true` whose `else break end` jumps past the if's merge tail: R4A_NEW7 = bug AL): the
				-- edge cannot be printed here -- report it, so a later attempt or the state machine keeps the behaviour
				self:unstructured(out, "conditional exit past region to " .. pc, b.term.pc)
			elseif not (ctx.follows and ctx.follows[pc]) then
				-- v16k fix_gij: accepted past skipped blocks only: this path of the printed structure jumps over them (bug BK)
				self:relySkipped(e, pc, ctx)
			end
		end
	end
	return pc
end

-- v16k fix_gij: does the region [.., e) continue at pc past skipped blocks only? A then-branch followed by an else part
-- continues at the merge (ctx.elseEnd), not at e: skipped blocks count only from there, and a pc inside the else part
-- is never reached that way (R4A_NEW9 = bug BA: only the then-branch's dead end jump lay between e and the else start,
-- so the A-true/B-false path of `if A and B or false then` skipped the else-branch)
function Structurer:skippedTo(e, pc, ctx)
	local from = (ctx.elseFor == e and ctx.elseEnd) or e
	return pc >= from and self:allSkipped(from, pc)
end

-- v16k fix_gij: record the blocks skippedTo(e, pc, ctx) accepted to skip: Structurer:continueAt must not print them in
-- sequence afterwards (R4A_NEW11 = bug BK)
function Structurer:relySkipped(e, pc, ctx)
	local from = (ctx.elseFor == e and ctx.elseEnd) or e
	self.reliedSkip = self.reliedSkip or {}
	for _, bb in self.p.blocks do
		if bb.start >= from and bb.start < pc then
			self.reliedSkip[bb.start] = true
		end
	end
end

-- v16k fix_gij: every reachable block in [from, to) is a jump-only block leading to target (query: marks nothing)
function Structurer:onlyJumpsTo(from, to, target)
	for _, bb in self.p.blocks do
		if bb.start >= from and bb.start < to and self.reachable[bb]
			and not (isJumpOnly(bb) and self:resolveTrivial(bb.start, nil, true) == target) then
			return false
		end
	end
	return true
end

-- #203: may the span [other, limit) after a then-arm [ft, other) whose end jump goes to the loop's latch become its
-- else part? `if c then A <jump latch> end B <latch>` is `if c then A else B end` exactly when B is entered only at
-- `other` from the condition chain [cs, ft). True (keep the arm's `continue` and B flat) if a reachable block of the
-- then-arm has any edge into B -- RF06's `if b then continue end` whose false edge falls into B -- or any other block
-- outside the if enters B. Every edge counts: block successors (successors in analysis.luau) are both targets of
-- conditional jumps, JUMP / JUMPX, LOADB's skip, the for-prep skips and the fall-through.
function Structurer:thenEntersElse(cs, ft, other, limit)
	local p = self.p
	local pc = other
	while pc < limit do
		local bb = p.blockAt[pc]
		if bb then
			for _, pb in bb.preds do
				local q = pb.start
				if self.reachable[pb] and not (q >= other and q < limit) and not (q >= cs and q < ft and pc == other) then
					return true
				end
			end
			pc = bb.endPc
		else
			local i = p.code[pc]
			pc += i and i.size or 1
		end
	end
	return false
end

-- v16k fix_gij: can a statement over the blocks [from, to) that continues at `to` not express one of their exits? True
-- if a reachable block there has a successor in (to, e] that neither leads where `to` leads (through jump-only blocks) nor
-- is printed as a statement of its own (break / continue / a copy of a small return block: breakSeq, exitBlockStmts --
-- R4A_NEW6b's `else return x` arm). Structurer:range continues at the pc a construct returns, so every
-- normal exit of the construct must continue there (Structurer:continueAt). conditionalBody's dup-else path copies the
-- else part [other, x) and merges at x; in `if (A or B) and C then else continue end <rest>` (A, B, C with hoisted
-- temporaries, O0) x is the else arm and the copied part [C, x) also exits past it -- C true jumps over the else arm to
-- <rest> -- so that exit was lost (x skipped) or ran the else arm (x entered): R5B_NEW4 = bug BG
function Structurer:exitsPast(from, to, e, ctx)
	local lead = self:resolveTrivial(to, nil, true)
	local function own(pc)
		return pc == ctx.cont or pc == ctx.cont2 or self:breakSeq(pc, ctx) ~= nil or self:exitBlockStmts(pc) ~= nil
	end
	for _, bb in self.p.blocks do
		if bb.start >= from and bb.start < to and self.reachable[bb] then
			for _, sb in bb.succ do
				local t = sb.start
				if t > to and t <= e then
					local r = self:resolveTrivial(t, nil, true)
					if r ~= lead and not own(t) and not own(r) then
						return true
					end
				end
			end
		end
	end
	return false
end

-- A folded one-shot loop has no break/continue to print. One arm alone
-- enters [x,t); the other ends in a choice between jumping to t and
-- returning. Keep the tail in its owning arm and join at t (R082).
function Structurer:oneShotTail(out, ch, ft, other, x, e, ctx, cond)
	if ctx.brk or ctx.cont or not ch.inChain or ch.keepFt or x >= e then
		return nil
	end
	local p = self.p
	local ret = self:blockEndingAt(x)
	if isJumpOnly(ret) and not self.reachable[ret] then
		ret = self:blockEndingAt(ret.start)
	end
	if not (ret and self.reachable[ret] and ret.term and ret.term.op == OP.RETURN) then
		return nil
	end
	local jump = self:blockEndingAt(ret.start)
	local prefix = x ~= other and p.blockAt[ft]
	local skip = x == other and ft or other
	if not (isJumpOnly(jump) and self.reachable[jump] and jump.start > skip) then
		return nil
	end
	local t = jumpTarget(jump.term)
	if t <= x or t > e or not p.blockAt[t] or not p.blockAt[x] then
		return nil
	end

	-- NEW7: a single nonempty then block jumps over the skip arm.
	-- NEW7b: the chain itself branches to x; its fall-through may pass
	-- through a bare jump and dead padding before the skip arm.
	local route = p.blockAt[ch.ft]
	if x ~= other then
		if not (prefix and ft == ch.ft and prefix.endPc == other and prefix.term
			and (prefix.term.op == OP.JUMP or prefix.term.op == OP.JUMPX) and jumpTarget(prefix.term) == x) then
			return nil
		end
	elseif ft ~= ch.ft then
		if not (isJumpOnly(route) and jumpTarget(route.term) == ft and ft >= route.endPc
			and self:allUnreachable(route.endPc, ft)) then
			return nil
		end
	end
	if not route then
		return nil
	end
	for _, pred in route.preds do
		if self.reachable[pred] and not ch.inChain[pred.start] then
			return nil
		end
	end

	local owner
	for _, pred in p.blockAt[x].preds do
		if self.reachable[pred] then
			if owner or (prefix and pred ~= prefix) or (not prefix and not ch.inChain[pred.start]) then
				return nil
			end
			owner = pred
		end
	end
	if not owner then
		return nil
	end
	local pc = skip
	while pc < t do
		local bb = p.blockAt[pc]
		local first, limit = pc < x and skip or x, pc < x and x or t
		if not bb or bb.endPc > limit then
			return nil
		end
		if self.reachable[bb] then
			for _, pred in bb.preds do
				if self.reachable[pred] and (pred.start < first or pred.start >= limit) then
					if not ((pc == x and pred == owner) or (pc == skip and (ch.inChain[pred.start] or pred == route))) then
						return nil
					end
				end
			end
			if bb ~= ret and #bb.succ == 0 then
				return nil
			end
			for _, dest in bb.succ do
				if dest.start ~= t and (dest.start <= pc or dest.start >= limit) then
					return nil
				end
			end
		end
		pc = bb.endPc
	end

	-- Isolate all routing/copy marks until both closed subgraphs succeed.
	-- Share the immutable graph, not the enclosing retry's mutable state.
	local trial = setmetatable({ p = p, chunk = self.chunk, reachable = self.reachable, backSrc = self.backSrc,
		endAt = self.endAt, errors = 0, dupBudget = self.dupBudget, singleExitRecovery = true, relocatedJoin = t }, Structurer)
	local depth = ctx.depth or 0
	local skipB = trial:range(skip, x, { depth = prefix and depth or depth + 1, follows = { [t] = true }, followsFor = x })
	local tail = trial:range(x, t, { depth = prefix and depth + 1 or depth })
	if trial.errors ~= 0 then
		return nil
	end
	self.dupBudget = trial.dupBudget
	local thenB, elseB = skipB, tail
	if prefix then
		thenB, elseB = table.clone(prefix.stmts), skipB
		self:appendStmts(thenB, tail)
	end
	local s = ch.nodes[1].term.pc
	table.insert(out, { t = "if", cond = cond, thenB = thenB, elseB = elseB, pc = s, s = s, m = t,
		hoist = self:hoistInfo(s, t) })
	return t
end

-- An inlined operand can branch around another operand *and* its test.
-- Restrict staging to a forward, single-entry prefix with two normal exits.
-- A fresh hoisted local starts nil; only the edge entering its block sets it.
function Structurer:stageForward(out, ch, ft, other, e, ctx)
	local s = ch.nodes[1].term.pc
	if not self.forwardRecovery[s] or not ch.inChain or ft <= s or ft >= other or other >= e or other - ft > 200 then
		return nil
	end
	local prefixPreds = ch.nodes[1].prefixPreds
	local p, blocks, far = self.p, {}, nil
	local pc = ft
	while pc < other do
		local b = p.blockAt[pc]
		if not b or b.endPc <= pc or b.endPc > other then return nil end
		pc = b.endPc
		if not self.reachable[b] then continue end
		if #blocks >= 24 or #b.succ ~= (b.cond and 2 or 1) then return nil end
		for _, pred in b.preds do
			if self.reachable[pred] then
				if b.start == ft then
					if not ch.inChain[pred.start] and not (prefixPreds and prefixPreds[pred.start])
						and not (isJumpOnly(pred) and pred.start == ch.ft
						and #pred.preds == 1 and ch.inChain[pred.preds[1].start]) then return nil end
				elseif pred.start < ft or pred.start >= b.start then
					return nil
				end
			end
		end
		for _, i in b.insns do
			if i.deinlined or i.capRefs or i.capVals or i.op == OP.CLOSEUPVALS or i.op == OP.NEWCLOSURE
				or i.op == OP.DUPCLOSURE or i.op == OP.CAPTURE or (i.op == OP.CALL and i.c == 0)
				or (i.op == OP.GETVARARGS and i.b == 0) or (i.op == OP.CALL and i.b == 0)
				or (i.op == OP.SETLIST and i.c == 0) then return nil end
		end
		if b.term and not (b.cond and COND_JUMPS[b.term.op] or b.term.op == OP.JUMP or b.term.op == OP.JUMPX) then
			return nil
		end
		for _, dest in b.succ do
			local t = dest.start
			if t <= b.start or t > e then return nil end
			if t > other then
				if far and t ~= far then return nil end
				far = t
			end
		end
		table.insert(blocks, b)
	end
	if not far or #blocks < 2 then return nil end
	local hoist, flags, body = self:hoistInfo(ft, other), {}, {}
	local function flag(t)
		if not flags[t] then
			flags[t] = p.nextTemp()
			table.insert(hoist, { r = flags[t], pc = s, name = "cond" })
		end
		return flags[t]
	end
	local function edge(t, at)
		if t == other then return {} end
		return { { t = "assign", targets = { Reg(flag(t)) }, values = { K(true, "boolean") }, pc = at } }
	end
	for _, b in blocks do
		local stmts = table.clone(b.stmts)
		if b.cond then
			local at = b.term.pc
			table.insert(stmts, { t = "if", cond = b.cond, thenB = edge(jumpTarget(b.term), at),
				elseB = edge(b.endPc, at), pc = at, s = at, m = b.endPc, hoist = {} })
		else
			self:appendStmts(stmts, edge(b.succ[1].start, b.start))
		end
		if b.start == ft then
			self:appendStmts(body, stmts)
		else
			table.insert(body, { t = "if", cond = Reg(flag(b.start)), thenB = stmts, pc = b.start,
				s = b.start, m = b.endPc, hoist = self:hoistInfo(b.start, b.endPc) })
		end
	end
	table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = body, pc = s, s = s, m = other, hoist = hoist })
	-- The synthetic test represents the exits of the entire prefix. Keep
	-- that information local to this branch, never on the original CFG.
	local incoming = table.clone(ch.inChain)
	for _, b in blocks do incoming[b.start] = true end
	local branch = { start = other - 1, endPc = other, stmts = {}, cond = Reg(flag(far)), prefixPreds = incoming,
		term = { op = OP.JUMPIF, pc = other - 1, size = 1, jt = far } }
	return self:conditional(out, branch, e, ctx)
end

-- A dead end jump after a returning arm marks a shared one-block tail.
-- One intervening sibling jumps over it; the siblings on both sides need it.
function Structurer:siblingTail(out, b, ch, ft, other, e, ctx)
	if ft >= other or other >= e then return nil end
	local last = self:blockEndingAt(other)
	if not last or not last.term or (last.term.op ~= OP.JUMP and last.term.op ~= OP.JUMPX) then return nil end
	local x, s = jumpTarget(last.term), b.term.pc
	local fl = self.sibling
	if fl then
		if e ~= fl.tail or x ~= fl.join or not self.reachable[last] or last.start < ft or ctx.cont ~= fl.cont
			or fl.left >= ft or fl.right < other or fl.used then return nil end
		-- Only the final jump may leave the arm: the assignment below must
		-- not also run on a path reaching the shared tail directly.
		local pc = ft
		while pc < other do
			local bb = self.p.blockAt[pc]
			if not bb or bb.endPc <= pc or bb.endPc > other then return nil end
			for _, dest in bb.succ do
				if bb ~= last and (dest.start <= pc or dest.start >= other) then return nil end
			end
			pc = bb.endPc
		end
		fl.used = true
		local sub = table.clone(ctx)
		sub.depth = (ctx.depth or 0) + 1
		local arm = self:range(ft, last.term.pc, sub)
		table.insert(arm, { t = "assign", targets = { Reg(fl.r) }, values = { K(true, "boolean") }, pc = last.term.pc })
		table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = arm, elseB = self:range(other, e, ctx),
			pc = s, s = s, m = e, hoist = self:hoistInfo(s, e) })
		return e
	end
	local tail = self.p.blockAt[x]
	if not self.forwardRecovery[s] or self.reachable[last] or not ctx.cont or not tail or tail.term
		or x <= other or tail.endPc ~= e or not self.reachable[tail] then return nil end
	local left, right = x, other
	for _, pred in tail.preds do
		if self.reachable[pred] then
			if pred.start < other or pred.start >= x then return nil end
			left, right = math.min(left, pred.start), math.max(right, pred.start)
		end
	end
	if left >= right then return nil end
	fl = { r = self.p.nextTemp(), tail = x, join = e, left = left, right = right, cont = ctx.cont }
	self.sibling = fl
	table.insert(out, { t = "assign", targets = { Reg(fl.r) }, values = { K(false, "boolean") }, pc = s, localHint = "exited" })
	local merge = self:conditionalBody(out, b, e, ctx)
	self.sibling = nil
	if merge ~= x or not fl.used then
		self:unstructured(out, "unconfirmed shared tail", s)
		return e
	end
	table.insert(out, { t = "if", cond = Un("not", Reg(fl.r)), thenB = table.clone(tail.stmts),
		pc = x, s = x, m = e, hoist = self:hoistInfo(x, e) })
	return e
end

local function pureTest(c)
	if c.t == "un" and c.op == "not" then
		return pureTest(c.e)
	elseif c.t == "bin" and (c.op == "and" or c.op == "or") then
		return pureTest(c.l) and pureTest(c.r)
	end
	return c.t == "reg" or c.t == "k"
end

-- Both outcomes continue at target. A folded `picked and false or true`
-- needs no test of picked, but even a comparison can run a metamethod.
function Structurer:emitTest(out, ch, target, pc)
	local cond = self:chainCond(ch, target)
	if not pureTest(cond) then
		table.insert(out, { t = "if", cond = cond, thenB = {}, pc = pc, s = pc, m = target, hoist = {} })
	end
end

function Structurer:trySingleExit(out, b, ch, e)
	local target = ch.exits[1]
	if target >= ch.ft and target <= e then
		for _, bb in self.p.blocks do
			if bb.start >= ch.ft and bb.start < target and self.reachable[bb]
				and not (isJumpOnly(bb) and self:resolveTrivial(bb.start, nil) == target) then
				return nil
			end
		end
		self:emitTest(out, ch, target, b.term.pc)
		return target
	end
	return nil
end

function Structurer:branchContext(c, guards, depth)
	local c2 = table.clone(c)
	c2.guards, c2.depth = guards, depth
	return c2
end

function Structurer:markTailGuard(st, ch, other, ft)
	st.guard, st.contCond, st.ft = true, self:chainCond(ch, other), ft
	-- v16k fix_gij: contCond is only valid for the cond it was derived with (flattenGuardRuns; bug BF)
	st.contFor = st.cond
end

function Structurer:conditionalBoundary(bStart, ft, other, e, ctx)
	local thenEnd, merge = other, other
	local lastBlock = self:blockEndingAt(other)
	local lastI = lastBlock and lastBlock.term
	-- A do-return in an inlined arm leaves dead statements between the
	-- live jump to the caller and the start of the other arm.
	if lastBlock and not lastI and not self.reachable[lastBlock] and lastBlock.start > ft then
		local live = self:blockEndingAt(lastBlock.start)
		if live and live.start == ft and live.term and (live.term.op == OP.JUMP or live.term.op == OP.JUMPX)
			and jumpTarget(live.term) > other and jumpTarget(live.term) <= e then
			if self.earlyExitRecovery then
				lastBlock, lastI = live, live.term
			else
				self.earlyExitWanted = true
			end
		end
	end
	-- the jump that skips the else-branch marks the if/else boundary even when it is unreachable
	-- (e.g. the then-branch ends in a loop whose exit was redirected past it)
	-- v15: also when the whole last block is dead code (an inlined function's implicit `return nil` path;
	-- regress R037): dead blocks are never printed, but their jump still marks the boundary
	if lastI and (lastI.op == OP.JUMP or lastI.op == OP.JUMPX) then
		local x = jumpTarget(lastI)
		-- v16j: a continue (including a CLOSEUPVALS + JUMP tail) exits the loop body, not an else-arm.
		-- Keep it inside the then-region so a nested guard need not duplicate the remainder (regress RF06).
		-- #203: only while something else enters the would-be else part (Structurer:thenEntersElse)
		local loopContinue = self.loopExitRecovery and (x == ctx.cont or x == ctx.cont2)
			and self:thenEntersElse(bStart, ft, other, x)
		if x > other and x <= e and x ~= ctx.brk and not loopContinue then
			thenEnd = lastI.pc
			merge = x
			if self.reachable[lastBlock] then
				self:entered(x) -- v16k fix_gij: the then-branch's end jump continues there (F6 / F7)
			end
		elseif x > e and ctx.follows and ctx.follows[x] and x ~= ctx.brk
			and (x ~= ctx.cont or not self:thenEntersElse(bStart, ft, other, e)) then
			-- the then-branch jumps to where the enclosing region continues: everything after this
			-- if (up to the end of the region) is effectively its else-branch
			thenEnd = lastI.pc
			merge = e
			if self.reachable[lastBlock] then
				self:entered(x) -- v16k fix_gij: see above
			end
		end
	end
	return thenEnd, merge, lastBlock, lastI
end

function Structurer:tryDuplicateElse(out, ft, other, e, ctx, cond, lastBlock, lastI, guards, depth1, s)
	local p = self.p
	local x = jumpTarget(lastI)
	local dupSize = 0
	for q = other, x - 1 do
		if p.code[q] and not p.code[q].dead then
			dupSize += 1
		end
	end
	-- v16k fix_gij: duplicate the else part only if every exit continues at x (Structurer:exitsPast; bug BG)
	if x > other and x <= e and x ~= ctx.brk and x ~= ctx.cont and lastBlock.start >= ft
		and dupSize <= 24 and self.dupBudget >= dupSize and not self:exitsPast(other, x, e, ctx) then
		self.dupBudget -= dupSize
		local thenB = lastBlock.start > ft and self:range(ft, lastBlock.start, self:branchContext(ctx, guards, depth1)) or {}
		self:appendStmts(thenB, lastBlock.stmts)
		table.insert(thenB, { t = "if", cond = self:chainCond({ nodes = { lastBlock } }, other),
			thenB = self:range(other, x, self:branchContext(ctx, guards, depth1)), pc = lastI.pc, s = lastI.pc, m = x, hoist = {} })
		table.insert(out, { t = "if", cond = cond, thenB = thenB, elseB = self:range(other, x, self:branchContext(ctx, guards, ctx.depth)),
			pc = s, s = s, m = x, hoist = self:hoistInfo(s, x) })
		return x
	end
	return nil
end

function Structurer:tryEnclosingElse(out, b, ch, ft, other, e, ctx, guards, depth1, s)
	local p = self.p
	if other == ctx.elseStart and other >= e then
		local size = 0
		for q = ctx.elseStart, ctx.elseEnd - 1 do
			if p.code[q] and not p.code[q].dead then
				size += 1
			end
		end
		if size <= 40 and self.dupBudget >= size then
			self.dupBudget -= size
			local copyCtx = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, guards = guards, depth = ctx.depth }
			-- v16k fix_gij: the fall-through may lead past the region (resolved through a jump-only block, e.g. the
			-- `do break end` of a one-shot repeat jumping to the loop's exit): range(ft, e) is then empty and that path
			-- fell to the merge; print the jump itself (break / continue / a copy of a small return block, or reported)
			-- (R4A_NEW21 = bug CU, hunt_r4a's rung)
			local thenB
			if ft > e then
				thenB = {}
				self:jumpTo(thenB, ft, e, e, self:branchContext(ctx, guards, depth1))
			else
				thenB = self:range(ft, e, self:branchContext(ctx, guards, depth1))
			end
			local elseB = self:range(ctx.elseStart, ctx.elseEnd, copyCtx)
			table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = thenB, elseB = elseB, pc = s, s = s, m = e,
				hoist = self:hoistInfo(s, e) })
			return e
		end
		if size > 40 and #ch.nodes == 1 and p.blockAt[b.start] == b and jumpTarget(b.term) == other then
			self.sharedElseWanted = self.sharedElseWanted or {}
			self.sharedElseWanted[other] = b
		end
	end
	-- v16k fix_gij: the same for the fall-through: resolved through jump-only blocks (the folded `or false` block of
	-- `if A and B or false then`, B carrying statements) it enters the enclosing else-branch while the taken edge stays in
	-- this region: `if <reach other> then <other..e> else <copy of the else part> end` (R4A_NEW9 = bug BA; the edge was
	-- dropped and the A-true/B-false path skipped the else-branch)
	-- (only in analyzeProto's final attempt, elseCopyRecovery: where an earlier attempt structures the function -- e.g.
	-- loopExitRecovery keeping a `continue` inside the then-region -- that structure is kept and nothing is copied;
	-- elseCopyWanted tells analyzeProto that the final attempt can differ from the previous one)
	local elseCopy = ft == ctx.elseStart and ft >= e and other > s and other < e
		and self:onlyJumpsTo(ch.ft, other, ft)
	if elseCopy and not self.elseCopyRecovery then
		self.elseCopyWanted = true
	elseif elseCopy then
		local size = 0
		for q = ctx.elseStart, ctx.elseEnd - 1 do
			if p.code[q] and not p.code[q].dead then
				size += 1
			end
		end
		if size <= 40 and self.dupBudget >= size then
			self.dupBudget -= size
			local copyCtx = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, guards = guards, depth = ctx.depth }
			local thenB = self:range(other, e, self:branchContext(ctx, guards, depth1))
			local elseB = self:range(ctx.elseStart, ctx.elseEnd, copyCtx)
			table.insert(out, { t = "if", cond = self:chainCond(ch, other), thenB = thenB, elseB = elseB, pc = s, s = s, m = e,
				hoist = self:hoistInfo(s, e) })
			return e
		end
		if size > 40 and #ch.nodes == 1 and p.blockAt[b.start] == b and jumpTarget(b.term) == other then
			self.sharedElseWanted = self.sharedElseWanted or {}
			self.sharedElseWanted[ft] = b
		end
	end
	return nil
end

function Structurer:finishConditional(out, ch, ftBlock, ft, other, e, ctx, guards, depth1, asGuard, s)
	local p = self.p
	if ctx.follows and ctx.follows[other] and other > e then
		-- early exit to where the enclosing construct continues: guard the rest of this region
		local rest
		if ft >= e then
			-- v11: the fall-through was resolved past this region (e.g. to the loop exit); range(ft, e) would be
			-- empty and silently drop a break/continue (regress R011)
			if self:breakSeq(ft, ctx) then
				rest = self:breakSeq(ft, ctx)
			elseif ft == ctx.cont or (ctx.cont2 and ft == ctx.cont2) then
				rest = { { t = "continue" } }
			elseif ft == e then
				rest = {}
			else
				self:unstructured(out, "conditional fall-through past region to " .. ft, s)
				return e
			end
		else
			rest = self:range(ft, e, self:branchContext(ctx, guards, depth1))
		end
		local st = { t = "if", cond = self:chainCond(ch, ft), thenB = rest, pc = s, s = s, m = e,
			hoist = self:hoistInfo(s, e) }
		if asGuard and not st.elseB then self:markTailGuard(st, ch, other, ft) end
		table.insert(out, st)
		return e
	end
	local exitStmts = self:exitBlockStmts(other)
	if exitStmts then
		table.insert(out, { t = "if", cond = self:chainCond(ch, other), thenB = table.clone(exitStmts), pc = s, s = s, m = ft, hoist = {} })
		self:copied(other, ch.nodes) -- v16k fix_gij: the chain's edges into `other` are printed (R4A_NEW6 = bug AJ)
		return ft
	end
	-- v14: the fall-through is only a bare jump to ft and the other exit lies between it and ft:
	--   [conds] -> ft0: JUMP ft ; other: <code> ; ft
	-- (e.g. nested ifs whose innermost then-branch is empty). This is `if <reach other> then <other..ft> end`.
	-- v15: ft may also lie past the region when the region's end leads there (the if is the last statement of an
	-- enclosing branch whose end jumps on to ft): then the if ends at e (regress R036)
	local fend = ft
	-- v16k fix_gij: only when the block at e is reachable: a DEAD block at e (the outer then-arm's dead end jump) leads
	-- nowhere, so a jump to ft is not "falling to the region end" (R4A_NEW15 = bug BW: the inner `break` was lost)
	if ft > e and ((ctx.follows and ctx.follows[ft]) or (p.blockAt[e] and self.reachable[p.blockAt[e]]
		and self:resolveTrivial(e, nil, true) == ft)) then
		fend = e
	end
	if ch.ft and ch.ft ~= ft and other > ch.ft and other < fend and fend <= e then
		local ok = true
		for _, bb in p.blocks do
			if bb.start >= ch.ft and bb.start < other and self.reachable[bb]
				and not (isJumpOnly(bb) and self:resolveTrivial(bb.start, nil, true) == ft) then
				ok = false
			end
		end
		if ok then
			local follows = { [ft] = true, [fend] = true }
			local sub = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, follows = follows, followsFor = fend,
				guards = guards, depth = depth1 }
			table.insert(out, { t = "if", cond = self:chainCond(ch, other), thenB = self:range(other, fend, sub), pc = s, s = s,
				m = fend, hoist = self:hoistInfo(s, fend) })
			return fend
		end
	end
	-- A folded one-shot continue can jump past a live merge to a terminal
	-- block. Copy that return only on the fall-through edge; the taken edge
	-- still enters the merge (or the rest of this arm) normally. The bare
	-- jump writes no registers. Calls and CLOSEUPVALS in the copy run only
	-- on the original exit path, which immediately returns from the function.
	if self.tailExitRecovery and not ctx.brk and not ctx.cont and ft > e and other <= e and isJumpOnly(ftBlock)
		and ftBlock.endPc == other and jumpTarget(ftBlock.term) == ft then
		local terminal = self:exitBlockStmts(ft)
		if terminal and #p.blockAt[ft].insns <= self.dupBudget then
			self.dupBudget -= #p.blockAt[ft].insns
			table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = table.clone(terminal),
				pc = s, s = s, m = other, hoist = {} })
			self:copied(ft, { ftBlock })
			return other
		end
	end
	if ft == e and other > e then
		self.failedBoundaries = self.failedBoundaries or {}
		self.failedBoundaries[e] = s
	end
	self:unstructured(out, "conditional jump to " .. other, s)
	return ft
end

function Structurer:conditionalBody(out, b, e, ctx)
	local p = self.p
	local ch = self:chain(b, e)
	-- v16j: an optimized condition can have one resolved exit (e.g. `effect() and false`). Keep its
	-- evaluation, then skip only dead code and bare jumps to that same continuation (regress RF09-RF11).
	-- Reintroducing the raw edges here would invent a then/else boundary inside the dead arm.
	if self.singleExitRecovery and #ch.exits == 1 then
		local res = self:trySingleExit(out, b, ch, e)
		if res ~= nil then return res end
	end
	if #ch.exits ~= 2 then
		-- v16k fix_gij: `raw`: see Structurer:chainCond (the chain marked nothing, Structurer:chain)
		ch = { nodes = { b }, exits = { b.term.pc + b.term.size, jumpTarget(b.term) }, ft = b.term.pc + b.term.size, raw = true }
	end
	local ft = ch.ft
	-- chain followed by an empty jump block:  [conds][JUMP X][then...][X]
	local ftBlock = p.blockAt[ft]
	if isJumpOnly(ftBlock) and #ch.exits == 2 then
		local X = self:resolveTrivial(ft, nil, ch.raw) -- v16k fix_gij: only a query for a reverted chain
		local nextPc = ftBlock.endPc
		-- only valid when the "then" part [nextPc, X) lies inside the region being structured
		if X <= e and ((ch.exits[1] == X and ch.exits[2] == nextPc) or (ch.exits[2] == X and ch.exits[1] == nextPc)) then
			ft = nextPc
		end
	end
	if not (ch.exits[1] == ft or ch.exits[2] == ft) then
		-- a fall-through block that only jumps to one of the exits is the same place as that exit
		local rf = self:resolveTrivial(ft, nil)
		if rf == ch.exits[1] or rf == ch.exits[2] then
			ft = rf
		else
			ch.keepFt = ft
		end
	end
	local other = ch.exits[1] == ft and ch.exits[2] or ch.exits[1]
	local s = b.term.pc
	-- both exits leave this region: one is a loop break/continue, the other is the end of the region
	do
		local function kind(x)
			if self:breakSeq(x, ctx) then
				return "break"
			elseif (x == ctx.cont or x == ctx.cont2) and x ~= e then
				return "continue"
			end
			return nil
		end
		if #ch.exits == 2 and other ~= nil and other ~= ft then
			local kf, ko = kind(ft), kind(other)
			-- v16j: the fall-through can be a bare jump to a loop exit while the taken edge resumes the
			-- body immediately after that jump. Keep the condition's polarity and emit the exit on that
			-- path, rather than treating its forward target as a then-region (regress RF01-RF05).
			-- v16k fix_gij: also when only unreachable blocks lie between that jump and the resumed body (the dead code Luau
			-- keeps after `do break end` / `do continue end` in an if arm, which made the function a state machine: hunt_r4a's
			-- readability report RD11, probes smdead / deadcode1)
			if self.loopExitRecovery and kf and isJumpOnly(ftBlock) and other < e
				and (other == ftBlock.endPc or (other > ftBlock.endPc and self:allUnreachable(ftBlock.endPc, other))) then
				local thenB = kf == "break" and self:breakSeq(ft, ctx) or { { t = kf } }
				table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = thenB, pc = s, s = s, m = other, hoist = {} })
				return other
			end
			if kf and (other == e or ko) then
				local thenB = kf == "break" and self:breakSeq(ft, ctx) or { { t = kf } }
				table.insert(out, { t = "if", cond = self:chainCond(ch, ft), thenB = thenB, pc = s, s = s, m = e, hoist = {} })
				if ko and other ~= e then
					self:appendStmts(out, ko == "break" and self:breakSeq(other, ctx) or { { t = ko } })
				end
				return e
			end
		end
	end
	if other == ft or other == nil then
		self:emitTest(out, ch, ft, s)
		return ft
	end
	local obseq = self:breakSeq(other, ctx)
	if obseq then
		table.insert(out, { t = "if", cond = self:chainCond(ch, other), thenB = obseq, pc = s, s = s, m = ft, hoist = {} })
		return ft
	end
	-- v16h: a conditional jump to the loop's continue point that is also where this region ends (or leads) compiles
	-- exactly like `if <not cond> then <rest of the region> end` (for / for-in / repeat bodies end at the continue
	-- point); print that form -- the one sources usually have -- instead of `if cond then continue end` + rest
	-- v16i: such tail guards nest, at most MAX_TAIL_GUARDS deep per loop-body path (a long run of guards would
	-- exceed Luau's nesting limit, and nested scopes defeat the 200-local scope wrapping; regress R054); beyond
	-- that, and for a jump to a while loop's latch, the guard stays `continue`. flattenGuardRuns turns runs of
	-- more than MAX_GUARD_RUN nested guards back into guard clauses
	local contLike = other == ctx.cont or (ctx.cont2 ~= nil and other == ctx.cont2)
	local contIsEnd = other == e or (other > e and ctx.follows and ctx.follows[other]) or false
	-- v16k fix_scopes AO-f: no tail guards in a function whose printed form had more than Luau's 200 active locals with
	-- them (decompileOnce retries it with p.noTailGuards; ACK fix_gij): a guard nests the rest of the loop body, so the
	-- locals its first statements read (`return a, b`) stay active over the later source block it then holds, and no
	-- do ... end wrap can end them before that block's locals (rev_fix_scopes HARD_NOCAP_root: 200 -> 201). Without
	-- the guard the rest stays at the same level: `if cond then continue end`, as beyond MAX_TAIL_GUARDS.
	local asGuard = contLike and contIsEnd and (ctx.guards or 0) < MAX_TAIL_GUARDS and (ctx.depth or 0) < MAX_GUARD_DEPTH
		and not self.p.noTailGuards
	if contLike and not asGuard then
		table.insert(out, { t = "if", cond = self:chainCond(ch, other), thenB = { { t = "continue" } }, pc = s, s = s, m = ft, hoist = {} })
		return ft
	end
	local guards = (ctx.guards or 0) + (asGuard and 1 or 0)
	-- nesting depth: then-branches and loop bodies add a level; else-branches stay at this level (elseif chains
	-- print flat)
	local depth1 = (ctx.depth or 0) + 1
	-- v16i: on recovery, stage an effectful and/or tail before choosing the if/else boundary.
	local staged = self:stageCondition(out, ch, ft, other, e, s, ctx)
	if staged then
		return staged
	end
	if self.forwardRecovery then
		local recovered = self:siblingTail(out, b, ch, ft, other, e, ctx) or self:stageForward(out, ch, ft, other, e, ctx)
		if recovered then return recovered end
	end
	if other > ft and other <= e then
		local thenEnd, merge, lastBlock, lastI = self:conditionalBoundary(b.start, ft, other, e, ctx)
		local cond = self:chainCond(ch, ft)
		local join = self.tailExitRecovery and self:oneShotTail(out, ch, ft, other, merge, e, ctx, cond)
		if join then return join end
		-- then-branch ending in a conditional jump past the else-region: duplicate the else part
		if merge == other and lastI and COND_JUMPS[lastI.op] and lastI.pc + lastI.size == other and self.reachable[lastBlock] then
			local res = self:tryDuplicateElse(out, ft, other, e, ctx, cond, lastBlock, lastI, guards, depth1, s)
			if res ~= nil then return res end
		end
		local follows = { [merge] = true }
		if merge == e and ctx.follows then
			for k in ctx.follows do
				follows[k] = true
			end
		end
		local subThen = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, follows = follows, followsFor = thenEnd,
			guards = guards, depth = depth1 }
		if merge ~= other then
			subThen.elseStart, subThen.elseEnd, subThen.elseFor = other, merge, thenEnd
		end
		local sub = { brk = ctx.brk, brk2 = ctx.brk2, cont = ctx.cont, cont2 = ctx.cont2, follows = follows, followsFor = merge,
			guards = guards, depth = ctx.depth }
		local thenB = self:range(ft, thenEnd, subThen)
		if ch.raw then
			self:entered(other) -- v16k fix_gij: a reverted chain's own jump enters its else-branch / the merge (s14 f24)
		end
		local elseB = nil
		if merge ~= other then
			elseB = self:range(other, merge, sub)
		end
		local st = { t = "if", cond = cond, thenB = thenB, elseB = elseB, pc = s, s = s, m = merge,
			hoist = self:hoistInfo(s, merge) }
		if asGuard and not st.elseB then self:markTailGuard(st, ch, other, ft) end
		table.insert(out, st)
		return merge
	end
	if ctx.elseStart and ctx.elseFor == e and (other == ctx.elseStart or ft == ctx.elseStart) then
		local res = self:tryEnclosingElse(out, b, ch, ft, other, e, ctx, guards, depth1, s)
		if res ~= nil then return res end
	end
	return self:finishConditional(out, ch, ftBlock, ft, other, e, ctx, guards, depth1, asGuard, s)
end

-- v14: a repeat body can jump past the presumed start of the until-condition (cs) into the condition itself;
-- then cs's statements are conditional, not the end of the body. The condition starts at the furthest such
-- target (all blocks from there to L were already accepted as condition blocks by the caller's walk).
-- v16k perf_c1 (CB): index in p.blocks of the first block whose start is >= pc (#p.blocks + 1 if none). buildBlocks
-- appends the blocks in pc order (ascending starts) and nothing changes p.blocks afterwards, so a scan of the blocks
-- with start in a range can begin there and stop at the first start past the range: the same blocks in the same order
-- as a scan of all blocks with that range test (one such scan per loop made repeat-until chains quadratic)
function Structurer:firstBlockFrom(pc)
	local blocks = self.p.blocks
	local lo, hi = 1, #blocks
	while lo <= hi do
		local mid = (lo + hi) // 2
		if blocks[mid].start < pc then
			lo = mid + 1
		else
			hi = mid - 1
		end
	end
	return lo
end

function Structurer:untilStart(h, cs, L)
	local far = nil
	local blocks = self.p.blocks
	for k = self:firstBlockFrom(h.start), #blocks do -- v16k perf_c1 (CB): only starts in [h.start, cs.start)
		local bb = blocks[k]
		if bb.start >= cs.start then
			break
		end
		if bb.start >= h.start and bb.start < cs.start and bb.term and self.reachable[bb] then
			local t = jumpTarget(bb.term)
			if t and t > cs.start and t <= L and (not far or t > far) then
				far = t
			end
		end
	end
	local nb = far and self.p.blockAt[far]
	return nb or cs
end

function Structurer:loop(out, h, L, e, ctx)
	local p = self.p
	local li = p.code[L]
	local exit = L + li.size
	self:loopSpanAt(exit, h.start) -- v16k fix_gij: bug CN
	local hoist = self:hoistInfo(h.start, exit)
	if COND_JUMPS[li.op] then
		-- repeat ... until <cond> with a conditional back jump
		local cs = p.blockOf[L]
		while #cs.stmts == 0 do
			local prev = self:blockEndingAt(cs.start)
			-- a condition block with statements can still start the until-chain (its statements end the body)
			if prev and prev.cond and prev.start >= h.start and (prev ~= h or #prev.stmts > 0) then
				local function okT(x)
					return x == h.start or x == exit or (x >= cs.start and x <= L)
				end
				if okT(jumpTarget(prev.term)) and okT(prev.term.pc + prev.term.size) then
					cs = prev
				else
					break
				end
			else
				break
			end
		end
		cs = self:untilStart(h, cs, L)
		local nodes = {}
		for k = self:firstBlockFrom(cs.start), #p.blocks do -- v16k perf_c1 (CB): only starts in [cs.start, L]
			local bb = p.blocks[k]
			if bb.start > L then
				break
			end
			if bb.start >= cs.start and bb.start <= L then
				table.insert(nodes, bb)
			end
		end
		local cond = self:chainCond({ nodes = nodes, keepFt = exit }, exit)
		-- `continue` jumps straight to the until-condition; if the condition block also holds body statements,
		-- a jump to its start is not a continue (it must still run those statements)
		local body = cs.start > h.start and self:range(h.start, cs.start, { brk = exit, cont = #cs.stmts == 0 and cs.start or -1, depth = (ctx.depth or 0) + 1 }) or {}
		self:appendStmts(body, cs.stmts)
		self:checkRepeatContinue(body, cond, h.start, exit)
		table.insert(out, { t = "repeat", body = body, cond = cond, pc = h.start, s = h.start, m = exit, hoist = hoist,
			condClose = closeRegIn(p, cs.start, exit) })
		return exit
	end

	-- while <cond> do ... end
	-- the optimizer may send the exit straight to where the jump-only block after the loop leads
	local exitR = self:resolveTrivial(exit, nil)
	local brk2 = exitR ~= exit and exitR or nil
	if brk2 then
		-- every loop exit goes straight to exitR: the jump block at exit is unreachable, but the structured loop
		-- ends there, so it must still be printed (as break / continue / nothing)
		local xb = p.blockAt[exit]
		if xb then
			self.forceVisit = self.forceVisit or {}
			self.forceVisit[exit] = true
		end
	end
	-- v13e: the loop's exits may jump past its natural exit: over dead code (e.g. an inlined function's unreachable
	-- trailing return) and over straight-line "tail" blocks that only the loop reaches (a return value assigned on
	-- one exit path). Then the real continuation is after those blocks and each tail becomes part of the break
	-- that enters it (regress R030). Checked before the while-<cond> form: a header condition that exits
	-- into a tail is printed as `if cond then <tail> break end` inside `while true`.
	if not brk2 then
		local loopJumps = {}
		for k = self:firstBlockFrom(h.start), #p.blocks do -- v16k perf_c1 (CB): only starts in [h.start, L]
			local bb = p.blocks[k]
			if bb.start > L then
				break
			end
			if bb.start >= h.start and bb.start <= L and bb.term then
				local jt = jumpTarget(bb.term)
				if jt then
					loopJumps[jt] = true
				end
			end
		end
		local x, guard = exit, 0
		local seen, cand = {}, {}
		while guard < 16 do
			guard += 1
			local xb = p.blockAt[x]
			-- stop at the first place the loop's exits actually jump to: that is the continuation
			if not xb or self.backSrc[x] or (x ~= exit and loopJumps[x]) then
				break
			end
			if not self.reachable[xb] then
				seen[xb] = true
				x = xb.endPc
				continue
			end
			local ok = xb.term == nil
			for _, pb in xb.preds do
				if not ((pb.start >= h.start and pb.start <= L) or seen[pb]) then
					ok = false
				end
			end
			if not ok then
				break
			end
			seen[xb] = true
			table.insert(cand, xb)
			x = xb.endPc
		end
		local jumped = x ~= exit and loopJumps[x] == true
		if jumped then
			local tails = {}
			for _, xb in cand do
				tails[xb.start] = xb
			end
			self.brkTails = self.brkTails or {}
			self.brkTails[x] = tails
			local hoist2 = self:hoistInfo(h.start, x)
			local body = self:range(h.start, L, { brk = x, cont = h.start, cont2 = self:latchOf(L, h.start), depth = (ctx.depth or 0) + 1 })
			flattenGuardRuns(body)
			table.insert(out, { t = "while", cond = K(true, "boolean"), body = body, pc = h.start, s = h.start, m = x, hoist = hoist2 })
			-- v16k fix_gij: the exits jump past the end of the enclosing region (e.g. to the enclosing loop's exit, over a dead
			-- RETURN copy of its `break`): emit that jump after the loop (R4A_L1 = bug L)
			if x > e then
				self:jumpTo(out, x, exit, e, ctx, h.start, exit) -- v16k fix_gij: + bug CN's registration
			end
			return x
		end
	end
	if self:isCondOnly(h) then
		local ch = self:chain(h)
		if #ch.exits == 2 then
			local ex1, ex2 = ch.exits[1], ch.exits[2]
			local function isExit(x)
				return x == exit or x == exitR
			end
			if (isExit(ex1) and ex2 == ch.ft) or (isExit(ex2) and ex1 == ch.ft) then
				ch.keepFt = ch.ft
				local cond = self:chainCond(ch, ch.ft)
				local body = self:range(ch.ft, L, { brk = exit, brk2 = brk2, cont = h.start, cont2 = self:latchOf(L, h.start),
					depth = (ctx.depth or 0) + 1 })
				flattenGuardRuns(body)
				table.insert(out, { t = "while", cond = cond, body = body, pc = h.start, s = h.start, m = exit, hoist = hoist })
				return exit
			end
		end
	end
	-- repeat-until whose condition exits forward and falls into the back jump
	-- v16k fix_gij: ... or into the scope close in front of it: when the body's locals are captured, Luau closes them
	-- before the back jump (`CLOSEUPVALS; JUMPBACK`) and again at the exit; that block is the until-condition's "false"
	-- target (read1's readability survey #2a, SV07: such loops printed as `while true do .. if c then break end end`)
	local lb = p.blockOf[L]
	local Lb = L
	if lb.start < L then
		local onlyClose = true
		for q = lb.start, L - 1 do
			local qi = p.code[q]
			if qi and qi.op ~= OP.CLOSEUPVALS then
				onlyClose = false
			end
		end
		for _, st in lb.stmts do
			if st.t ~= "close" then
				onlyClose = false
			end
		end
		if onlyClose then
			Lb = lb.start
		end
	end
	if lb.start == Lb then
		local prev = self:blockEndingAt(Lb)
		if prev and prev.start >= h.start and prev.cond and prev.term.pc + prev.term.size == Lb then
			local cs = prev
			local t0 = jumpTarget(prev.term)
			if t0 == Lb or t0 == exit or (t0 >= cs.start and t0 < Lb) then
				while #cs.stmts == 0 do
					local pp = self:blockEndingAt(cs.start)
					if pp and pp.start >= h.start and pp.cond and (pp ~= h or #pp.stmts > 0) then
						local t1, t2 = jumpTarget(pp.term), pp.term.pc + pp.term.size
						if (t1 == Lb or t1 == exit or (t1 >= cs.start and t1 < Lb)) and (t2 == Lb or t2 == exit or (t2 >= cs.start and t2 < Lb)) then
							cs = pp
						else
							break
						end
					else
						break
					end
				end
				cs = self:untilStart(h, cs, Lb)
				local nodes = {}
				local hasExit = false
				for k = self:firstBlockFrom(cs.start), #p.blocks do
					local bb = p.blocks[k]
					if bb.start >= Lb then
						break
					end
					table.insert(nodes, bb)
					if bb.term and jumpTarget(bb.term) == exit then
						hasExit = true
					end
				end
				-- a jump from the body straight to the back-jump skips the until-condition: not a repeat loop
				local bypass = false
				for k = self:firstBlockFrom(h.start), #p.blocks do -- v16k perf_c1 (CB): only starts in [h.start, cs.start)
					local bb = p.blocks[k]
					if bb.start >= cs.start then
						break
					end
					if bb.term and (jumpTarget(bb.term) == L or jumpTarget(bb.term) == Lb) then
						bypass = true
					end
				end
				if hasExit and not bypass and (cs ~= h or #cs.stmts > 0) then
					local cond = self:chainCond({ nodes = nodes, keepFt = exit }, exit)
					-- `continue` jumps straight to the until-condition; if the condition block also holds body statements,
		-- a jump to its start is not a continue (it must still run those statements)
		local body = cs.start > h.start and self:range(h.start, cs.start, { brk = exit, cont = #cs.stmts == 0 and cs.start or -1, depth = (ctx.depth or 0) + 1 }) or {}
					self:appendStmts(body, cs.stmts)
					self:checkRepeatContinue(body, cond, h.start, exit)
					table.insert(out, { t = "repeat", body = body, cond = cond, pc = h.start, s = h.start, m = exit, hoist = hoist,
						condClose = closeRegIn(p, cs.start, exit) })
					return exit
				end
			end
		end
	end
	local body = self:range(h.start, L, { brk = exit, brk2 = brk2, cont = h.start, cont2 = self:latchOf(L, h.start),
		depth = (ctx.depth or 0) + 1 })
	flattenGuardRuns(body)
	table.insert(out, { t = "while", cond = K(true, "boolean"), body = body, pc = h.start, s = h.start, m = exit, hoist = hoist })
	return exit
end end --[[v16k integ (kH): close H6]]


do (function(...) ----------------------------------------------------------------------------------------------------
-- Naming
----------------------------------------------------------------------------------------------------
local RESERVED = {}
for _, k in { "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in", "local",
	"nil", "not", "or", "repeat", "return", "then", "true", "until", "while" } do
	RESERVED[k] = true
end
-- names we never pick for new locals (contextual keywords / confusing)
-- v16k read1: `self` is allowed (RD4: `local self = setmetatable({}, C)` printed `self2`). A variable printed `self`
-- captured by a `:` method would be shadowed by the method's implicit self: the fix-self guard handles every
-- capture printed `self` (Printer:selfAliases in Printer:assign's sugar branch, the check in Printer:closure);
-- de-inlined calls and globals named `self` are handled in Printer:assign's sugar branch (methodSelfConflict) and
-- Printer:expr "outerlocal" (review R1, R2)
local AVOID = { continue = true, export = true, type = true, typeof = true }

isIdent = function(s)
	-- v16j: identifiers are ASCII only (regress R061)
	return type(s) == "string" and string.match(s, "^[A-Za-z_][A-Za-z0-9_]*$") ~= nil and not RESERVED[s]
end

local function sanitize(name, exact)
	if type(name) ~= "string" then
		return nil
	end
	-- Debug names are observable via debug.info; only shorten inferred names. "_" is still a placeholder.
	if exact and name ~= "_" and isIdent(name) then
		return name
	end
	name = string.gsub(name, "[^A-Za-z0-9_]", "_")
	name = string.gsub(name, "_+", "_")
	if name == "" or name == "_" then
		return nil
	end
	if string.match(name, "^%d") then
		name = "_" .. name
	end
	if #name > 40 then
		name = string.sub(name, 1, 40)
	end
	return name
end

local function lowerFirst(s)
	return (string.gsub(s, "^[A-Z]", string.lower))
end

local function singular(s)
	if not s then
		return nil
	end
	local lower = string.lower(s)
	if lower == "children" then
		return string.sub(s, 1, -4)
	elseif lower == "descendants" then
		return "descendant"
	elseif string.match(s, "ies$") then
		return string.sub(s, 1, -4) .. "y"
	elseif string.match(s, "sses$") or string.match(s, "xes$") then
		return string.sub(s, 1, -3)
	elseif string.match(s, "[^s]s$") then
		return string.sub(s, 1, -2)
	end
	return nil
end

local SERVICE_LIKE = { GetService = true, FindService = true, FindFirstChild = true, WaitForChild = true,
	FindFirstChildOfClass = true, FindFirstChildWhichIsA = true, FindFirstAncestor = true,
	FindFirstAncestorOfClass = true, FindFirstAncestorWhichIsA = true }

-- v16j: parameter names of well-known Roblox event callbacks (`x.ChildAdded:Connect(function(child) ... end)`) and the
-- first value of `event:Wait()` (style_names SN023-SN025)
local EVENT_PARAMS = {
	ChildAdded = { "child" }, ChildRemoved = { "child" },
	DescendantAdded = { "descendant" }, DescendantRemoving = { "descendant" },
	PlayerAdded = { "player" }, PlayerRemoving = { "player" },
	CharacterAdded = { "character" }, CharacterRemoving = { "character" }, CharacterAppearanceLoaded = { "character" },
	Touched = { "hit" }, TouchEnded = { "hit" },
	InputBegan = { "input", "gameProcessed" }, InputEnded = { "input", "gameProcessed" },
	InputChanged = { "input", "gameProcessed" },
	Heartbeat = { "deltaTime" }, RenderStepped = { "deltaTime" }, Stepped = { "time", "deltaTime" },
	AncestryChanged = { "child", "parent" },
	HealthChanged = { "health" }, StateChanged = { "oldState", "newState" }, Seated = { "active", "seatPart" },
	MoveToFinished = { "reached" }, Chatted = { "message" }, Equipped = { "mouse" },
	FocusLost = { "enterPressed", "inputObject" }, OnServerEvent = { "player" }, MouseClick = { "player" },
}
-- v16j: names for the values of `local a, b = f(...)` (style_names SN026)
local function multiNames(e)
	if not (e and e.t == "call") then
		return nil
	end
	if not e.method and e.fn.t == "global" and (e.fn.name == "pcall" or e.fn.name == "xpcall") then
		return { "success", "result" }
	end
	if e.method == "FindPartOnRay" or e.method == "FindPartOnRayWithWhitelist" or e.method == "FindPartOnRayWithIgnoreList" then
		return { "hit", "position", "normal", "material" }
	end
	return nil
end
-- v16j: without debug info, a parameter whose initial value is used with fields / methods only an InputObject or a
-- Player has is named after it (style_names SN027)
local INPUT_FIELDS = { KeyCode = true, UserInputType = true, UserInputState = true }
local PLAYER_FIELDS = { Character = true, UserId = true, CharacterAdded = true }
local PLAYER_METHODS = { GetMouse = true, LoadCharacter = true, Kick = true }
local function paramUsageName(p, r)
	if not p.insns then
		return nil
	end
	local kind = nil
	for _, i in p.insns do
		local ud = (i.op == OP.GETTABLEKS or i.op == OP.NAMECALL) and i.b == r and i.useDefs and i.useDefs[r]
		if ud and table.find(ud, -1) then
			local key = p.k[i.aux] and p.k[i.aux].value
			local k2
			if i.op == OP.GETTABLEKS then
				k2 = (INPUT_FIELDS[key] and "input") or (PLAYER_FIELDS[key] and "player") or nil
			else
				k2 = PLAYER_METHODS[key] and "player" or nil
			end
			if k2 then
				if kind and kind ~= k2 then
					return nil
				end
				kind = k2
			end
		end
	end
	return kind
end
local function inferName(e, fctx)
	if not e then
		return nil
	end
	local t = e.t
	if t == "call" then
		local a1 = e.args[1]
		local strArg = a1 and a1.t == "k" and a1.kind == "string" and a1.v or nil
		if e.method then
			if SERVICE_LIKE[e.method] and strArg then
				return sanitize(strArg)
			end
			if e.method == "GetAttribute" and strArg then
				return sanitize(lowerFirst(strArg))
			end
			if e.method == "Clone" then
				local n = inferName(e.obj, fctx)
				return n and sanitize(lowerFirst(n) .. "Clone") or "clone"
			end
			local rest = string.match(e.method, "^[gG]et([A-Z][A-Za-z0-9]*)$")
			if rest then
				return sanitize(lowerFirst(rest))
			end
			if e.method == "Connect" or e.method == "Once" or e.method == "ConnectParallel" then
				return "connection"
			end
			-- v16j: `player.CharacterAdded:Wait()` -> character; `remotes.GetPlotOwner:InvokeServer(...)` -> plotOwner
			-- (explicit ASCII classes, as everywhere since R061)
			local ev = e.obj.t == "index" and e.obj.key.t == "k" and e.obj.key.kind == "string" and e.obj.key.v
			if ev then
				if e.method == "Wait" and EVENT_PARAMS[ev] then
					return EVENT_PARAMS[ev][1]
				end
				local remote = (e.method == "InvokeServer" or e.method == "InvokeClient") and string.match(ev, "^Get([A-Z][A-Za-z0-9]*)$")
				if remote then
					return sanitize(lowerFirst(remote))
				end
			end
			return nil
		end
		local fn = e.fn
		if fn.t == "global" and fn.name == "require" and a1 then
			return inferName(a1, fctx)
		end
		-- v16j: `local ok = pcall(f)`
		if fn.t == "global" and (fn.name == "pcall" or fn.name == "xpcall") then
			return "success"
		end
		if fn.t == "index" and fn.key.t == "k" and fn.key.v == "new" and fn.obj.t == "global" then
			if fn.obj.name == "Instance" and strArg then
				return sanitize(lowerFirst(strArg))
			end
			return sanitize(lowerFirst(fn.obj.name))
		end
		local fname = fn.t == "global" and fn.name or (fn.t == "index" and fn.key.t == "k" and fn.key.v)
		if type(fname) == "string" then
			local rest = string.match(fname, "^[gG]et([A-Z][A-Za-z0-9]*)$")
			if rest then
				return sanitize(lowerFirst(rest))
			end
		end
		return nil
	elseif t == "index" then
		if e.key.t == "k" and e.key.kind == "string" then
			return sanitize(e.key.v)
		end
	elseif t == "global" then
		return sanitize(e.name)
	elseif t == "table" then
		return "tbl"
	elseif t == "k" and e.kind == "string" then
		return "str"
	elseif t == "bin" and e.op == "or" then
		-- v16j: `local character = player.Character or player.CharacterAdded:Wait()`
		for _, side in { e.l, e.r } do
			if side.t == "index" or side.t == "call" then
				local n = inferName(side, fctx)
				if n then
					return n
				end
			end
		end
	end
	return nil
end

do (function(...) ----------------------------------------------------------------------------------------------------
-- Function printing context (scopes, names)
----------------------------------------------------------------------------------------------------
local FuncCtx = {}
FuncCtx.__index = FuncCtx

function FuncCtx.new(printer, p, parent, upNames)
	local self = setmetatable({}, FuncCtx)
	self.printer = printer
	self.p = p
	self.parent = parent
	self.upNames = upNames or {}
	self.scopes = {}
	self.closureVars = {} -- v16j: closure-definition pc -> its printed variable (regress R3B_B1b)
	self.counts = {}
	self.indent = 0
	-- v16k read2: measure declarations in the scopes actually printed, not bytecode assignments (R2).
	self.printedLocals, self.localRoot = {}, {}
	return self
end

function FuncCtx:isTaken(name)
	if name == "_" then
		return false
	end
	if not isIdent(name) or AVOID[name] then
		return true
	end
	if self.printer.globals[name] then
		return true
	end
	local c = self
	while c do
		if (c.counts[name] or 0) > 0 then
			return true
		end
		-- upNames never change after the context is created: look them up in a set
		local set = c.upSet
		if not set then
			set = {}
			for _, u in c.upNames do
				set[u] = true
			end
			c.upSet = set
		end
		if set[name] then
			return true
		end
		c = c.parent
	end
	return false
end

-- v16k read1: may a parameter of this new function take `name` although a variable of an enclosing function has it
-- (shadowing that variable inside)? Only if the function never refers to it: it reaches enclosing variables through
-- its upvalues (upNames, which also carry every capture of its nested closures) and, for calls the de-inliner
-- restored, by the name of an enclosing closure variable (Printer:expr "outerlocal"); globals are printed by name.
-- Used for `argN` parameters without a debug name (RD14: `local function inner(arg12)` inside `outer(arg1, arg2)`)
-- DK2: for a function's exact debug name, reg is the register being redeclared. Contextual keywords are legal
-- here. Earlier names must be replaced by this declaration or already hidden from lookup; reject unlisted aliases.
function FuncCtx:canShadow(name, debugName, reg)
	if not isIdent(name) or (AVOID[name] and not debugName) or self.printer.globals[name] then
		return false
	end
	local count = self.counts[name] or 0
	if count > 0 then
		if not reg then
			return false
		end
		for _, sc in self.scopes do
			for _, v in sc.list or EMPTY_LIST do
				if v.name == name then
					if v.r == nil or (v.r ~= reg and self:lookup(v.r) == v) then
						return false
					end
					count -= 1
				end
			end
		end
		if count ~= 0 then
			return false
		end
	end
	for _, u in self.upNames do
		if u == name then
			return false
		end
	end
	local c = self.parent
	while c do
		for _, v in c.closureVars do
			if v.name == name then
				return false
			end
		end
		c = c.parent
	end
	return true
end

function FuncCtx:uniqueName(base, numbered)
	-- v15: sanitize() maps "_" to nil; unused variables must keep "_" (for _, v in ipairs(t))
	if base == "_" then
		-- v16k read1: not when the chunk uses a global `_`: a read of it in the variable's scope would read the
		-- variable (an unused for-in variable at g0/g1 hid the global; regress RR1_01_*)
		if not self.printer.globals["_"] then
			return "_"
		end
		base = "unused"
	end
	base = sanitize(base, true) or "v"
	if not numbered and not self:isTaken(base) then
		return base
	end
	local start = numbered and 1 or 2
	-- separate hints for the two start points (numbered: from 1, plain: from 2), each "all lower ones are taken"
	local all = self.nameHint
	if not all then
		all = { {}, {} }
		self.nameHint = all
	end
	local hints = all[start]
	local n = hints[base]
	if not n or n < start then
		n = start
	end
	-- v16k read1: a base ending in a digit is numbered after `_` (`arg1_2`; `arg12` read as the 12th argument; RD14)
	local sep = string.match(base, "%d$") and "_" or ""
	while self:isTaken(base .. sep .. n) do
		n += 1
		if n == start + 1 and not hints[base] then
			-- Ancestor scopes stay active while this child prints. Match the mode's start and
			-- exact base so lower suffixes use the same separator (e.g. arg1_2).
			local ancestor = self.parent
			while ancestor do
				local allHints = ancestor.nameHint
				local inherited = allHints and allHints[start][base]
				if inherited then
					n = math.max(n, inherited)
					break
				end
				ancestor = ancestor.parent
			end
		end
	end
	hints[base] = n
	return base .. sep .. n
end

-- v16k fix_p (DL): compare old and corrected bindings with identical uniqueness and receiver rules.
function FuncCtx:closureName(base, p, r, bindPc)
	-- DK2: preserve a repeated definition's exact name only if no live binding is hidden.
	if base and base ~= "_" and base ~= "self" and p.lines ~= nil and base == p.debugname
		and self:isTaken(base) and self:canShadow(base, true, r) then
		return base
	end
	local name = self:uniqueName(base or "fn", base == nil)
	-- v16k read1: a closure reached by its printed name must not hide a method's receiver.
	if name == "self" and bindPc then
		local n = 2
		while self:isTaken("self" .. n) do
			n += 1
		end
		name = "self" .. n
	end
	return name
end

function FuncCtx:pushScope(newFunction)
	local previous = self.localRoot
	if newFunction then
		self.localRoot = {}
	end
	table.insert(self.scopes, { vars = {}, names = {}, localRootBefore = previous, printedLocals = {} })
end

function FuncCtx:popScope()
	local s = table.remove(self.scopes)
	for _, v in s.printedLocals do
		v.localEnd = math.min(v.localEnd or math.huge, (self.seq or 0) + 0.5)
	end
	self.localRoot = s.localRootBefore
	local all = self.nameHint
	for _, name in s.names do
		local c = self.counts[name] - 1
		self.counts[name] = c
		if c == 0 and all then
			-- the name is free again: every base it can be built from (base .. number) must restart below it
			for _, hints in all do
				for b, h in hints do
					if #name > #b and string.sub(name, 1, #b) == b then
						local num = string.sub(name, #b + 1)
						if string.match(b, "%d$") then
							num = string.match(num, "^_(%d+)$") or "" -- v16k read1: `arg1_2` (FuncCtx:uniqueName)
						end
						if string.match(num, "^%d+$") then
							local v = tonumber(num)
							if v < h then
								hints[b] = v
							end
						end
					end
				end
			end
		end
	end
end

function FuncCtx:trackLocal(var)
	var.localRoot = self.localRoot
	table.insert(self.printedLocals, var)
	table.insert(var.scope.printedLocals, var)
end

function FuncCtx:declare(r, name)
	local s = self.scopes[#self.scopes]
	local var = { name = name, r = r, declSeq = self.seq or 0, scope = s }
	s.vars[r] = var
	s.list = s.list or {}
	table.insert(s.list, var)
	self:trackLocal(var)
	if name ~= "_" then
		table.insert(s.names, name)
		self.counts[name] = (self.counts[name] or 0) + 1
	end
	return var
end

function FuncCtx:lookup(r)
	for n = #self.scopes, 1, -1 do
		local v = self.scopes[n].vars[r]
		if v then
			return v
		end
	end
	return nil
end

-- v16j: bind when the closure is assigned, never by a register's stale or later web (regress RDI08)
function FuncCtx:bindClosure(e, var)
	if e.bindPc then
		self.closureVars[e.bindPc] = var
	end
end

function FuncCtx:activeVar(r)
	local v = self:lookup(r)
	-- v16k read1: a `_` variable is never assigned again: a later write declares a new variable, so no read of a local
	-- `_` is ever printed and several `_` declarations cannot hide each other (RD10, FuncCtx:discardLocal)
	if v and not v.dead and not v.capturedVal and v.name ~= "_" then
		return v
	end
	return nil
end

-- v16k fix_scopes D2a: Luau starts the debug locals of `local a, b, c = e1, e2, e3` after the LAST value is stored, so
-- the store of e1 into a's register r is not followed by a's start: only the code computing e2, e3 into registers
-- above r lies in between, and the locals of r and of registers above r start at the same pc. -> that pc, or nil
-- (fuzz_scopes seed 3 O0g2: the source's `local a448, a449, a450 = t[45] + 0, ...` printed as `a282 = t[45] + 0`, a
-- dead local of an earlier block, which tied every block in between into one scope: > 200 locals)
-- (a FuncCtx field in a do ... end block, not chunk-level locals: the main chunk is at Luau's 200-local limit,
-- lead rule 2026-11-03)
do
	local MULTI_STOP = {}
	function FuncCtx.multiLocalStart(p, r, from, anyPosition)
		if not next(MULTI_STOP) then
			for _, n in { "JUMPBACK", "FORNPREP", "FORNLOOP", "FORGLOOP", "FORGPREP", "FORGPREP_INEXT", "FORGPREP_NEXT",
				"RETURN", "CLOSEUPVALS" } do
				MULTI_STOP[OP[n]] = true
			end
		end
		local starts = p.locStartsAt
		if not starts then
			starts = {}
			for _, lv in p.locvars do
				starts[lv.startpc] = starts[lv.startpc] or {}
				table.insert(starts[lv.startpc], lv.reg)
			end
			p.locStartsAt = starts
		end
		local q = from
		while q < p.sizecode do
			local at = starts[q]
			if at then
				local mine, above = false, false
				for _, reg in at do
					if reg == r then
						mine = true
					elseif reg > r or anyPosition then
						above = true
					end
				end
				if mine then
					return if above then q else nil
				end
			end
			local j = p.code[q]
			if not j then
				return nil
			end
			if not j.dead then
				if MULTI_STOP[j.op] then
					return nil
				end
				for _, w in writesOf(j) do
					if w <= r then
						return nil
					end
				end
			end
			q += j.size
		end
		return nil
	end
end

-- v11: with debug info, does a *different* local for register r start right after the write at pc?
-- Then the write initialises that new local; reusing an older variable of the same register would merge two
-- locals (wrong when the new one is captured per loop iteration: regress R008).
function FuncCtx:freshDebugLocal(r, pc, var)
	local p = self.p
	-- the dispatch fallback binds one long-lived variable per register on purpose: never split there
	if self.dispatch or not (p.locvars and pc and var) then
		return false
	end
	local ins = p.code[pc]
	local nextPc = pc + (ins and ins.size or 1)
	-- v16k read1 (backlog RDB1): a constructor's value is complete after its item stores (ins.ctorEnd), a closure's
	-- after its CAPTUREs, and Luau starts the local there -- a `local function` local even AT its closure (so that the
	-- closure can capture it). Nothing writes r in between, so a debug local of r starting there holds this value
	-- (only nextPc was checked: the old variable was reused, `v1 = {i, i * 2, KC}` for `local t = {...}`,
	-- `function v1()` for `local function show()`)
	local startPcs = { nextPc }
	if ins then
		if (ins.op == OP.NEWTABLE or ins.op == OP.DUPTABLE) and ins.ctorEnd and ins.ctorEnd > pc then
			local e = p.code[ins.ctorEnd]
			table.insert(startPcs, ins.ctorEnd + (e and e.size or 1))
		elseif ins.op == OP.NEWCLOSURE or ins.op == OP.DUPCLOSURE then
			local q = nextPc
			while p.code[q] and p.code[q].op == OP.CAPTURE do
				q += p.code[q].size or 1
			end
			if q ~= nextPc then
				table.insert(startPcs, q)
			end
			table.insert(startPcs, pc)
		end
	end
	-- v12: several debug locals can start at the same pc (inlined parameters); fresh only if none of them is the
	-- variable already bound to the register (regress R021)
	local starts, matches = false, false
	-- v16k perf: only the locals starting at nextPc (sorted index, see locvarsOf)
	-- v16k fix_scopes D2a: the locals of `local a, b, c = e1, e2, e3` all start after the LAST value is stored; the
	-- store of e1 is this write when only e2, e3 are computed (into the registers above r) up to that start
	-- (port: D2a's second pass visits the locals starting at that pc through the same sorted index)
	local rec = locvarsOf(p, r, true)
	local lvs = rec.lvs
	local startPc = nextPc
	for pass = 1, 2 do
		-- v16k integ (#31 RDB1 x #29 D2a): pass 1 scans RDB1's start positions (startPcs[1] = nextPc), pass 2
		-- D2a's multi-local start when no local starts at any of them (see the merge REPORT)
		for k = 1, (pass == 1 and #startPcs or 1) do
			local at = pass == 1 and startPcs[k] or startPc
			for n = rec.from(at), #lvs do
				local lv = lvs[n]
				if lv.startpc ~= at then
					break
				end
				local nm = sanitize(lv.name, true)
				if nm then
					starts = true
					if string.sub(var.name, 1, #nm) == nm then
						matches = true
					end
				end
			end
		end
		-- The multi-local scan can only find a start for r at or after nextPc.
		-- Check this after the direct positions: a recursive closure can start at pc.
		if starts or #lvs == 0 or lvs[#lvs].startpc < nextPc then
			break
		end
		startPc = FuncCtx.multiLocalStart(p, r, nextPc)
		if not startPc then
			break
		end
	end
	if not starts or matches then
		return false
	end
	-- v16j: a local declared at this write is visible only in the current block. When the new debug local starts
	-- at a merge point (its initial value is computed with control flow that stayed statements, e.g. the and/or
	-- argument of an O2-inlined call whose operands contain inlined statements), its reads also see definitions
	-- on the other paths -- earlier in the code than this write, which is the last one before the merge. Those
	-- paths assign the variable already bound to the register, and the reads after the merge use it: keep it
	-- (declaring `local ha` inside the else branch left the read after the merge with the other path's variable:
	-- fuzz_r3b B5; regress_names2 RN007, RN008). Later assignments of the new local (pc after this write) do not
	-- prevent the split.
	if ins and not ins.dead and ins.defUses then
		for _, u in ins.defUses[r] or EMPTY_LIST do
			local ui = p.code[u]
			for _, d in (ui and ui.useDefs and ui.useDefs[r]) or EMPTY_LIST do
				if d < pc then
					return false
				end
			end
		end
	end
	return true
end

-- debug-info name for a local in register r that becomes live after pc
function FuncCtx:debugName(r, pc, maxPc)
	pc = pc or -1
	local p = self.p
	if not p.locvars then
		return nil
	end
	-- v16k perf: the first local with startpc > pc in the sorted index (see locvarsOf), if it starts by maxPc
	local rec = locvarsOf(p, r, true)
	local best = rec.lvs[rec.from(pc + 1)]
	if best and maxPc and best.startpc > maxPc then
		best = nil
	end
	return best and sanitize(best.name, true)
end

-- v16j: debug-info name for the local that the value written to r at pc initializes. debugName (the earliest debug
-- local of r that starts after pc) also named a compiler temporary after a local declared much later in the same
-- register, after other writes of r (`local tmp = x or 1` ... `local tmp2 = y`; `local tmp = {}` for a metatable
-- temporary). The local must hold the written value: one of the value's reads lies in the local's range, or nothing
-- writes r between pc and the local's start (straight-line order). inclusive: a local starting at pc counts too.
-- (style_names SN003, SN004, SN011, SN012)
function FuncCtx:initDebugName(r, pc, inclusive)
	local p = self.p
	if not (p.locvars and pc) then
		return self:debugName(r, pc)
	end
	-- v16k perf: the first local with startpc > pc (>= pc if inclusive) in the sorted index (see locvarsOf)
	local rec = locvarsOf(p, r, true)
	local best = rec.lvs[rec.from(inclusive and pc or pc + 1)]
	if not best then
		return nil
	end
	local i = p.code[pc]
	local uses = i and not i.dead and i.defUses and i.defUses[r]
	if uses then
		for _, u in uses do
			if u >= best.startpc and u < best.endpc then
				return sanitize(best.name, true)
			end
		end
	end
	local q = pc + (i and i.size or 1)
	while q < best.startpc do
		local j = p.code[q]
		if j then
			if not j.dead then
				for _, w in writesOf(j) do
					if w == r then
						return nil
					end
				end
			end
			q += j.size
		else
			q += 1
		end
	end
	return sanitize(best.name, true)
end

-- v16k read1: does the write to r at pc initialize a debug local named `_` that nothing reads, captures or assigns
-- while it is live (`local _, n = string.gsub(s, "a", "")`)? sanitize maps `_` to nil, so it was printed `vN` (RD10).
-- Such a local may keep the name `_`: it is never read, and FuncCtx:activeVar never hands a `_` variable out for a
-- later write, so the output never reads a local `_` and several `_` declarations cannot hide each other.
function FuncCtx:discardLocal(r, pc)
	local p = self.p
	if self.dispatch or not (p.locvars and pc) then
		return false
	end
	-- the local initDebugName looks at (the first one of r starting after pc); nothing between the write and the
	-- local's end may read, capture or write r (no other write initializes it, `_` is never read or assigned)
	local rec = locvarsOf(p, r, true)
	local lv = rec.lvs[rec.from(pc + 1)]
	local i = p.code[pc]
	local uses = i and not i.dead and i.defUses and i.defUses[r]
	if not (lv and lv.name == "_" and uses and #uses == 0) then
		return false
	end
	local q = pc + i.size
	while q < lv.endpc do
		local j = p.code[q]
		if j then
			if not j.dead then
				local reads, writes = readsWrites(j)
				if table.find(reads, r) or table.find(writes, r) or (j.capRefs and j.capRefs[r])
					or (j.capVals and j.capVals[r]) then
					return false
				end
			end
			q += j.size
		else
			q += 1
		end
	end
	return true
end
do (function(...) ----------------------------------------------------------------------------------------------------
-- Printer
----------------------------------------------------------------------------------------------------
--[[local REJOIN_CTORS, MENTIONS_REG: hoisted]] -- set once the rejoin pass is defined (driver section)
--[[local encodedHashSize: hoisted]] -- defined in the driver section
local Printer = {}
Printer.__index = Printer
Printer.SPEC_ABORT = {} -- v16k perf_c1 (AY): raised by closure / iife inside a speculative table render

do --[[v16k integ (kH): open H7]] local PREC = { ["or"] = 1, ["and"] = 2, ["<"] = 3, [">"] = 3, ["<="] = 3, [">="] = 3, ["~="] = 3, ["=="] = 3,
	[".."] = 4, ["+"] = 5, ["-"] = 5, ["*"] = 6, ["/"] = 6, ["//"] = 6, ["%"] = 6, ["^"] = 8 }
local RIGHT = { [".."] = true, ["^"] = true }
local FLIP = { ["<"] = ">", ["<="] = ">=" }
local COMPOUND = { ["+"] = true, ["-"] = true, ["*"] = true, ["/"] = true, ["//"] = true, ["%"] = true,
	["^"] = true, [".."] = true }

-- v16k fix_wx: one-result spellings are safe only under the chunk-wide library trust proof (RD15/R6).
local SINGLE_RESULT, LIBRARY_ROOTS = {}, {}
for _, name in { "tostring", "tonumber", "type", "typeof", "rawget", "rawlen", "rawequal", "setmetatable", "getmetatable",
	"math.abs", "math.ceil", "math.floor", "math.max", "math.min", "math.sqrt", "math.clamp", "math.sign", "math.round",
	"math.random", "math.sin", "math.cos", "math.tan", "math.exp", "math.log", "math.pow", "math.noise", "math.fmod",
	"string.format", "string.len", "string.lower", "string.upper", "string.rep", "string.reverse", "string.sub",
	"string.char", "table.concat", "table.create", "table.clone", "table.find", "table.pack", "table.freeze",
	"Instance.new", "Vector3.new", "Vector2.new", "CFrame.new", "Color3.new", "Color3.fromRGB", "UDim2.new",
	"UDim2.fromScale", "UDim2.fromOffset", "UDim.new", "TweenInfo.new", "BrickColor.new", "vector.create",
	"buffer.create", "bit32.band", "bit32.bor", "bit32.bxor", "bit32.lshift", "bit32.rshift" } do
	SINGLE_RESULT[name] = true
	local root = string.match(name, "^([^%.]+)%.")
	if root then
		LIBRARY_ROOTS[root] = true
	end
end

local function singleResultPath(e)
	if e.t ~= "call" or e.method then
		return nil
	end
	local f, path = e.fn
	if f.t == "global" and f.import then
		path = f.name
	elseif f.t == "index" and f.import and f.obj.t == "global" and f.key.t == "k" and f.key.kind == "string" then
		path = f.obj.name .. "." .. f.key.v
	end
	return path and SINGLE_RESULT[path] and path or nil
end

function Printer.new(chunk, options)
	-- v16k read2 BT: GETIMPORT is emitted only with O1+; its presence proves table prediction is available.
	local tableHints = false
	for _, p in chunk.protos do
		for _, ins in p.code do
			if ins.op == OP.GETIMPORT then
				tableHints = true
				break
			end
		end
		if tableHints then
			break
		end
	end
	-- v16k fix_wx: share fix_f's trust ledger; resolve result boundaries after all functions have printed.
	-- v16k fix-f: fixfVars = declarations with a typed initializer (index = marker id), fixfSites = `k + e` / `k * e`
	return setmetatable({ chunk = chunk, options = options, globals = {}, errors = 0,
		fixfLibUnsafe = {}, singleResultSites = {}, fixfVars = {}, fixfSites = {}, tableHints = tableHints }, Printer)
end

-- v16k fix_wx: fix_f's library escape rule, shared by type and arity decisions; dynamic code defeats the proof.
function Printer:fixfLibUse(name)
	if name == "_G" or name == "getfenv" or name == "setfenv" or name == "loadstring" then
		self.fixfLibUnsafe["*"] = true
	elseif name == "getmetatable" then
		self.fixfLibUnsafe.string = true
	elseif LIBRARY_ROOTS[name] then
		self.fixfLibUnsafe[name] = true
	end
end

function Printer:libraryIsTrusted(root)
	-- v16k fix-f CK (option B): no library trust. The program's own code that the decompiler never sees -- a
	-- `require`d module, any function value from another chunk -- can replace any builtin (`math.floor = f`,
	-- `getfenv(2).math = t`); a call kept to one result keeps its parentheses (regress CK01-CK06)
	return false
end

function Printer:fixfLibWrite(target)
	if target.t == "global" then
		self:fixfLibUse(target.name)
		if SINGLE_RESULT[target.name] then
			self.fixfLibUnsafe._G = true
		end
	elseif target.t == "index" and target.obj.t == "global" then
		self:fixfLibUse(target.obj.name)
	end
end

function Printer:singleResultBoundary(e, text)
	if e.t == "call" and e.method and string.sub(text, 1, 1) == "`" then
		-- An interpolated string printed by Printer:interp always yields one string (#230).
		return text
	end
	local path = singleResultPath(e)
	if not path then
		return "(" .. text .. ")"
	end
	local sites = self.singleResultSites
	table.insert(sites, string.match(path, "^([^%.]+)%.") or "_G")
	local id = #sites
	return "\6" .. id .. "\7" .. text .. "\8" .. id .. "\7"
end

-- Jump between marker starts with a plain search. A pattern scan over the whole
-- body would also visit every byte of every string literal twice.
local function resolveBoundary(printer, body, marker, paren)
	local pos = string.find(body, marker, 1, true)
	if not pos then
		return body
	end
	local pattern = marker .. "(%d+)\7"
	local parts, start = {}, 1
	while pos do
		local first, last, id = string.find(body, pattern, pos)
		if not first then
			break
		end
		table.insert(parts, string.sub(body, start, first - 1))
		if not printer:libraryIsTrusted(printer.singleResultSites[tonumber(id)]) then
			table.insert(parts, paren)
		end
		start = last + 1
		pos = string.find(body, marker, start, true)
	end
	table.insert(parts, string.sub(body, start))
	return table.concat(parts)
end

function Printer:resolveSingleResults(body)
	body = resolveBoundary(self, body, "\6", "(")
	return resolveBoundary(self, body, "\8", ")")
end

-- v16k fix-r4a: the printed code's helpers (a stored multi-value result: table.pack / table.unpack; a SETLIST that
-- could not be folded back into its constructor: table.move / select; the state-machine fallback's pairs / ipairs
-- forms: type / typeof / error) are fields of one runtime table, a local of the main chunk that is
-- filled with the builtins when the chunk starts (rtPrelude). The original never looked these up: a lookup later, in
-- the environment of the function that uses them, is observable (setfenv, a traced or partial environment: extra
-- __index calls, `attempt to call a nil value`). decompileOnce reserves the name (rtName) when the analysis created a
-- helper or a function will be printed as a state machine with a pairs / ipairs form; a helper it did not predict
-- reserves it for a second attempt (regress R4A_C1, R4A_D1, R4A_E1)
-- v16k fix-r4a R3: a function that cannot take the runtime table as one more upvalue (it or an enclosing function
-- already has Luau's 200; decompileOnce: rtBlocked) uses the base forms instead, i.e. the builtin looked up as a
-- global when the helper runs (documented fallback; the global names are reserved; regress R4A_R3_*)
function Printer:rtRef(name, fctx)
	-- v16k fix-r4a R1: a builtin is the value captured when the chunk started, else the global of the executing
	-- function at the moment of use (the base's lookup; the names are reserved: no printed local hides them). The
	-- stand-in for a SETLIST with a multret tail is a function created where it is used, so that its fallback
	-- lookups see that function's environment too
	local blocked = fctx and self.rtBlocked and self.rtBlocked[fctx.p]
	if name == "setlist" then
		-- BT r5 (#8): the self-move grows the array part exactly like SETLIST (tmove with t = 1 resizes iff
		-- last > sizearray, the same luaH_resizearray call); table.move into the table alone would not
		local move, select = self:rtRef("move", fctx), self:rtRef("select", fctx)
		return "(function(t, i, ...) local n = " .. select .. "(\"#\", ...); " .. move .. "(t, 1, i + n - 1, 1, t); "
			.. move .. "({...}, 1, n, i, t) end)"
	elseif name == "setlistgrow" then
		local move = self:rtRef("move", fctx)
		return "(function(s, f, e, i, t) " .. move .. "(t, 1, i + e - f, 1, t); " .. move .. "(s, f, e, i, t) end)"
	end
	local lib = Printer.rtLib[name]
	local global = lib and (lib .. "." .. name) or name
	if blocked then
		return global
	end
	if not self.rtName then
		self.chunk.outerSkip.needRt = true
		self.retryOuter = true
		return "__rt." .. name
	end
	self.rtUsed[name] = true
	return "(" .. self.rtName .. "." .. name .. " or " .. global .. ")"
end

-- the runtime table's definition (first statements of the main chunk). v16k fix-r4a R1 (lead's helper contract):
-- the builtins the used helpers need are captured once, when the chunk starts, and guarded: inside pcall (a missing
-- or replaced library, a member that raises, a `type` that is not usable cannot stop the chunk: nothing more is
-- captured), and only a function is taken. A captured builtin is immune to later changes of the global or of the
-- library table (a program that replaces table.pack does not reach the helpers; R4A_D6). One that was not captured is
-- looked up as a global by the executing function when it is needed (Printer:rtRef `(__rt.pack or table.pack)`, the
-- base's lookup: a program that sets it up first still works; R4A_R1_*). Trusted: pcall is absent or the real one
Printer.rtLib = { pack = "table", unpack = "table", move = "table" }
function Printer:rtPrelude()
	local used = self.rtUsed
	if not (self.rtName and used and next(used)) then
		return nil
	end
	local rt = self.rtName
	local gets = {}
	for name in used do
		local l = Printer.rtLib[name]
		table.insert(gets, name .. " = " .. (l and (l .. "." .. name) or name))
	end
	table.sort(gets)
	local lines = { "local " .. rt .. " = {}", "if pcall then", "\tpcall(function()" }
	-- v16k fix-r4a R1 (review round 2): no flag "all captured" any more (`ok`, cleared only by a captured value that is
	-- not a function, stayed true for a member that was nil: no entry of the constructor; RC_ENTRY_repair_*): every
	-- use of a builtin decides by itself
	local one = "\t\tfor name, f in {" .. table.concat(gets, ", ") .. "} do"
	if #one <= 100 then
		table.insert(lines, one)
	else
		table.insert(lines, "\t\tfor name, f in {")
		for n, g in gets do
			table.insert(lines, "\t\t\t" .. g .. (n < #gets and "," or ""))
		end
		table.insert(lines, "\t\t} do")
	end
	table.insert(lines, "\t\t\tif type(f) == \"function\" then")
	table.insert(lines, "\t\t\t\t" .. rt .. "[name] = f")
	table.insert(lines, "\t\t\tend")
	table.insert(lines, "\t\tend")
	table.insert(lines, "\tend)")
	table.insert(lines, "end")
	return table.concat(lines, "\n") .. "\n"
end

-- Only wide windows can exhaust 255 registers alongside at most 200 locals.
-- Use print sequences, not PCs: a copied exit can occur at two different depths.
function Printer:noteWindow(fctx, width)
	if width > 55 and not fctx.dispatch and fctx.blockNode then
		local seq = fctx.seq
		fctx.windows = fctx.windows or {}
		local prior = fctx.windows[seq]
		if not prior or prior.width < width then
			fctx.windows[seq] = { at = seq, change = 0, width = width, root = fctx.localRoot }
		end
	end
end

-- v16k read2: the same declaration/sequence boundaries used by scope wrapping give the
-- actual printed peak. Retry only constructor rewrites whose temporaries are active above 200 (R2).
function Printer:checkCtorLocals(fctx)
	local p = fctx.p
	if not p.ctorTempOwners or (not next(p.ctorTempOwners) and not fctx.splitTable and not fctx.windows) then
		return
	end
	local roots = {}
	for _, v in fctx.printedLocals do
		-- v16k integ (rev_fix_p R19, 5th resolution): fix_p's spilled registers / capture-record slots are table fields, not locals.
		if not v.field then
			local events = roots[v.localRoot]
			if not events then
				events = {}
				roots[v.localRoot] = events
			end
			-- v16k integ (D1 x read2 R2): a hoisted local is active from its wrap's start (placeWraps sets localStart).
			table.insert(events, { at = v.localStart or v.declSeq, change = 1, var = v })
			table.insert(events, { at = v.localEnd or ((fctx.seq or 0) + 0.5), change = -1, var = v })
		end
	end
	-- A zero-change sample sees the locals before the statement declares its
	-- results. Window widths never contribute to the local peak or owner checks.
	local pressure
	if fctx.windows then
		for _, site in fctx.windows do
			if roots[site.root] then
				table.insert(roots[site.root], site)
			end
		end
	end
	local peak = 0
	for _, events in roots do
		table.sort(events, function(a, b)
			return a.at < b.at or (a.at == b.at and a.change < b.change)
		end)
		local active, count = {}, 0
		for _, event in events do
			if event.width then
				if count + event.width > 255 then
					pressure = pressure or {}
					pressure[event.at] = event.width
				end
				continue
			end
			count += event.change
			active[event.var] = event.change == 1 or nil
			peak = math.max(peak, count)
			if count > 200 then
				for v in active do
					local pc = v.r and p.ctorTempOwners[v.r]
					if pc ~= nil then
						local skip = self.chunk.ctorSkip[p.id]
						if not skip then
							skip = {}
							self.chunk.ctorSkip[p.id] = skip
						end
						if not skip[pc] then
							skip[pc] = true
							self.retryCtor = true
						end
					end
				end
			end
		end
	end
	-- Only reconsider table splits if the chosen wraps still exceed the local limit.
	if peak > 200 and fctx.splitTable then
		local skip = self.chunk.ctorSkip
		skip[p.id] = skip[p.id] or {}
		skip[p.id].reuseTables = true
		self.retryCtor = true
	end
	p.printedLocalPeak = math.max(p.printedLocalPeak or 0, peak)
	if fctx.windows then
		local skip = self.chunk.ctorSkip[p.id]
		if skip and skip.tightWrap then
			-- A later chunk-wide retry can change the printed body and raise its peak independently of these cuts.
			if peak > skip.tightWrap.peak then
				skip.tightWrap.peak = peak
			end
		elseif pressure and peak <= 200 then
			skip = skip or {}
			self.chunk.ctorSkip[p.id] = skip
			skip.tightWrap = { peak = peak, sites = pressure }
			self.retryCtor = true
		end
	end
end

-- v16k fix-r4a R3b: the most locals active at one point of a printed function (root = its fctx.localRoot), counted on
-- the declaration / scope-end boundaries checkCtorLocals uses (table fields are not locals)
function Printer:localPeak(fctx, root)
	local events = {}
	for _, v in fctx.printedLocals do
		if not v.field and v.localRoot == root then
			table.insert(events, { at = v.declSeq, change = 1 })
			table.insert(events, { at = v.localEnd or ((fctx.seq or 0) + 0.5), change = -1 })
		end
	end
	table.sort(events, function(a, b)
		return a.at < b.at or (a.at == b.at and a.change < b.change)
	end)
	local count, peak = 0, 0
	for _, event in events do
		count += event.change
		peak = math.max(peak, count)
	end
	return peak
end

-- `str`:format(...) built only from %* placeholders -> interpolated string
function Printer:interp(e, fctx)
	local parts = Printer.fixf.interpParts(e) -- v16k fix-f: the parse moved to interpParts
	if not parts then
		return nil
	end
	local out = {}
	for _, part in parts do
		if part.lit then
			local s = string.sub(fmtString(part.lit), 2, -2)
			s = string.gsub(s, '\\"', '"')
			s = string.gsub(s, "`", "\\`")
			s = string.gsub(s, "{", "\\{")
			table.insert(out, s)
		else
			local s = self:expr(part.arg, fctx, 0)
			if string.sub(s, 1, 1) == "{" then
				s = "(" .. s .. ")"
			end
			table.insert(out, "{" .. s .. "}")
		end
	end
	return "`" .. table.concat(out) .. "`"
end

-- expression usable as a prefix (call target / indexed object)
function Printer:prefix(e, fctx)
	local t = e.t
	local s = self:expr(e, fctx, 0)
	if (t == "reg" or t == "global" or t == "upval" or t == "outerlocal" or t == "index" or t == "call" or t == "helper")
		and string.sub(s, 1, 1) ~= "`" then
		return s
	end
	return "(" .. s .. ")"
end

function Printer:exprList(list, fctx)
	local out = {}
	for n, e in list do
		local s = self:expr(e, fctx, 0)
		-- v16k fix_wx: preserve CALL's one-result boundary even when the imported builtin was replaced.
		if n == #list and (e.t == "call" or e.t == "vararg") and not e.multret then
			s = self:singleResultBoundary(e, s) -- v16k fix_wx: defer trusted-builtin exemptions until chunk end.
		end
		out[n] = s
	end
	return table.concat(out, ", ")
end

-- v16k read2: padding may repeat a real constant key, never evaluate a key twice (Y/AU).
-- Keep this helper on Printer; composed builds have no spare chunk-level locals.
function Printer.scalarCtorKey(k)
	return k and k.t == "k" and (k.kind == "string" or k.kind == "boolean"
		or (k.kind == "number" and k.v == k.v))
end

-- BT r5 (#8): a key-only split prefix with integer keys gets no trailing nil padding (R016: a padded slot could
-- overwrite a keyed store). Leading nils cannot: Luau flushes the pending positional chunk before the first keyed item,
-- so they reserve the input's array part and the keyed stores land in it. Only when the keyed items (with the hash
-- reservation) still encode the input's hash size: with positional items present no [k] counts as indexSize. A literal
-- whose own [1]..[n] keys already make Luau's indexSize equal aux keeps its natural form.
function Printer:leadingArrayPad(e, items, hpad, fctx, eligible)
	local aux = e.ntAux or 0
	if not eligible or aux == 0 or not e.ntB or aux > ((fctx.p and fctx.p.sizecode) or 0) then
		return 0
	end
	local nh, index, records = hpad, 0, 0
	for _, it in items do
		if it.positional then
			return 0
		end
		nh += 1
		local k = it.k
		if k.t == "k" and k.kind == "number" and k.v == index + 1 then
			index += 1
		elseif k.t == "k" and k.kind == "string" then
			records += 1
		end
	end
	if nh == 0 or encodedHashSize(nh) ~= e.ntB or (hpad == 0 and index == aux and index + records == nh) then
		return 0
	end
	if self.chunk then
		self.chunk.buAnchored = true
	end
	return aux
end

-- BT r5 (#8, 2101161): a split prefix with integer keys gets no trailing nil padding (R016: a padded slot could
-- overwrite a keyed store), so its array part can stay smaller than the input's and a later [aux + 1] insert rehashes
-- the input but not the printed table. Nil items placed right after the last positional item give the literal the
-- input's array size (NEWTABLE aux) while its hash size stays the input's B: they flush with that chunk, before every
-- later keyed item (which then lands exactly as in the input), and they write nil over nil without a resize because
-- every keyed item before them is an array slot in [1, np] or one of at most 2^(B-1) distinct hash keys, so no rehash
-- can change the array first.
function Printer:splitArrayPad(e, items, predArr, hpad, fctx, eligible)
	local aux = e.ntAux or 0
	if not eligible or aux == 0 or not e.ntB or aux > ((fctx.p and fctx.p.sizecode) or 0) then
		return 0
	end
	local np, nh, last = 0, hpad, nil
	for n, it in items do
		if it.positional then
			if it.v.multret then
				return 0
			end
			np += 1
			last = n
		else
			nh += 1
		end
	end
	if not last or np + predArr >= aux or encodedHashSize(nh) ~= e.ntB then
		return 0
	end
	local cap = e.ntB == 0 and 0 or 2 ^ (e.ntB - 1)
	local keys, nkeys = {}, 0
	for n = 1, last - 1 do
		local it = items[n]
		local k = not it.positional and it.k
		if k then
			if k.t ~= "k" or k.kind == "nil" then
				return 0
			elseif k.kind == "number" then
				if not (k.v >= 1 and k.v <= np and k.v == math.floor(k.v)) then
					return 0
				end
			elseif not keys[k.v] then
				keys[k.v] = true
				nkeys += 1
				if nkeys > cap then
					return 0
				end
			end
		end
	end
	if self.chunk then
		self.chunk.buAnchored = true
	end
	return aux - np, last
end

-- #254 (2109105): a split prefix with an integer key outside 1..np before a positional item gets neither trailing nor
-- split nils (either could overwrite it), so its array part stayed np and an [np + 1] store hit Luau's boundary rehash
-- inside the constructor, shrinking the input's hash part. Nothing can observe a positional value before the literal
-- completes, and Luau flushes it before the next keyed item, so `[i] = v` at its own position writes the same slots in
-- the same order. The literal is then key-only and leadingArrayPad reserves aux before any item. That is exact only if
-- no earlier keyed item can rehash the reserved table: each is an integer key in 1..aux (an array slot) or one of at
-- most 2^(B-1) distinct non-numeric constant keys. Returns the items and the hash padding recomputed for them.
function Printer:keyedPositionals(e, items, predArr, predHash, hpad, fctx)
	local aux = e.ntAux or 0
	local np, last = 0, nil
	for n, it in items do
		if it.positional then
			if it.v.multret then
				return nil
			end
			np += 1
			last = n
		end
	end
	if not last or np + predArr >= aux or not e.ntB or e.ntB == 0 then
		return nil
	end
	local cap = 2 ^ (e.ntB - 1)
	local keys, nkeys, blocked = {}, 0, false
	for n = 1, last - 1 do
		local k = not items[n].positional and items[n].k
		if not k then
			continue
		elseif k.t ~= "k" or k.kind == "nil" then
			return nil
		elseif k.kind == "number" then
			if not (k.v >= 1 and k.v <= aux and k.v == math.floor(k.v)) then
				return nil
			end
			blocked = blocked or k.v > np
		elseif not keys[k.v] then
			keys[k.v] = true
			nkeys += 1
			if nkeys > cap then
				return nil
			end
		end
	end
	if not blocked then
		return nil
	end
	local out, i = table.create(#items), 0
	for n, it in items do
		if it.positional then
			i += 1
			out[n] = { k = K(i, "number"), v = it.v }
		else
			out[n] = it
		end
	end
	if hpad > 0 then
		hpad = 0
		if encodedHashSize(#out + predHash) < e.ntB then
			hpad = math.max(0, (e.ntB == 1 and 1 or (2 ^ (e.ntB - 2) + 1)) - #out)
		end
	end
	if self:leadingArrayPad(e, out, hpad, fctx, true) == 0 then
		return nil
	end
	return out, hpad
end

function Printer.appendNils(out, count)
	for _ = 1, count do
		table.insert(out, "nil")
	end
end

-- An explicit [1] is hashed at O0. A single positional field reserves the
-- input's array slot at every level. SETLIST can run after the other stores
-- only when none of them could overwrite that slot.
function Printer.singleArrayField(e)
	local index
	for n, it in e.items do
		if it.positional or it.k.t ~= "k" then
			return nil
		elseif it.k.kind ~= "string" then
			if index or it.k.v ~= 1 or it.v.multret then
				return nil
			end
			index = n
		end
	end
	if index and encodedHashSize(#e.items - 1) == e.ntB then
		return index
	end
	return nil
end

-- #272: trailing positional nils write only slots np+1..ntAux, so an integer key outside
-- that range survives them. Without positional items they would also turn off indexSize (R016).
function Printer.arrayPadHitsKey(items, ntAux)
	local np = 0
	for _, it in items do
		if it.positional then
			np += 1
		end
	end
	if np == 0 then
		return true
	end
	for _, it in items do
		local k = not it.positional and it.k
		if k and (k.t ~= "k" or (k.kind == "number" and not (k.v <= np or k.v > ntAux))) then
			return true -- a dynamic key may land in the padded range; a NaN key compares false both ways
		end
	end
	return false
end

-- #272: TableShape sizes an empty printed literal from its later stores. Credit that
-- prediction only when the printed stores were fully modeled and reproduce both input
-- sizes; otherwise the literal is padded, which makes it nonempty, and Luau then predicts
-- neither part. This also refuses an over-prediction (an inlined or loop store, a store
-- after reassignment of the same local).
-- Luau counts only identifier fields (predLocalHash, not `t["!"]`) and numeric keys in
-- visit order, including a short `for i = 1, K` loop index (predShapeArr).
-- #254: TableShape predicts only a single-name `local x = {}` / `local x = setmetatable({}, mt)` (Printer:declTable);
-- a reassignment `x = {}`, a multiple local or a nested literal gets no prediction. Only an array credit requires the
-- declaration: a hash-only reassignment keeps its legacy unpadded form, since `_ = nil` fields would take hash nodes.
function Printer.exactEmptyPrediction(e)
	local predHash, predArr = e.predLocalHash or 0, e.predShapeArr or 0
	if (e.localDecl or (e.ntAux or 0) == 0) and not e.predUnmodeled and predArr == (e.ntAux or 0) and encodedHashSize(predHash) == (e.ntB or 0) then
		return predHash, predArr
	end
	return 0, 0
end

-- #254: mark a copy of the table a single-name local declaration initializes (`v` or setmetatable's first argument)
-- for exactEmptyPrediction; the shared lifted node stays unmarked.
function Printer.declTable(v)
	if v.t == "table" and #v.items == 0 then
		v = table.clone(v)
		v.localDecl = true
	elseif v.t == "call" and v.fn and v.fn.t == "global" and v.fn.name == "setmetatable" and #v.args == 2
		and v.args[1].t == "table" and #v.args[1].items == 0 then
		v = table.clone(v)
		v.args = table.clone(v.args)
		v.args[1] = table.clone(v.args[1])
		v.args[1].localDecl = true
	end
	return v
end

-- #272: the printed stores' array prediction is fully modeled by the visit-order count
-- (no predicting `for i = 1, K` loop index adds or suppresses slots).
function Printer.shapeArrayExact(v)
	return (v.predShapeArr or 0) == (v.predLocalArr or 0)
end

-- #272: how the later write of register r at flat index m relates to the table r got at
-- statement st (flat index n), following otherWeb in Printer:assign. "same": the printed local is
-- reassigned (one web, or a write the printer keeps on that local: dispatch, an open by-reference
-- capture, a deeper block, a live debug local, or a value that reads r), and TableShape keeps
-- counting its stores. "next": another local (a sequential web in st's block, or after it ended).
-- "nested": a nested local shadows st's until the end of the write's block. nil when unknown. scope[k] = { depth, last flat index of k's statement list }.
function Printer.reassignKind(p, fctx, flat, scope, n, m, r)
	local st, x = flat[n], flat[m]
	local old = p.webOf and st.pc and p.webOf(st.pc, r)
	local new = old and x.pc and p.webOf(x.pc, r)
	if not new then
		return nil
	elseif new == old then
		return "same"
	elseif not (p.websSequential and p.websSequential(old, new)) then
		return nil
	elseif m > scope[n][2] then
		return "next" -- st's block has ended
	elseif scope[m][1] ~= scope[n][1] then
		-- A deeper block: otherWeb (D2b) declares a nested local, shadowing st's only until that block
		-- ends, when the new web stays inside the block's pc range, as do r's other definitions there,
		-- and none of its keep-the-local guards applies. Never "same" across block depths.
		local rng = scope[m][3]
		local lo, hi
		if rng and p.webSpan then
			lo, hi = p.webSpan(new)
		end
		if not fctx.dispatch and lo and hi and lo >= rng[1] and hi < rng[2] and fctx:defsWithin(r, rng[1], rng[2])
			and not (p.refCaptured and p.refCaptured[r]) and not liveLocvar(p, r, x.pc)
			and not (x.t == "assign" and x.values and MENTIONS_REG(x.values, r)) then
			return "nested"
		end
		return nil
	elseif fctx.dispatch or (p.refCaptured and p.refCaptured[r] and (not p.capOpenAt or p.capOpenAt(r, x.pc)))
		or liveLocvar(p, r, x.pc) or (x.t == "assign" and x.values and MENTIONS_REG(x.values, r)) then
		return "same"
	end
	return "next"
end

-- #272: `t.k op= v` / `t[k] op= v`, printed as a compound assignment (as in Printer:assign),
-- which TableShape never counts.
function Printer.compoundStore(x, tg)
	local v = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.values[1]
	return v and v.t == "bin" and COMPOUND[v.op] and eqExpr(v.l, tg) or false
end

-- #272: an empty sized literal's identifier stores name more distinct keys than the input's hash
-- size (B) holds: the input had some of them bracketed (`t["q"]`), which TableShape never counts.
-- Bracket the stores of the excess keys, latest first, skipping a key that names a function
-- (`function t.k()` keeps its debug name). Applied only when enough keys can be bracketed to
-- reach B exactly. Returns the identifier key count TableShape then predicts.
function Printer.shapeHashBrackets(chunk, keyOrder, keyStores, named, ntB)
	local fits = ntB == 0 and 0 or 2 ^ (ntB - 1)
	if encodedHashSize(fits) ~= ntB then
		return named
	end
	local picked = {}
	for n = #keyOrder, 1, -1 do
		if named - #picked <= fits then
			break
		end
		local key, closure = keyOrder[n], false
		for _, st in keyStores[key] do
			local v = st.x.values and st.x.values[1]
			closure = closure or (v and v.t == "closure")
		end
		if not closure then
			table.insert(picked, key)
		end
	end
	if named - #picked > fits or encodedHashSize(named - #picked) ~= ntB then
		return named
	end
	for _, key in picked do
		for _, st in keyStores[key] do
			st.tg.shapeBracket = true
		end
	end
	return named - #picked
end

-- #272: TableShape predicts `t[i]` in `for i = 1, K do` as K array slots when nothing predicted
-- the array yet. It reads the AST: start and limit must be numeric literals (1 and 1..16) and the
-- step must be omitted. Any other operand prints as an expression or an explicit step, which Luau
-- never predicts. Returns K, or nil.
function Printer.shapeLoopBound(s)
	local a, b, c = s.start, s.limit, s.step
	if a and b and c and c.t == "k" and c.kind == "number" and c.v == 1
		and a.t == "k" and a.kind == "number" and a.v == 1
		and b.t == "k" and b.kind == "number" and b.v >= 1 and b.v <= 16 then
		return math.floor(b.v)
	end
	return nil
end

-- #272: map each statement to the numeric loops around it (innermost last). Statements
-- outside every loop have no entry.
function Printer.shapeLoopsOf(stmts)
	local loopsOf = {}
	local function walk(list, loops)
		for _, st in list do
			local inner = loops
			if loops then
				loopsOf[st] = loops
			end
			if st.t == "fornum" then
				inner = loops and table.clone(loops) or {}
				table.insert(inner, { reg = st.reg, bound = Printer.shapeLoopBound(st) })
			end
			for _, k in { "thenB", "elseB", "body" } do
				if type(st[k]) == "table" then
					walk(st[k], inner)
				end
			end
		end
	end
	walk(stmts, nil)
	return loopsOf
end

-- #272: TableShape's visit-order array prediction after one more store `t[key]` (target tg),
-- given the printed loops around it. Luau predicts from the loop variable itself only
-- (AstExprLocal), never from a copy. For an empty sized literal (events ~= nil) each store that
-- can predict is recorded, so Printer.shapeArrayParens can suppress the wrong ones.
function Printer.shapeArrayStore(key, loops, arr, tg, events)
	if key.t == "k" then
		if key.kind == "number" and key.v == key.v then
			if events then
				table.insert(events, { k = key.v, tg = tg })
			end
			if key.v == arr + 1 then
				arr += 1
			end
		end
		return arr
	end
	for i = #loops, 1, -1 do
		local loop = loops[i]
		if key.t == "reg" and loop.reg == key.r then
			if loop.bound then
				if events then
					table.insert(events, { bound = loop.bound, tg = tg })
				end
				if arr == 0 then
					arr = loop.bound
				end
			end
			return arr
		end
	end
	return arr
end

-- #272: when Luau's prediction from the printed stores misses the input's array size (aux), print
-- `t[(k)]` for the stores that predict wrongly: a parenthesized index is no constant number or loop
-- variable for TableShape, and only that one store changes. TableShape credits the first loop store
-- (only while nothing is predicted) and each constant k == arr + 1. Each predicting store is tried
-- as the first one kept: every store before it that would predict is suppressed, and so is every
-- later store that would push the count past aux. The first choice whose kept stores reproduce aux
-- exactly is applied; otherwise nothing changes and the literal is padded as before.
-- Returns the array size Luau then predicts.
function Printer.shapeArrayParens(events, natural, aux)
	if natural == aux then
		return natural
	end
	local function replay(first)
		local arr, marks = 0, {}
		for n, ev in events do
			local keep
			if n < first then
				keep = ev.k and ev.k ~= arr + 1 -- a constant that predicts nothing now stays
			elseif ev.k then
				keep = ev.k <= aux
				if keep and ev.k == arr + 1 then
					arr += 1
				end
			else
				keep = arr > 0 or ev.bound <= aux
				if keep and arr == 0 then
					arr = ev.bound
				end
			end
			if not keep then
				if not ev.tg then
					return nil
				end
				table.insert(marks, ev.tg)
			end
		end
		return arr == aux and #marks > 0 and marks or nil
	end
	-- A kept first store starts the count from zero: k == 1, or a loop bound within aux (with aux 0,
	-- every predicting store is suppressed). The earliest event giving a start value dominates later
	-- ones with the same start, so at most 17 replays run (linear in the stores).
	local seen = {}
	for first = 1, #events + 1 do
		local ev, start = events[first], nil
		if ev then
			start = (ev.k == 1 and 1) or (not ev.k and ev.bound <= aux and ev.bound) or nil
		elseif aux == 0 then
			start = 0
		end
		if not start or seen[start] then
			continue
		end
		seen[start] = true
		local marks = replay(first)
		if marks then
			for _, tg in marks do
				tg.shapeParen = true
			end
			return aux
		end
	end
	return natural
end

-- v16k read2: a split prefix may reserve its first following store's key only before any
-- observable use. Stay within the straight-line block and exclude shared by-reference locals (R5).
function Printer:seedConstructors(stmts, p)
	for n, st in stmts do
		local v = st.t == "assign" and #st.targets == 1 and st.targets[1].t == "reg"
			and #st.values == 1 and st.values[1]
		-- v16k read2: a call can expose the table or install __newindex before the store (R11).
		local tv = v and v.t == "table" and v
		if not (tv and tv.ntB and tv.ntB > 0) then
			continue
		end
		tv.seedKey, tv.seedOp = nil, nil
		local hasKey = false
		for _, it in tv.items do
			hasKey = hasKey or (not it.positional and Printer.scalarCtorKey(it.k))
		end
		local r = st.targets[1].r
		if hasKey or refCapAll(p)[r] then
			continue
		end
		for m = n + 1, #stmts do
			local x = stmts[m]
			if x.t ~= "assign" and x.t ~= "callstmt" and x.t ~= "close" then
				break
			end
			if MENTIONS_REG(x, r) then
				local tg = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.targets[1]
				if tg and tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == r
					and Printer.scalarCtorKey(tg.key) and not MENTIONS_REG(x.values, r) then
					tv.seedKey = K(tg.key.v, tg.key.kind)
					-- v16k read2 BT: optimized source stores distinguish a prediction hint from an O0 literal.
					tv.seedOp = p.code[x.pc] and p.code[x.pc].op
				end
				break
			end
		end
	end
end

-- Keep simple record chains together. Each matching template emits exactly
-- one named field, with no padding, result markers or constructor retries.
local function recordChain(self, e, fctx)
	local names = {}
	while e.t == "table" do
		local keys, item = e.templateKeys, e.items[1]
		if e.ntB or not keys or #keys ~= 1 or #e.items ~= 1 or item.positional
			or item.k.t ~= "k" or item.k.kind ~= "string" or keys[1].v ~= item.k.v or not isIdent(item.k.v) then
			return nil
		end
		table.insert(names, item.k.v)
		e = item.v
	end
	if e.t ~= "vararg" and not (e.t == "reg" and not e.cqConst and fctx:lookup(e.r)) then
		return nil
	end
	local value = self:expr(e, fctx, 0)
	local parts, width = {}, 0
	for n, name in names do
		table.insert(parts, "{")
		width += 1
		local tail = if n == #names then #value + #names else 1
		if n > 1 and width + #name + 3 + tail > 100 then
			table.insert(parts, "\n" .. string.rep("\t", fctx.indent + 1))
			width = 0
		end
		table.insert(parts, name .. " = ")
		width += #name + 3
	end
	table.insert(parts, value)
	table.insert(parts, string.rep("}", #names))
	return table.concat(parts)
end

-- Subtract invisible deferred markers when checking a table constructor's single-line width (DI #36).
function Printer.tableVisibleLength(flat, hasRuntimeCalls)
	local visibleLength = #flat
	if string.find(flat, "\6", 1, true) or string.find(flat, "\8", 1, true) then
		for marker in string.gmatch(flat, "[\6\8]%d+\7") do
			visibleLength -= #marker - 1
		end
	end
	if hasRuntimeCalls and string.find(flat, "\14", 1, true) then
		for marker in string.gmatch(flat, "\14%d+\15") do
			visibleLength -= #marker - 1
		end
	end
	if string.find(flat, "\3", 1, true) or string.find(flat, "\5", 1, true) then
		for marker in string.gmatch(flat, "[\3\5]%d+\4") do
			visibleLength -= #marker
		end
	end
	return visibleLength
end

-- Format a number literal, parenthesizing only when operator precedence requires it.
-- `-10` parses as unary minus (precedence 7), tighter than `*`, `/`, `//`, `%` (6).
-- `0/0`, `1/0`, `-1/0`, and `-(0/0)` need parens at ctxPrec >= 7.
-- Plain negative literals only need parens at ctxPrec >= 8 (operands of `^`),
-- while unary `-` wraps leading `-` directly in the `un` branch (RD13).
function Printer.formatNumberOperand(s, ctxPrec)
	local isDiv = s == "0/0" or s == "1/0" or s == "-1/0" or s == "-(0/0)"
	if isDiv then
		if ctxPrec >= 7 then
			return "(" .. s .. ")"
		end
	elseif string.sub(s, 1, 1) == "-" and ctxPrec >= 8 then
		return "(" .. s .. ")"
	end
	return s
end

function Printer:outerLocalText(e, fctx)
	-- v16j: resolve the definition visible at this nested function's creation, not lookup(register).
	-- Dispatch variables are long-lived; structured variables must still be in scope (regress RDI05-RDI11).
	local c = fctx.parent
	while c and c.p.id ~= e.owner do
		c = c.parent
	end
	local v = c and c.closureVars[e.defpc]
	-- v16k read1: the printed name must also reach v from here: no function between this one and the owner may
	-- declare it (a `:` method's receiver is declared as `self` without FuncCtx:uniqueName; review R1). Else the
	-- call stays inlined, like a definition out of scope
	local hidden = false
	if v then
		local x = fctx
		while x and x ~= c do
			if (x.counts[v.name] or 0) > 0 then
				hidden = true
				break
			end
			x = x.parent
		end
	end
	-- v16k read1 (DK2): nor may the owner itself have declared the name again after v (Printer:assign keeps a named
	-- function's debug name for a new local of the same register: FuncCtx:canShadow with reg)
	local at = v and not hidden and table.find(c.scopes, v.scope)
	if at and (c.counts[v.name] or 0) > 1 then
		local after = false
		for n = at, #c.scopes do
			for _, w in c.scopes[n].list or EMPTY_LIST do
				if w == v then
					after = true
				elseif w.name == v.name and (after or n > at) then
					hidden = true
				end
			end
		end
	end
	if at and not hidden then
		v.lastUse = c.seq
		fctx:noteRef(v.name) -- v16k fix_scopes D1
		return v.name
	end
	local skip = self.chunk.outerSkip
	skip[e.caller] = skip[e.caller] or {}
	skip[e.caller][e.callpc] = true
	self.retryOuter = true -- this output is discarded; the retry leaves this call site's body inlined
	return "__outer" .. e.r
end

function Printer:constructorItems(e)
	-- v16k read2: live placeholders reserve the unfilled DUPTABLE keys without evaluating
	-- later values early. Preserve its hash layout across unavoidable splits (N/RD5).
	local items = e.items
	if e.templateKeys then
		-- v16k read2: reserve every missing occurrence in template order, including duplicates (R1).
		local filled = {}
		for _, it in items do
			if it.k and it.k.t == "k" then
				filled[it.k.v] = (filled[it.k.v] or 0) + 1
			end
		end
		for _, key in e.templateKeys do
			if (filled[key.v] or 0) > 0 then
				filled[key.v] -= 1
			else
				if items == e.items then
					items = table.clone(items)
				end
				-- v16k read2: VM templates keep unfilled keys non-nil; nil lets GC retire the key (R4).
				table.insert(items, { k = key, v = K(false, "boolean") })
			end
		end
	end
	-- v16k read2 BT: explicit list entries retain sequential numeric allocation at O0 too.
	-- Convert only the complete known array prefix, preserving each value's evaluation position.
	-- v16k read2 R29: numeric input-pinning forms stand down together for a target-following chunk.
	if e.ntAux and e.ntAux > 0 and not self.chunk.btTargetOnly then
		local nextIndex, complete = 1, true
		for _, it in items do
			if it.positional then
				complete = false
				break
			elseif it.k and it.k.t == "k" and it.k.kind == "number" then
				if it.k.v ~= nextIndex then
					complete = false
					break
				end
				nextIndex += 1
			end
		end
		if complete and nextIndex - 1 == e.ntAux then
			self.chunk.btPinned, self.chunk.buAnchored = true, true
			items = table.clone(items)
			for n, it in items do
				if it.k and it.k.t == "k" and it.k.kind == "number" then
					items[n] = { v = it.v, positional = true, fixedResult = true }
				end
			end
		end
	end
	return items
end

function Printer:constructorLayout(e, fctx, items)
	-- v11: a NEWTABLE whose positional entries were split off (cut by a basic block, dispatch fallback, ...)
	-- keeps its original array-part size via trailing nil entries; the split-off stores write absolute
	-- indices afterwards, so contents are unchanged but #t with holes matches (regress R010 forced)
	local pad = 0
	-- v12: integer constant keys interact with the compiler's array prediction (O-level dependent) and a padded
	-- positional nil could overwrite them: no padding then (regress R016), unless every key lies outside the
	-- padded slots (#272, Printer.arrayPadHitsKey)
	local intKeys, dynKeys, seedAt, recordAt, recordsOnly = false, false, nil, nil, #items > 0
	local indexCount, predictsArray, indexedStore = 0, #items > 0, false
	for n, it in items do
		if not it.positional and not seedAt and Printer.scalarCtorKey(it.k) then
			seedAt = n
		end
		if it.positional or it.k.t ~= "k" or it.k.kind ~= "string" then
			recordsOnly = false
		elseif not recordAt then
			recordAt = n
		end
		if not it.positional and it.k and it.k.t == "k" and it.k.kind == "number" then
			intKeys = true
		elseif not it.positional and it.k and it.k.t ~= "k" then
			dynKeys = true
		end
		-- v16k read2 BT: indexSize needs only records and the exact numeric sequence 1..n (R22).
		if not it.positional and it.k.t == "k" and it.k.kind == "number" and it.k.v == indexCount + 1 then
			indexCount += 1
			indexedStore = indexedStore or it.storeOp == OP.SETTABLEN
		elseif it.positional or not (it.k.t == "k" and it.k.kind == "string" and isIdent(it.k.v)) then
			predictsArray = false
		end
	end
	-- v16k read2: NEWTABLE inserts keys sequentially, unlike a prepopulated DUPTABLE (Y).
	-- v16k read2 BT: later unrepresented stores make this a split prefix, even at O0 (R24).
	local laterStore = false
	local origin = e.ntProto and self.chunk.protos[e.ntProto]
	local allocation = origin and e.ntPc and origin.code[e.ntPc]
	if predictsArray and indexCount > 0 and allocation then
		local represented = {}
		for _, it in e.items do
			if it.storePc then
				represented[it.storePc] = true
			end
		end
		-- v16k read2 BT: marked constructor stores omit the table from defUses; inspect the original stores (R24).
		local pc = e.ntPc + (allocation.size or 1)
		local ins = origin.code[pc]
		while ins do
			if ((ins.op == OP.SETTABLE or ins.op == OP.SETTABLEKS or ins.op == OP.SETTABLEN) and ins.b == e.ntReg)
				or (ins.op == OP.SETLIST and ins.a == e.ntReg) then
				if not represented[pc] then
					laterStore = true
					break
				end
			elseif table.find(ins.writes or EMPTY_LIST, e.ntReg) then
				break
			end
			pc += ins.size or 1
			ins = origin.code[pc]
		end
	end
	-- v16k read2 BT: only complete O0 literals keep the compiler's natural indexSize quirk (R22/R24).
	-- v16k read2 R29: BU's input-selected retry must keep its pin even if an overwrite now folds into the prefix.
	local keepNewTable = e.ntB and e.ntB > 0 and e.ntAux == 0
		and (recordsOnly or (not self.chunk.btTargetOnly and predictsArray
			and indexCount > 0 and (indexedStore or laterStore or self.chunk.buOff)))
	local arrayField = intKeys and e.ntAux == 1 and e.ntB > 0 and Printer.singleArrayField(e)
	local seedKey = seedAt and items[seedAt].k or e.seedKey
	-- v16k read2: without a real prefix store or a proven unobserved first-store seed,
	-- retain the predecessor's empty-literal layout. Reads, captures, branches and
	-- calls (including dynamic/reassigned callees) cannot use the no-padding path (R12-R15).
	local legacyPad = #e.items == 0 and not seedKey
	-- #254 (2107969): a positional-only split prefix without a seed key must still reserve the input's hash size;
	-- with B 0 a later named store rehashed the array part away, and SETLIST growth then kept that order. Leading
	-- `[1] = nil` fields count toward NEWTABLE's hash size but write array slot 1 (aux >= 1), so unlike `_ = nil`
	-- they occupy no hash node; the positional items then overwrite slot 1.
	local positionalPad = not seedKey and #items > 0
	for _, it in items do
		if not it.positional or it.v.multret then
			positionalPad = false
			break
		end
	end
	-- v16k read2: Luau predicts later stores only for an empty printed initializer (AU).
	-- Keep the metadata for assign's empty-literal replay, but not a nonempty literal.
	-- v16k read2 BT: only a proven empty local declaration may credit prediction for a seed (R19).
	-- Keep the observable/unproved legacy path unchanged; reassignment repair is separate CC work.
	-- #272: an empty literal keeps its credit only when it reproduces the input sizes exactly
	-- (exactEmptyPrediction for the legacy literal; the btTargetOnly retry applies the same parity).
	local predHash, predArr = 0, 0
	if legacyPad then
		predHash, predArr = Printer.exactEmptyPrediction(e)
	elseif e.localPrediction then
		predHash, predArr = e.predLocalHash or 0, e.predLocalArr or 0
	end
	-- v16k read2 R29: a target-selected actual local can use prediction instead of a new explicit seed reservation.
	if self.chunk.btTargetOnly and e.btNaturalInit and not legacyPad then
		predHash, predArr = e.btPredHash or 0, e.btPredArr or 0
		-- #272: a seeded empty local keeps that credit only when its stores are modeled and Luau's
		-- prediction then reproduces both input sizes (an unrolled loop may still differ).
		if not (Printer.shapeArrayExact(e) and (e.predShapeArr or 0) == (e.ntAux or 0)
			and encodedHashSize(predHash) == (e.ntB or 0) and not e.predUnmodeled) then
			predHash, predArr = 0, 0
		end
	end
	-- #254: a dynamic key may land in the padded slots too.
	if e.ntAux and e.ntAux > 0 and not ((intKeys or dynKeys) and Printer.arrayPadHitsKey(items, e.ntAux)) then
		local np, multret = 0, false
		for _, it in items do
			if it.positional then
				np += 1
				if it.v.multret then
					multret = true
				end
			end
		end
		if not multret and np + predArr < e.ntAux then
			pad = e.ntAux - np
		end
	end
	-- v16k read2: array padding makes the emitted literal nonempty too; Luau then predicts neither part (AU, #272).
	if pad > 0 then
		predHash, predArr = 0, 0
	end
	local hpad = 0
	-- v16k read2: intKeys restricts positional nils, not hash padding with a repeated key (R8).
	if e.ntB and e.ntB > 0 and (seedKey or legacyPad or positionalPad) then
		local nh = 0
		for _, it in items do
			if not it.positional then
				nh += 1
			end
		end
		-- the printed code's own later `t.k = v` stores re-create the original size (v16)
		if encodedHashSize(nh + predHash) < e.ntB then
			local target = e.ntB == 1 and 1 or (2 ^ (e.ntB - 2) + 1)
			hpad = math.max(0, target - nh)
		end
	end
	-- v12o: padding is normally needed only for items split off into later stores, at most one per
	-- instruction; a larger request comes from corrupt NEWTABLE operands and must not blow up memory
	-- (robust regression RB001: aux = 2^30 -> a billion nils)
	do
		-- #272: an empty literal (seeded or not) drops both paddings when either exceeds the cap; one
		-- side alone would only turn off the prediction that sizes the other.
		local limit = (fctx.p and fctx.p.sizecode) or 0
		if #e.items == 0 and (pad > limit or hpad > limit) then
			pad, hpad = 0, 0 -- #272: one-sided padding of an empty literal (seeded or not) only turns off its prediction
		end
		if pad > limit then
			pad = 0
		end
		if hpad > limit then
			hpad = 0
		end
	end
	-- v16k fix_62127 (BU2): padding reproduces the input's sizes at every O level (input-anchored)
	if (pad > 0 or hpad > 0) and self.chunk then
		self.chunk.buAnchored = true
	end
	-- v16k read2 BT: an existing bracketed reservation already disables indexSize.
	if hpad > 0 and not recordsOnly then
		keepNewTable = false
	end
	-- v16k read2 R29: a numeric guard is another input anchor; an empty declared table follows target sizing.
	if keepNewTable and not recordsOnly and recordAt then
		self.chunk.btPinned, self.chunk.buAnchored = true, true
	end
	-- v16k read2 R29: the empty seeded prefix's array/hash reservation is an input pin too.
	if #e.items == 0 and not legacyPad and (pad > 0 or hpad > 0) then
		self.chunk.btPinned, self.chunk.buAnchored = true, true
	end
	-- v16k read2 R29: observed legacy nil padding can rehash to a target trace; it is not a reliable input layout.
	if legacyPad and (pad > 0 or hpad > 0) then
		self.chunk.btTargetFollowing = true
	end
	if #items == 0 and pad == 0 and hpad == 0 then
		if e.btNaturalInit then
			self.chunk.btTargetFollowing = true
		end
		return nil
	end
	-- DK: a bracketed field forces sequential NEWTABLE insertion, but also removes a
	-- function's debug name. Padding or more than 32 fields already rule out DUPTABLE.
	local bracket
	if keepNewTable and recordAt and hpad == 0 and (not recordsOnly or #items <= 32) then
		for n, it in items do
			-- Numeric fields are already bracketed and cannot disable indexSize.
			if it.k.kind == "string" and (it.v.t ~= "closure" or self.chunk.protos[it.v.proto].debugname ~= it.k.v) then
				bracket = n
				break
			end
		end
		if not bracket then
			-- Every field needs its name. Retry with the first closure bound to a local.
			local pc = items[recordAt].v.ctorStore
			if pc then
				local skip = self.chunk.ctorSkip
				skip[fctx.p.id] = skip[fctx.p.id] or {}
				if not skip[fctx.p.id][pc] then
					skip[fctx.p.id][pc] = true
					self.retryCtor = true
				end
			end
		end
	end
	if intKeys and pad == 0 and not arrayField then
		local keyed, keyedHpad = self:keyedPositionals(e, items, predArr, predHash, hpad, fctx)
		if keyed then
			items, hpad = keyed, keyedHpad
		end
	end
	local out = table.create(positionalPad and hpad or 0, "[1] = nil")
	-- #254: a dynamic key also suppresses trailing nils; leading and split nils are written before it.
	local keyedPad = (intKeys or dynKeys) and pad == 0 and not arrayField
	Printer.appendNils(out, self:leadingArrayPad(e, items, hpad, fctx, keyedPad))
	local splitPad, splitPadAt = self:splitArrayPad(e, items, predArr, hpad, fctx, keyedPad)
	return items, out, splitPad, splitPadAt, hpad, seedKey, seedAt, arrayField, bracket, pad, legacyPad, positionalPad
end

function Printer:expr(e, fctx, ctxPrec, foldChain)
	ctxPrec = ctxPrec or 0
	local t = e.t
	if t == "k" then
		local kind = e.kind
		if kind == "nil" then
			return "nil"
		elseif kind == "boolean" then
			return tostring(e.v)
		elseif kind == "number" then
			local s = fmtNumber(e.v)
			-- v16k integ: this lineage prints +-inf as 1/0 / -1/0 (fix-r4a): D1's `math` record is only conservative.
			if e.v == math.huge or e.v == -math.huge then
				fctx:noteRef("math") -- v16k fix_scopes D1: printed as math.huge
			end
			-- v16k fix-r4a: 0/0, 1/0 and -1/0 are `/` expressions: parenthesized exactly where `a / b` would be
			-- (ctxPrec > PREC["/"]: unary operand, right operand of * / // %, operands of ^); plain negative
			-- number literals (unary `-`, prec 7) only need parens at ctxPrec >= 8 (left operand of `^`, RD13).
			return Printer.formatNumberOperand(s, ctxPrec)
		elseif kind == "string" then
			return fmtString(e.v)
		elseif kind == "vector" then
			local v = e.v
			-- v16k fix_scopes D1: the constructor path's root (`vector` of vector.create) is a reference
			local ctor = self.options.vectorCtor or "Vector3.new"
			if string.match(ctor, "^[%a_][%w_]*[%w_%.:]*$") then
				fctx:noteRef(string.match(ctor, "^[%a_][%w_]*"))
			else
				fctx:noteUnknown()
			end
			for k = 1, 3 do
				if v[k] == math.huge or v[k] == -math.huge then
					fctx:noteRef("math")
				end
			end
			return ("%s(%s, %s, %s)"):format(ctor, fmtNumber(v[1]), fmtNumber(v[2]), fmtNumber(v[3]))
		elseif kind == "integer" then
			-- 64-bit integer constant: printed as a number, flagged because the source type may differ
			self.errors += 1
			local s = string.format("%.0f", e.v) .. " --[[int64" .. (e.exact and "" or ", rounded") .. "]]"
			if string.sub(s, 1, 1) == "-" and ctxPrec >= 7 then
				return "(" .. s .. ")"
			end
			return s
		end
		return "nil"
	elseif t == "reg" then
		local v = fctx:lookup(e.r)
		-- v16k fix_k (CQ): a constant `^` base of O0 code (Lifter:lift1): a dispatch variable is no compile-time
		-- constant, its constant expression is
		if e.cqConst and fctx.dispatch then
			if v then
				v.lastUse = fctx.seq
			end
			return self:expr(e.cqConst, fctx, ctxPrec)
		end
		if v then
			v.lastUse = fctx.seq -- v13b: name printed (scope wrapping)
			fctx:noteRef(v.name) -- v16k fix_scopes D1
			return v.name
		end
		self.errors += 1
		fctx:noteRef("__R" .. e.r)
		return "__R" .. e.r
	elseif t == "global" then
		-- v16k fix_wx: a library member read is not an escaping library value (shared fix_f rule).
		if self.fixfMemberOf ~= e or e.name == "_G" then
			self:fixfLibUse(e.name)
		end
		self.fixfMemberOf = nil
		if isIdent(e.name) then
			fctx:noteRef(e.name) -- v16k fix_scopes D1
			return e.name
		end
		fctx:noteRef("_G")
		return "_G[" .. fmtString(e.name) .. "]"
	elseif t == "upval" then
		local name = fctx.upNames[e.i] or ("__up" .. e.i)
		fctx:noteRef(name) -- v16k fix_scopes D1
		return name
	elseif t == "outerlocal" then
		return self:outerLocalText(e, fctx)
	elseif t == "index" then
		local key = e.key
		if key.t == "k" and key.kind == "string" then
			self.fixfMemberOf = e.obj -- v16k fix_wx: preserve trust for a plain member read.
		end
		local obj = self:prefix(e.obj, fctx)
		if key.t == "k" and key.kind == "string" and isIdent(key.v) and not e.shapeBracket then
			return obj .. "." .. key.v
		end
		if e.shapeParen then -- #272: not a loop variable for TableShape (shapeArrayParens)
			return obj .. "[(" .. self:expr(key, fctx, 0) .. ")]"
		end
		return obj .. "[" .. self:expr(key, fctx, 0) .. "]"
	elseif t == "call" then
		if #e.args >= 54 then
			self:noteWindow(fctx, #e.args + (e.method and 2 or 1))
		end
		if e.method then
			local s = self:interp(e, fctx)
			if s then
				return s
			end
			local obj = self:prefix(e.obj, fctx)
			-- v16j names: parameter names for a callback of a well-known event (`x.ChildAdded:Connect(function(child)`)
			local cb = e.args[1]
			if cb and cb.t == "closure" and (e.method == "Connect" or e.method == "Once" or e.method == "ConnectParallel")
				and e.obj.t == "index" and e.obj.key.t == "k" and e.obj.key.kind == "string" then
				cb.paramHints = EVENT_PARAMS[e.obj.key.v]
			end
			if isIdent(e.method) then
				return obj .. ":" .. e.method .. "(" .. self:exprList(e.args, fctx) .. ")"
			end
			self.errors += 1
			return obj .. "[" .. fmtString(e.method) .. "](--[[self]] " .. self:exprList(e.args, fctx) .. ")"
		end
		local fn = self:prefix(e.fn, fctx)
		if e.fastcall then
			fn = self:runtimeBuiltin(e, fn, fctx)
		end
		return fn .. "(" .. self:exprList(e.args, fctx) .. ")"
	elseif t == "vararg" then
		return "..."
	elseif t == "helper" then
		return self:rtRef(e.name, fctx)
	elseif t == "rawcall" then
		-- v16k fix_scopes D1: the template's global names (e.refs), else unknown
		if e.refs then
			for _, nm in e.refs do
				fctx:noteRef(nm)
			end
		else
			fctx:noteUnknown()
		end
		return e.code .. "(" .. self:exprList(e.args, fctx) .. ")"
	elseif t == "bin" then
		local op, l, r = e.op, e.l, e.r
		-- v16k fix_close (DA): not a comparison whose orientation the lift took from the evaluation order (Lifter:cond)
		if FLIP[op] and l.t == "k" and r.t ~= "k" and not e.srcOrder then
			op = FLIP[op]
			l, r = r, l
		end
		local prec = PREC[op]
		local ls, rs
		local checkFold = op == "+" or op == "*"
		if RIGHT[op] then
			if op == ".." and ctxPrec ~= prec and fctx.p.maxstack > 55 then
				-- Luau reserves the right spine together, then evaluates calls
				-- into scratch registers above it. Never reassociate its operands.
				local width, part = 2, r
				while part.t == "bin" and part.op == ".." do
					width += 1
					part = part.r
				end
				self:noteWindow(fctx, width + 2)
			end
			ls = self:expr(l, fctx, prec + 1)
			rs = self:expr(r, fctx, prec)
		else
			-- fixfFold stops at an empty left fold. Share that fact only up this left spine,
			-- across plain register/upvalue reads that cannot change bindings while printing the right side.
			if checkFold and l.t == "bin" and (l.op == "+" or l.op == "*")
				and (r.t == "upval" or (r.t == "reg" and not r.cqConst)) then
				foldChain = foldChain or {}
				ls = self:expr(l, fctx, prec, foldChain)
			else
				ls = self:expr(l, fctx, prec)
			end
			-- v16h: `and` / `or` are associative (same value, same evaluation order): print `a and (b and c)` as
			-- `a and b and c`, the way the source most likely wrote it
			rs = self:expr(r, fctx, ((op == "and" or op == "or") and r.t == "bin" and r.op == op) and prec or prec + 1)
		end
		-- if-expressions swallow everything to their right: parenthesize as operands
		if l.t == "ife" then
			ls = "(" .. self:expr(l, fctx, 0) .. ")"
		end
		-- v16k fix-f: a left operand of + / * that Luau -O2 folds into a number constant (see fixfFold) stays on the
		-- left only while Luau cannot type the whole expression a number (see FIXF_BUILTIN): record its type
		-- derivation; Printer:fixfResolve decides, once the chunk is printed, whether the left operand needs
		-- `(k :: any)` (markers until then)
		-- review R6: cfold = the condition under which l folds into a number (or a constant of unknown kind)
		local fixf = Printer.fixf
		local cfold
		if checkFold and not (foldChain and foldChain.empty) then
			local folds = fixf.fold(l, fctx)
			if foldChain and next(folds) == nil then
				foldChain.empty = true
			end
			cfold = fixf.number(folds)
		end
		if cfold then
			local lt = fixf.tree(l, fctx)
			local rt = lt and fixf.tree(r, fctx)
			if rt then
				-- v16k fix-f v3.4 (NaN pairs): knan = l may fold into a NaN and r may be a NaN at run time
				-- (Printer:fixfResolve casts l then even when r is surely a number)
				table.insert(self.fixfSites, { tree = { op = "arith", l = lt, r = rt }, cfold = cfold,
					wrap = string.match(ls, "^%-?[%w_%.]+$") == nil, knan = fixf.runNaN(r, fctx) and fixf.nan(l, fctx) })
				local id = #self.fixfSites
				ls = "\3" .. id .. "\4" .. ls .. "\5" .. id .. "\4"
			end
		end
		local s = ls .. " " .. op .. " " .. rs
		if prec < ctxPrec then
			return "(" .. s .. ")"
		end
		return s
	elseif t == "un" then
		local inner = self:expr(e.e, fctx, 7)
		if e.e.t == "ife" then
			inner = "(" .. self:expr(e.e, fctx, 0) .. ")"
		end
		local s
		if e.op == "not" then
			s = "not " .. inner
		elseif e.op == "-" then
			if string.sub(inner, 1, 1) == "-" then
				inner = "(" .. inner .. ")"
			end
			s = "-" .. inner
		else
			s = "#" .. inner
		end
		if 7 < ctxPrec then
			return "(" .. s .. ")"
		end
		return s
	elseif t == "ife" then
		local parts = { "if " .. self:expr(e.c, fctx, 0) .. " then " .. self:expr(e.a, fctx, 0) }
		local b = e.b
		while b.t == "ife" do
			table.insert(parts, " elseif " .. self:expr(b.c, fctx, 0) .. " then " .. self:expr(b.a, fctx, 0))
			b = b.b
		end
		table.insert(parts, " else " .. self:expr(b, fctx, 0))
		local s = table.concat(parts)
		if ctxPrec > 0 then
			return "(" .. s .. ")"
		end
		return s
	elseif t == "table" then
		if not self.specTable and #e.items == 1 and e.items[1].v.t == "table" and e.templateKeys then
			local chain = recordChain(self, e, fctx)
			if chain then
				return chain
			end
		end
		-- v16k perf_c1 (AY): a multi-line table rendered its items twice (at fctx.indent to find a newline, then a
		-- reindented copy at fctx.indent + 1): 2^depth renders for nested constructors. Now the outermost table
		-- re-enters under pcall with self.specTable set, and every table inside renders its items once, at
		-- fctx.indent + 1. Exact while no closure / iife is rendered (the other kinds read fctx.indent only after a
		-- "\n" and write only idempotently, besides self.errors): newline-ness and newline-free texts do not depend
		-- on the indent. closure / iife raise Printer.SPEC_ABORT before any effect: the table is then rendered the
		-- old way (copy with noSpec).
		if not self.specTable and not e.reindented and not e.noSpec and #e.items > 0 then
			-- v16k perf_c1 (AYC): scopes too: a closure's dispatch wrapper pushes one on this context
			local errors0, indent0, scopes0 = self.errors, fctx.indent, #fctx.scopes
			-- v16k perf_c1 (AYC-k): fix_f's cast markers "\3id\4" / "\5id\4" carry id = #self.fixfSites (one registration
			-- per render) and count in the width test below. The old render of a closure-containing table (abort at its
			-- first closure, then the double render) registers each of its sites again: a speculation that entered a
			-- closure keeps its single render only if it registered no site; else it ends where the old one aborted, at
			-- its first closure, the sites truncated to that point (as Printer:functionBody drops a discarded attempt's)
			local sites0 = #self.fixfSites
			self.specSites, self.specClosure = sites0, nil
			self.specTable = true
			local ok, res = pcall(self.expr, self, e, fctx, ctxPrec)
			self.specTable = nil
			local entered = self.specClosure
			self.specClosure = nil
			if ok and entered and #self.fixfSites > sites0 then
				ok, res = false, Printer.SPEC_ABORT
			end
			if ok then
				return res
			elseif res ~= Printer.SPEC_ABORT then
				error(res, 0)
			end
			if entered then
				for k = #self.fixfSites, sites0 + 1, -1 do
					self.fixfSites[k] = nil
				end
			end
			while #fctx.scopes > scopes0 do
				fctx:popScope()
			end
			self.errors, fctx.indent = errors0, indent0
			local copy = table.clone(e)
			copy.noSpec = true
			return self:expr(copy, fctx, ctxPrec)
		end
		local input = if e.templateKeys or (e.ntAux and e.ntAux > 0 and not self.chunk.btTargetOnly)
			then self:constructorItems(e) else e.items
		local items, out, splitPad, splitPadAt, hpad, seedKey, seedAt, arrayField, bracket, pad, legacyPad, positionalPad =
			self:constructorLayout(e, fctx, input)
		if not items then return "{}" end
		-- v16k perf_c1 (AY): inside a speculative render the items are rendered once, at fctx.indent + 1
		local spec = self.specTable and not e.reindented and not e.noSpec
		local errors0 = self.errors
		if spec then
			fctx.indent += 1
		end
		local function reserveKey()
			local item = "[" .. self:expr(seedKey, fctx, 0) .. "] = false"
			for _ = 1, hpad do
				table.insert(out, item)
			end
		end
		for n, it in items do
			-- v16k read2: reserve the first constant key immediately before its own value,
			-- after all earlier dynamic insertions. The value (even a call) still runs once (R7).
			if hpad > 0 and n == seedAt then
				reserveKey()
			end
			local vs = self:expr(it.v, fctx, 0)
			if it.positional or n == arrayField then
				-- v16k read2 BT port: fixed-result fields override trust; ordinary tails keep WX's boundary.
				if n == #items and it.fixedResult and (it.v.t == "call" or it.v.t == "vararg"
					or it.v.t == "iife" or it.v.t == "rawcall") then
					vs = "(" .. vs .. ")"
				elseif n == #items and (it.v.t == "call" or it.v.t == "vararg") and not it.v.multret then
					vs = self:singleResultBoundary(it.v, vs)
				end
				table.insert(out, vs)
			elseif n ~= bracket and it.k.t == "k" and it.k.kind == "string" and isIdent(it.k.v)
				-- v16k read1 (CP): `name = function` names the function name; an anonymous one keeps `["name"] =`, which
				-- names nothing (`t.b = function` absorbed into the constructor at -O1+)
				and not (it.v.t == "closure" and not self:namedDef(self.chunk.protos[it.v.proto], it.k.v)) then
				table.insert(out, it.k.v .. " = " .. vs)
			else
				table.insert(out, "[" .. self:expr(it.k, fctx, 0) .. "] = " .. vs)
			end
			if n == splitPadAt then Printer.appendNils(out, splitPad) end
		end
		if spec then
			fctx.indent -= 1
		end
		for _ = 1, pad do
			table.insert(out, "nil")
		end
		if hpad > 0 and legacyPad then
			-- v16k read2: an empty prefix has no existing keys; this is exactly the signed
			-- predecessor's nil padding, not a seed that an observer can suppress or redirect.
			for _ = 1, hpad do
				table.insert(out, "_ = nil")
			end
		elseif hpad > 0 and not seedAt and not positionalPad then
			-- v16k read2: an empty/dynamic-only prefix inserts its first unconditional store's key last (R5).
			reserveKey()
		end
		local flat = "{" .. table.concat(out, ", ") .. "}"
		-- v16k fix_wx: deferred arity markers occupy at most one visible parenthesis each (R7);
		-- cast markers (`\3id\4` / `\5id\4`, DI #36) are stripped before emitting.
		local visibleLength = Printer.tableVisibleLength(flat, self.runtimeCalls)
		if visibleLength <= 100 and not string.find(flat, "\n") then
			return flat
		end
		if string.find(flat, "\n") and not e.reindented then
			if spec then
				-- v16k perf_c1 (AY): `out` = the reindented copy's items; both old passes counted their warnings
				self.errors += self.errors - errors0
				local ind = string.rep("\t", fctx.indent + 1)
				return "{\n" .. ind .. table.concat(out, ",\n" .. ind) .. "\n" .. string.rep("\t", fctx.indent) .. "}"
			end
			fctx.indent += 1
			local copy = table.clone(e)
			copy.reindented = true
			local s2 = self:expr(copy, fctx, ctxPrec)
			fctx.indent -= 1
			return s2
		end
		local base = e.reindented and fctx.indent - 1 or fctx.indent
		local ind = string.rep("\t", base + 1)
		return "{\n" .. ind .. table.concat(out, ",\n" .. ind) .. "\n" .. string.rep("\t", base) .. "}"
	elseif t == "closure" then
		-- v16k perf_c1 (AYC): a closure renders inside a speculation (its effects are idempotent since ledger BD), unless
		-- a function of its subtree is printed through functionBody's dispatch pcall, which would catch an abort
		if self.specTable and self:specDispatch(self.chunk.protos[e.proto]) then
			error(Printer.SPEC_ABORT)
		end
		if self.specTable then
			-- v16k perf_c1 (AYC-k): a site registered since the speculation started: the old render registers it again
			if #self.fixfSites > self.specSites then
				error(Printer.SPEC_ABORT)
			end
			self.specClosure = true
			local s = self:closure(e, fctx, nil)
			if #self.fixfSites > self.specSites then
				error(Printer.SPEC_ABORT)
			end
			return s
		end
		return self:closure(e, fctx, nil)
	elseif t == "method" then
		self.fixfMemberOf = e.obj -- v16k fix-f: a member read
		return self:prefix(e.obj, fctx) .. "." .. e.name
	elseif t == "self" or t == "groupcont" then
		return ""
	elseif t == "raw" then
		-- v16j dispatch: verbatim code (the box of a register in the dispatch fallback, regress RD007)
		fctx:noteUnknown() -- v16k fix_scopes D1
		return e.code
	elseif t == "iife" then
		if self.specTable then
			error(Printer.SPEC_ABORT) -- v16k perf_c1 (AY): state effects: the enclosing table renders the old way
		end
		-- statements that ran between two constructor entries (inlined call), kept in place
		local lines = {}
		-- v16k read2: IIFE locals belong to a different printed function, not its caller (R2).
		local root, firstLocal = fctx.localRoot, #fctx.printedLocals + 1
		fctx.localRoot = {}
		fctx.indent += 1
		for _, st in e.stmts do
			self:stmt(st, fctx, lines, false)
		end
		self:line(lines, fctx, "return " .. self:exprList({ e.value }, fctx))
		if self.dgPending then self:dgResolve(lines) end
		fctx.indent -= 1
		for n = firstLocal, #fctx.printedLocals do
			local v = fctx.printedLocals[n]
			v.localEnd = math.min(v.localEnd or math.huge, (fctx.seq or 0) + 0.5)
		end
		fctx.localRoot = root
		-- v16k fix_62127 (CX): a body that uses the enclosing function's `...` gets the varargs passed through
		if Lifter.hasVararg(e.stmts) or Lifter.hasVararg(e.value) then -- v16k integ (#56 CX x kH): hasVararg is local to kH block H2 (Lifter.hasVararg below it)
			return "(function(...)\n" .. table.concat(lines, "\n") .. "\n" .. string.rep("\t", fctx.indent) .. "end)(...)"
		end
		return "(function()\n" .. table.concat(lines, "\n") .. "\n" .. string.rep("\t", fctx.indent) .. "end)()"
	end
	self.errors += 1
	return "--[[?" .. tostring(t) .. "]]nil"
end

-- v16k perf_c1 (AYC): would P or a function nested in it be printed through Printer:functionBody's dispatch pcall (the
-- same condition)? Cached on P (structErrors / failed / options are fixed while printing)
-- v16k perf_c1 (R6): the walk runs on an explicit stack, not on the Luau call stack: accepted, unused ACYCLIC child
-- metadata may nest any number of protos (a chain of ~20k overflowed the recursion this replaces). Frames = 4 slots
-- (proto, list, last key, stage 1 = its children P.p / 2 = its closure constants P.k); `next` visits a list in the
-- order of the former `for _, x in list` (plain table: array part, then hash part). Same protos in the same order, same
-- early exit on the first true, same in-progress mark (R5) and the same cache writes in the same sequence as before.
function Printer:specDispatch(P)
	if not P then
		return false
	end
	local v = P.specDispatch
	if v ~= nil then
		return v
	end
	local o, protos = self.options, self.chunk.protos
	local st, n = {}, 0
	local Q, r = P, false -- Q = a proto to enter (no cached answer); r = the answer the last finished walk returned
	while true do
		if Q then
			if not Q.failed and ((Q.structErrors or 0) > 0 or o.forceDispatch) and o.dispatchFallback ~= false then
				Q.specDispatch = true
				r = true
			else
				-- v16k perf_c1 (R5): in progress = true. Accepted child metadata may be cyclic (a proto listing itself,
				-- an ancestor or a proto that lists it back): a walk that returns to a proto in progress answers true ->
				-- the speculation aborts and the table renders the old way (the base's double render). Never read when
				-- the child graph is acyclic (then every answer is the one before).
				Q.specDispatch = true
				st[n + 1], st[n + 2], st[n + 3], st[n + 4] = Q, Q.p or {}, nil, 1
				n += 4
				r = false
			end
			Q = nil
		end
		if n == 0 then
			return r
		end
		local F = st[n - 3]
		if r then
			-- a nested walk answered true: so does F (the former loops' break)
			F.specDispatch = true
			st[n - 3], st[n - 2], st[n - 1], st[n] = nil, nil, nil, nil
			n -= 4
		else
			local list, key, stage = st[n - 2], st[n - 1], st[n]
			local C, more = nil, false
			while true do
				local x
				key, x = next(list, key)
				if key == nil then
					if stage == 2 then
						break
					end
					-- v16k perf_c1 (R5): then the functions F's closure constants create (DUPCLOSURE): the printer
					-- reaches them too. Compiler output also lists each of them as a child (no change there); otherwise
					-- this edge can only turn a speculation into the old render
					stage = 2
					list = F.k or {}
				elseif stage == 1 then
					C, more = protos[x], true
					break
				elseif x.type == "closure" then
					C, more = protos[x.proto], true
					break
				end
			end
			if more then
				st[n - 2], st[n - 1], st[n] = list, key, stage
				if C then
					local cv = C.specDispatch
					if cv == nil then
						Q = C
					else
						r = cv
					end
				end
			else
				F.specDispatch = false
				st[n - 3], st[n - 2], st[n - 1], st[n] = nil, nil, nil, nil
				n -= 4
			end
		end
	end
end

function Printer:capNames(e, fctx, rename)
	local names = {}
	local vars = {} -- v16k fix-f: the printed local behind each upvalue (fixfTree)
	for n, c in e.caps do
		if c.kind == "reg" then
			local v = fctx:lookup(c.r)
			if v then
				v.lastUse = fctx.seq
				fctx:noteRef(v.name) -- v16k fix_scopes D1
				names[n - 1] = v.name
				vars[n - 1] = v
				-- Even after a close, an escaping closure can still observe this binding.
				if v.reusableTable then
					v.reusableTable = nil
				end
				if not c.ref and not v.capturedVal then
					-- Only a later write on the same path needs a new local. Log new marks, not inherited ones.
					v.capturedVal = true
					if fctx.capLog then
						table.insert(fctx.capLog, v)
					end
				end
			else
				names[n - 1] = "__R" .. c.r
				self.errors += 1
			end
		else
			names[n - 1] = fctx.upNames[c.i] or ("__up" .. c.i)
			vars[n - 1] = fctx.fixfUp and fctx.fixfUp[c.i]
			fctx:noteRef(names[n - 1]) -- v16k fix_scopes D1
		end
		-- v16k fix-self: a by-value capture read through the alias local declared just before the definition
		-- (Printer:selfAliases, regress R4B_self_alias_*)
		if rename and rename[n - 1] then
			names[n - 1] = rename[n - 1]
		end
	end
	return names, vars
end

-- v16k fix-self: Luau -O1+ gives `local signal = self` no register of its own when neither local is ever written:
-- the alias shares self's register and has no instruction, so a closure capturing it captures the register printed
-- `self`. Printed as a `function node:Disconnect()` method, that upvalue name then binds to the method's own implicit
-- self (regress R4B_self_alias_*). For a `:` method definition, every capture that would be printed `self` (the
-- implicit self parameter of an enclosing method, or since v16k read1 any variable printed `self`: RD4 removed it from
-- AVOID) gets the
-- source's name for that upvalue (the child's debug upvalue name), declared right before the definition as
-- `local signal = self`. Only for captures by value (the register / upvalue chain is never written, so the copy is the
-- same value at every later read), never in the dispatch fallback. Returns the rename table for capNames, or false
-- when a capture cannot be aliased (Printer:closure then drops the `:` sugar instead).
function Printer:selfAliases(e, p, fctx, out)
	local todo = {}
	for n, c in e.caps do
		local var, name
		if c.kind == "reg" then
			var = fctx:lookup(c.r)
			name = var and var.name
		else
			name = fctx.upNames[c.i]
		end
		if name == "self" then
			local byVal
			if c.kind == "reg" then
				byVal = not c.ref
			else
				byVal = fctx.upByVal ~= nil and fctx.upByVal[c.i] == true
			end
			local alias = p.upvalnames and sanitize(p.upvalnames[n - 1], true)
			if fctx.dispatch or not byVal or not alias or alias == "self" then
				return false
			end
			table.insert(todo, { n = n, key = var or c.i, var = var, name = name, alias = alias })
		end
	end
	local rename = {}
	for _, t in todo do
		-- several definitions capturing the same value share one alias while its scope is open (same output list:
		-- not across an iife body)
		fctx.selfAliasOf = fctx.selfAliasOf or {}
		local known = fctx.selfAliasOf[t.key]
		if known and known.out == out and table.find(fctx.scopes, known.var.scope) then
			known.var.lastUse = fctx.seq
			rename[t.n - 1] = known.var.name
		else
			local nm = fctx:uniqueName(t.alias)
			-- declared like FuncCtx:declare (name reserved until the scope ends, counted by Printer:block /
			-- wrapScopes) but not bound to the register: later reads of the register keep the original name
			local s = fctx.scopes[#fctx.scopes]
			local av = { name = nm, declSeq = fctx.seq or 0, lastUse = fctx.seq, scope = s }
			s.list = s.list or {}
			table.insert(s.list, av)
			fctx:trackLocal(av) -- v16k read2: aliases are real printed declarations too (R2).
			table.insert(s.names, nm)
			fctx.counts[nm] = (fctx.counts[nm] or 0) + 1
			if t.var then
				t.var.lastUse = fctx.seq
			end
			self:line(out, fctx, "local " .. nm .. " = " .. t.name)
			fctx.selfAliasOf[t.key] = { var = av, out = out }
			rename[t.n - 1] = nm
		end
	end
	return rename
end

-- v16k read1: the pc where the parameters' debug ranges start: Luau declares them after the function's first
-- instruction when that is PREPVARARGS (pc 1 in every vararg function), else at pc 0 (RD3)
local function paramStartPc(p)
	local i = (p.origCode or p.code)[0]
	if i and i.op == OP.PREPVARARGS then
		return i.size or 1
	end
	return 0
end

-- v16k read1: may printed code inside the function of proto p (defined in context fctx), or inside a function nested in
-- it, mean a `self` other than the method's receiver (review R1, R2)? The receiver is the one binding printed under a
-- fixed name instead of FuncCtx:uniqueName, so it hides every other `self` in the whole method:
-- - a global `self` printed inside: a live GETGLOBAL / SETGLOBAL / GETIMPORT of the bytecode (also of an O2-inlined
--   body kept inline: deinline = false or not restorable), a global node in the tree of a pseudo instruction (a
--   collapsed value region: its own GETGLOBAL is dead), or a global the decompiler emits there itself: the root of
--   options.vectorCtor for a vector constant (Printer:expr). The other emitted globals have fixed names (table,
--   select, error, the dispatch fallback's tonumber ... coroutine; see the reservations after collectGlobals);
-- - a closure variable of a function enclosing p that a de-inlined call inside reaches by name (Printer:expr
--   "outerlocal"), printed `self`.
-- Trees of dead pseudo instructions are searched too (a de-inlined call or region a bigger region absorbed is also in
-- the live tree; else dead code): an over-approximation, it can only drop the sugar more often.
-- Captures printed `self` are aliased or refused by Printer:selfAliases / Printer:closure (fix-self).
local function methodSelfConflict(printer, p, fctx)
	local chunk, seen, seenNode = printer.chunk, {}, {}
	local vroot = string.match(printer.options.vectorCtor or "Vector3.new", "^[A-Za-z_][A-Za-z0-9_]*")
	local function namedSelf(e)
		if seenNode[e] then
			return false
		end
		seenNode[e] = true
		if e.t == "global" and e.name == "self" then
			return true
		end
		if e.t == "outerlocal" then
			local c = fctx
			while c and c.p.id ~= e.owner do
				c = c.parent
			end
			local v = c and c.closureVars[e.defpc]
			if v and v.name == "self" then
				return true
			end
		end
		for _, x in e do
			if type(x) == "table" and namedSelf(x) then
				return true
			end
		end
		return false
	end
	local function scan(q)
		if not q or seen[q] then
			return false
		end
		seen[q] = true
		for _, i in q.code do
			local op = i.op
			if not i.dead and (op == OP.GETGLOBAL or op == OP.SETGLOBAL) then
				local k = q.k[i.aux]
				if k and k.value == "self" then
					return true
				end
			elseif not i.dead and op == OP.GETIMPORT then
				local k = q.k[i.d]
				if k and k.type == "import" and importPath(q, k.id)[1] == "self" then
					return true
				end
			end
			if i.tree and namedSelf(i.tree) then
				return true
			end
		end
		for _, k in q.k do
			if k.type == "vector" and vroot == "self" then
				return true
			end
		end
		for _, id in q.p do
			if scan(chunk.protos[id]) then
				return true
			end
		end
		for _, k in q.k do
			if k.type == "closure" and scan(chunk.protos[k.proto]) then
				return true
			end
		end
		return false
	end
	return scan(p)
end

-- v16k deinline2 BQ: monotone site refusals reuse the existing print/reparse retry.
function Printer:refuseInlineSites(sites)
	for _, site in sites or EMPTY_LIST do
		local skip = self.chunk.outerSkip.inline
		skip[site.caller] = skip[site.caller] or {}
		if not skip[site.caller][site.pc] then
			skip[site.caller][site.pc] = true
			self.retryOuter = true
		end
	end
end

-- print a closure; header = nil (anonymous) | "local function x" | "function a.b"
function Printer:closure(e, fctx, header, selfMethod, rename)
	local p = self.chunk.protos[e.proto]
	local upNames, upVars = self:capNames(e, fctx, rename)
	-- v16k fix-self: the implicit `self` parameter is declared under that fixed name, not through uniqueName (which
	-- avoids every upvalue name): a capture printed `self` would read the method's own receiver instead of the
	-- captured value. Drop the `:` sugar then; the parameter gets a unique name (self2) like any other local.
	-- Printer:selfAliases avoids this where it can (regress R4B_self_alias_*, R4B_FS*)
	if selfMethod then
		for _, u in upNames do
			if u == "self" then
				selfMethod = false
				if header then
					header = string.gsub(header, ":([A-Za-z0-9_]+)$", ".%1")
				end
				break
			end
		end
	end
	local child = FuncCtx.new(self, p, fctx, upNames)
	child.fixfUp = upVars -- v16k fix-f
	-- v16k fix-self: which upvalues hold a value that never changes (captured by value, also through upvalues of
	-- upvalues): only those may be copied into an alias local by Printer:selfAliases
	local upByVal = {}
	for n, c in e.caps do
		if c.kind == "reg" then
			upByVal[n - 1] = not c.ref
		else
			upByVal[n - 1] = fctx.upByVal ~= nil and fctx.upByVal[c.i] == true
		end
	end
	child.upByVal = upByVal
	child.indent = fctx.indent + 1
	child:pushScope()
	local params = {}
	-- v16k fix-f (review R5): Luau -O2 inlines a call whose callee is a function bound to a never-written local or
	-- called directly (Compiler.cpp getFunctionExpr; canInline: not vararg, not a `:` method) -- printed with
	-- `local function x` or as an expression, never with `function a.b` (a field, a global, an assigned local) -- and
	-- binds every never-written parameter whose argument is a constant, or missing (nil), as that constant: `#p`,
	-- `math.abs(p)`, `if p then 17 else 19` fold in the inlined body (regress RVF30-RVF32). Such a parameter may be a
	-- constant of any kind; cost model, depth limit and call sites are not mirrored (unknown = may fold: at most a
	-- needless annotation)
	local fixfInline = not p.isvararg and not selfMethod and (header == nil or string.sub(header, 1, 15) == "local function ")
	for r = 0, p.numparams - 1 do
		local name
		if r == 0 and selfMethod then
			name = "self"
		else
			-- v16j: without debug names: event callback parameters, then names from how the body uses the parameter
			name = child:debugName(r, -1, paramStartPc(p)) -- v16k read1: vararg functions too (RD3)
			if not name and not p.locvars then
				name = (e.paramHints and e.paramHints[r + 1]) or paramUsageName(p, r)
			end
			if not name and child:canShadow("arg" .. (r + 1)) then
				name = "arg" .. (r + 1) -- v16k read1: every function's parameters are arg1, arg2, ... (RD14)
			else
				name = child:uniqueName(name or ("arg" .. (r + 1)))
			end
		end
		local pv = child:declare(r, name)
		if fixfInline then
			pv.fixfFolds = Printer.fixf.param -- v16k fix-f (review R5): a constant once inlined, unless written (fixfAssign)
		end
		table.insert(params, name)
	end
	if selfMethod then
		table.remove(params, 1)
	end
	if p.isvararg then
		table.insert(params, "...")
	end
	local body = self:functionBody(p, child)
	-- v16k deinline2 BQ: only a structurally printed immutable local function can be re-inlined.
	if not header or not string.match(header, "^local function ") or p.usedDispatch or p.failed then
		self:refuseInlineSites(self.chunk.inlineUsers[p.id])
	end
	if p.usedDispatch or p.failed then
		self:refuseInlineSites(self.chunk.inlineLiterals[p.id])
	end
	child:popScope()
	local head = (header or "function") .. "(" .. table.concat(params, ", ") .. ")"
	if body == "" then
		return head .. " end"
	end
	return head .. "\n" .. body .. string.rep("\t", fctx.indent) .. "end"
end

function Printer:functionBody(p, fctx)
	if p.failed then
		self.errors += 1
		local ind = string.rep("\t", fctx.indent)
		local lines = { ind .. "-- decompilation failed: " .. tostring(p.failed) }
		local dis = {}
		disassembleProto(self.chunk, p, dis)
		for _, l in dis do
			table.insert(lines, ind .. "-- " .. l)
		end
		table.insert(lines, ind .. "error(\"function could not be decompiled\")")
		fctx:noteRef("error") -- v16k fix_scopes D1
		return table.concat(lines, "\n") .. "\n"
	end
	local stmts = p.ast
	local last = stmts[#stmts]
	if last and last.t == "return" and #last.values == 0 then
		stmts = table.clone(stmts)
		table.remove(stmts)
	end
	-- A lone return has no stores to predict, declarations to wrap or child statement blocks.
	if #stmts == 1 and stmts[1].t == "return" then
		local out = {}
		self:stmt(stmts[1], fctx, out, true)
		fctx.seq += 1 -- end of the block, as in Printer:block
		return out[1] .. "\n"
	end
	-- v16: Luau (-O1+) sizes `local t = {}` from the constant keys assigned to t later in the function. Record
	-- what the printed code will let it predict, so constructor padding is only added when still needed.
	do
		local flat, lastStore, uncertainStore = {}, {}, {}
		local hasLoop = false -- #272
		local scope = {} -- #272: per flat index, { depth, last flat index of its list, pc range of its block }
		local function walk(list, loop, depth, rng)
			local entries = {}
			for _, st in list do
				table.insert(flat, st)
				local entry = { depth or 0, 0, rng }
				scope[#flat] = entry
				table.insert(entries, entry)
				if st.t == "assign" then
					for _, target in st.targets do
						if target.t == "index" then
							target.shapeBracket, target.shapeParen = nil, nil
						end
					end
				end
				hasLoop = hasLoop or st.t == "fornum"
				if st.t == "assign" then
					for _, target in st.targets do
						if target.t == "index" and target.obj.r ~= nil then
							local r = target.obj.r
							lastStore[r] = #flat
							-- A loop index may predict a range. The padding scan also
							-- skips parallel assignments and non-register receivers.
							if loop or #st.targets > 1 or target.obj.t ~= "reg" then
								uncertainStore[r] = #flat
							end
						end
					end
				end
				for _, k in { "thenB", "elseB", "body" } do
					if type(st[k]) == "table" then
						walk(st[k], loop or st.t == "fornum" or st.t == "forin", (depth or 0) + 1,
							st.s and st.m and { st.s, st.m } or nil)
					end
				end
			end
			for _, entry in entries do
				entry[2] = #flat
			end
		end
		walk(stmts)
		-- #272: both are built on the first sized initializer only.
		local captured, shapeLoops
		for n, st in flat do
			local tv = st.t == "assign" and #st.targets == 1 and st.targets[1].t == "reg" and #st.values == 1 and st.values[1]
			local shapeOnly = false
			-- v16k read2: Luau also predicts later fields through the builtin setmetatable
			-- initializer. Only trust imports for sized tables (RD7). For an unsized
			-- argument we also need to know if the emitted syntax could enable prediction.
			if tv and tv.t == "call" and tv.fn and tv.fn.t == "global" and tv.fn.name == "setmetatable"
				and #tv.args == 2 and tv.args[1].t == "table"
				and ((tv.fn.import and not ENV_DYNAMIC) or (tv.args[1].ntB == 0 and tv.args[1].ntAux == 0)) then
				-- v16k read2 R29: classify the emitted syntax at O0 too, without granting new RD7 prediction credit.
				shapeOnly = not tv.fn.import or ENV_DYNAMIC
				tv = tv.args[1]
			end
			if tv and tv.t == "table" and (tv.ntB or tv.ntAux) then
				local r = st.targets[1].r
				local keys, ints = {}, {}
				for _, it in tv.items do
					if not it.positional and it.k and it.k.t == "k" and it.k.kind == "string" then
						keys[it.k.v] = true
					end
				end
				local namedKeys = table.clone(keys)
				local nk, namedHash, localArr, maxArray, extra, namedStores = 0, 0, 0, 0, false, true
				local lastNamedHashPc
				local unsized = tv.ntB == 0 and tv.ntAux == 0 and #tv.items == 0
				local shapeArr, unmodeled = 0, false -- #272: TableShape's array count with loop indices
				local sized = (tv.ntB or 0) > 0 or (tv.ntAux or 0) > 0
				-- #272: the predicting stores of an empty sized literal, the only kind Luau predicts.
				local events = sized and #tv.items == 0 and {} or nil
				local keyStores, keyOrder = events and {}, nil
				if sized and not shapeLoops then
					shapeLoops = hasLoop and Printer.shapeLoopsOf(stmts) or EMPTY_LIST
				end
				-- TableShape also visits nested functions. A capture by value or
				-- reference makes this register's local-only count inconclusive.
				if unsized and not captured then
					captured = {}
					for _, i in p.origCode or p.code do
						if i.op == OP.CAPTURE and i.a ~= 2 then
							captured[i.b] = true
						end
					end
				end
				local incomplete = unsized and (captured[r] or (p.bufferedStores and p.bufferedStores[r])
					or n + 400 < #flat or (uncertainStore[r] or 0) > n)
				-- v16k read2 BT: natural splits need every later store, not a truncated prediction window (R19).
				local skipUntil = 0 -- #272: the end of a nested local's block that shadows this one
				for m = n + 1, #flat do
					if m <= skipUntil then
						continue
					end
					local x = flat[m]
					local stop = false
					for _, tg in x.targets or {} do
						if tg.t == "reg" and tg.r == r then
							stop = true
						elseif tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == r then
							local key = tg.key
							if Printer.compoundStore(x, tg) then
								continue -- #272: TableShape never predicts a compound assignment
							end
							local loops = shapeLoops and shapeLoops[x]
							if loops or key.t == "k" then
								shapeArr = Printer.shapeArrayStore(key, loops or EMPTY_LIST, shapeArr, tg, events)
							end
							if key.t == "k" and key.kind == "string" and isIdent(key.v) then
								if keyStores then -- #272: the identifier stores of an empty sized literal
									keyStores[key.v] = keyStores[key.v] or {}
									table.insert(keyStores[key.v], { tg = tg, x = x })
								end
								if not namedKeys[key.v] then
									namedKeys[key.v] = true
									namedHash += 1
									if keyStores then
										keyOrder = keyOrder or {}
										table.insert(keyOrder, key.v)
									end
									lastNamedHashPc = x.pc
								end
								local ins = p.code[x.pc]
								namedStores = namedStores and ins and ins.op == OP.SETTABLEKS or false
							elseif key.t == "k" and key.kind == "number" and key.v >= 1 and key.v % 1 == 0 then
								-- v16k read2 BT: Luau predicts numeric stores in visit order, not as a set (R19b).
								if key.v == localArr + 1 then
									localArr += 1
								end
								maxArray = math.max(maxArray, key.v)
							else
								extra = true
							end
						end
					end
					if stop then
						-- A register write need not end the printed local's lifetime.
						incomplete = incomplete or (lastStore[r] or 0) >= m
						-- #272: TableShape follows the printed local (AstLocal) across reassignment. In the same
						-- web the write reassigns this local: keep counting its stores for an empty sized literal.
						-- A sequential web is another local; its stores are not this one's.
						local lifetime = Printer.reassignKind(p, fctx, flat, scope, n, m, r)
						if lifetime == "nested" and events then
							skipUntil = scope[m][2]
							continue
						elseif lifetime == "same" and events then
							continue
						elseif lifetime == "nested" then
							break
						elseif lifetime ~= "next" then
							unmodeled = unmodeled or (lastStore[r] or 0) >= m
						end
						break
					end
					local tg = x.t == "assign" and #x.targets == 1 and x.targets[1]
					if tg and tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == r and tg.key.t == "k" then
						if tg.key.kind == "string" and not keys[tg.key.v] then
							keys[tg.key.v] = true
							nk += 1
						elseif tg.key.kind == "number" and tg.key.v == tg.key.v then
							-- v16k fix_f (BE): a NaN key (the store raises "table index is NaN" at run time) is never an array
							-- index for Luau's predictor and cannot be a key of `ints` (the decompiler crashed; regress BE01-BE05)
							ints[tg.key.v] = true
						end
					end
				end
				local na = 0
				while ints[na + 1] do
					na += 1
				end
				-- #272: suppress wrong loop predictions only where the empty literal can then stay exact.
				if events and #events > 0 and not unmodeled and encodedHashSize(namedHash) >= (tv.ntB or 0) then
					shapeArr = Printer.shapeArrayParens(events, shapeArr, tv.ntAux or 0)
				end
				-- #272: likewise bracket identifier stores that over-predict the hash part.
				if keyOrder and not unmodeled and shapeArr == (tv.ntAux or 0) and encodedHashSize(namedHash) > (tv.ntB or 0) then
					namedHash = Printer.shapeHashBrackets(self.chunk, keyOrder, keyStores, namedHash, tv.ntB or 0)
				end
				if not shapeOnly then
					tv.predHash, tv.predArr, tv.predExtra = nk, na, extra or maxArray > localArr
					-- v16k read2 BT: only printed identifier stores fund the natural declaration's hash part.
					tv.predLocalHash, tv.predLocalArr, tv.predNamedStores = namedHash, localArr, namedStores
					tv.lastNamedHashPc = lastNamedHashPc
				end
				tv.btPredHash, tv.btPredArr = namedHash, localArr -- v16k read2 R29: classification only.
				tv.predShapeArr = shapeArr
				tv.predUnmodeled = unmodeled
				if unsized then
					-- One hash node has no collision chain. Even one array slot
					-- changes the sizearray+1 rehash trigger for a write to t[2].
					tv.dgBare = not incomplete and na == 0 and nk <= 1
				end
			end
		end
	end
	local out = {}
	self:block(stmts, fctx, out, true)
	if #out == 0 then
		return ""
	end
	return table.concat(out, "\n") .. "\n"
end

function Printer:line(out, fctx, s)
	table.insert(out, string.rep("\t", fctx.indent) .. s)
end

-- v13b: Luau allows at most 200 active locals per function. The structurer does not recover the source's
-- do ... end scopes, so a long block can declare more. When one scope declares more than WRAP_LIMIT locals,
-- groups of statements whose locals are never referenced after the group are wrapped in do ... end
-- (behaviour-neutral: every name is still visible wherever it is used). Smaller blocks are printed unchanged.
local WRAP_LIMIT, WRAP_CHUNK = 120, 80
-- v16k fix_scopes: Luau's own limit. Wraps are chosen so that no point of the printed function has more active
-- locals whenever do ... end wraps can achieve it (Printer:wrapScopes, Printer:placeWraps).
local LOCAL_LIMIT = 200
Printer.LOCAL_LIMIT = LOCAL_LIMIT -- v16k integ (#28.2 x kH): for code outside kH block H7 (#28.2's R3b check in decompileOnce, block H8)
function Printer:block(stmts, fctx, out, noScope, beforePop)
	self:seedConstructors(stmts, fctx.p)
	if not noScope then
		fctx:pushScope()
	end
	local sc = fctx.scopes[#fctx.scopes]
	sc.list = sc.list or {}
	local list0 = #sc.list
	local lineAt, seqAt = {}, {}
	-- v16k fix_scopes: the blocks printed into one `out` form a tree (node.at = the statement of the enclosing block
	-- that contains this one). Each block computes its candidate wraps when it ends; the outermost one chooses them
	-- all and inserts them (Printer:placeWraps), when every enclosing block's wraps are known.
	local saved = fctx.blockNode
	local node = { out = out, indent = fctx.indent, lineAt = lineAt, kids = {}, N = #stmts }
	-- v16k fix_scopes D2b: the pc range [s, m) of the loop whose body this block is (otherWeb)
	node.range, fctx.loopRange = fctx.loopRange, nil
	local isRoot = not (saved and saved.out == out)
	if not isRoot then
		node.at = saved.cur
		table.insert(saved.kids, node)
	end
	fctx.blockNode = node
	-- v16k read1: the statement list being printed and the current index (splitStaysInBlock, bug AH)
	local frame = { stmts = stmts, index = 0, scope = sc }
	fctx.blockStack = fctx.blockStack or {}
	table.insert(fctx.blockStack, frame)
	local consumed = 0
	for n, s in stmts do
		frame.index = n
		frame.hoist = s.hoist
		lineAt[n], seqAt[n] = #out, fctx.seq or 0
		node.cur = n
		if n <= consumed then
			continue
		end
		if s.t == "assign" and #s.targets == 2 and #s.values == 1 and s.values[1].t == "call" then
			local joined = self:joinResultMoves(fctx, stmts, n)
			if joined then
				s, consumed = joined, n + 2
			end
		end
		-- a close right before an exit only ends the variables on that exit path
		local nx = s.t == "close" and stmts[n + 1]
		if not (nx and (nx.t == "return" or nx.t == "break" or nx.t == "continue")) then
			self:stmt(s, fctx, out, n == #stmts)
		end
	end
	table.remove(fctx.blockStack)
	lineAt[#stmts + 1], seqAt[#stmts + 1] = #out, fctx.seq or 0
	-- uses from here on (e.g. a repeat's until-condition in beforePop) count as "after the block"
	fctx.seq = (fctx.seq or 0) + 1
	node.cur = #stmts + 1
	if beforePop then
		beforePop()
	end
	fctx.blockNode = saved
	-- v16i: locals still active in enclosing scopes count against Luau's limit as well: a nested block whose own
	-- declarations stay below WRAP_LIMIT can still exceed 200 together with them (regress R055)
	local active = list0 -- declared before this block's statements (enclosing scopes, earlier in this scope)
	for k = 1, #fctx.scopes - 1 do
		active += #(fctx.scopes[k].list or EMPTY_LIST)
	end
	self:wrapScopes(node, fctx, sc, list0, seqAt, active)
	if isRoot then
		if self.dgPending then self:dgResolve(out) end
		self:placeWraps(node)
		-- v16k fix_scopes AO-f: a function printed from its structure (not the state machine) that stays over the limit
		if node.overLimit and not fctx.dispatch then
			self.overLimit = self.overLimit or {}
			self.overLimit[fctx.p.id] = true
		end
	elseif node.sc then
		local parent = fctx.blockStack[#fctx.blockStack]
		node.ifArm = parent.stmts[parent.index].t == "if"
	end
	if not noScope then
		fctx:popScope()
	end
end

-- v16k fix_scopes D1: is e a global or a global's field path? (Luau calls `local max = math.max` as the builtin
-- only while the local is never assigned)
local function globalPath(e)
	while e.t == "index" do
		e = e.obj
	end
	return e.t == "global"
end

-- v16k fix_scopes D1 (review R5, lead decision; replaces the R1-R4 text tokenizer): the names the printer emits as
-- bindings -- variable, upvalue and global references, assignment targets, and the roots of library references the
-- printer makes up itself (`math` of math.huge, `vector` of the configured vector constructor, `table` / `select` of
-- the SETLIST template, `error` of a failed function's stub) -- are recorded per statement sequence number (fctx.seq)
-- of this function and of every enclosing one (a closure printed inside statement s of its parent belongs to s).
-- String contents, field names, constructor keys and comments are never recorded: they are not bindings.
-- Declarations are not recorded either (a nested block's own `local x` hides an outer x the same way before and
-- after a hoist). Printer:hoistChoice asks whether a hoisted name is among them (Printer:hoistChoice shadows()).
function FuncCtx:noteRef(name)
	local c = self
	while c do
		local k = (c.nRefs or 0) + 1
		local rs = c.refSeq
		if not rs then
			rs = {}
			c.refSeq, c.refName = rs, {}
		end
		rs[k], c.refName[k], c.nRefs = c.seq or 0, name, k
		c = c.parent
	end
end
-- verbatim code whose names are not known (the dispatch printer's raw code and helper templates): no hoisted
-- declaration may move across the statement printing it
function FuncCtx:noteUnknown()
	local c = self
	while c do
		c.unknownSeq = c.unknownSeq or {}
		c.unknownSeq[c.seq or 0] = true
		c = c.parent
	end
end

-- v16k fix_scopes D1 (case R): the line just printed into out is `local NAMES = VALUES`, declaring vars. Record it so
-- that Printer:wrapScopes may print `local NAMES` before a do ... end wrap and the line as `NAMES = VALUES` inside
-- it (the same statement: the values are evaluated and assigned the same way). Not recorded: an empty constructor
-- (Luau sizes `local t = {}` from the stores that follow it), a global or global path (a never-assigned local
-- holding a builtin is called as the builtin), closures, `_`, and the dispatch printer (its own variables).
-- v16k read1 (C4 k-line port, #62): after the whole chunk is printed (wraps and hoists placed), a line that
-- Printer:assign marked with \17 (a new local whose every value is a nil constant) drops ` = nil` / ` = nil, nil`
-- while it is still a declaration: `local fib` for `local fib = nil` (Luau compiles both alike). A declaration that
-- fix_scopes' D1 planner hoisted before a wrap (`fib = nil` stays in place: the reset on every pass) loses only the
-- marker; so does any marked line of another shape (kept as printed)
function Printer:nilDeclResolve(body)
	-- v16k perf_c1 (c4lin): gsub(body, "([^\n]*)\17", resolve) retried its greedy line scan at every position (cost ~
	-- sum of squared line lengths). Same result in linear time: per line holding a "\17", the text from the line start
	-- through its LAST "\17" becomes resolve(the text before that "\17"); every other byte is kept
	local function resolve(line)
		local decl, rest = string.match(line, "^(\t*local .-) = nil(.*)$")
		if decl and string.gsub(rest, ", nil", "") == "" then
			return decl
		end
		return line
	end
	local i = string.find(body, "\17", 1, true)
	if not i then
		return body
	end
	local out, from = {}, 1
	while i do
		local s = i
		while s > from and string.byte(body, s - 1) ~= 10 do
			s -= 1
		end
		local e = string.find(body, "\n", i, true)
		local j = string.find(body, "\17", i + 1, true)
		while j and (not e or j < e) do
			i = j
			j = string.find(body, "\17", i + 1, true)
		end
		table.insert(out, string.sub(body, from, s - 1))
		table.insert(out, resolve(string.sub(body, s, i - 1)))
		from = i + 1
		i = j
	end
	table.insert(out, string.sub(body, from))
	return table.concat(out)
end

function Printer:noteHoistable(fctx, out, vars, values)
	if fctx.dispatch then
		return
	end
	for _, v in values do
		if (v.t == "table" and #v.items == 0) or v.t == "closure" or globalPath(v)
			or Printer.declTable(v) ~= v then -- #254: also a predicted `setmetatable({}, mt)` initializer
			return
		end
	end
	local names = {}
	for n, var in vars do
		if var.name == "_" then
			return
		end
		names[n] = var.name
	end
	local text = table.concat(names, ", ")
	local prefix = string.rep("\t", fctx.indent) .. "local " .. text .. " = "
	local k = #out
	-- v16k fix-f (k-line port): F's declaration markers ("\1id\2" after a name, Printer:fixfMark) are no source text
	local line = out[k] or ""
	local _, last = string.find(line, " = ", fctx.indent + 7, true)
	if not last or string.gsub(string.sub(line, 1, last), "\1%d+\2", "") ~= prefix then
		return
	end
	local rec = { out = out, line = k, tabs = fctx.indent, names = text, list = names, n = #vars }
	for _, var in vars do
		var.hoist = rec
	end
end

-- Refine only a selected plain wrap, never the local-limit plans.
function Printer:tightWrapCuts(node, fctx, wraps, stmtOf, reach)
	local tight = fctx.p.ctorSkip and fctx.p.ctorSkip.tightWrap
	if not (tight and fctx.windows and #wraps > 0) then
		return
	end
	-- A window inside a nested block cuts before its enclosing statement.
	local seqAt, lineAt = node.seqAt, node.lineAt
	local cuts = {}
	for seq, width in tight.sites do
		local site = fctx.windows[seq]
		if site and site.root == fctx.localRoot and site.width == width
			and seq > seqAt[1] and seq <= seqAt[node.N + 1] then
			cuts[stmtOf(seq)] = true
		end
	end
	for _, w in wraps do
		local lo = w[1]
		for m = lo + 1, w[2] do
			if not cuts[m] then
				continue
			end
			-- Keep every declaration used at or beyond the cut outside,
			-- including closure captures and repeat's until condition.
			local first, stop = nil, m
			for n = m - 1, lo - 1, -1 do
				if n == lo - 1 or (reach[n] and reach[n] >= stop) then
					if first and lineAt[first] < lineAt[stop] then
						node.tightWraps = node.tightWraps or table.clone(wraps)
						table.insert(node.tightWraps, { first, stop - 1, tight = true })
					end
					first, stop = nil, n
				elseif node.decls[n] then
					first = n
				end
			end
			lo = m
		end
	end
end

-- The plan list of a block that adds no wraps, shared per peak: placeWraps, planD and planX only read node.opts* (planX
-- clones a list before extending it), and a plan without wraps is never compared with node.tightWraps.
function Printer:emptyPlan(peak)
	local plans = self.emptyPlans
	if not plans then
		plans = {}
		self.emptyPlans = plans
	end
	local opts = plans[peak]
	if not opts then
		opts = { { wraps = {}, peak = peak } }
		plans[peak] = opts
	end
	return opts
end

-- v16k fix_scopes: the candidate wraps of one block, as node.opts = { { wraps = { {a, b}, ... }, peak = P }, ... }:
-- opts[1] is the v13b choice (no wraps when the block declares at most WRAP_LIMIT locals), opts[2] (only when
-- opts[1] exceeds Luau's limit and opts[2] does better) the exact choice. peak = the most locals active at any point
-- of the block, counting every local of the enclosing scopes (`active`) as active and the nested blocks at their
-- node.peak. node.peak = the lowest peak (what the enclosing block plans with).
-- v16k fix_scopes D1: every block also has plan B, node.optsB / node.hpeak: the same with the nested blocks at their
-- node.hpeak, plus the hoisting choice (Printer:hoistChoice) where the others still exceed the limit. A function's
-- tree uses plan B only when plan A (the choice of every earlier version) exceeds the limit (Printer:placeWraps).
function Printer:wrapScopes(node, fctx, sc, list0, seqAt, active)
	local N, lineAt = node.N, node.lineAt
	local own = active + #sc.list - list0
	-- A leaf with no declarations cannot lower its inherited peak, even above the limit.
	if #node.kids == 0 and (own <= WRAP_LIMIT or own == active) then
		local plans = self.emptyPlans
		local opts = plans and plans[own] or self:emptyPlan(own)
		node.peak, node.hpeak, node.cpeak, node.dpeak = own, own, own, own
		node.opts, node.optsB, node.optsC, node.optsD = opts, opts, opts, opts
		return
	end
	-- peakAt[m] = the most locals active inside the blocks nested in statement m (counted as above)
	local peakAt, nestedPeak = {}, 0
	local peakAtB, nestedB, kidsDiffer = {}, 0, false
	-- v16k fix_scopes D1.1 (review R9): plan C = plan B with the nested blocks at their plan-C peaks and the best-cut
	-- hoisting policy (Printer:hoistChoice `best`); used only where a whole tree's plans A and B both exceed the limit
	local peakAtC, nestedC, kidsDifferC, cDiffA = {}, 0, false, false
	-- v16k fix_scopes D1.2 (AO-e scoping): plan D = plan C with the nested blocks at their plan-D peaks and every
	-- hoisting policy (Printer:hoistChoice "all": first cut, best score, fewest hoisted locals; the lowest plan);
	-- used only where a whole tree's plans A, B and C all exceed the limit
	-- v16k fix_scopes D1.2 (review R10): planned by Printer:planD, only for such a tree (from node.own / node.planX)
	for _, kid in node.kids do
		peakAt[kid.at] = math.max(peakAt[kid.at] or 0, kid.peak)
		nestedPeak = math.max(nestedPeak, kid.peak)
		peakAtB[kid.at] = math.max(peakAtB[kid.at] or 0, kid.hpeak)
		nestedB = math.max(nestedB, kid.hpeak)
		if kid.hpeak ~= kid.peak then
			kidsDiffer = true
		end
		peakAtC[kid.at] = math.max(peakAtC[kid.at] or 0, kid.cpeak)
		nestedC = math.max(nestedC, kid.cpeak)
		if kid.cpeak ~= kid.hpeak then
			kidsDifferC = true
		end
		if kid.cpeak ~= kid.peak then
			cDiffA = true
		end
	end
	-- also when a nested block exceeds Luau's limit: ending this block's earlier locals before it can bring it down
	-- (regress R4B_wrap_nested_block_over_limit)
	if own <= WRAP_LIMIT and nestedPeak <= LOCAL_LIMIT then
		node.peak = math.max(own, nestedPeak)
		node.opts = { { wraps = {}, peak = node.peak } }
		node.hpeak, node.optsB = node.peak, node.opts
		if kidsDiffer then
			node.hpeak = math.max(own, nestedB)
			node.optsB = { { wraps = {}, peak = node.hpeak } }
		end
		node.cpeak, node.optsC = node.hpeak, node.optsB
		if kidsDifferC then
			node.cpeak = math.max(own, nestedC)
			node.optsC = { { wraps = {}, peak = node.cpeak } }
		end
		node.own = own
		return
	end
	-- statement n covers sequence numbers (seqAt[n], seqAt[n + 1]]; anything later is "after the block" (N + 1)
	local function stmtOf(q)
		if q > seqAt[N + 1] then
			return N + 1
		end
		local lo, hi = 1, N
		while lo < hi do
			local mid = (lo + hi) // 2
			if seqAt[mid + 1] < q then
				lo = mid + 1
			else
				hi = mid
			end
		end
		return lo
	end
	-- v16k integ (read2 R2 x fix_scopes): placeWraps ends the printed locals of the wraps it picks (bookkeeping).
	node.sc, node.seqAt = sc, seqAt
	local reach, decls = {}, {}
	for k = list0 + 1, #sc.list do
		local v = sc.list[k]
		local d = stmtOf(v.declSeq)
		local u = math.max(d, stmtOf(v.lastUse or v.declSeq))
		reach[d] = math.max(reach[d] or d, u)
		decls[d] = (decls[d] or 0) + 1
	end
	node.decls = decls
	-- smallest group starting at n that contains every use of the locals declared inside it
	local function group(n)
		local b, cnt, m = n, 0, n
		while m <= b and b <= N do
			cnt += decls[m] or 0
			if (reach[m] or m) > b then
				b = reach[m]
			end
			m += 1
		end
		return b, cnt
	end
	-- the most locals active in statements a..b when `base` locals stay active throughout and the statements' own
	-- declarations accumulate (peakAt[m] counted every earlier local of this block: `closed` of them ended before a)
	local function peakIn(a, b, base, closed)
		local p, cnt = 0, base
		for m = a, b do
			cnt += decls[m] or 0
			p = math.max(p, cnt, (peakAt[m] or 0) - closed)
		end
		return p
	end
	-- the wraps for statements lo..hi, appended to `wraps`. `base` locals are active throughout the range (enclosing
	-- scopes, and this block's locals declared before lo that are still active); `closed` of this block's locals
	-- declared before lo have ended. exact = false is the v13b choice: closable groups merged up to WRAP_CHUNK
	-- declarations, larger groups not wrapped (their first statement stays at this level and smaller groups inside are
	-- wrapped). exact = true, used only when that choice exceeds Luau's limit (it ignored the locals active around a
	-- wrap: regress R4B_wrap_chunk_ignores_active_locals, R4B_wrap_chunk_nested_peak): a group joins the current wrap
	-- only while no point of it exceeds the limit, groups of any size are wrapped (R4B_wrap_big_groups_keep_heads_open),
	-- a wrap whose inside still exceeds the limit gets nested wraps there, and groups reaching hi stay unwrapped (a
	-- wrap ending at hi ends nothing earlier).
	local function choose(lo, hi, base, closed, exact, wraps)
		local open, ended = 0, 0 -- this range's locals left at this level (active up to hi) / ended by its wraps
		local ca, cb, cc = nil, nil, 0
		local function flush()
			if ca and cc > 0 then
				if lineAt[cb + 1] < lineAt[ca] + 1 then
					open += cc -- prints no line: nothing to wrap
				else
					local w = { ca, cb }
					if exact and peakIn(ca, cb, base + open, closed + ended) > LOCAL_LIMIT then
						choose(ca, cb, base + open, closed + ended, true, wraps)
						w.outer = true
					end
					table.insert(wraps, w)
					ended += cc
				end
			end
			ca, cb, cc = nil, nil, 0
		end
		local n = lo
		while n <= hi do
			local b, cnt = group(n)
			if b > hi or (if exact then b == hi else cnt > WRAP_CHUNK) then
				-- not closable (or too large to help): statement n stays at this level, later groups may still wrap
				flush()
				open += decls[n] or 0
				n += 1
			else
				if cc > 0 and (cc + cnt > WRAP_CHUNK
					or (exact and peakIn(n, b, base + open + cc, closed + ended) > LOCAL_LIMIT)) then
					flush()
				end
				ca = ca or n
				cb = b
				cc += cnt
				n = b + 1
			end
		end
		flush()
	end
	-- the most locals active at any point of the block with these wraps (nested wraps end their locals first; every
	-- local is counted once)
	local function sweep(wraps)
		local endsAt = {}
		for _, w in wraps do
			endsAt[w[2]] = endsAt[w[2]] or {}
			table.insert(endsAt[w[2]], w[1])
		end
		local gone, peak, cnt, closed = {}, active, active, 0
		for m = 1, N + 1 do
			cnt += decls[m] or 0
			peak = math.max(peak, cnt, (peakAt[m] or 0) - closed)
			for _, a in endsAt[m] or EMPTY_LIST do
				for q = a, m do
					if not gone[q] then
						gone[q] = true
						cnt -= decls[q] or 0
						closed += decls[q] or 0
					end
				end
			end
		end
		return peak
	end
	-- no lexical "safety net" any more. It dropped every wrap one of whose names occurred as text anywhere later in
	-- the block -- field names (`t.alpha`), table keys, strings, comments, other functions' locals (the state-machine
	-- note, the dispatch `__iter` helper) -- and each dropped wrap left its locals active to the end of the block, past
	-- 200 (regress R4B_wrap_safety_net_*). The groups are built from declSeq/lastUse, which record every printed use
	-- of a variable (Printer:expr reg/outerlocal, capNames, assign, the dispatch printer), so no wrap hides a use: a
	-- later local or global with the same text is a different variable (names are unique while the scope is open),
	-- and a nested function reaches these locals only through its captures (capNames).
	local wraps = {}
	if own > WRAP_LIMIT then
		choose(1, N, active, 0, false, wraps)
		self:tightWrapCuts(node, fctx, wraps, stmtOf, reach)
	end
	-- the exact choice (computed only where the given choice exceeds the limit)
	local function exactChoice()
		local exact = {}
		choose(1, N, active, 0, true, exact)
		local p = sweep(exact)
		-- a wrap that got nested wraps stays only if ending its locals is still needed after it (largest first)
		local outer = {}
		for _, w in exact do
			if w.outer then
				table.insert(outer, w)
			end
		end
		table.sort(outer, function(x, y)
			if x[2] - x[1] ~= y[2] - y[1] then
				return x[2] - x[1] > y[2] - y[1]
			end
			return x[1] < y[1]
		end)
		for _, w in outer do
			local rest = {}
			for _, x in exact do
				if x ~= w then
					table.insert(rest, x)
				end
			end
			local p2 = sweep(rest)
			if p2 <= math.max(p, LOCAL_LIMIT) then
				exact, p = rest, p2
			end
		end
		return exact, p
	end
	local peak = sweep(wraps)
	node.opts = { { wraps = wraps, peak = peak } }
	if peak > LOCAL_LIMIT then
		local exact, p = exactChoice()
		if p < peak then
			table.insert(node.opts, { wraps = exact, peak = p })
			peak = p
		end
	end
	node.peak = peak
	-- v16k fix_scopes D1 (case R): plan B. Where it still exceeds the limit, a group whose locals are used after it
	-- only through statements printed as `local NAMES = VALUES` (Printer:noteHoistable) is wrapped anyway: those
	-- names are declared right before its `do` and the statement assigns them inside (each O2-inlined
	-- `local tI = {GA, T[K(i)]}` leaves 3 temporaries + tI, and tI is used at the end).
	-- v16k fix_scopes D1.1: computed by planX for plan B (best = false: unchanged) and plan C (best = true)
	local peakAtA = peakAt
	local function planX(peakAtX, nestedX, differX, best)
		local optsX = node.opts
		if differX then
			-- the same choices with the nested blocks at these peaks (the v13b greedy does not depend on them)
			if own <= WRAP_LIMIT and nestedX <= LOCAL_LIMIT then
				local p = math.max(own, nestedX)
				return { { wraps = {}, peak = p } }, p
			end
			peakAt = peakAtX
			optsX = { { wraps = wraps, peak = sweep(wraps) } }
			if optsX[1].peak > LOCAL_LIMIT then
				local exact, p = exactChoice()
				if p < optsX[1].peak then
					table.insert(optsX, { wraps = exact, peak = p })
				end
			end
			peakAt = peakAtA
		end
		local pX = optsX[#optsX].peak
		if pX > LOCAL_LIMIT then
			local hw, hp, adjAt = self:hoistChoice(node, fctx, sc, list0, seqAt, stmtOf, reach, decls, peakAtX, active, best)
			if hw and hp < pX then
				optsX = table.clone(optsX)
				table.insert(optsX, { wraps = hw, peak = hp, adjAt = adjAt })
				pX = hp
			end
		end
		return optsX, pX
	end
	node.optsB, node.hpeak = planX(peakAtB, nestedB, kidsDiffer, false)
	if kidsDifferC or node.hpeak > LOCAL_LIMIT then
		node.optsC, node.cpeak = planX(peakAtC, nestedC, cDiffA, true)
	else
		node.optsC, node.cpeak = node.optsB, node.hpeak
	end
	node.planX = planX
end

-- v16k fix_scopes D1.2 (review R10): plan D of node's tree (node.dpeak / node.optsD), computed bottom-up exactly as
-- Printer:wrapScopes computed it when each block ended -- from the same state: node.planX, or node.own for a block
-- without planning. Printer:placeWraps calls it only for a tree whose plans A, B and C all exceed the limit; elsewhere
-- plan D is never used, and planning it (every hoisting policy again) only cost time (R059: an inner block at 207
-- in a tree that fits at 82). The state is unchanged since: what planX reads of fctx and sc later grows only past the
-- block (sequence numbers above seqAt[N + 1], ignored there).
function Printer:planD(node)
	local peakAtD, nestedD, kidsDifferD, dDiffA = {}, 0, false, false
	for _, kid in node.kids do
		self:planD(kid)
		peakAtD[kid.at] = math.max(peakAtD[kid.at] or 0, kid.dpeak)
		nestedD = math.max(nestedD, kid.dpeak)
		if kid.dpeak ~= kid.cpeak then
			kidsDifferD = true
		end
		if kid.dpeak ~= kid.peak then
			dDiffA = true
		end
	end
	local planX = node.planX
	if not planX then
		node.dpeak, node.optsD = node.cpeak, node.optsC
		if kidsDifferD then
			node.dpeak = math.max(node.own, nestedD)
			node.optsD = { { wraps = {}, peak = node.dpeak } }
		end
	elseif kidsDifferD or node.cpeak > LOCAL_LIMIT then
		node.optsD, node.dpeak = planX(peakAtD, nestedD, dDiffA, "all")
	else
		node.optsD, node.dpeak = node.optsC, node.cpeak
	end
end

function Printer.hoistRecords(node, sc, list0, stmtOf, decls)
	-- hrec[d] = the record of statement d's declaration when every local statement d declares belongs to it
	local hrec, any = {}, false
	for k = list0 + 1, #sc.list do
		local v = sc.list[k]
		local d = stmtOf(v.declSeq)
		local h = v.hoist
		if h and h.out ~= node.out then
			h = nil
		end
		if hrec[d] == nil then
			hrec[d] = h or false
		elseif hrec[d] ~= h then
			hrec[d] = false
		end
	end
	for d, h in hrec do
		if h and h.n == decls[d] and d <= node.N then
			any = true
		else
			hrec[d] = false
		end
	end
	return any and hrec or nil
end

-- the wrap [n, m] for a group starting at n that is not closable as printed: every local declared in n..m is last
-- used by m except those of the hoistable statements H (used after m), and some local ends. Preferred: the first
-- such m where every statement of H lives on after m at least as long as the group is long (`local v6 = v5`,
-- `local v7 = v5 * 2` read at the end: an O2-inlined call with two results), not a temporary dying soon after m
-- (hoisted, it would stay active to the end of the block); else the first such m. -> m, number of locals ending,
-- H (statement numbers, ascending)
-- v16k fix_scopes D1.1 (review R9): with `best`, when no such m exists, the m that ends the most locals net of
-- the hoisted ones that die soon (not "good": hoisted, they stay active until the enclosing wrap or block ends,
-- although a wrap could have ended them right after their last use) instead of the first one
function Printer.hoistCut(n, hi, best, hoisted, reach, hrec, decls, shadows)
	local bNH, cnt = n, 0 -- bNH: the furthest reach of the statements that are not in H
	local H, nH, leave, blocked, first = {}, 0, {}, {}, nil
	for m = n, hi - 1 do
		-- members of H last used by m die at m
		for _, e in leave[m] or EMPTY_LIST do
			if H[e] then
				H[e] = nil
				nH -= 1
				cnt += decls[e]
			end
		end
		if not hoisted[m] then
			local r = reach[m] or m
			if hrec[m] and r > m then
				H[m] = true
				nH += 1
				leave[r] = leave[r] or {}
				table.insert(leave[r], m)
			else
				cnt += decls[m] or 0
				if r > bNH then
					bNH = r
				end
			end
		end
		if bNH >= hi then
			break
		end
		while bNH <= m and nH > 0 and cnt > 0 do
			local list = {}
			for e in H do
				table.insert(list, e)
			end
			table.sort(list)
			local bad = nil
			for _, e in list do
				if blocked[e] == nil then
					blocked[e] = shadows(n, e)
				end
				if blocked[e] then
					bad = e
					break
				end
			end
			if not bad then
				local good, waste = true, 0
				for _, e in list do
					if reach[e] - m < m - n + 1 then
						good = false
						waste += decls[e]
					end
				end
				if good then
					return m, cnt, list
				end
				-- v16k fix_scopes D1.2: policy "min": the fewest hoisted locals, then the most ended, then the earlier
				-- cut (on chains every longer cut scores higher, and a long cut's inside then hoists short-lived
				-- temporaries again)
				local nh = 0
				for _, e in list do
					nh += decls[e]
				end
				if
					not first
					or (best == true and cnt - waste > first[4])
					or (best == "min" and (nh < first[5] or (nh == first[5] and cnt > first[2])))
				then
					first = { m, cnt, list, cnt - waste, nh }
				end
				break
			end
			-- a statement whose names would capture a use (review R1) is not hoisted from n: its locals stay in
			-- the group, which then has to reach its last use
			H[bad] = nil
			nH -= 1
			cnt += decls[bad]
			if reach[bad] > bNH then
				bNH = reach[bad]
			end
		end
		if bNH >= hi then
			break
		end
	end
	if first then
		return first[1], first[2], first[3]
	end
	return nil
end

-- as sweep(wraps), for the hoisting wraps in the list: a hoisted local is active from its wrap's first statement
-- until the innermost wrap around that wrap ends
function Printer.sweepHoists(wraps, N, active, decls, peakAt)
	local hst, cov, endsAt, opensH = {}, {}, {}, {}
	for _, w in wraps do
		endsAt[w[2]] = endsAt[w[2]] or {}
		table.insert(endsAt[w[2]], w)
		if w.nh then
			opensH[w[1]] = (opensH[w[1]] or 0) + w.nh
			for _, e in w.hoist do
				hst[e] = true
				for m = w[1], e - 1 do
					cov[m] = (cov[m] or 0) + decls[e]
				end
			end
		end
	end
	local gone, pending, adjAt = {}, {}, {}
	local peak, cnt, closed = active, active, 0
	for m = 1, N + 1 do
		cnt += (opensH[m] or 0) + (if hst[m] then 0 else decls[m] or 0)
		adjAt[m] = closed - (cov[m] or 0)
		peak = math.max(peak, cnt, (peakAt[m] or 0) - closed + (cov[m] or 0))
		local ws = endsAt[m]
		if ws then
			table.sort(ws, function(x, y)
				return x[1] > y[1]
			end)
			for _, w in ws do
				for q = w[1], m do
					if not gone[q] then
						gone[q] = true
						local k = if hst[q] then 0 else decls[q] or 0
						cnt -= k
						closed += k
					end
				end
				-- the locals hoisted before wraps inside w end with w
				for i = #pending, 1, -1 do
					local pw = pending[i]
					if pw[1] >= w[1] then
						cnt -= pw.nh
						closed += pw.nh
						table.remove(pending, i)
					end
				end
				if w.nh then
					table.insert(pending, w)
				end
			end
		end
	end
	return peak, adjAt
end

-- v16k fix_scopes D1: the exact choice of Printer:wrapScopes (choose(.., exact = true)), where a statement whose group
-- is not closable may still start a wrap by hoisting (hoistCut): the wrap [n, m] ends where every local declared in n..m
-- is last used by m except those of statements recorded by Printer:noteHoistable that are used later (H: `local GA3 =
-- GA ... local v6 = GA3` + `local tbl4 = {v6, v5[2]}`: the temporaries die at m, tbl4 lives on). H's names are
-- declared right before the wrap's `do` (w.hoist = H's statements, w.recs = their records) and count as active from
-- the wrap's first statement on. Such a wrap holds exactly that group: each `local x` stays next to the statements
-- computing x. Afterwards the hoisting wraps that end no more locals than they hoist (a chain `local v2 = v1 + a`,
-- `local v3 = v2 + b`, ...) are all dropped when the block stays within the limit without them. -> wraps, peak,
-- adjAt (adjAt[m] = how many of this block's locals counted by a block nested in statement m are not active there:
-- ended minus hoisted ahead of their statement), or nil when nothing is hoistable.
function Printer:hoistChoice(node, fctx, sc, list0, seqAt, stmtOf, reach, decls, peakAt, active, best)
	local N, lineAt = node.N, node.lineAt
	local hrec = Printer.hoistRecords(node, sc, list0, stmtOf, decls)
	if not hrec then
		return nil
	end
	-- hoisted[d]: statement d's locals are declared before a wrap (they declare nothing at d); cover[m] = hoisted
	-- locals active at statement m that a block nested in m did not count (declared after m in the printed order)
	local hoisted, cover = {}, {}
	local function hdecls(m)
		return if hoisted[m] then 0 else decls[m] or 0
	end
	-- group(n) with the hoisted statements left out
	local function hgroup(n)
		local b, cnt, m = n, 0, n
		while m <= b and b <= N do
			if not hoisted[m] then
				cnt += decls[m] or 0
				local r = reach[m] or m
				if r > b then
					b = r
				end
			end
			m += 1
		end
		return b, cnt
	end
	-- review R1-R5: `local NAMES` moved up to the wrap's start is in scope over the statements n..e-1 and over e's own
	-- value. A name printed there as a binding -- a global the printer emits itself and no bytecode global reserves
	-- (`vector.create` for a vector constant, before `local vector = ...`), an upvalue, a global, a nested block's own
	-- local (conservative), also inside closures printed there -- would be captured by the hoisted local. The printer
	-- recorded those names per statement sequence number (FuncCtx:noteRef; statement e's value is printed before its
	-- names are declared, so it belongs to e's numbers (seqAt[e], seqAt[e + 1]]). Hoist only when none of the names
	-- is among them and no statement there printed verbatim code (FuncCtx:noteUnknown).
	local refSeq, refName, nRefs, unknown = fctx.refSeq, fctx.refName, fctx.nRefs or 0, fctx.unknownSeq
	local function shadows(n, e)
		local lo, hi = seqAt[n], seqAt[e + 1]
		for q in unknown or EMPTY_LIST do
			if q > lo and q <= hi then
				return true
			end
		end
		local set = {}
		for _, nm in hrec[e].list do
			set[nm] = true
		end
		-- refs are appended in sequence order: the first one after lo by bisection
		local a, b = 1, nRefs + 1
		while a < b do
			local mid = (a + b) // 2
			if refSeq[mid] > lo then
				b = mid
			else
				a = mid + 1
			end
		end
		for k = a, nRefs do
			if refSeq[k] > hi then
				break
			end
			if set[refName[k]] then
				return true
			end
		end
		return false
	end
	local function hpeakIn(a, b, base, closed)
		local p, cnt = 0, base
		for m = a, b do
			cnt += hdecls(m)
			p = math.max(p, cnt, (peakAt[m] or 0) - closed + (cover[m] or 0))
		end
		return p
	end
	-- as choose(lo, hi, base, closed, true, wraps)
	local bestCut = false -- v16k fix_scopes D1.1: hoistCut's policy for this planning pass (see the end)
	local function chooseH(lo, hi, base, closed, wraps)
		local open, ended = 0, 0
		local ca, cb, cc = nil, nil, 0
		local function flush()
			if ca and cc > 0 then
				if lineAt[cb + 1] < lineAt[ca] + 1 then
					open += cc
				else
					local w = { ca, cb }
					if hpeakIn(ca, cb, base + open, closed + ended) > LOCAL_LIMIT then
						chooseH(ca, cb, base + open, closed + ended, wraps)
						w.outer = true
					end
					table.insert(wraps, w)
					ended += cc
				end
			end
			ca, cb, cc = nil, nil, 0
		end
		local n = lo
		while n <= hi do
			local b, cnt = hgroup(n)
			if b < hi then
				if cc > 0 and (cc + cnt > WRAP_CHUNK or hpeakIn(n, b, base + open + cc, closed + ended) > LOCAL_LIMIT) then
					flush()
				end
				ca = ca or n
				cb = b
				cc += cnt
				n = b + 1
			else
				flush()
				local e, cnt2, list = Printer.hoistCut(n, hi, bestCut, hoisted, reach, hrec, decls, shadows)
				-- a group whose first statement would be hoisted starts after it instead (its locals stay active
				-- from there on either way, and it keeps its `local x = ...`)
				if e and list[1] ~= n then
					local k, recs = 0, {}
					for _, h in list do
						hoisted[h] = true
						k += decls[h]
						table.insert(recs, hrec[h])
						for m = n, h - 1 do
							cover[m] = (cover[m] or 0) + decls[h]
						end
					end
					local w = { n, e, hoist = list, recs = recs, nh = k, ends = cnt2 }
					if hpeakIn(n, e, base + open + k, closed + ended) > LOCAL_LIMIT then
						chooseH(n, e, base + open + k, closed + ended, wraps)
						w.outer = true
					end
					table.insert(wraps, w)
					open += k
					ended += cnt2
					n = e + 1
				else
					open += hdecls(n)
					n += 1
				end
			end
		end
		flush()
	end
	local function plan(best)
		table.clear(hoisted)
		table.clear(cover)
		bestCut = best
		local wraps = {}
		chooseH(1, N, active, 0, wraps)
		local p, adjAt = Printer.sweepHoists(wraps, N, active, decls, peakAt)
		-- the weak hoisting wraps (no wraps inside) go together when not needed
		local strong, weak = {}, false
		for _, w in wraps do
			if w.nh and not w.outer and w.ends <= w.nh then
				weak = true
			else
				table.insert(strong, w)
			end
		end
		if weak then
			local p2, adj2 = Printer.sweepHoists(strong, N, active, decls, peakAt)
			if p2 <= math.max(p, LOCAL_LIMIT) then
				wraps, p, adjAt = strong, p2, adj2
			end
		end
		-- as for the exact choice: a wrap that got nested wraps stays only if still needed (never one that hoists)
		local outer = {}
		for _, w in wraps do
			if w.outer and not w.nh then
				table.insert(outer, w)
			end
		end
		table.sort(outer, function(x, y)
			if x[2] - x[1] ~= y[2] - y[1] then
				return x[2] - x[1] > y[2] - y[1]
			end
			return x[1] < y[1]
		end)
		for _, w in outer do
			local rest = {}
			for _, x in wraps do
				if x ~= w then
					table.insert(rest, x)
				end
			end
			local p2, adj2 = Printer.sweepHoists(rest, N, active, decls, peakAt)
			if p2 <= math.max(p, LOCAL_LIMIT) then
				wraps, p, adjAt = rest, p2, adj2
			end
		end
		return wraps, p, adjAt
	end
	local wraps, p, adjAt = plan(false)
	-- v16k fix_scopes D1.1 (review R9): plan C (best) where the first-cut plan still exceeds the limit: the best-cut
	-- plan when it does better
	if best and p > LOCAL_LIMIT then
		local w2, p2, adj2 = plan(true)
		if p2 < p then
			wraps, p, adjAt = w2, p2, adj2
		end
		-- v16k fix_scopes D1.2: plan D also tries the fewest-hoisted-locals policy; the lowest plan, earlier on ties
		if best == "all" and p > LOCAL_LIMIT then
			w2, p2, adj2 = plan("min")
			if p2 < p then
				wraps, p, adjAt = w2, p2, adj2
			end
		end
	end
	return wraps, p, adjAt
end

-- An if arm already supplies this entire scope. Keep the planned local ends, but omit the extra do/end.
local function redundantArmWrap(node, opts, pick, w)
	return node.ifArm and pick == opts[1] and #pick.wraps == 1 and w[1] == 1 and w[2] == node.N
		and not node.tightWraps and not w.recs and not pick.adjAt
end

-- v16k fix_scopes: choose the wraps of every block of the tree, outermost first, and insert them into out in one pass.
-- A block keeps the v13b choice (opts[1]: the output of earlier versions) whenever it stays within Luau's limit once
-- the enclosing blocks' chosen wraps have ended their locals (`closedAbove`); otherwise it takes its best choice, which
-- the enclosing blocks planned with (their node.peak counted it). A nested block counts every enclosing local as
-- active, so deciding there alone would change blocks whose enclosing block ends those locals anyway (regress R059).
function Printer:placeWraps(root)
	-- v16k fix_scopes D1: plan B (hoisting) only for a tree whose plan A exceeds the limit and plan B stays within it;
	-- every other tree is printed exactly as before
	local useB = root.peak > LOCAL_LIMIT and root.hpeak <= LOCAL_LIMIT
	-- v16k fix_scopes D1.1 (review R9): plan C only for a tree whose plans A and B both exceed the limit and plan C
	-- stays within it (every tree D1 printed within the limit is printed exactly as before)
	local useC = root.peak > LOCAL_LIMIT and root.hpeak > LOCAL_LIMIT and root.cpeak <= LOCAL_LIMIT
	-- v16k fix_scopes D1.2: plan D only for a tree whose plans A, B and C all exceed the limit and plan D stays within it
	local useD = root.peak > LOCAL_LIMIT and root.hpeak > LOCAL_LIMIT and root.cpeak > LOCAL_LIMIT
	-- v16k fix_scopes D1.2 (review R10): planned only here, for such a tree (Printer:planD)
	if useD then
		self:planD(root)
		useD = root.dpeak <= LOCAL_LIMIT
	end
	-- v16k fix_scopes AO-f: no plan keeps this tree within the limit (Printer:block reports it to decompileOnce)
	root.overLimit = root.peak > LOCAL_LIMIT and not (useB or useC or useD)
	local found = {}
	local function resolve(node, closedAbove)
		local opts = if useD then node.optsD elseif useC then node.optsC elseif useB then node.optsB else node.opts
		-- v16k fix_scopes D1: the first choice that stays within the limit, else the lowest (the last); with one or
		-- two choices the same as before
		local pick = opts[#opts]
		for _, o in opts do
			if o.peak - closedAbove <= LOCAL_LIMIT then
				pick = o
				break
			end
		end
		-- closedAt[m] = this block's locals ended by the picked wraps before statement m (D1: minus the ones hoisted
		-- ahead of their statement, pick.adjAt)
		local closedAt = pick.adjAt or (#pick.wraps > 0 and {} or EMPTY_LIST) -- written only below, with wraps
		if #pick.wraps > 0 then
			local endsAt = {}
			local wraps = if node.tightWraps and pick.wraps == node.opts[1].wraps then node.tightWraps else pick.wraps
			for _, w in wraps do
				-- v16k integ: read2's R2 bookkeeping (k12 did this in wrapScopes for its chosen wraps): a picked wrap
				-- ends the printed locals declared inside it; wrap choice and emitted text unchanged.
				-- v16k integ (D1 x read2 R2): a hoisting wrap's own hoisted locals (w.recs) are declared before its `do`:
				-- not ended by it, and active from its first statement on (localStart, read by checkCtorLocals).
				local hoisted = {}
				for _, rec in w.recs or EMPTY_LIST do
					hoisted[rec] = true
				end
				-- trackLocal appends in sequence order. A wrap covers (lo, hi], excluding parameters
				-- and enclosing declarations even when it starts at the first statement.
				local locals = node.sc.printedLocals
				local lo, hi = node.seqAt[w[1]], node.seqAt[w[2] + 1]
				local a, b = 1, #locals + 1
				while a < b do
					local mid = (a + b) // 2
					if locals[mid].declSeq <= lo then
						a = mid + 1
					else
						b = mid
					end
				end
				for i = a, #locals do
					local v = locals[i]
					if v.declSeq > hi then
						break
					end
					if v.hoist and hoisted[v.hoist] then
						v.localStart = math.min(v.localStart or math.huge, lo + 0.5)
					else
						v.localEnd = math.min(v.localEnd or math.huge, hi + 0.5)
					end
				end
				-- The extra ends count in checkCtorLocals, but must not change
				-- which plan an inner block selects.
				if not w.tight then
					endsAt[w[2]] = endsAt[w[2]] or {}
					table.insert(endsAt[w[2]], w[1])
				end
				if not redundantArmWrap(node, opts, pick, w) then
					table.insert(found, { first = node.lineAt[w[1]] + 1, last = node.lineAt[w[2] + 1], ind = node.indent,
						recs = w.recs })
				end
			end
			if not pick.adjAt then
				local gone, closed, decls = {}, 0, node.decls
				for m = 1, node.N + 1 do
					closedAt[m] = closed
					for _, a in endsAt[m] or EMPTY_LIST do
						for q = a, m do
							if not gone[q] then
								gone[q] = true
								closed += decls[q] or 0
							end
						end
					end
				end
			end
		end
		for _, kid in node.kids do
			resolve(kid, closedAbove + (closedAt[kid.at] or 0))
		end
	end
	resolve(root, 0)
	if #found == 0 then
		return
	end
	local out = root.out
	-- v16k fix_scopes D1: a hoisted declaration `local NAMES = VALUES` becomes `NAMES = VALUES`; `local NAMES` is
	-- printed right before its wrap's `do` (below)
	for _, w in found do
		if w.recs then
			local names = {}
			for _, rec in w.recs do
				local line = out[rec.line]
				-- v16k fix-f (k-line port): F's declaration markers move with `local` to the hoisted declaration (an
				-- annotation is valid only there; Printer:fixfResolve prints them as `: any` or nothing)
				local eq = string.find(line, " = ", rec.tabs + 7, true)
				local decl = string.sub(line, rec.tabs + 7, eq - 1)
				out[rec.line] = string.sub(line, 1, rec.tabs) .. (string.gsub(decl, "\1%d+\2", "")) .. string.sub(line, eq)
				table.insert(names, decl)
			end
			w.decl = "local " .. table.concat(names, ", ")
		end
	end
	-- every line inside k wraps gets k more tabs; nested blocks' lines lie inside their statement's lines, so the
	-- wraps of all blocks nest (several opening at one line: the longest first; closing: the shortest first)
	local opensAt, closesAt = {}, {}
	for _, w in found do
		opensAt[w.first] = opensAt[w.first] or {}
		table.insert(opensAt[w.first], w)
		closesAt[w.last] = closesAt[w.last] or {}
		table.insert(closesAt[w.last], w)
	end
	local first, last = root.lineAt[1] + 1, root.lineAt[root.N + 1]
	local new, depth = {}, 0
	for k = first, last do
		local os = opensAt[k]
		if os then
			table.sort(os, function(x, y)
				return x.last > y.last
			end)
			for _, w in os do
				if w.decl then
					table.insert(new, string.rep("\t", w.ind + depth) .. w.decl)
				end
				table.insert(new, string.rep("\t", w.ind + depth) .. "do")
				depth += 1
			end
		end
		local line = out[k]
		if depth > 0 then
			local tabs = string.rep("\t", depth)
			line = tabs .. string.gsub(line, "\n", "\n" .. tabs)
		end
		table.insert(new, line)
		local cs = closesAt[k]
		if cs then
			table.sort(cs, function(x, y)
				return x.first > y.first
			end)
			for _, w in cs do
				depth -= 1
				table.insert(new, string.rep("\t", w.ind + depth) .. "end")
			end
		end
	end
	local tail = table.move(out, last + 1, #out, 1, {})
	for k = #out, first, -1 do
		out[k] = nil
	end
	table.move(new, 1, #new, first, out)
	table.move(tail, 1, #tail, first + #new, out)
end

function Printer:nested(stmts, fctx, out, beforePop)
	fctx.indent += 1
	self:block(stmts, fctx, out, false, beforePop)
	fctx.indent -= 1
end

-- A write needs the same cell after leaving the construct or starting a new
-- iteration. A forward store in the same iteration alone does not: repeat
-- bodies can close their own locals just before the back edge.
function Printer.captureNeedsHoist(p, s, r, pc)
	-- Only crossing this loop's own header creates a new iteration of its
	-- body. An inner loop can update a local of the outer body (R012).
	local header = s.s
	if s.t == "fornum" or s.t == "forin" then
		header += 1
	end
	local function store(i)
		if i.op == OP.CLOSEUPVALS and i.a <= r then
			return false
		end
		if table.find(i.writes, r) then
			return true
		end
		return nil
	end
	-- All exits ask about the same cell. Only a completed negative search can reach the next exit.
	local storeSeen = {}
	return flowSearch(p, pc, function(i)
		if i.op == OP.CLOSEUPVALS and i.a <= r then
			return false
		end
		local within = false
		for _, target in i.succ do
			if target >= s.s and target < s.m and not (s.body and target == header and target <= i.pc) then
				within = true
			elseif not storeSeen[target] and flowSearch(p, target, store, nil, storeSeen) ~= false then
				return true
			end
		end
		if not within then return false end
		return nil
	end) ~= false
end

-- A straight-line suffix ending in CLOSEUPVALS cannot carry the closed
-- registers out of the construct. Share that negative proof across captures.
local function captureCloses(p, start, limit)
	local closed = {}
	local threshold, nextInsn
	for k = Printer.insnsFrom(p.insns, limit) - 1, start, -1 do
		local i = p.insns[k]
		if i.dead or p.code[i.pc] ~= i then
			threshold, nextInsn = nil, nil
			continue
		end
		if threshold and (p.blockOf[i.pc] ~= p.blockOf[nextInsn.pc] or #i.succ ~= 1
			or i.succ[1] ~= nextInsn.pc or i.pc + i.size ~= nextInsn.pc) then
			threshold = nil
		end
		if i.op == OP.CLOSEUPVALS then
			threshold = math.min(threshold or i.a, i.a)
		elseif threshold and (i.op == OP.CAPTURE or i.capRefs) then
			closed[i.pc] = threshold
		end
		nextInsn = i
	end
	return closed
end

-- CY: a folded initializer can leave a captured register without a printed local.
-- A later write through the same cell need not have any ordinary def-use edge
-- across the construct, so hoistInfo alone cannot keep the closure and write together.
function Printer.captureHoists(s, fctx)
	local p = fctx.p
	if fctx.dispatch or not p.refCaptured or not next(p.refCaptured)
		or type(s.s) ~= "number" or type(s.m) ~= "number" then
		return s.hoist
	end
	local first
	for r in p.refCaptured do
		if not fctx:activeVar(r) then
			first = first or {}
			first[r] = false
		end
	end
	if not first then return s.hoist end
	for _, h in s.hoist or EMPTY_LIST do
		first[h.r] = nil
	end
	if not next(first) then return s.hoist end
	local hoist = s.hoist
	local queried, closed
	for k = Printer.insnsFrom(p.insns, s.s), #p.insns do
		local i = p.insns[k]
		if i.pc >= s.m then break end
		if i.dead then continue end
		for _, r in i.writes do
			if first[r] == false then
				first[r] = i.pc
			end
		end
		for _, r in refCapsOf(i) or EMPTY_LIST do
			if first[r] == nil then continue end
			-- Keep the single-capture path allocation-free.
			if queried and not closed then
				closed = captureCloses(p, k, s.m)
			end
			queried = true
			if closed and closed[i.pc] and closed[i.pc] <= r then continue end
			if Printer.captureNeedsHoist(p, s, r, i.pc) then
				if hoist == s.hoist then
					hoist = table.clone(s.hoist or EMPTY_LIST)
				end
				table.insert(hoist, { r = r, pc = first[r] or i.pc })
				first[r] = nil
			end
		end
	end
	if hoist ~= s.hoist then
		table.sort(hoist, function(a, b) return a.r < b.r end)
	end
	return hoist
end

function Printer:hoist(s, fctx, out)
	local hoist = Printer.captureHoists(s, fctx)
	-- Keep the entry decision while printing this construct. Once the local
	-- is active, recomputing the list in carriesOut would omit it.
	local frame = fctx.blockStack and fctx.blockStack[#fctx.blockStack]
	if frame and frame.stmts[frame.index] == s then
		frame.hoist = hoist
	end
	if not hoist or next(hoist) == nil then
		return
	end
	local names = {}
	for _, h in hoist do
		if not fctx:activeVar(h.r) then
			-- v16j names: only a debug local that holds the hoisted value (was: any later local of the register)
			-- v16j fallback: synthetic condition flags have no debug local; retain collision-safe names (regress R047-R053).
			-- v16j merge: the synthetic name first (a staged flag lives in a temporary register above every debug local,
			-- for which initDebugName returns nil anyway), otherwise the debug local that holds the hoisted value
			-- (style_add S012_SF001-SF006, S011_SN031)
			local name = h.name or fctx:initDebugName(h.r, h.pc, true)
			name = fctx:uniqueName(name or "v", name == nil)
			fctx:declare(h.r, name)
			table.insert(names, name)
		end
	end
	if #names > 0 then
		self:line(out, fctx, "local " .. table.concat(names, ", "))
	end
end

-- v16k perf: index of the first instruction in `insns` (p.insns: the live instructions in increasing pc order, as
-- computeDefUse lists them) whose pc is >= pc (#insns + 1 if none). The printer's loop scans below visited every
-- instruction of the function per loop statement (quadratic for many loops: closures family at -O1 -g2); visiting
-- only the instructions from this index on, until the loop's end pc, visits the same instructions in the same order.
function Printer.insnsFrom(insns, pc)
	local lo, hi = 1, #insns + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if insns[mid].pc < pc then
			lo = mid + 1
		else
			hi = mid
		end
	end
	return lo
end

-- A loop body that closes upvalues (CLOSEUPVALS r) creates fresh locals in registers >= r on every iteration.
-- Any older variable still mapped to those registers is dead at loop entry (Luau places body locals above all
-- live outer locals), so the body must declare new locals instead of reusing it.
function Printer:freshLoopRegs(body, fctx, extraMin, s0, m0)
	-- v12: a register that the loop writes and closures capture BY VALUE holds a fresh local every iteration
	-- (Luau only captures by value when the local is never reassigned): no outer variable may be reused for it,
	-- even without a CLOSEUPVALS (regress R015)
	if s0 and m0 and fctx.p.insns then
		local capV, wr = {}, {}
		local insns = fctx.p.insns
		for n = Printer.insnsFrom(insns, s0), #insns do -- v16k perf: only [s0, m0) (see Printer.insnsFrom)
			local i = insns[n]
			if i.pc >= m0 then
				break
			end
			if not i.dead then
				if i.op == OP.CAPTURE and i.a == 0 then
					capV[i.b] = true
				end
				for r in i.capVals or EMPTY_LIST do -- v16i: inside value regions (regress R056)
					capV[r] = true
				end
				for _, w in i.writes do
					wr[w] = true
				end
			end
		end
		for r in capV do
			if wr[r] then
				for n = #fctx.scopes, 1, -1 do
					local v = fctx.scopes[n].vars[r]
					if v then
						v.dead = true
					end
				end
			end
		end
	end
	local minR = extraMin
	-- closes at the top level of the body and inside if-branches mark per-iteration locals; a close right before
	-- `return` is skipped (a return closes captured locals of the whole function, also ones outside the loop)
	-- v16k fix_close (BO): more generally, only a close from which the iteration can still go on -- reach the end of
	-- the body, a `continue` or a `break` -- marks per-iteration locals (Luau closes captured body locals on each of
	-- those paths). A close after which every path returns never reaches another iteration: it can be the end of a
	-- block declared BEFORE the loop, in a post-loop tail the structurer copied into the branch that leaves the loop
	-- (an O2-inlined early `return`), and must not kill that live local. The scan runs backwards; `reach` = the
	-- statements after the current one can reach the loop's continuation (-> whether the list's start can)
	-- v16k fix_close (BZ): a close inside the body can also end variables declared BEFORE the loop: an O2-inlined
	-- function's `return` closes that function's captured locals (`MOVE result; CLOSEUPVALS L; JUMP past the loop`,
	-- printed `result = ..; break`). Luau places body locals above every variable in scope at the loop, so a close
	-- whose register is at or below a register that still holds a variable from before the loop at the loop head --
	-- one the loop reads with a value from before the loop (live-in), or one an open by-reference capture holds there
	-- -- ends such variables, not per-iteration locals, and must not kill them at loop entry (their loop-carried store
	-- would become a fresh local: `x = x.parent` printed `local parent = v1.parent`, an endless loop)
	local preLoopTop -- highest such register (-1: none); computed on the first counted close
	local function bodyClose(r)
		if not (s0 and m0 and fctx.p.insns) then
			return true
		end
		if not preLoopTop then
			local top = -1
			local insns = fctx.p.insns
			for n = Printer.insnsFrom(insns, s0), #insns do
				local i = insns[n]
				if i.pc >= m0 then
					break
				end
				if not i.dead then
					-- Lazy useDefs only contains cached entries; query each read explicitly.
					for _, ur in i.reads do
						if ur > top then
							for _, d in i.useDefs[ur] or EMPTY_LIST do
								if d < s0 then
									top = ur
									break
								end
							end
						end
					end
				end
			end
			local p = fctx.p
			if p.captureOpenAt and p.refCaptured then
				for cr in p.refCaptured do
					if cr > top and p.captureOpenAt(cr, s0) then
						top = cr
					end
				end
			end
			preLoopTop = top
		end
		return r > preLoopTop
	end
	local function scan(list, reach)
		for n = #list, 1, -1 do
			local st = list[n]
			local t = st.t
			if t == "close" then
				if reach and bodyClose(st.r) then
					minR = minR and math.min(minR, st.r) or st.r
				end
			elseif t == "return" then
				reach = false
			elseif t == "break" or t == "continue" then
				reach = true
			elseif t == "if" then
				local viaThen = scan(st.thenB, reach)
				if st.elseB then
					reach = scan(st.elseB, reach) or viaThen
				else
					reach = reach or viaThen
				end
			end
		end
		return reach
	end
	scan(body, true)
	if not minR then
		return
	end
	for n = #fctx.scopes, 1, -1 do
		for r, v in fctx.scopes[n].vars do
			if r >= minR then
				v.dead = true
			end
		end
	end
end

-- v16k read1 (CP): may a definition be printed in the named form (`local function NAME`, `function NAME`, `function
-- a.NAME`, `function a:NAME`, constructor field `NAME = function`)? That form gives the prototype the debug name NAME
-- (debug.info(fn, "n"), tracebacks); `local f = function`, `f = function`, `t.f = function` give none. With debug info
-- (-g1 / -g2: the prototype has line info) the original's name is known: only a form that reproduces it (an anonymous
-- original printed `local function fn1` / `function t.b` reported "fn1" / "b": rev_deinline2 ANON01, ANON02). Without
-- debug info (-g0) no function has a name and both forms are the same program: the named form stays.
function Printer:namedDef(proto, name)
	return proto == nil or proto.lines == nil or proto.debugname == name
end

function Printer:isFuncPath(e)
	if e.t == "global" then
		return isIdent(e.name)
	elseif e.t == "index" then
		return e.key.t == "k" and e.key.kind == "string" and isIdent(e.key.v) and (e.obj.t == "reg" or self:isFuncPath(e.obj))
	end
	return false
end

-- statements may not start with '(' (ambiguous with the previous line)
local function guardLine(s)
	local c = string.sub(s, 1, 1)
	if c == "(" or c == "`" or c == '"' or c == "{" or c == "\14" then
		return "do " .. s .. " end"
	end
	return s
end

-- v16k fix_close: how control can leave a statement list, as a bit set: EXIT_NORMAL = it can reach its end (fall
-- through), EXIT_BREAK / EXIT_CONTINUE = by a break / continue of the enclosing loop, EXIT_RETURN = by a return. Every
-- path is followed (if branches, loop bodies; statements after one that cannot end normally are unreachable), so the
-- `if` printer knows which branches reach the code after it (ledger AX)
do --[[v16k integ: open R1]] local EXIT_NORMAL, EXIT_BREAK, EXIT_CONTINUE, EXIT_RETURN = 1, 2, 4, 8
-- a constant condition's truth value (nil: not a constant)
local function constTruth(e)
	if e and e.t == "k" then
		return not (e.kind == "nil" or (e.kind == "boolean" and e.v == false))
	end
	return nil
end
-- A sibling can run after this capture on a later iteration only if the same
-- local survives the back edge. Locals declared inside the loop are fresh.
local function survivesIteration(frames, scope)
	for n = #frames, 2, -1 do
		if frames[n].scope == scope then
			break
		end
		local parent = frames[n - 1]
		local t = parent.stmts[parent.index].t
		if t == "while" or t == "repeat" or t == "fornum" or t == "forin" then
			return true
		end
	end
	return false
end

-- exits of if / loop statements, computed once per node (every nested `if` asks for its branches: linear, not
-- quadratic in the nesting depth); the printed AST does not change while it is printed
local EXITS = setmetatable({}, { __mode = "k" })
local stmtExits
local function listExits(list)
	local acc = 0
	for _, s in list do
		local x = stmtExits(s)
		acc = bit32.bor(acc, bit32.band(x, EXIT_BREAK + EXIT_CONTINUE + EXIT_RETURN))
		if bit32.band(x, EXIT_NORMAL) == 0 then
			return acc
		end
	end
	return bit32.bor(acc, EXIT_NORMAL)
end
function stmtExits(s)
	local t = s.t
	if t == "return" then
		return EXIT_RETURN
	elseif t == "break" then
		return EXIT_BREAK
	elseif t == "continue" then
		return EXIT_CONTINUE
	elseif t ~= "if" and t ~= "while" and t ~= "repeat" and t ~= "fornum" and t ~= "forin" then
		return EXIT_NORMAL
	end
	local x = EXITS[s]
	if x then
		return x
	end
	if t == "if" then
		local c = constTruth(s.cond)
		x = c ~= false and listExits(s.thenB) or 0
		if c ~= true then
			x = bit32.bor(x, s.elseB and listExits(s.elseB) or EXIT_NORMAL)
		end
	else
		local body = listExits(s.body)
		local ends = true -- the loop's own test can end it (a for loop always can)
		if t == "while" then
			ends = constTruth(s.cond) ~= true
		elseif t == "repeat" then
			-- the until-test runs after the body ends normally or continues
			ends = bit32.band(body, EXIT_NORMAL + EXIT_CONTINUE) ~= 0 and constTruth(s.cond) ~= false
		end
		x = bit32.band(body, EXIT_RETURN)
		if ends or bit32.band(body, EXIT_BREAK) ~= 0 then
			x = bit32.bor(x, EXIT_NORMAL)
		end
	end
	EXITS[s] = x
	return x
end

-- v16k fix_close: a loop's body has been printed: the closes of its if-branches that left by break / continue
-- (Printer:stmt `if`) reach the code after the loop, so they apply there; `saved` = the enclosing loop's list
function Printer:loopCarried(fctx, saved)
	local list = fctx.loopCarry
	fctx.loopCarry = saved
	fctx.closeLog = fctx.closeLog or {}
	for _, v in list do
		if not v.dead then
			v.dead = true
			table.insert(fctx.closeLog, v)
		end
	end
end

-- v16k fix_close (BZ): the scope end of a loop left only through `close(r); break` (an O2-inlined function's `return`
-- inside its loop: `MOVE result; CLOSEUPVALS L; JUMP past the loop`, L = that function's lowest captured local, declared
-- BEFORE the loop). Printer:block skips a close directly before `break` and Printer:freshLoopRegs does not count it at
-- loop entry (it ends variables from before the loop), so the variables it ends stayed live after the loop: the next
-- store to their register (Luau reuses it, e.g. for the next inlined call's result) was printed as an assignment to the
-- old by-reference-captured variable, which its closures then saw. Path-sensitive: only when no path reaches the code
-- after the loop without such a close -- the loop's own test cannot end it, and every `break` of the loop (also in
-- if-branches; not those of nested loops) directly follows a close -- are the variables at or above the highest of
-- those registers out of scope after the loop (logged like a `close` statement, so an enclosing if-branch can undo it)
function Printer:loopExitClose(s, fctx)
	if s.t == "while" then
		if constTruth(s.cond) ~= true then
			return
		end
	elseif s.t == "repeat" then
		if bit32.band(listExits(s.body), EXIT_NORMAL + EXIT_CONTINUE) ~= 0 and constTruth(s.cond) ~= false then
			return
		end
	else
		return
	end
	local R
	local function walk(list)
		for n, st in list do
			if st.t == "break" then
				local c = list[n - 1]
				if not (c and c.t == "close" and type(c.r) == "number") then
					return false
				end
				R = R and math.max(R, c.r) or c.r
			elseif st.t == "if" then
				if not walk(st.thenB) or (st.elseB and not walk(st.elseB)) then
					return false
				end
			end
		end
		return true
	end
	if not walk(s.body) or not R then
		return
	end
	fctx.closeLog = fctx.closeLog or {}
	for n = #fctx.scopes, 1, -1 do
		for r, v in fctx.scopes[n].vars do
			if r >= R and not v.dead then
				table.insert(fctx.closeLog, v)
				v.dead = true
			end
		end
	end
end

function Printer.undoIfBranch(branch, fctx, log, mark, ended, caps, capMark, joinedCaps)
	local captured = #caps > capMark
	if #log <= mark and not captured then
		return capMark, joinedCaps -- No exit analysis for branches without closes or captures.
	end
	local ex = listExits(branch)
	if captured then
		local later = bit32.band(ex, EXIT_NORMAL + EXIT_BREAK + EXIT_CONTINUE) ~= 0
		local last = #caps
		-- Compact loop-carried marks in place so an enclosing if can still undo them.
		for k = capMark + 1, last do
			local v = caps[k]
			if later and survivesIteration(fctx.blockStack, v.scope) then
				capMark += 1
				caps[capMark] = v
			else
				v.capturedVal = false
				if later then
					joinedCaps = joinedCaps or {}
					table.insert(joinedCaps, v)
				end
			end
		end
		for k = capMark + 1, last do
			caps[k] = nil
		end
	end
	local carry = bit32.band(ex, EXIT_BREAK + EXIT_CONTINUE) ~= 0 and fctx.loopCarry
	local reaches = bit32.band(ex, EXIT_NORMAL) ~= 0 or (bit32.band(ex, EXIT_BREAK + EXIT_CONTINUE) ~= 0 and not carry)
	for k = #log, mark + 1, -1 do
		local v = log[k]
		v.dead = false
		if reaches then
			table.insert(ended, v)
		end
		if carry then
			table.insert(carry, v)
		end
		log[k] = nil
	end
	return capMark, joinedCaps
end

-- v16j: an inner `if` whose hoisted registers all have a variable already declares nothing: it can be an
-- `elseif` too (`local kind` + `if .. then kind = .. elseif .. then kind = .. else kind = .. end`; style_names
-- SN021)
function Printer.elseifDeclaresNothing(st, fctx)
	for _, h in Printer.captureHoists(st, fctx) or EMPTY_LIST do
		if not fctx:activeVar(h.r) then
			return false
		end
	end
	return true
end

-- a live local captured by value is still the right variable if the loop never writes its register
function Printer.isReadOnlyCaptured(s, fctx, r)
	local v = fctx:lookup(r)
	if not (v and not v.dead and v.capturedVal) then
		return false
	end
	local insns = fctx.p.insns or EMPTY_LIST
	for n = Printer.insnsFrom(insns, s.s), #insns do -- v16k perf: only [s.s, s.m) (see Printer.insnsFrom)
		local i = insns[n]
		if i.pc >= s.m then
			break
		end
		if not i.dead then
			for _, w in i.writes do
				if w == r then
					return false
				end
			end
		end
	end
	return true
end

function Printer:prepareRepeat(s, fctx, out)
	local function hasContinue(list)
		for _, st in list do
			if st.t == "continue" then
				return true
			elseif st.t == "if" and (hasContinue(st.thenB) or (st.elseB and hasContinue(st.elseB))) then
				return true
			end
		end
		return false
	end
	if hasContinue(s.body) then
		local names = {}
		for r in summarize(s.cond).regs do
			if not fctx:activeVar(r) and not Printer.isReadOnlyCaptured(s, fctx, r) then
				local dn = fctx:debugName(r, s.pc - 1)
				local name = fctx:uniqueName(dn or "v", dn == nil)
				fctx:declare(r, name)
				table.insert(names, name)
			end
		end
		if #names > 0 then
			table.sort(names)
			self:line(out, fctx, "local " .. table.concat(names, ", "))
		end
	end
end

-- Both for headers leave the iterator scope open for Printer:stmt to print the body.
function Printer:beginNumericFor(s, fctx, out)
	local header = self:expr(s.start, fctx, 0) .. ", " .. self:expr(s.limit, fctx, 0)
	if not (s.step.t == "k" and s.step.kind == "number" and s.step.v == 1) then
		header ..= ", " .. self:expr(s.step, fctx, 0)
	end
	-- v16k fix-f (review R5 sibling): Luau -O2 unrolls a numeric `for` whose start, limit and step fold into
	-- numbers (Compiler.cpp tryCompileUnrolledFor: at most 25 iterations within a cost limit, loop variable never
	-- written) and binds the loop variable as a number constant in every copy of the body: `math.abs(i)`,
	-- `if i == 2 then 10 else 20` fold there. Iteration count and cost are not mirrored (unknown = may fold)
	local fixf = Printer.fixf
	local fixfUnroll = fixf.always -- review R6: the condition under which all three fold into numbers
	for _, b in { s.start, s.limit, s.step } do
		local c = fixf.number(fixf.fold(b, fctx))
		fixfUnroll = c and fixfUnroll and fixf.all(fixfUnroll, c)
	end
	-- v12: per-iteration scope reset happens before the loop variable exists (regress R012)
	self:freshLoopRegs(s.body, fctx, nil, s.s, s.m)
	fctx:pushScope()
	local name = fctx:debugName(s.reg, s.pc - 1, s.m)
	if not name then
		for _, cand in { "i", "j", "k", "l", "m", "n" } do
			if not fctx:isTaken(cand) then
				name = cand
				break
			end
		end
	end
	name = fctx:uniqueName(name or "i")
	local lv = fctx:declare(s.reg, name)
	-- v16k fix-f v4: always a number at run time (FORNPREP checks), untyped for Luau (Printer:fixfResolve)
	lv.fixfLoop = true
	lv.dgIterator = s.start.t == "k" and s.start.v == 1 and s.limit.t == "k"
		and s.limit.kind == "number" and s.limit.v <= 16 and s.step.t == "k" and s.step.v == 1
	if fixfUnroll then
		lv.fixfFolds = { N = fixfUnroll } -- v16k fix-f (review R5 sibling): a number constant per unrolled copy
		lv.fixfNaN = false -- v16k fix-f v3.4: never a NaN inside the body (a NaN start never enters the loop)
	end
	self:line(out, fctx, "for " .. name .. " = " .. header .. " do")
end

function Printer:beginGenericFor(s, fctx, out)
	local exprs = self:exprList(s.exprs, fctx)
	-- v12: before the loop variables are declared (regress R012)
	self:freshLoopRegs(s.body, fctx, nil, s.s, s.m)
	fctx:pushScope()
	local first = s.exprs[1]
	local isPairs, isIpairs = false, s.prep == OP.FORGPREP_INEXT
	local coll = first
	if first and first.t == "call" and first.fn and first.fn.t == "global" then
		if first.fn.name == "ipairs" then
			isIpairs = true
			coll = first.args[1]
		elseif first.fn.name == "pairs" then
			isPairs = true
			coll = first.args[1]
		end
	elseif first and first.t == "global" and first.name == "next" then
		isPairs = true
		coll = s.exprs[2]
	end
	local valueName = singular(coll and inferName(coll, fctx))
	if valueName then
		valueName = lowerFirst(valueName)
	end
	local loopInsn = fctx.p.code[s.loopPc]
	local names = {}
	-- v15d: a loop variable the body assigns to (`for _, v in pairs(t) do v = nil end`) is not "unused":
	-- naming it `_` / dropping it would print a misleading `_ = nil`
	local writtenInBody = {}
	local insns = fctx.p.insns or EMPTY_LIST
	-- v16k perf: only the instructions with s.pc < pc < s.loopPc (pcs are integers; see Printer.insnsFrom)
	for n = Printer.insnsFrom(insns, s.pc + 1), #insns do
		local i = insns[n]
		if i.pc >= s.loopPc then
			break
		end
		if not i.dead then
			for _, w in i.writes do
				writtenInBody[w] = true
			end
		end
	end
	for n, r in s.regs do
		local used = (loopInsn.defUses and loopInsn.defUses[r] and #loopInsn.defUses[r] > 0) or writtenInBody[r]
		local name = fctx:debugName(r, s.pc - 1, s.m)
		if not name then
			if not used then
				name = "_"
			elseif n == 1 and (#s.regs > 1 or isPairs or isIpairs
				or (#s.exprs == 1 and first and first.t ~= "call")) then
				-- v15: the only variable of `for k in pairs(t)` / `for k in t` is the key
				name = isIpairs and "i" or "k"
			elseif n == 2 or #s.regs == 1 then
				name = valueName or "v"
			else
				name = "v" .. n
			end
		end
		name = fctx:uniqueName(name)
		fctx:declare(r, name)
		table.insert(names, name)
	end
	-- v15: trailing unused variables carry no information (`for k, _ in pairs(t)` -> `for k in pairs(t)`);
	-- the iterator is still called the same way, only fewer results are kept
	local shown = #names
	while shown > 1 and names[shown] == "_" do
		shown -= 1
	end
	self:line(out, fctx, "for " .. table.concat(names, ", ", 1, shown) .. " in " .. exprs .. " do")
end

function Printer:stmt(s, fctx, out, isLast)
	fctx.seq = (fctx.seq or 0) + 1
	local t = s.t
	if t == "assign" then
		self:assign(s, fctx, out)
	elseif t == "callstmt" then
		local str = self:expr(s.call, fctx, 0)
		if string.sub(str, 1, 1) == "`" then
			str = "local _ = " .. str
			-- v16k read2: this unnamed declaration also occupies a local slot (R2).
			fctx:trackLocal({ declSeq = fctx.seq, scope = fctx.scopes[#fctx.scopes] })
		end
		self:line(out, fctx, guardLine(str))
	elseif t == "return" then
		local str = #s.values > 0 and ("return " .. self:exprList(s.values, fctx)) or "return"
		self:line(out, fctx, isLast and str or ("do " .. str .. " end"))
	elseif t == "break" or t == "continue" then
		self:line(out, fctx, isLast and t or ("do " .. t .. " end"))
	elseif t == "rebox" then
		self:line(out, fctx, s.box .. " = {v = " .. s.box .. ".v}")
	elseif t == "comment" then
		self.errors += 1
		self:line(out, fctx, "-- " .. s.text)
	elseif t == "close" then
		-- CLOSEUPVALS: locals >= r go out of scope (logged so sibling if-branches can undo it)
		fctx.closeLog = fctx.closeLog or {}
		for n = #fctx.scopes, 1, -1 do
			for r, v in fctx.scopes[n].vars do
				if r >= s.r then
					if not v.dead then
						table.insert(fctx.closeLog, v)
					end
					v.dead = true
				end
			end
		end
	elseif t == "if" then
		self:hoist(s, fctx, out)
		-- v16: an empty `if c then end` only evaluates c: `X or true`, `X and false` and `not X` have the same
		-- effects as X, so print the plain condition the source most likely had (`if v then end`)
		if #s.thenB == 0 and not s.elseB and s.cond then
			local c = s.cond
			local changed = true
			while changed do
				changed = false
				if c.t == "bin" and ((c.op == "or" and c.r.t == "k" and c.r.v == true)
					or (c.op == "and" and c.r.t == "k" and c.r.v == false)) then
					c, changed = c.l, true
				elseif c.t == "un" and c.op == "not" then
					c, changed = c.e, true
				end
			end
			if c ~= s.cond then
				s = table.clone(s)
				s.cond = c
			end
		end
		-- closes in one branch must not affect its sibling branches; after the if they all apply
		-- v16k fix_close: ... the closes of the branches that can reach the code after the if (EXIT_NORMAL): a branch
		-- that always leaves by return / break / continue never gets there, so a variable it closed is still live on
		-- the paths that do (its next store was declared as a new local the closures do not see; ledger AX). A branch
		-- that can leave by break / continue hands its closes to the enclosing loop (Printer:loopCarried)
		fctx.closeLog = fctx.closeLog or {}
		local log = fctx.closeLog
		local mark = #log
		local ended = {}
		-- DY: a capture in a copied return tail must not split sibling writes.
		-- Conditions run before their arms, so keep their captures outside the rollback.
		fctx.capLog = fctx.capLog or {}
		local caps = fctx.capLog
		self:line(out, fctx, "if " .. self:expr(s.cond, fctx, 0) .. " then")
		local capMark = #caps
		local joinedCaps
		-- v16k fix_scopes D2b: the pc range of the if-statement for the branches (otherWeb; nil without one)
		local rng = s.s and s.m and { s.s, s.m } or nil
		fctx.loopRange = rng
		self:nested(s.thenB, fctx, out)
		capMark, joinedCaps = Printer.undoIfBranch(s.thenB, fctx, log, mark, ended, caps, capMark, joinedCaps)
		local elseB = s.elseB
		while elseB and #elseB == 1 and elseB[1].t == "if" and Printer.elseifDeclaresNothing(elseB[1], fctx) do
			local e2 = elseB[1]
			self:line(out, fctx, "elseif " .. self:expr(e2.cond, fctx, 0) .. " then")
			capMark = #caps
			rng = e2.s and e2.m and { e2.s, e2.m } or nil
			fctx.loopRange = rng
			self:nested(e2.thenB, fctx, out)
			capMark, joinedCaps = Printer.undoIfBranch(e2.thenB, fctx, log, mark, ended, caps, capMark, joinedCaps)
			elseB = e2.elseB
		end
		if elseB and #elseB > 0 then
			self:line(out, fctx, "else")
			fctx.loopRange = rng
			self:nested(elseB, fctx, out)
			capMark, joinedCaps = Printer.undoIfBranch(elseB, fctx, log, mark, ended, caps, capMark, joinedCaps)
		end
		if joinedCaps then
			for _, v in joinedCaps do
				if not v.capturedVal then
					v.capturedVal = true
					table.insert(caps, v)
				end
			end
		end
		for _, v in ended do
			if not v.dead then
				v.dead = true
				table.insert(log, v)
			end
		end
		self:line(out, fctx, "end")
	elseif t == "while" then
		self:hoist(s, fctx, out)
		self:line(out, fctx, "while " .. self:expr(s.cond, fctx, 0) .. " do")
		self:freshLoopRegs(s.body, fctx, nil, s.s, s.m)
		local carry = fctx.loopCarry -- v16k fix_close: see Printer:loopCarried
		fctx.loopCarry = {}
		fctx.loopRange = { s.s, s.m } -- v16k fix_scopes D2b (otherWeb)
		self:nested(s.body, fctx, out)
		self:loopCarried(fctx, carry)
		self:loopExitClose(s, fctx) -- v16k fix_close (BZ): see Printer:loopExitClose
		self:line(out, fctx, "end")
	elseif t == "repeat" then
		self:hoist(s, fctx, out)
		self:prepareRepeat(s, fctx, out)
		self:line(out, fctx, "repeat")
		self:freshLoopRegs(s.body, fctx, s.condClose, s.s, s.m)
		local condStr
		local carry = fctx.loopCarry -- v16k fix_close: see Printer:loopCarried
		fctx.loopCarry = {}
		fctx.loopRange = { s.s, s.m } -- v16k fix_scopes D2b (otherWeb)
		self:nested(s.body, fctx, out, function()
			condStr = self:expr(s.cond, fctx, 0)
		end)
		self:loopCarried(fctx, carry)
		self:loopExitClose(s, fctx) -- v16k fix_close (BZ): see Printer:loopExitClose
		self:line(out, fctx, "until " .. condStr)
	elseif t == "fornum" then
		self:hoist(s, fctx, out)
		self:beginNumericFor(s, fctx, out)
		local carry = fctx.loopCarry -- v16k fix_close: see Printer:loopCarried
		fctx.loopCarry = {}
		fctx.loopRange = { s.s, s.m } -- v16k fix_scopes D2b (otherWeb)
		self:nested(s.body, fctx, out)
		self:loopCarried(fctx, carry)
		fctx:popScope()
		self:line(out, fctx, "end")
	elseif t == "forin" then
		self:hoist(s, fctx, out)
		self:beginGenericFor(s, fctx, out)
		local carry = fctx.loopCarry -- v16k fix_close: see Printer:loopCarried
		fctx.loopCarry = {}
		fctx.loopRange = { s.s, s.m } -- v16k fix_scopes D2b (otherWeb)
		self:nested(s.body, fctx, out)
		self:loopCarried(fctx, carry)
		fctx:popScope()
		self:line(out, fctx, "end")
	else
		self.errors += 1
		self:line(out, fctx, "-- unknown statement " .. tostring(t))
	end
end end --[[v16k integ: close R1]]

function Printer:newLocalName(fctx, r, pc, value, hint)
	local name = fctx:initDebugName(r, pc)
	if name then
		return fctx:uniqueName(name)
	end
	if fctx:discardLocal(r, pc) then
		return fctx:uniqueName("_") -- v16k read1: `local _, n = ...` (RD10)
	end
	if hint then
		return fctx:uniqueName(hint)
	end
	local inferred = value and inferName(value, fctx)
	if inferred then
		return fctx:uniqueName(inferred)
	end
	return fctx:uniqueName("v", true)
end

-- v16k fix_k (AP): does an expression contain a closure that captures register r BY VALUE?
do --[[v16k integ: open R2]] local function capturesByValue(x, r, seen)
	if type(x) ~= "table" then
		return false
	end
	seen = seen or {}
	if seen[x] then
		return false
	end
	seen[x] = true
	if x.t == "closure" and x.caps then
		for _, c in x.caps do
			if c.kind == "reg" and c.r == r and not c.ref then
				return true
			end
		end
	end
	for _, v in x do
		if type(v) == "table" and capturesByValue(v, r, seen) then
			return true
		end
	end
	return false
end

-- v16: does the write at pc start a different variable than `var` (another web of the same register)?
-- v16k fix_scopes D2b (review R6/R7): does every definition of r with pc in [s, m) belong to a web whose definitions
-- and uses all lie in [s, m)? (cached per register and range; a definition without a known span counts as leaving)
-- (a FuncCtx method, not a chunk-level local: the main chunk is at Luau's 200-local limit, lead rule 2026-11-03)
function FuncCtx:defsWithin(r, s, m)
	local p = self.p
	local cache = p.defsWithinCache
	if not cache then
		cache = {}
		p.defsWithinCache = cache
		local defs = {}
		for _, i in p.insns do
			if not i.dead then
				for _, w in i.writes do
					defs[w] = defs[w] or {}
					table.insert(defs[w], i.pc)
				end
			end
		end
		p.defPcs = defs
	end
	-- per register, then per range (numeric keys: no key string per call)
	local byReg = cache[r]
	if not byReg then
		byReg = {}
		cache[r] = byReg
	end
	local byS = byReg[s]
	if not byS then
		byS = {}
		byReg[s] = byS
	end
	local res = byS[m]
	if res == nil then
		res = true
		-- defPcs lists are in pc order (p.insns): the definitions in [s, m) are one run, found by binary search
		local list = p.defPcs[r] or EMPTY_LIST
		local lo, hi = 1, #list + 1
		while lo < hi do
			local mid = (lo + hi) // 2
			if list[mid] < s then
				lo = mid + 1
			else
				hi = mid
			end
		end
		for k = lo, #list do
			local q = list[k]
			if q >= m then
				break
			end
			local wlo, whi = p.webSpan(p.webOf(q, r))
			if not (wlo and whi and wlo >= s and whi < m) then
				res = false
				break
			end
		end
		byS[m] = res
	end
	return res
end
local function otherWeb(fctx, var, r, pc, values)
	local p = fctx.p
	local nested = false
	-- v16j: `var.initNil` (`local x` then `x = ...`: the nil is never read) only without debug info; with it, a write
	-- outside the live range of every debug local of r cannot assign the `local x` (two O2-inlined calls of
	-- `sum(t, init)`: the second call's table argument printed as `init = {4}`; style_names SN018)
	-- v16k fix_k (R7, a16): a by-reference capture keeps the write in the same variable only while it is open at
	-- the write (the cell is shared); a capture of an earlier, closed web of r does not (path-sensitive, not per
	-- register)
	-- v16k fix-f: the same rule (regress R4A_F1: a number temporary and a later captured object `o` shared one
	-- variable, Luau -O2 typed it a number and swapped `2 + v3`); p.capOpenAt also counts an unknown pc or a
	-- register whose captures are not tracked (only dead CAPTURE instructions) as shared (k-line port)
	if not (var and var.web and p.webOf and pc) or fctx.dispatch
		or (p.refCaptured and p.refCaptured[r] and (not p.capOpenAt or p.capOpenAt(r, pc)))
		or (var.initNil and not p.locvars) then
		return false
	end
	-- v16g: the new local is declared in the current scope and is only visible until that scope ends; in a nested
	-- block (loop body, if branch) a later read of the same web after the block would still see the old variable.
	-- Only the scope that declared the old variable is sure to enclose every later read (regress R045)
	if var.scope ~= fctx.scopes[#fctx.scopes] then
		-- v16k fix_scopes D2b: except in a loop body when every definition and use of the new web lies within the
		-- loop (pc range [s, m)): then no read after the body needs it (a value carried around the loop or out of
		-- it joins the web of a definition outside the loop). Without it, without debug info, the locals of a
		-- source block inside a loop reused dead locals of the enclosing scope and tied unrelated blocks into one
		-- scope (fuzz_scopes seed 3 O0g0: `v87 = tbl[56]` in a repeat body; > 200 locals)
		local rng = fctx.blockNode and fctx.blockNode.range
		local w = rng and p.webSpan and p.webOf(pc, r)
		local lo, hi
		if w then
			lo, hi = p.webSpan(w)
		end
		if not (lo and hi and lo >= rng[1] and hi < rng[2]) then
			return false
		end
		-- review R6/R7: and only when every other definition of r in [s, m) stays within [s, m) too. The new local
		-- hides var for the rest of the block, so a later write whose value leaves the block (R059: the last
		-- `acc = ...` of an if-branch, read after the if) would assign the new local instead of var
		if not fctx:defsWithin(r, rng[1], rng[2]) then
			return false
		end
		-- v16k fix_scopes D2b (k-line port): never for a register captured by reference anywhere in the function (the
		-- guard above refuses it only while a capture is open at the write): a nested new local could be captured
		-- itself while a write after the block, printed to the enclosing variable, must reach the same closure (as on
		-- the signed D2, whose guard refuses such registers outright)
		if p.refCaptured and p.refCaptured[r] then
			return false
		end
		nested = true
	end
	-- v16j: with debug info, a write while a debug local of r is live assigns that local: it never starts another
	-- variable, whatever the value looks like (`x = tmp` / `y = x` in a swap, a temporary moved into x at -O0;
	-- style_names SN001-SN005). (Checked before the value walks below: every check up to the web test only rejects,
	-- and none has side effects, so their order does not change the result.)
	if liveLocvar(p, r, pc) then
		return false
	end
	-- `x = x + 1`: the new value reads the old one -> an update of the same variable
	-- v16k fix_k (AP): not when the value captures r BY VALUE: Luau copies a local into a closure only when that local
	-- is never assigned again, so this write starts another variable (two O2-inlined IIFEs reusing one temporary:
	-- `cap` captured by the first closure, then that closure moved into the same register; regress RAP1)
	-- Lifting records every by-value register capture, including closures inside value regions.
	-- A discarded lift can only leave an extra candidate for the exact expression check.
	local captured = values and p.valueCaptured and p.valueCaptured[r] and capturesByValue(values, r)
	if not captured and values and MENTIONS_REG and MENTIONS_REG(values, r) then
		return false
	end
	local w = p.webOf(pc, r)
	-- v16k fix_k (AP, a15): a value that captures r BY VALUE proves the old variable is never assigned again, so the
	-- write starts another variable even when a loop contains both webs (the forced printer's `while true do` shape
	-- re-decompiled: gen_r5d's forced -> normal round trip)
	-- v16k fix_scopes D2b: second result -- the new local is declared in a block nested in var's scope (var stays
	-- alive after that block, review R6); also for the capture-by-value return (port)
	if captured then
		return w ~= nil and w ~= var.web, nested
	end
	return w ~= nil and w ~= var.web and p.websSequential(var.web, w), nested
end
local function noteWeb(fctx, r, pc, value)
	local var = fctx:lookup(r)
	if var and fctx.p.webOf and pc then
		var.web = fctx.p.webOf(pc, r)
		var.initNil = value and value.t == "k" and value.kind == "nil" or nil
	end
end

-- #257: the new local hides the enclosing variable for the rest of the block, so every LATER definition of r printed in
-- that block assigns the new local (or a further split of it) too. If one of those definitions is read outside the
-- block, the enclosing variable never receives its value and the read after the block sees an older one. Happens when
-- Structurer:stageForward splits one source block into sibling `if flag then` blocks: fuzz_r3b 701034 (`nan35` read in
-- the next staged block printed as `h15_b`) and 701468 (the hoisted `h10_a` read nil). True if such a definition exists.
local function laterDefEscapes(p, r, pc, inside)
	for b in inside do
		for _, j in b.insns do
			if j.pc > pc and not j.dead and j.defUses and table.find(j.writes or EMPTY_LIST, r) then
				for _, u in j.defUses[r] or EMPTY_LIST do
					local ub = p.blockOf[u]
					if not (ub and inside[ub]) then
						return true
					end
				end
			end
		end
	end
	return false
end

-- v16k read1 (bug AH): the write s (at pc) starts a new debug local of r inside a block nested in the one that declared
-- the variable bound to r. The new local is visible only in this block, so the split is safe only if no read after
-- this block can see the written value: every use of the definition (reaching-definition chains: def-clear paths)
-- lies in a basic block printed in the rest of this block -- the blocks of its remaining statements and every block
-- of the constructs among them; in the definition's own block only after it -- and no closure shares r (a
-- by-reference capture open at the write, or made in those blocks, could see writes printed after this block). A
-- read through a loop back edge (before the write), past the block's end (a break / jump, a loop condition) or in
-- another branch is not in those blocks. Otherwise Printer:assign keeps the enclosing variable (`v = value`).
local function splitStaysInBlock(fctx, r, pc, s)
	local p = fctx.p
	local i = p.code[pc]
	local frame = fctx.blockStack and fctx.blockStack[#fctx.blockStack]
	if not (i and not i.dead and i.defUses and p.blockOf and p.blocks and frame and frame.stmts[frame.index] == s) then
		return false
	end
	if p.captureOpenAt and p.captureOpenAt(r, pc) then
		return false
	end
	local inside = {}
	for k = frame.index, #frame.stmts do
		local st = frame.stmts[k]
		if type(st.s) == "number" and type(st.m) == "number" then
			for _, b in p.blocks do
				if b.start >= st.s and b.start < st.m then
					inside[b] = true
				end
			end
		end
		local b = type(st.pc) == "number" and p.blockOf[st.pc]
		if b then
			inside[b] = true
		end
	end
	local own = p.blockOf[pc]
	for _, u in i.defUses[r] or EMPTY_LIST do
		local b = p.blockOf[u]
		if not (b and inside[b]) or (b == own and u <= pc) then
			return false
		end
	end
	if laterDefEscapes(p, r, pc, inside) then
		return false
	end
	for b in inside do
		for _, j in b.insns do
			if (j.op == OP.CAPTURE and j.a == 1 and j.b == r) or (j.capRefs and j.capRefs[r]) then
				return false
			end
		end
	end
	return true
end

-- v16k read1 (bug AH): does a construct being printed around the current block -- up to the one in the scope that
-- declared var -- carry a value of r out through var? Its hoist list names r: a definition of r inside it is read
-- after it, and Printer:hoist declared nothing because var was active. Then var must stay assignable in the rest of
-- that construct (AH: a split in one branch marked var dead and the sibling branches' writes became block locals).
-- Without such a construct, a dead var only makes later writes declare their own locals (k5's behaviour, kept).
local function carriesOut(fctx, var, r)
	local frames = fctx.blockStack
	if not frames then
		return true
	end
	for k = #frames - 1, 1, -1 do
		local f = frames[k]
		for _, h in f.hoist or EMPTY_LIST do
			if h.r == r then
				return true
			end
		end
		if f.scope == var.scope then
			return false
		end
	end
	return false
end

-- v16k read2 BT: g2 distinguishes an empty declaration from a literal initialized before its local starts.
function Printer:emptyCtorBinding(fctx, r, pc)
	local p = fctx.p
	local ins = pc and p.code[pc]
	if not (p.locvars and ins and ins.op == OP.NEWTABLE) then
		return false
	end
	local nextPc = pc + ins.size
	local lv = liveLocvar(p, r, nextPc)
	return lv ~= nil and lv.startpc == nextPc
end

-- DG: only optimized bytecode tells us that a zero-sized NEWTABLE was not
-- predicted. At O0 even a single local has zero operands. In particular R19's
-- folded key and its second table must both follow the target optimization.
-- Use positive evidence, not the absence of imports or integer literals.
local optimizedOps = {}
for _, name in { "GETIMPORT", "GETTABLEN", "SETTABLEN", "ADDK", "SUBK", "MULK", "DIVK", "MODK", "POWK", "IDIVK",
	"ANDK", "ORK", "SUBRK", "DIVRK", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS", "FASTCALL", "FASTCALL1",
	"FASTCALL2", "FASTCALL2K", "FASTCALL3", "FORGPREP_NEXT", "FORGPREP_INEXT", "DUPCLOSURE" } do
	optimizedOps[OP[name]] = true
end

local function optimizedInput(chunk)
	if chunk.dgOptimized ~= nil then
		return chunk.dgOptimized
	end
	for _, p in chunk.protos do
		local code = p.origCode or p.code
		for _, i in code do
			local optimized = optimizedOps[i.op]
			if i.op == OP.LOADN then
				-- O0 also emits LOADN 1 for a numeric for's default step.
				local nextOp = code[i.pc + i.size]
				optimized = not (i.d == 1 and nextOp and nextOp.op == OP.FORNPREP and nextOp.a == i.a - 1)
			end
			if optimized then
				chunk.dgOptimized = true
				return true
			end
		end
	end
	chunk.dgOptimized = false
	return false
end

-- BT: at g1 a single line suggests a split literal. Keep its padding because
-- O0 cannot predict the hash size from stores after an empty initializer.
function Printer:singleLineSplitTable(p, r, pc, last)
	if not (p.lines and not p.locvars and pc and last and last > pc and optimizedInput(self.chunk)) then
		return false
	end
	local code = p.origCode or p.code
	local alloc, store = code[pc], code[last]
	if not (alloc and alloc.op == OP.NEWTABLE and alloc.a == r and store and store.b == r
		and (store.op == OP.SETTABLEKS or store.op == OP.SETTABLE)) then
		return false
	end
	local line = p.lines[pc]
	local q = pc + alloc.size
	while q <= last do
		if not code[q] or p.lines[q] ~= line then
			return false
		end
		q += code[q].size
	end
	return true
end

-- At the local limit, print `a, b = f()` instead of declaring two result slots
-- and moving them into existing locals. Keep each destination's own definition pc.
function Printer:joinResultMoves(fctx, stmts, n)
	local s, p = stmts[n], fctx.p
	local call = p.code[s.pc]
	if fctx.dispatch or not (call and call.op == OP.CALL and call.c == 3 and call.defUses and stmts[n + 2]) then
		return nil
	end
	local active = 0
	for _, scope in fctx.scopes do
		active += #(scope.list or EMPTY_LIST)
	end
	if active + 2 <= LOCAL_LIMIT then
		return nil
	end
	local targets, pcs = {}, {}
	local pc = s.pc + call.size
	for k = 1, 2 do
		local st, move = stmts[n + k], p.code[pc]
		if not (move and move.op == OP.MOVE and st.pc == pc and st.t == "assign"
			and #st.targets == 1 and st.targets[1].t == "reg" and st.targets[1].r == move.a
			and #st.values == 1 and st.values[1].t == "reg" and st.values[1].r == move.b) then
			return nil
		end
		local r, dest = move.b, move.a
		local slot = r - call.a + 1
		local uses, defs = call.defUses[r], move.useDefs and move.useDefs[r]
		if not (s.targets[slot] and s.targets[slot].t == "reg" and s.targets[slot].r == r
			and uses and #uses == 1 and uses[1] == pc and defs and #defs == 1 and defs[1] == s.pc)
			or targets[slot] or fctx:activeVar(r) or liveLocvar(p, r, pc)
			or (p.captureOpenAt and p.captureOpenAt(r, s.pc)) then
			return nil
		end
		local var = fctx:activeVar(dest)
		if dest >= call.a or not var or fctx:freshDebugLocal(dest, pc, var)
			or otherWeb(fctx, var, dest, pc, st.values) then
			return nil
		end
		targets[slot], pcs[slot] = st.targets[1], pc
		pc += move.size
	end
	if targets[1].r == targets[2].r then
		return nil
	end
	return { t = "assign", targets = targets, values = s.values, pc = s.pc, movePcs = pcs }
end

-- TableShape follows the declared local, even across reassignment and nested
-- functions. Keep the output index stable until the root inserts its wraps.
function Printer:dgCandidate(out, var, rhs)
	self.dgPending = self.dgPending or {}
	local pending = self.dgPending[out] or {}
	self.dgPending[out] = pending
	pending[#out] = var
	var.dgRhs = rhs
end

function Printer:dgResolve(out)
	local pending = self.dgPending[out]
	if not pending then return end
	self.dgPending[out] = nil
	for line, var in pending do
		if not var.dgStore and not self.dgUncertain then
			out[line] = string.sub(out[line], 1, -#var.dgRhs - 3) .. var.dgRhs
		end
		var.dgRhs = nil
	end
end

function Printer:dgTarget(tg, fctx)
	if tg.t ~= "index" or (tg.obj.t ~= "reg" and tg.obj.t ~= "upval") then return end
	local var = Printer.fixf.var(tg.obj, fctx)
	if not var then
		self.dgUncertain = true
	elseif var.dgRhs and not var.dgStore then
		local key = tg.key
		if key.t == "k" then
			var.dgStore = (key.kind == "string" and isIdent(key.v)) or (key.kind == "number" and key.v == 1)
		elseif key.t == "reg" or key.t == "upval" then
			local iterator = Printer.fixf.var(key, fctx)
			var.dgStore = not iterator or iterator.dgIterator
		end
	end
end

-- v16k read2: a missing duplicate must not overwrite an already written field with a
-- placeholder. Allocate the complete live template first, then replay the real prefix (R1/R4).
function Printer:replayTemplate(s, fctx, out, r, v, var)
	local replay = false
	local written, left = {}, {}
	for _, it in v.items do
		if it.k and it.k.t == "k" then
			written[it.k.v] = true
			left[it.k.v] = (left[it.k.v] or 0) + 1
		end
	end
	for _, key in v.templateKeys do
		if (left[key.v] or 0) > 0 then
			left[key.v] -= 1
		elseif written[key.v] then
			replay = true
		end
	end
	if not replay then
		return false
	end
	local allocation = table.clone(v)
	allocation.items = {}
	allocation.localDecl = not var or nil
	local value = self:expr(allocation, fctx, 0)
	if var then
		var.lastUse = fctx.seq
		self:fixfAssign(var, allocation, fctx) -- v16k fix-f (k-line port): read2's replay writes the local
		noteWeb(fctx, r, s.pc, v)
		self:line(out, fctx, var.name .. " = " .. value)
	else
		local name = self:newLocalName(fctx, r, s.pc, v)
		var = fctx:declare(r, name)
		noteWeb(fctx, r, s.pc, v)
		self:line(out, fctx, "local " .. name .. " = " .. value)
	end
	for _, it in v.items do
		var.lastUse = fctx.seq
		self:line(out, fctx, var.name .. "[" .. self:expr(it.k, fctx, 0) .. "] = " .. self:expr(it.v, fctx, 0))
	end
	return true
end

function Printer:declareClosure(s, fctx, out, r, v)
	local selfRef = false
	local oldRef = false -- v16k fix_k (AP)
	for _, c in v.caps do
		if c.kind == "reg" and c.r == r then
			selfRef = true
			-- v16k fix_k (AP): made in another register and moved into r (MOVE coalescing of an O2-inlined
			-- call): it captured r's previous value, not itself -- print the body before declaring the local
			if v.dest and v.dest ~= r then
				oldRef = true
			end
		end
	end
	local p = self.chunk.protos[v.proto]
	-- v16k fix_p (DL): an inlined parameter's debug local must not rename the original function.
	local debugName = fctx:initDebugName(r, s.pc)
	local name = sanitize(p.debugname, true) or debugName
	-- v16k fix_p (DL R23): keep the old written binding when renaming would enable O2 inlining.
	-- Compare its final name: uniqueness or the receiver rule can already recover the proto name.
	local protect = selfRef and debugName ~= nil and debugName ~= name
	if protect then
		protect = not self:namedDef(p, fctx:closureName(debugName, p, r, v.bindPc))
	end
	name = fctx:closureName(name, p, r, v.bindPc)
	-- v16: `local function f` for every closure stored in a new local (same behaviour as
	-- `local f = function` unless the body refers to f, and the name is unique so it cannot)
	if not oldRef then
		local declared = fctx:declare(r, name)
		declared.inlineProto = v.proto -- v16k deinline2 BQ: watch this exact lexical binding for later writes.
		fctx:bindClosure(v, declared) -- v16j: record this local function's definition (regress R3B_B1a)
		noteWeb(fctx, r, s.pc, v)
		-- v16k read1 (CP): `local function f` names the function f (Printer:namedDef); an anonymous original is
		-- `local f = function`, or `local f` + `f = function` when the body refers to f (only `local function`
		-- puts f in scope inside its own body; Luau inlines neither less nor more: `local f = function` is
		-- inlined like `local function f`, `local f; f = function` never, like the original's assignment)
		if self:namedDef(p, name) then
			if protect then
				self:line(out, fctx, "local " .. name)
				self:line(out, fctx, self:closure(v, fctx, "function " .. name))
			else
				self:line(out, fctx, self:closure(v, fctx, "local function " .. name))
			end
		elseif selfRef then
			self:line(out, fctx, "local " .. name)
			self:line(out, fctx, self:closure(v, fctx, name .. " = function"))
		else
			self:line(out, fctx, self:closure(v, fctx, "local " .. name .. " = function"))
		end
		return
	end
	local str = self:closure(v, fctx, nil)
	fctx:declare(r, name)
	noteWeb(fctx, r, s.pc, v)
	self:line(out, fctx, "local " .. name .. " = " .. str)
end

function Printer:replayNamedPrefix(s, fctx, out, r, v)
	local ok, seen, namedPrefix = true, {}, true
	for _, it in v.items do
		if it.positional or not (it.k and it.k.t == "k" and it.k.kind == "string" and isIdent(it.k.v))
			or seen[it.k.v] or MENTIONS_REG(it, r) then
			ok = false
			break
		end
		seen[it.k.v] = true
		namedPrefix = namedPrefix and it.storeOp == OP.SETTABLEKS
	end
	-- v16k read2 BT: stripped optimized NEW5 twins are indistinguishable; prefer their natural source.
	-- O0 stores and g2 local ranges retain the distinguishable literal form.
	if ok and (self:emptyCtorBinding(fctx, r, s.pc)
		or (not fctx.p.locvars and (self.tableHints or namedPrefix)))
		and encodedHashSize(#v.items) < v.ntB
		and encodedHashSize(#v.items + (v.predLocalHash or 0)) == v.ntB
		and not self:singleLineSplitTable(fctx.p, r, s.pc, v.lastNamedHashPc) then
		local name = self:newLocalName(fctx, r, s.pc, v)
		fctx:declare(r, name)
		noteWeb(fctx, r, s.pc, v)
		self:line(out, fctx, "local " .. name .. " = {}")
		fctx:noteRef(name) -- v16k fix_scopes D1
		self.chunk.btTargetFollowing = true -- v16k read2 R29: this replay relies on target-level prediction.
		for _, it in v.items do
			if it.v.t == "closure" then
				-- v16k read1 (CP): the named form only where the constructor field named the function too
				local head = "function " .. name .. "." .. it.k.v
				if not self:namedDef(self.chunk.protos[it.v.proto], it.k.v) then
					head = name .. "." .. it.k.v .. " = function"
				end
				self:line(out, fctx, self:closure(it.v, fctx, head))
			else
				self:line(out, fctx, name .. "." .. it.k.v .. " = " .. self:expr(it.v, fctx, 0))
			end
		end
		return true
	end
	return false
end

function Printer:assignFunctionPath(tg, v, fctx, out)
	local p = self.chunk.protos[v.proto]
	-- v16k read1 (CP): `function g()` / `function a.b()` / `function a:b()` name the function g / b; an anonymous
	-- original is stored (`a.b = function`, no `:` sugar)
	local named = self:namedDef(p, tg.t == "global" and tg.name or tg.key.v)
	local selfMethod = false
	if named and tg.t == "index" and p.numparams >= 1 and p.locvars then
		local startPc = paramStartPc(p) -- v16k read1: `function Signal:Fire(...)` (RD3)
		for _, lv in p.locvars do
			if lv.reg == 0 and lv.startpc == startPc and lv.name == "self" then
				selfMethod = true
			end
		end
	end
	-- v16k read1: explicit parameters (the first one named by uniqueName: self2) when code inside the method could
	-- mean another `self` (a global, an enclosing closure variable reached by a de-inlined call; review R1, R2)
	if selfMethod and methodSelfConflict(self, p, fctx) then
		selfMethod = false
	end
	-- v16k fix-self: a capture printed `self` would mean the method's own self: read it through an alias local
	-- declared here, or drop the sugar (regress R4B_self_alias_*, R4B_FS*)
	local rename = nil
	if selfMethod then
		rename = self:selfAliases(v, p, fctx, out)
		if not rename then
			selfMethod = false
		end
	end
	local path = self:expr(tg, fctx, 0)
	if self.dgPending then self:dgTarget(tg, fctx) end
	if not named then
		self:line(out, fctx, self:closure(v, fctx, path .. " = function"))
		return
	end
	if selfMethod then
		path = string.gsub(path, "%.([A-Za-z0-9_]+)$", ":%1")
	end
	self:line(out, fctx, self:closure(v, fctx, "function " .. path, selfMethod, rename or nil))
end

function Printer.classifyTargets(s, fctx, targets)
	local allNew, anyNew = true, false
	-- A nested target needs a declaration even though its enclosing variable stays active.
	-- Keep these target keys separate from the register-keyed `fresh` variables below.
	local nestedNew = {}
	for n, tg in targets do
		local av = tg.t == "reg" and fctx:activeVar(tg.r)
		if av then
			local other, nested = false, false
			if not av.capturedVal then
				other, nested = otherWeb(fctx, av, tg.r, s.movePcs and s.movePcs[n] or s.pc, s.values)
			end
			if av.capturedVal or other then
				if nested then -- v16k fix_scopes D2b (review R6): a nested new local only hides av in its block
					nestedNew[tg] = true
				else
					av.dead = true
				end
				av = nil
			end
		end
		if tg.t == "reg" and not av then
			anyNew = true
		else
			allNew = false
		end
	end
	return allNew, anyNew, nestedNew
end

function Printer:declareTargets(s, fctx, out, targets, values, valueStr)
	local names = {}
	-- v16j: `local success, result = pcall(...)` / `local hit, position = workspace:FindPartOnRay(...)`
	local multi = #targets > 1 and #values == 1 and multiNames(values[1]) or nil
	local vars = {}
	-- v16k fix-f: Luau types the n-th local by the n-th value (a call only its first local); before they exist
	local fxs = {}
	for n in targets do
		fxs[n] = self:fixfInit(values[n], fctx)
	end
	for n, tg in targets do
		names[n] = self:newLocalName(fctx, tg.r, s.pc, #targets == 1 and values[1] or nil, multi and multi[n])
		vars[n] = fctx:declare(tg.r, names[n])
		noteWeb(fctx, tg.r, s.pc, #targets == 1 and values[1] or nil)
		names[n] ..= self:fixfMark(vars[n], fxs[n])
	end
	-- v16k read1 (C4, #62): `local a, b` for `local a, b = nil, nil` (marker \17: see the single-target case)
	local allNil = #values == #targets
	for _, v in values do
		if not (v.t == "k" and v.kind == "nil") then
			allNil = false
			break
		end
	end
	self:line(out, fctx, "local " .. table.concat(names, ", ") .. " = " .. valueStr .. (allNil and "\17" or ""))
	self:noteHoistable(fctx, out, vars, values) -- v16k fix_scopes D1: may move before a wrap (case R)
end

function Printer:assign(s, fctx, out)
	local targets, values = s.targets, s.values
	-- v16k fix_wx: later writes, including nested functions, invalidate earlier builtin assumptions.
	for _, target in targets do
		self:fixfLibWrite(target)
	end
	if #targets == 1 and targets[1].t == "reg" then
		local r = targets[1].r
		local v = values[1]
		local var = fctx:activeVar(r)
		if var and var.capturedVal then
			var = nil
		end
		if var then
			local other, nested = otherWeb(fctx, var, r, s.pc, s.values)
			-- Sequential unsized tables before the first capture can share one local.
			-- Never hoist an empty constructor or merge across a branch or loop.
			if other and not nested and var.reusableTable and v.t == "table" and #v.items == 0
				and v.ntB == 0 and v.ntAux == 0 and fctx.p.blockOf[s.pc] == fctx.p.blocks[1]
				and #fctx.p.blocks[1].preds == 0 then
				if fctx.p.ctorSkip and fctx.p.ctorSkip.reuseTables then
					other = false
				else
					fctx.splitTable = true
				end
			end
			if other then
				if not nested then -- v16k fix_scopes D2b (review R6): a nested new local only hides var in its block
					var.dead = true
				end
				var = nil
			end
		end
		if var and fctx:freshDebugLocal(r, s.pc, var) then
			if var.scope == fctx.scopes[#fctx.scopes] or not carriesOut(fctx, var, r) then
				var.dead = true
				var = nil
			elseif splitStaysInBlock(fctx, r, s.pc, s) then
				-- v16k read1 (bug AH): the new local only hides var in this block; var stays alive for the code
				-- after it (marking it dead leaked: a sibling branch declared block locals for writes that a read
				-- after the construct takes from var). Not safe -> var is assigned (splitStaysInBlock)
				var = nil
			end
		end
		if var and var.inlineProto then
			-- v16k deinline2 BQ: a later assignment makes even an earlier local-function binding non-constant.
			self:refuseInlineSites(self.chunk.inlineUsers[var.inlineProto])
			self:refuseInlineSites(self.chunk.inlineLiterals[var.inlineProto])
			var.inlineProto = nil
		end
		-- v16k read2 BT: Luau predicts an empty local initializer, never a reassignment.
		-- Preserve the natural module form only when its identifier stores reproduce both sizes (R19).
		if not var and not fctx.dispatch and v.t == "table" and #v.items == 0 and v.seedKey
			and v.ntB and v.ntB > 0
			and encodedHashSize(v.predLocalHash or 0) == v.ntB and (v.predLocalArr or 0) == (v.ntAux or 0)
			and Printer.shapeArrayExact(v) and not v.predUnmodeled
			and (self:emptyCtorBinding(fctx, r, s.pc) or (not fctx.p.locvars
				and (self.tableHints or v.seedOp == OP.SETTABLEKS or v.seedOp == OP.SETTABLEN))) then
			v = table.clone(v)
			v.localPrediction = true
		end
		if v.t == "table" and v.templateKeys and #v.items < #v.templateKeys then
			if self:replayTemplate(s, fctx, out, r, v, var) then
				return
			end
		end
		if var then
			var.lastUse = fctx.seq -- v13b: the existing variable's name is printed below
			fctx:noteRef(var.name) -- v16k fix_scopes D1
			if var.web and fctx.p.webOf and s.pc then
				var.web = fctx.p.webOf(s.pc, r) -- v16: the variable now holds this definition
			end
			self:fixfAssign(var, v, fctx) -- v16k fix-f
			if v.t == "bin" and COMPOUND[v.op] and v.l.t == "reg" and v.l.r == r then
				-- v16k read1 (C4, #62): Luau parses `x op= exp` with a whole expression on the right (x op (exp)): no
				-- parentheses around it (`x += (a + b)` printed for `x += a + b`)
				self:line(out, fctx, var.name .. " " .. v.op .. "= " .. self:expr(v.r, fctx, 0))
				return
			end
			if v.t == "closure" then
				fctx:bindClosure(v, var) -- v16j: also bind predeclared dispatch registers (regress R3B_B1b)
				-- v16k read1 (CP): `function f` names the function f; any other original is assigned (`f = function`)
				local head = "function " .. var.name
				if not self:namedDef(self.chunk.protos[v.proto], var.name) then
					head = var.name .. " = function"
				end
				self:line(out, fctx, self:closure(v, fctx, head))
				return
			end
			self:line(out, fctx, var.name .. " = " .. self:expr(v, fctx, 0))
			return
		end
		if v.t == "closure" then
			self:declareClosure(s, fctx, out, r, v)
			return
		end
		-- v16k read2 BT: only printed identifier fields fund an exact natural module allocation (R19).
		if v.t == "table" and v.ntB and v.ntB > 0 and (v.ntAux or 0) == 0 and #v.items > 0
			and not fctx.dispatch and v.predExtra ~= nil and (v.predLocalArr or 0) == 0 and Printer.shapeArrayExact(v)
			and not v.predUnmodeled then
			if self:replayNamedPrefix(s, fctx, out, r, v) then
				return
			end
		end
		-- v16k read2 BT: non-identifier stores cannot fund a natural empty replay (NEW5).
		-- v16k read2 R29: mark only a real single-local initializer; reassignments do not get table prediction.
		local predicted = v.t == "table" and v or nil
		local predictedCall = v.t == "call" and v.fn and v.fn.t == "global" and v.fn.name == "setmetatable"
			and #v.args == 2 and v.args[1].t == "table"
		if predictedCall then
			predicted = v.args[1]
		end
		-- v16k read2 R29: a newly printed local is predicted even inside a dispatcher; reused registers are not.
		if predicted and #predicted.items == 0
			and ((predicted.btPredHash or 0) > 0 or (predicted.btPredArr or 0) > 0) then
			predicted = table.clone(predicted)
			predicted.btNaturalInit = true
			if predictedCall then
				v = table.clone(v)
				v.args = table.clone(v.args)
				v.args[1] = predicted
			else
				v = predicted
			end
		end
		local str = self:expr(Printer.declTable(v), fctx, 0)
		-- TableShape counts later stores only for a single bare initializer.
		-- Group the RHS rather than rejoining unrelated locals or changing scope.
		-- functionBody records prediction on the table, including setmetatable's
		-- first argument. At O0 a shared debug start proves either local order.
		local dgRhs
		if not fctx.dispatch and predicted and predicted.ntB == 0 and predicted.ntAux == 0
			and #predicted.items == 0 and not predicted.dgBare then
			local p = fctx.p
			local i = s.pc and p.code[s.pc]
			-- Stripped O0 cannot distinguish one local from a split declaration.
			-- Both accept the input's unpredicted size unless a keyed constructor
			-- elsewhere may follow the target level instead (R19).
			if (not p.locvars and not self.chunk.dgVariableKey) or optimizedInput(self.chunk)
				or (p.locvars and i and FuncCtx.multiLocalStart(p, r, s.pc + i.size, true)) then
				dgRhs = str
				str = "(" .. str .. ")"
			end
		end
		local fx = self:fixfInit(v, fctx) -- v16k fix-f: typed before the new local exists
		local name = self:newLocalName(fctx, r, s.pc, v, s.localHint)
		local declared = fctx:declare(r, name)
		if v.t == "table" and #v.items == 0 and v.ntB == 0 and v.ntAux == 0
			and not fctx.p.locvars and fctx.p.refCaptured[r] then
			declared.reusableTable = true
		end
		noteWeb(fctx, r, s.pc, v)
		-- v16k fix_k (CR): a definition read by a power as a run-time value (Lifter:bindNonConst): written after its
		-- declaration, the local is no compile-time constant the recompiler could fold
		local nc = fctx.p.nonConstDefs
		if nc and s.pc and nc[s.pc] and Lifter.mayFold(v) then
			self:line(out, fctx, "local " .. name)
			fctx:noteRef(name)
			self:line(out, fctx, name .. " = " .. str)
			return
		end
		-- v16k read1 (C4, #62): `local fib` for `local fib = nil` (the same LOADNIL / constant-nil local in Luau). The
		-- line keeps ` = nil` plus the marker \17 until the chunk is printed, so fix_scopes' D1 planner records and
		-- hoists it exactly as before; Printer:nilDeclResolve then drops ` = nil` where it is still a declaration
		local nilMark = (v.t == "k" and v.kind == "nil") and "\17" or ""
		self:line(out, fctx, "local " .. name .. self:fixfMark(declared, fx) .. " = " .. str .. nilMark)
		if dgRhs then self:dgCandidate(out, declared, dgRhs) end
		self:noteHoistable(fctx, out, { declared }, values) -- v16k fix_scopes D1: may move before a wrap (case R)
		return
	end

	-- function a.b.c() / function a:b() sugar
	if #targets == 1 and values[1].t == "closure" and targets[1].t ~= "reg" and self:isFuncPath(targets[1]) then
		self:assignFunctionPath(targets[1], values[1], fctx, out)
		return
	end

	local valueStr
	if #targets == 1 and #values == 1 then
		valueStr = self:expr(values[1], fctx, 0)
	else
		valueStr = self:exprList(values, fctx)
	end
	local allNew, anyNew, nestedNew = Printer.classifyTargets(s, fctx, targets)
	if allNew then
		self:declareTargets(s, fctx, out, targets, values, valueStr)
		return
	end
	local fresh = {} -- v16k read1: the variables declared just below (FuncCtx:activeVar hides a `_` one; RD10)
	if anyNew then
		local names = {}
		for _, tg in targets do
			if tg.t == "reg" and (nestedNew[tg] or not fctx:activeVar(tg.r)) then
				local name = self:newLocalName(fctx, tg.r, s.pc, nil)
				fresh[tg.r] = fctx:declare(tg.r, name)
				table.insert(names, name)
			end
		end
		self:line(out, fctx, "local " .. table.concat(names, ", "))
	end
	local ts = {}
	for n, tg in targets do
		if tg.t == "reg" then
			local var = fctx:activeVar(tg.r) or fresh[tg.r]
			if var then
				if var.inlineProto then
					-- v16k deinline2 BQ: multiple-assignment writes also invalidate a constant function binding.
					self:refuseInlineSites(self.chunk.inlineUsers[var.inlineProto])
					self:refuseInlineSites(self.chunk.inlineLiterals[var.inlineProto])
					var.inlineProto = nil
				end
				var.lastUse = fctx.seq
				if var.web and fctx.p.webOf and s.pc then
					var.web = fctx.p.webOf(s.movePcs and s.movePcs[n] or s.pc, tg.r)
				end
				self:fixfAssign(var, values[n], fctx) -- v16k fix-f (past the values: nil or more results)
			end
			ts[n] = var and var.name or ("__R" .. tg.r)
			fctx:noteRef(ts[n]) -- v16k fix_scopes D1
		else
			if tg.t == "upval" then
				self:fixfAssign(fctx.fixfUp and fctx.fixfUp[tg.i], values[n], fctx) -- v16k fix-f: the outer local
			end
			ts[n] = self:expr(tg, fctx, 0)
		end
	end
	if #targets == 1 and #values == 1 then
		local v = values[1]
		-- (v16i: the target's own read may run __index -- the same in both forms; only its object and key
		-- expressions are evaluated once by `+=` but twice by the plain form)
		local tg1 = targets[1]
		local tgSide = tg1.t == "index" and (summarize(tg1.obj).side or summarize(tg1.key).side)
		-- v16k fix-f CL-g: read2's RD6 puts ONE object node into both the target and the operand (the bytecode's
		-- single evaluation, which only `+=` prints; the plain form would evaluate it twice): since CL-g its read
		-- may run code (a standard name's getter) -- still one evaluation (style S016_RD6; regress CLG05)
		if tgSide and v.t == "bin" and v.l.t == "index" and rawequal(v.l.obj, tg1.obj)
			and not summarize(tg1.key).side then
			tgSide = false
		end
		if v.t == "bin" and COMPOUND[v.op] and eqExpr(v.l, tg1) and not tgSide then
			-- v16k read1 (C4, #62): the right-hand side is a whole expression (see the register case above)
			self:line(out, fctx, guardLine(ts[1] .. " " .. v.op .. "= " .. self:expr(v.r, fctx, 0)))
			return
		end
	end
	if self.dgPending then
		for _, tg in targets do self:dgTarget(tg, fctx) end
	end
	self:line(out, fctx, guardLine(table.concat(ts, ", ") .. " = " .. valueStr))
end end --[[v16k integ: close R2]] end --[[v16k integ (kH): close H7]]

-- v16k fix-f: Luau -O2 compiles `k + e` / `k * e` (k a number constant) as ADDK / MULK e, k -- the operands swapped,
-- so __add / __mul receive (e, k) and an arithmetic error names the operand types the other way round -- whenever its
-- type map (Compiler/Types.cpp, TypeMapVisitor) types `k + e` a number, i.e. e a number. A local is typed by its
-- declaration's initializer only; later assignments are ignored. Printed code can be typed where the original was not
-- (a number temporary merged with a later object, an O2-inlined `local v = five()` printed as `local v = 5`, a lost
-- `: any` annotation, an -O0 / -O1 original, which never swaps) while the value is a table or nil at run time; the
-- printed program must keep the original's operand order at every optimization level it is compiled with. fixfTree
-- mirrors TypeMapVisitor for printed expressions -- every resolved type, not only numbers: `v * "tag"` is a vector
-- when v is one (regress RVF02, RVF03) -- and the printer records each declared local's initializer, what is assigned
-- to it later (Printer:fixfMark / fixfAssign) and the right operand of every printed `k + e` / `k * e`. Once the whole
-- chunk is printed (print order is not run order: loops, closures), Printer:fixfResolve finds the locals that may
-- hold another type, annotates `: any` the declarations -- marked "\1id\2" until then -- of those a number-typed
-- operand relies on, re-evaluates every operand with these annotations and casts `(k :: any)` -- marked "\3id\4" ..
-- "\5id\4" -- where one is still a number for Luau that may be something else (regress R4A_F1, F01-F14)
-- v16k fix-f: the F helpers below live in ONE do-block (lead rule 2026-11-03: no new chunk-level locals; the
-- composed decompiler is at Luau's limit of 200 active locals); the code outside the block reaches the helpers it
-- needs through Printer.fixf (set at the end of the block)
do
	local FIXF_BUILTIN = {} -- builtin function path -> Luau's type of its result (TypeMapVisitor visit(AstExprCall)):
	-- "N" number, "V" vector, "S" string, "B" boolean, "M" typed a number but may be nil or a boolean at run time
	do
		for _, n in { "abs", "acos", "asin", "atan2", "atan", "ceil", "cosh", "cos", "deg", "exp", "floor", "fmod",
			"frexp", "ldexp", "log10", "log", "max", "min", "modf", "pow", "rad", "sinh", "sin", "sqrt", "tanh", "tan",
			"clamp", "sign", "round", "lerp" } do
			FIXF_BUILTIN["math." .. n] = "N"
		end
		for _, n in { "arshift", "band", "bnot", "bor", "bxor", "extract", "lrotate", "lshift", "replace", "rrotate",
			"rshift", "countlz", "countrz", "byteswap" } do
			FIXF_BUILTIN["bit32." .. n] = "N"
		end
		for _, n in { "readi8", "readu8", "readi16", "readu16", "readi32", "readu32", "readf32", "readf64" } do
			FIXF_BUILTIN["buffer." .. n] = "N"
		end
		for _, n in { "create", "normalize", "cross", "floor", "ceil", "abs", "sign", "clamp", "min", "max" } do
			FIXF_BUILTIN["vector." .. n] = "V"
		end
		FIXF_BUILTIN["rawlen"], FIXF_BUILTIN["string.len"] = "N", "N"
		FIXF_BUILTIN["vector.magnitude"], FIXF_BUILTIN["vector.dot"] = "N", "N"
		FIXF_BUILTIN["tonumber"], FIXF_BUILTIN["string.byte"], FIXF_BUILTIN["bit32.btest"] = "M", "M", "M"
		for _, n in { "type", "typeof", "tostring", "string.char", "string.sub" } do
			FIXF_BUILTIN[n] = "S"
		end
		FIXF_BUILTIN["rawequal"] = "B"
	end
	local FIXF_ARITH = { ["+"] = true, ["-"] = true, ["*"] = true, ["/"] = true, ["//"] = true, ["%"] = true, ["^"] = true }
	local FIXF_COMPARE = { ["=="] = true, ["~="] = true, ["<"] = true, ["<="] = true, [">"] = true, [">="] = true }

	-- v16k fix-f: the printed local that a `reg` / `upval` expression names
	local function fixfVar(e, fctx)
		if e.t == "reg" then
			return fctx:lookup(e.r)
		elseif e.t == "upval" then
			return fctx.fixfUp and fctx.fixfUp[e.i]
		end
		return nil
	end
	-- v16k fix-f: builtin path of a printed function expression (`math.floor`, `tonumber`; Luau also resolves a builtin
	-- through a local initialized with it)
	local function fixfPath(e, fctx)
		if e.t == "global" then
			return e.name
		elseif e.t == "index" and e.obj.t == "global" and e.key.t == "k" and e.key.kind == "string" then
			return e.obj.name .. "." .. e.key.v
		end
		local v = fixfVar(e, fctx)
		return v and v.fixfAlias
	end

	-- `str`:format(...) built only from %* placeholders: the parts of the interpolated string Printer:interp prints, or nil
	-- (v16k fix-f: split off Printer:interp unchanged, so that fixfTree knows which method calls print as a string)
	local function interpParts(e)
		if not (e.method == "format" and e.obj.t == "k" and e.obj.kind == "string") then
			return nil
		end
		local fmt = e.obj.v
		local parts, lit = {}, {}
		local argi, pos = 0, 1
		while pos <= #fmt do
			local ch = string.sub(fmt, pos, pos)
			if ch == "%" then
				local nx = string.sub(fmt, pos + 1, pos + 1)
				if nx == "%" then
					table.insert(lit, "%")
					pos += 2
				elseif nx == "*" then
					argi += 1
					local a = e.args[argi]
					if not a or (a.multret and argi == #e.args) then
						return nil
					end
					table.insert(parts, { lit = table.concat(lit) })
					lit = {}
					table.insert(parts, { arg = a })
					pos += 2
				else
					return nil
				end
			else
				table.insert(lit, ch)
				pos += 1
			end
		end
		if argi ~= #e.args or argi == 0 then
			return nil
		end
		table.insert(parts, { lit = table.concat(lit) })
		return parts
	end

	-- v16k fix-f: how Luau types printed expression e (Compiler/Types.cpp TypeMapVisitor), with the printed locals bound
	-- now and evaluated once the chunk is printed (Printer:fixfResolve, which knows the `: any` annotations): false = no
	-- type (nil, globals, tables, closures, calls of other functions, `..`, `and`, `or`); "N" number, "V" vector, "S"
	-- string, "B" boolean; { ty, lib } a library function's result ("M": a number for Luau that may be nil or a boolean
	-- at run time: tonumber, string.byte, bit32.btest); { v = local } (typed by its
	-- initializer, var.fixfTree); { op = "arith", l, r } (a vector if either side is one and both have a type, a number
	-- if both are numbers), { op = "neg", x } (numbers and vectors), { op = "ife", a, b } (both branches of one type),
	-- { op = "comp", x } (`.X` / `.Y` / `.Z` of a vector: a number)
	local function fixfTree(e, fctx)
		local t = e.t
		if t == "k" then
			local kind = e.kind
			if kind == "number" or kind == "integer" then
				return "N"
			elseif kind == "vector" then
				return "V"
			elseif kind == "string" then
				return "S"
			elseif kind == "boolean" then
				return "B"
			end
		elseif t == "reg" or t == "upval" then
			local v = fixfVar(e, fctx)
			if v and (v.fixfTree or v.fixfLoop) then
				return { v = v }
			end
		elseif t == "un" then
			if e.op == "#" then
				return "N" -- Luau errors unless __len returns a number
			elseif e.op == "not" then
				return "B"
			end
			local x = fixfTree(e.e, fctx)
			return x and { op = "neg", x = x }
		elseif t == "bin" then
			if FIXF_COMPARE[e.op] then
				return "B"
			elseif FIXF_ARITH[e.op] then
				local l = fixfTree(e.l, fctx)
				local r = l and fixfTree(e.r, fctx)
				return r and { op = "arith", l = l, r = r }
			end
		elseif t == "ife" then
			local a = fixfTree(e.a, fctx)
			local b = a and fixfTree(e.b, fctx)
			return b and { op = "ife", a = a, b = b }
		elseif t == "call" then
			if e.method then
				-- printed as an interpolated string: string.format through the string metatable
				return interpParts(e) ~= nil and { ty = "S", lib = "string" }
			end
			local path = fixfPath(e.fn, fctx)
			local ty = path and (FIXF_BUILTIN[path] or (path == fctx.printer.options.vectorCtor and "V"))
			if ty then
				-- a library function's result (lib = the library table, "_G" for the global functions); v16k fix-f BY: never
				-- trusted at run time (Printer:fixfResolve)
				return { ty = ty, lib = string.match(path, "^([^%.]+)%.") or "_G" }
			end
		elseif t == "index" or t == "method" then
			local name = e.name
			if t == "index" then
				local key = e.key
				name = key.t == "k" and key.kind == "string" and isIdent(key.v) and key.v -- `.name` (not `["name"]`)
			end
			if e.obj.t == "global" and e.obj.name == "vector" and (name == "zero" or name == "one") then
				return { ty = "V", lib = "vector" }
			elseif name == "X" or name == "Y" or name == "Z" then
				local x = fixfTree(e.obj, fctx)
				return x and { op = "comp", x = x }
			end
		end
		return false
	end
	-- v16k fix-f: builtin path -> kind of the constant Luau -O2 folds its call with constant arguments into
	-- (Compiler/BuiltinFolding.cpp foldBuiltin; math.frexp / math.modf and all other builtins are not folded)
	local FIXF_FOLD = {}
	do
		for _, n in { "abs", "acos", "asin", "atan2", "atan", "ceil", "cosh", "cos", "deg", "exp", "floor", "fmod",
			"ldexp", "log10", "log", "max", "min", "pow", "rad", "sinh", "sin", "sqrt", "tanh", "tan", "clamp", "sign",
			"round", "lerp" } do
			FIXF_FOLD["math." .. n] = "N"
		end
		for _, n in { "arshift", "band", "bnot", "bor", "bxor", "extract", "lrotate", "lshift", "replace", "rrotate",
			"rshift" } do
			FIXF_FOLD["bit32." .. n] = "N"
		end
		FIXF_FOLD["bit32.btest"], FIXF_FOLD["string.byte"], FIXF_FOLD["string.len"] = "B", "N", "N"
		FIXF_FOLD["type"], FIXF_FOLD["typeof"], FIXF_FOLD["vector.create"] = "S", "S", "V"
	end
	local FIXF_TRUTHY = { N = true, S = true, V = true, T = true, F = false, L = false } -- B, *: unknown
	-- v16k fix-f (review R6): a fold result (fixfFold) maps every kind of constant an expression may fold into to the
	-- condition under which it does: a formula over leaves {w = var} ("var is never written"), {all = list},
	-- {any = list} or FIXF_ALWAYS. Each alternative keeps only the locals ITS path relies on: once a condition is a
	-- constant, Luau (ConstantFolding.cpp analyze) takes one branch of an if-expression / `and` / `or` and never needs
	-- the other one to be constant. v3.2 merged all branches into one list of required locals, so a written local in a
	-- branch that inlining or a folded comparison discards suppressed the guard (regress RVF34, FX12-FX22)
	local FIXF_ALWAYS = { fixfHv = true } -- the condition that always holds (pre-evaluated for Printer:fixfResolve)
	local FIXF_PARAM = { ["*"] = FIXF_ALWAYS } -- a parameter of an inlined call: a constant of any kind
	local function fixfAll(a, b)
		if a == FIXF_ALWAYS or a == b then
			return b
		elseif b == FIXF_ALWAYS then
			return a
		end
		return { all = { a, b } }
	end
	local function fixfAny(a, b)
		if a == nil or a == b then
			return b
		elseif b == nil then
			return a
		elseif a == FIXF_ALWAYS or b == FIXF_ALWAYS then
			return FIXF_ALWAYS
		end
		return { any = { a, b } }
	end
	local function fixfAlt(r, k, c)
		r[k] = fixfAny(r[k], c)
	end
	-- the condition under which fold result r is a constant of any kind / may be a number constant (nil: never)
	local function fixfAnyKind(r)
		local c
		for _, kc in r do
			c = fixfAny(c, kc)
		end
		return c
	end
	local function fixfNumber(r)
		return fixfAny(r.N, r["*"])
	end
	-- v16k fix-f: the constants Luau -O2 may fold printed expression e into (Compiler/ConstantFolding.cpp analyze, with
	-- builtin folding), as a table kind -> condition (review R6): kinds "N" number, "S" string, "V" vector, "B" boolean,
	-- "T" true, "F" false, "L" nil, "*" a constant of some kind; the condition (see FIXF_ALWAYS) names the locals that
	-- alternative relies on: a local is a constant only if never written, known once the chunk is printed
	-- (Printer:fixfResolve). An empty table: never a constant. Errs towards constant -- folds that depend on the values
	-- (bit32.extract ranges, string.byte indexes, comparisons, the branch a condition of unknown value selects) or on
	-- getfenv / setfenv being absent count as folded: an operand wrongly taken for a constant costs at most a needless
	-- annotation (regress RVF20). Besides constant locals, -O2 binds constants the printed code does not show: parameters
	-- of inlined calls and the variable of an unrolled numeric `for` (fixfFolds set by Printer:closure / the `fornum`
	-- statement; review R5)
	local function fixfFold(e, fctx)
		local r = {}
		local t = e.t
		if t == "k" then
			local kind = e.kind
			if kind == "number" or kind == "integer" then
				r.N = FIXF_ALWAYS
			elseif kind == "string" then
				r.S = FIXF_ALWAYS
			elseif kind == "vector" then
				r.V = FIXF_ALWAYS
			elseif kind == "boolean" then
				r[e.v and "T" or "F"] = FIXF_ALWAYS
			elseif kind == "nil" then
				r.L = FIXF_ALWAYS
			end
		elseif t == "reg" or t == "upval" then
			local v = fixfVar(e, fctx)
			if v and v.fixfFolds then
				-- the local's alternatives, each also requiring the local itself to be never written (nodes shared by
				-- every use)
				v.fixfW = v.fixfW or { w = v }
				v.fixfUse = v.fixfUse or {}
				for k, c in v.fixfFolds do
					local u = v.fixfUse[k] or fixfAll(v.fixfW, c)
					v.fixfUse[k] = u
					r[k] = u
				end
			end
		elseif t == "un" then
			for k, c in fixfFold(e.e, fctx) do
				if e.op == "not" then
					local tr = FIXF_TRUTHY[k]
					fixfAlt(r, if tr == nil then "B" elseif tr then "F" else "T", c)
				elseif e.op == "#" then
					if k == "S" or k == "*" then
						fixfAlt(r, "N", c)
					end
				elseif k == "N" or k == "V" or k == "*" then
					fixfAlt(r, k, c)
				end
			end
		elseif t == "bin" then
			local op = e.op
			local a = fixfFold(e.l, fctx)
			if next(a) == nil then
				return r
			end
			local b = fixfFold(e.r, fctx)
			if op == "and" or op == "or" then
				-- `a and b` is b when a is truthy, else a; `a or b` is a when a is truthy, else b. A value of unknown
				-- truthiness (B, *) may go either way: both alternatives, each with its own locals (review R6)
				local isAnd = op == "and"
				for ka, ca in a do
					local tr = FIXF_TRUTHY[ka]
					if tr ~= isAnd then
						-- the value of a itself: falsy for `and` (false / nil), truthy for `or`
						local k = ka
						if ka == "B" then
							k = isAnd and "F" or "T"
						elseif ka == "*" and isAnd then
							k = "F"
						end
						fixfAlt(r, k, ca)
					end
					if tr ~= not isAnd then
						for kb, cb in b do
							fixfAlt(r, kb, fixfAll(ca, cb))
						end
					end
				end
			elseif next(b) == nil then
				return r
			elseif FIXF_COMPARE[op] then
				fixfAlt(r, "B", fixfAll(fixfAnyKind(a), fixfAnyKind(b)))
			elseif FIXF_ARITH[op] then
				for ka, ca in a do
					for kb, cb in b do
						local k
						if ka == "N" and kb == "N" then
							k = "N"
						elseif (ka == "N" or ka == "V" or ka == "*") and (kb == "N" or kb == "V" or kb == "*") then
							k = (ka == "*" or kb == "*") and "*" or "V"
						end
						if k then
							fixfAlt(r, k, fixfAll(ca, cb))
						end
					end
				end
			end
		elseif t == "ife" then
			-- a condition of unknown value (B, *) may select either branch: both alternatives, each with the locals of
			-- the condition and of its own branch only (review R6)
			local a, b
			for kc, cc in fixfFold(e.c, fctx) do
				local tr = FIXF_TRUTHY[kc]
				if tr ~= false then
					a = a or fixfFold(e.a, fctx)
					for ka, ca in a do
						fixfAlt(r, ka, fixfAll(cc, ca))
					end
				end
				if tr ~= true then
					b = b or fixfFold(e.b, fctx)
					for kb, cb in b do
						fixfAlt(r, kb, fixfAll(cc, cb))
					end
				end
			end
		elseif t == "call" then
			local path = not e.method and fixfPath(e.fn, fctx)
			local kind = path and (FIXF_FOLD[path] or (path == fctx.printer.options.vectorCtor and "V"))
			if kind then
				local c = FIXF_ALWAYS
				for _, a in e.args do
					local ac = fixfAnyKind(fixfFold(a, fctx))
					if not ac then
						return r
					end
					c = fixfAll(c, ac)
				end
				r[kind] = c
			end
		elseif t == "index" then
			local key = e.key
			if e.obj.t == "global" and e.obj.name == "math" and key.t == "k" and (key.v == "pi" or key.v == "huge") then
				r.N = FIXF_ALWAYS
			end
		end
		return r
	end
	-- v16k fix-f v3.4 (NaN pairs): folded builtins evaluated with this VM's own library (the same C functions as Luau's
	-- BuiltinFolding; only whether a result is a NaN is used); a library this VM lacks is simply not evaluated
	local FIXF_EVALLIB = {}
	do
		for path, kind in FIXF_FOLD do
			local lib, name = string.match(path, "^(%a+)%.(%w+)$")
			local tbl = (lib == "math" and math) or (lib == "bit32" and bit32) or (lib == "string" and string) or nil
			if kind == "N" and tbl and type(tbl[name]) == "function" then
				FIXF_EVALLIB[path] = tbl[name]
			end
		end
	end
	local FIXF_EVALOP = {
		["+"] = function(a, b)
			return a + b
		end,
		["-"] = function(a, b)
			return a - b
		end,
		["*"] = function(a, b)
			return a * b
		end,
		["/"] = function(a, b)
			return a / b
		end,
		["//"] = function(a, b)
			return a // b
		end,
		["%"] = function(a, b)
			return a % b
		end,
		["^"] = function(a, b)
			return a ^ b
		end,
	}
	-- v16k fix-f v3.4 (NaN pairs): the number or string Luau -O2 folds printed expression e into, when the printer knows
	-- it (assuming the locals it names are never written -- otherwise e is not a constant at all), else nil: literals,
	-- constant locals (their initializer, fixfMark), unary minus, `#"str"`, arithmetic of numbers, folded builtins of known
	-- arguments, math.pi / math.huge. Unknown: parameters, loop variables, conditions, everything else
	local function fixfExact(e, fctx)
		local t = e.t
		if t == "k" then
			local kind = e.kind
			if kind == "number" or kind == "integer" or kind == "string" then
				return e.v
			end
		elseif t == "reg" or t == "upval" then
			local v = fixfVar(e, fctx)
			return v and v.fixfExact
		elseif t == "un" then
			local x = fixfExact(e.e, fctx)
			if e.op == "-" and type(x) == "number" then
				return -x
			elseif e.op == "#" and type(x) == "string" then
				return #x
			end
		elseif t == "bin" then
			local f = FIXF_EVALOP[e.op]
			local a = f and fixfExact(e.l, fctx)
			local b = type(a) == "number" and fixfExact(e.r, fctx)
			if type(b) == "number" then
				return f(a, b)
			end
		elseif t == "call" then
			local path = not e.method and fixfPath(e.fn, fctx)
			local f = path and FIXF_EVALLIB[path]
			if f then
				local args = {}
				for n, a in e.args do
					local x = fixfExact(a, fctx)
					if x == nil then
						return nil
					end
					args[n] = x
				end
				local ok, x = pcall(f, table.unpack(args, 1, #e.args))
				if ok and type(x) == "number" then
					return x
				end
			end
		elseif t == "index" then
			local key = e.key
			if e.obj.t == "global" and e.obj.name == "math" and key.t == "k" and (key.v == "pi" or key.v == "huge") then
				return math[key.v]
			end
		end
		return nil
	end
	-- v16k fix-f v3.4 (NaN pairs): may the number constant Luau -O2 folds e into be a NaN? (asked only where fixfFold says
	-- e folds). A known value answers exactly; otherwise errs towards "may be": parameters of inlinable functions (any
	-- argument), arithmetic of unknown values (inf - inf, 0 * inf, 0 / 0, x % 0 ...), math builtins of unknown arguments;
	-- never: unrolled numeric-for variables (FORNPREP never enters a loop with a NaN start, a NaN step stops it), `#`,
	-- folded bit32 / string.byte / string.len results (integers), comparisons, `not`. known: fixfExact(e) is nil
	local function fixfNaN(e, fctx, known)
		if not known then
			local x = fixfExact(e, fctx)
			if x ~= nil then
				return x ~= x
			end
		end
		local t = e.t
		if t == "reg" or t == "upval" then
			local v = fixfVar(e, fctx)
			if v then
				return v.fixfNaN ~= false
			end
			return false
		elseif t == "un" then
			return e.op == "-" and fixfNaN(e.e, fctx)
		elseif t == "bin" then
			if e.op == "and" or e.op == "or" then
				return fixfNaN(e.l, fctx) or fixfNaN(e.r, fctx)
			end
			return FIXF_ARITH[e.op] == true
		elseif t == "ife" then
			return fixfNaN(e.a, fctx) or fixfNaN(e.b, fctx)
		elseif t == "call" then
			-- a method call (path false) or an unknown function (nil) never folds
			local path = not e.method and fixfPath(e.fn, fctx)
			return type(path) == "string" and string.sub(path, 1, 5) == "math." and FIXF_FOLD[path] == "N"
		end
		return false
	end
	-- v16k fix-f v3.4 (NaN pairs): may the RIGHT operand e of a `k + e` / `k * e` site be a NaN at run time? Not for a
	-- number literal or its negation (if k folds, the whole expression folds -- left operand first, like the run-time
	-- ADD -- else nothing is swapped), nor for the integer result of bit32.*, string.len, rawlen or buffer.read{i,u}N (a
	-- program that replaces one of them makes its result unsound -- Printer:fixfResolve casts then anyway); anything else
	-- may be, even `#x` (a '__len' metamethod may return a NaN), other calls and metamethod arithmetic (review R8)
	local function fixfRunNaN(e, fctx)
		local t = e.t
		if t == "k" then
			return false
		elseif t == "un" and e.op == "-" then
			return fixfRunNaN(e.e, fctx)
		elseif t == "call" then
			local path = not e.method and fixfPath(e.fn, fctx)
			if type(path) == "string" and FIXF_BUILTIN[path] == "N" and (string.sub(path, 1, 6) == "bit32."
				or path == "string.len" or path == "rawlen" or string.match(path, "^buffer%.read[iu]%d+$")) then
				return false
			end
		end
		return true
	end

	-- v16k fix-f: standard-library trust only against external hosts, never against the program's own writes (lead
	-- CONTRACT, extra/BUGS.md): a library function's result is taken for its Luau type only while the printed program
	-- cannot replace that function -- it never uses the library table as a value (`local m = math`, `rawset(math, ..)`,
	-- `math:f()`), never stores into it (`math.floor = f`, `function string.len() end`), never reads `_G`, and (string)
	-- never calls getmetatable (getmetatable("").__index is the string library); getfenv / setfenv: ENV_DYNAMIC
	-- (k-line port: that ledger is fix_wx's shared Printer:fixfLibUse / Printer:libraryIsTrusted -- RD15, a
	-- superset: also getfenv / setfenv / loadstring; its LIBRARY_ROOTS include every library FIXF_BUILTIN types)
	-- v16k fix-f BY: Printer:fixfResolve no longer consults it (no library trust: loadstring, a required module or a
	-- function the host hands in can replace a library function invisibly to this scan)

	-- v16k fix-f: the initializer v of a local about to be declared (evaluated before the local exists)
	function Printer:fixfInit(v, fctx)
		if not v then
			return nil
		end
		-- A call of anything but a typed or folded builtin (or `str`:format) has no type, alias or fold: the walks below
		-- would return nil
		if v.t == "call" then
			local path = not v.method and fixfPath(v.fn, fctx)
			if not (path and (FIXF_BUILTIN[path] or FIXF_FOLD[path] or path == fctx.printer.options.vectorCtor))
				and v.method ~= "format" then
				return nil
			end
		end
		local tree = fixfTree(v, fctx)
		local path = fixfPath(v, fctx)
		if not (path and FIXF_BUILTIN[path]) then
			path = nil
		end
		local folds = fixfFold(v, fctx) -- v16k fix-f (review R6): kind -> condition; nil = never a constant
		if next(folds) == nil then
			folds = nil
		end
		if not (tree or path or folds) then
			return nil
		end
		-- v16k fix-f v3.4 (NaN pairs): the value the local holds as a constant (if known) and whether it may be a NaN
		local exact = folds and fixfExact(v, fctx)
		local nan = false
		if folds then
			if exact == nil then
				nan = fixfNaN(v, fctx, true)
			else
				nan = exact ~= exact
			end
		end
		return { tree = tree, alias = path, folds = folds, exact = exact, nan = nan }
	end
	-- v16k fix-f: attach fixfInit's result to the declared local; returns the marker to print after its name
	function Printer:fixfMark(var, fx)
		if not fx then
			return ""
		end
		var.fixfAlias = fx.alias
		var.fixfFolds = fx.folds -- a constant for Luau if never written (kind -> condition, review R6)
		var.fixfExact, var.fixfNaN = fx.exact, fx.nan -- v16k fix-f v3.4 (NaN pairs): fixfExact / fixfNaN of its uses
		if not fx.tree then
			return ""
		end
		var.fixfTree = fx.tree
		table.insert(self.fixfVars, var)
		var.fixfId = #self.fixfVars
		return "\1" .. var.fixfId .. "\2"
	end
	-- v16k fix-f: value v (nil: unknown) printed into the existing local var
	function Printer:fixfAssign(var, v, fctx)
		if not var then
			return
		end
		var.fixfWritten = true -- not a constant local for Luau any more
		if not var.fixfTree then
			return
		end
		local tree = v and fixfTree(v, fctx)
		if tree then
			var.fixfAssigned = var.fixfAssigned or {}
			table.insert(var.fixfAssigned, tree)
		else
			var.fixfDirty = true
		end
	end
	-- A FASTCALL survived folding in the input. Inlining or combining assignments can expose
	-- constant arguments on the second compile, replacing a runtime lookup with a builtin result.
	-- Grouping just the callee disables builtin recognition without using another local (DD, BV).
	-- It also moves the lookup before the arguments: only group inert values, never another call,
	-- a field read, or arithmetic that could invoke a metamethod.
	function Printer:runtimeBuiltin(e, fn, fctx)
		-- Only scalar builtins. Vector constants print as constructor calls themselves;
		-- keep those on the existing vector typing/constructor path (S021_SY03).
		local kind = FIXF_FOLD[fixfPath(e.fn, fctx)]
		if not kind or kind == "V" or #e.args == 0 then
			return fn
		end
		local pureMemo = {}
		local function pureNumTree(tr)
			if tr == "N" then
				return true
			elseif type(tr) ~= "table" or tr.lib then
				return false
			elseif tr.v then
				local cached = pureMemo[tr.v]
				if cached ~= nil then
					return cached
				end
				pureMemo[tr.v] = false
				local ok = not tr.v.fixfWritten
					and ((tr.v.fixfLoop and not tr.v.fixfTree) or pureNumTree(tr.v.fixfTree))
				pureMemo[tr.v] = ok
				return ok
			elseif tr.op == "neg" then
				return pureNumTree(tr.x)
			elseif tr.op == "arith" then
				return pureNumTree(tr.l) and pureNumTree(tr.r)
			end
			return false
		end
		local function inertNum(a)
			local t = a.t
			if t == "k" then
				return a.kind == "number" and FIXF_ALWAYS or nil
			elseif t == "reg" or t == "upval" then
				local v = fixfVar(a, fctx)
				if not v or not v.fixfFolds or v.fixfWritten or v.fixfFolds == FIXF_PARAM
					or not ((v.fixfLoop and not v.fixfTree) or pureNumTree(v.fixfTree)) then
					return nil
				end
				return fixfNumber(fixfFold(a, fctx))
			elseif t == "un" and a.op == "-" then
				return inertNum(a.e)
			elseif t == "bin" and FIXF_ARITH[a.op] then
				local l = inertNum(a.l)
				local r = l and inertNum(a.r)
				return r and fixfAll(l, r) or nil
			end
			return nil
		end
		local c = FIXF_ALWAYS
		for _, a in e.args do
			if a.t == "reg" or a.t == "upval" then
				local v = fixfVar(a, fctx)
				-- A parameter alone isn't evidence of a constant in the printed program.
				if not v or not v.fixfFolds or v.fixfWritten or v.fixfFolds == FIXF_PARAM then
					return fn
				end
				c = fixfAll(c, fixfAnyKind(fixfFold(a, fctx)))
			elseif a.kind == "vector" then
				return fn
			elseif a.t ~= "k" and not Lifter.constTree(a) then
				local ac = inertNum(a)
				if not ac then
					return fn
				end
				c = fixfAll(c, ac)
			end
		end
		if c == FIXF_ALWAYS then
			return "(" .. fn .. ")"
		end
		-- A later assignment (including in another closure) rules out constant propagation.
		local calls = self.runtimeCalls or {}
		self.runtimeCalls = calls
		table.insert(calls, c)
		return "\14" .. #calls .. "\15" .. fn .. "\16"
	end
	-- string.gsub(body, pattern, repl) for an anchored pattern ("^...") that can only start at byte a or b: jumps
	-- between their plain occurrences instead of trying the pattern at every byte of the body (long literals). The
	-- same matches, replaced in the same left-to-right order; repl is a plain string (no "%" escapes) or a function
	-- of the captures that returns one
	local function fixfSub(body, a, b, pattern, repl)
		local pa = string.find(body, a, 1, true)
		local pb = b and string.find(body, b, 1, true)
		if not (pa or pb) then
			return body
		end
		local parts, n, start = {}, 0, 1
		while pa or pb do
			local pos = if pa and pb then math.min(pa, pb) else pa or pb
			local first, last, x, y = string.find(body, pattern, pos)
			local from = pos + 1
			if first then
				parts[n + 1] = string.sub(body, start, first - 1)
				parts[n + 2] = if type(repl) == "string" then repl else repl(x, y)
				n += 2
				start = last + 1
				from = start
			end
			if pa and pa < from then
				pa = string.find(body, a, from, true)
			end
			if pb and pb < from then
				pb = string.find(body, b, from, true)
			end
		end
		parts[n + 1] = string.sub(body, start)
		return table.concat(parts)
	end
	-- v16k fix-f: after the whole chunk is printed: `: any` / `(k :: any)` where Luau would swap a printed `k + e` /
	-- `k * e` whose e may be something else than a number at run time (see FIXF_BUILTIN); other markers vanish
	function Printer:fixfResolve(body)
		local vars, sites = self.fixfVars, self.fixfSites
		-- An operand folds when the condition of one of its alternatives holds (fixfFold, review R6): a formula DAG
		-- over "local never written" leaves (an initializer names earlier locals only), evaluated iteratively with
		-- memoization (node.fixfHv). Review R4 / lead rule: no analysis limit may prove "not constant" -- no depth
		-- limit; a cycle (impossible for printed initializers) answers "may fold"
		local function constant(root)
			local stack = { root }
			while #stack > 0 do
				local n = stack[#stack]
				if n.fixfHv ~= nil then
					table.remove(stack)
				else
					local value, pending
					if n.w then
						value = not n.w.fixfWritten
					else
						value = n.all ~= nil -- `all`: true until a false part; `any`: false until a true part
						for _, d in n.all or n.any do
							local dv = d.fixfHv
							if dv == nil and (d == n or d.fixfOpen) then
								dv = true
							end
							if dv == nil then
								pending = pending or d
							elseif dv ~= value then
								value, pending = dv, nil
								break
							end
						end
					end
					if pending then
						n.fixfOpen = true
						table.insert(stack, pending)
					else
						n.fixfHv, n.fixfOpen = value, nil
						table.remove(stack)
					end
				end
			end
			return root.fixfHv
		end
		if self.runtimeCalls then
			body = fixfSub(body, "\14", nil, "^\14(%d+)\15([^\16]+)\16", function(id, fn)
				return constant(self.runtimeCalls[tonumber(id)]) and "(" .. fn .. ")" or fn
			end)
		end
		if #sites == 0 then
			return #vars == 0 and body or fixfSub(body, "\1", nil, "^\1%d+\2", "")
		end
		-- A fixed type (string node) has no unsound dependencies in eval. Unless a NaN pair
		-- needs a cast, such a right operand can trigger neither untype nor a cast. Keep the
		-- markers through layout, but skip type propagation when every site is inert.
		local needsTypes = false
		for _, s in sites do
			if type(s.tree.r) ~= "string" or s.knan then
				needsTypes = true
				break
			end
		end
		if not needsTypes then
			body = fixfSub(body, "\1", nil, "^\1%d+\2", "")
			return fixfSub(body, "\3", "\5", "^[\3\5]%d+\4", "")
		end
		-- Only a site whose left operand folds is ever cast, and only such a site annotates locals (untype below):
		-- without one, every marker resolves to nothing. Asks the sites in the order of the first loop below, which
		-- asks them again: constant() memoizes (fixfHv) and settles cycles in visit order (fixfOpen)
		local folds = false
		for _, s in sites do
			if constant(s.cfold) then
				folds = true
				break
			end
		end
		if not folds then
			body = fixfSub(body, "\1", nil, "^\1%d+\2", "")
			body = fixfSub(body, "\3", nil, "^\3%d+\4", "")
			return fixfSub(body, "\5", nil, "^\5%d+\4", "")
		end
		local eval
		-- type of local v with the annotations chosen so far (memo cleared by retype; an initializer names earlier locals)
		local function varType(v)
			local ty = v.fixfTy
			if ty == nil then
				v.fixfTy = false
				ty = v.fixfAny and "A" or eval(v.fixfTree) or false
				v.fixfTy = ty
			end
			return ty or nil
		end
		-- (types computed in declaration order: each initializer only needs locals already typed -- no deep recursion)
		local function retype()
			for _, v in vars do
				v.fixfTy = nil
			end
			for _, v in vars do
				varType(v)
			end
		end
		-- Luau's type of a derivation ("A": the `any` of an annotated local) and whether its value may be something else
		-- at run time: a local that may hold another type or is `any`, and every library function's result (v16k fix-f
		-- BY: no library trust -- see Printer:fixfLibUse; the sites below ask only about their right operand)
		-- v16k fix-f v4: third result: the value is surely a number at run time (literals, sound number locals,
		-- never-written numeric-for variables, arithmetic / unary minus / if-expressions of such values, components of a
		-- sound vector; no library result since BY) -- whether or not Luau types it
		eval = function(n)
			if not n then
				return nil, false, false
			elseif type(n) == "string" then
				return n, false, n == "N"
			elseif n.lib then
				return n.ty == "M" and "N" or n.ty, true, false -- v16k fix-f BY: never trusted, never surely a number
			end
			local v = n.v
			if v then
				if v.fixfLoop and not v.fixfTree then
					return nil, false, not v.fixfWritten
				end
				local ty = varType(v)
				return ty, ty ~= nil and (v.fixfUnsound == true or ty == "A"), ty == "N" and not v.fixfUnsound
			end
			local op = n.op
			if op == "arith" then
				local a, ua, ra = eval(n.l)
				local b, ub, rb = eval(n.r)
				local rt = ra and rb
				if a and b then
					if a == "V" or b == "V" then
						-- v16k fix-f BX: Luau types `vec op x` a vector for ANY typed x, but the VM computes it itself only for numbers,
						-- vectors and strings that convert to a number; otherwise the metamethods run, and the string metatable is the
						-- program's to change (getmetatable("").__mul = f) -> with a string or boolean operand the result may be
						-- anything at run time (unconditional: getmetatable may arrive through varargs, upvalues, require, rawget)
						local meta = (a ~= "V" and a ~= "N") or (b ~= "V" and b ~= "N")
						return "V", ua or ub or meta, false
					elseif a == "N" and b == "N" then
						return "N", ua or ub, rt
					end
				end
				return nil, false, rt
			elseif op == "ife" then
				local a, ua, ra = eval(n.a)
				local b, ub, rb = eval(n.b)
				if a and a == b then
					return a, ua or ub, ra and rb
				end
				return nil, false, ra and rb
			else
				local a, u, ra = eval(n.x)
				if op == "neg" then
					if a == "N" or a == "V" then
						return a, u, ra
					end
					return nil, false, ra
				elseif a == "V" then
					return "N", u, not u
				end
			end
			return nil, false, false
		end
		-- the locals that may hold a value of another type than their declaration's (least fixpoint); fixfOwn: the local
		-- itself is assigned one (not only through the locals of its initializer)
		retype()
		local changed = true
		while changed do
			changed = false
			for _, v in vars do
				if not v.fixfUnsound then
					local ty = varType(v)
					local own = v.fixfDirty == true
					for _, a in v.fixfAssigned or EMPTY_LIST do
						local t2, u2, r2 = eval(a)
						-- v16k fix-f v4: a number local only needs run-time numbers (`value += i`, i a for variable)
						if (ty == "N" and not r2) or (ty ~= "N" and (u2 or t2 ~= ty)) then
							own = true
							break
						end
					end
					local _, u = eval(v.fixfTree)
					if own or u then
						v.fixfUnsound, v.fixfOwn = true, own
						changed = true
					end
				end
			end
		end
		-- the unannotated unsound locals a typed derivation relies on
		local function unsoundVars(n, out)
			if type(n) == "table" and eval(n) then
				local v = n.v
				if v then
					if v.fixfUnsound and not v.fixfAny then
						table.insert(out, v)
					end
				else
					unsoundVars(n.l or n.a or n.x, out)
					unsoundVars(n.r or n.b, out)
				end
			end
			return out
		end
		-- annotate the local that is assigned the other value itself: one unsound only through its initializer loses its
		-- type when a local of that initializer does (checked again below); true = some local was annotated
		local function untype(v, depth)
			if v.fixfAny then
				return false
			end
			if depth < 64 and not v.fixfOwn then
				for _, d in unsoundVars(v.fixfTree, {}) do
					if untype(d, depth + 1) then
						return true
					end
				end
			end
			v.fixfAny = true
			return true
		end
		-- v16k fix-f BY: a site's guard depends on its RIGHT operand e only. Luau constant-folds through a type
		-- assertion, so a guard never changes whether k folds; a folded k is a compile-time number and an unfolded k is
		-- never swapped (ADD / MUL keep the printed order) -- k's run-time type cannot matter. Returns Luau's type of
		-- the whole `k op e` and whether e may be something else than its type at run time
		local function siteType(s)
			return (eval(s.tree)), select(2, eval(s.tree.r))
		end
		for _, s in sites do
			if constant(s.cfold) then
				local ty, u = siteType(s)
				local guard = 0
				while ty == "N" and u and guard < 16 do
					guard += 1
					local cand = unsoundVars(s.tree.r, {})
					if not (cand[1] and untype(cand[1], 0)) then
						break
					end
					retype()
					ty, u = siteType(s)
				end
			end
		end
		-- with all annotations: an operand still a number for Luau that may be something else -> cast its constant
		retype()
		for _, s in sites do
			-- (a left operand that never folds is never cast: no types needed)
			local cast = false
			if constant(s.cfold) then
				local ty, u = siteType(s)
				-- v16k fix-f v3.4 (NaN pairs): a left operand that may fold into a NaN keeps the cast even when e is surely
				-- a number: this VM's NaN + NaN / NaN * NaN returns the FIRST operand's NaN and the swapped ADDK / MULK
				-- computes `e op k` (with one NaN operand, or none, both orders give the same bits)
				cast = ty == "N" and (u or s.knan)
			end
			s.cast = cast
		end
		body = fixfSub(body, "\1", nil, "^\1(%d+)\2", function(id)
			local v = vars[tonumber(id)]
			return v and v.fixfAny and ": any" or ""
		end)
		body = fixfSub(body, "\3", nil, "^\3(%d+)\4", function(id)
			local s = sites[tonumber(id)]
			return s and s.cast and (s.wrap and "((" or "(") or ""
		end)
		return fixfSub(body, "\5", nil, "^\5(%d+)\4", function(id)
			local s = sites[tonumber(id)]
			return s and s.cast and (s.wrap and ") :: any)" or " :: any)") or ""
		end)
	end
	-- v16k fix-f: the helpers the printer uses outside this block
	Printer.fixf = {
		var = fixfVar,
		interpParts = interpParts, tree = fixfTree, fold = fixfFold, number = fixfNumber, all = fixfAll,
		always = FIXF_ALWAYS, param = FIXF_PARAM, nan = fixfNaN, runNaN = fixfRunNaN,
	}
end

do (function(...) ----------------------------------------------------------------------------------------------------
-- Driver
----------------------------------------------------------------------------------------------------
-- does statement/expression x mention register R (reads, writes, closure captures)?
do --[[v16k integ (kH): open H8]] local function mentionsReg(x, R, seen)
	if type(x) ~= "table" then
		return false
	end
	seen = seen or {}
	if seen[x] then
		return false
	end
	seen[x] = true
	if (x.t == "reg" or x.t == "regref" or x.kind == "reg") and x.r == R then
		return true
	end
	if x.t == "close" and type(x.r) == "number" and x.r <= R then
		return true
	end
	for _, v in x do
		if type(v) == "table" and mentionsReg(v, R, seen) then
			return true
		end
	end
	return false
end
encodedHashSize = function(n)
	if n == 0 then
		return 0
	end
	local b = 0
	while bit32.lshift(1, b) < n do
		b += 1
	end
	return b + 1
end
local function isConstKey(e)
	return e.t == "k"
end
-- rebuild constructors that were cut by control flow (see fix_ctor_rejoin.py)
-- v16k read2: only a measured printed-local overflow disables a constructor rewrite (M/R2).
local rejoinItemTempsShared local function rejoinCtors(list, nextTemp, p) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k fix_62127 (restack on AB14): rejoinItemTemps is local to rejoinCtors (no new chunk-level locals)
	-- v16k fix_62127 (AQ): temporaries for one constructor item / store that rejoinCtors moves past an intermediate
	-- statement, in the bytecode's order: a register key (no seq / copied) is read by the SETTABLE after the value, a
	-- computed key before it; a key that may raise (nil / NaN) is then inserted into a scratch table right there, so the
	-- intermediate statement does not run before its error (review R1 / R2 rule of the state-machine path)
	local rejoinItemTemps = rejoinItemTempsShared if not rejoinItemTemps then function rejoinItemTemps(k, v, temp, pc, out)
		if k and k.t == "reg" and not k.seq and not k.copied then
			v = temp(v, pc)
			k = temp(k, pc)
		else
			k = k and temp(k, pc) or nil
			v = temp(v, pc)
		end
		if k and (k.t ~= "k" or not (k.kind == "string" or k.kind == "boolean" or (k.kind == "number" and k.v == k.v))) then
			-- v16k fix_62127 (AQ, review R7): the scratch insertion is `({})[key] = true` (printed `do ({})[key] = true
			-- end`): the same SETTABLE error, but no local -- a named scratch table per key (`local tbl = {[key] = true}`)
			-- added one live local per dynamic key and overflowed Luau's 200-local limit before the base did
			table.insert(out, { t = "assign", targets = { Index({ t = "table", items = {} }, k) },
				values = { K(true, "boolean") }, pc = pc })
		end
		return k, v
	end rejoinItemTempsShared = rejoinItemTemps end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k fix_62127 (restack on AB14): setlistArrayCount is local to rejoinCtors (no new chunk-level locals)
	-- v16k fix_62127 (AS): array slots a SETLIST emulation adds to the constructor's declared array size (NEWTABLE aux):
	-- Luau counts a trailing multret call there but not a trailing `...` (`{1, 2, g()}` aux 3, `{1, 2, ...}` aux 2)
	local function setlistArrayCount(sm)
		local n = #sm.vals
		local lv = sm.vals[n]
		if sm.multret and lv and lv.t == "vararg" then
			return n - 1
		end
		return n
	end
	local hasSetlist = false
	for _, st in list do
		if st.setlist or (st.t == "callstmt" and st.call.setlistMulti) then
			hasSetlist = true
		end
		for _, key in { "thenB", "elseB", "body" } do
			if type(st[key]) == "table" then
				rejoinCtors(st[key], nextTemp, p)
			end
		end
	end
	local n = 1
	while n <= #list do
		local st = list[n]
		local tbl = st.t == "assign" and #st.targets == 1 and #st.values == 1 and st.targets[1].t == "reg" and st.values[1]
		if tbl and tbl.t == "table" and tbl.ntB ~= nil and not (p.ctorSkip and p.ctorSkip[st.pc]) then
			local R = st.targets[1].r
			-- find the stores into R that follow, with only R-free statements in between
			local stores, lastStore = {}, nil
			local namedAt = nil -- v16k fix-r4a: index in stores of a tentative named-closure store (see below)
			local m = n + 1
			while m <= #list do
				local x = list[m]
				local tg = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.targets[1]
				local sm = x.t == "callstmt" and x.call.setlistMulti
				-- v16: `function t.name()` stays a definition (the function carries the field's name)
				-- v16k fix-r4a: a store into R stays a definition only if no SETLIST store of the constructor follows:
				-- Luau emits every keyed item before the final SETLIST, so with one after it the store is a field
				-- (`{q = function() end, y = F(3), F(4)}`; the stand-in left behind read table / select; R4A_E1)
				local v1 = x.values and x.values[1]
				if tg and tg.t == "index" and v1 and v1.t == "closure" and tg.key.t == "k" and DI_CHUNK
					and DI_CHUNK.protos[v1.proto] and DI_CHUNK.protos[v1.proto].debugname == tg.key.v then
					-- Only a SETLIST can undo namedAt. Rejoining can remove such stores, never add one.
					if not hasSetlist or not (tg.obj.t == "reg" and tg.obj.r == R) then
						break
					end
					namedAt = namedAt or #stores + 1
				end
				-- v16k fix_62127 (BU): an overwrite markConstructors kept out of the literal stays a statement (on O0 input
				-- the literal plus the store still match the declared shape, so the rejoin would fold it again)
				if x.ctorStop and tg and tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == R then
					break
				end
				-- v16k read1 (CP): with debug info, an ANONYMOUS function stored under an identifier key stays a store
				-- (`t.b = function`): inside the constructor it would print `b = function`, which names it b
				local vp = v1 and v1.t == "closure" and DI_CHUNK and DI_CHUNK.protos[v1.proto]
				if tg and tg.t == "index" and vp and vp.lines and tg.key.t == "k" and type(tg.key.v) == "string"
					and isIdent(tg.key.v) and vp.debugname ~= tg.key.v then
					break
				end
				if tg and tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == R and not mentionsReg(tg.key, R)
					and not mentionsReg(x.values[1], R) then
					table.insert(stores, m)
					lastStore = m
					-- Without SETLIST every further store adds a hash item. For a
					-- zero-array target the first matching prefix wins; if there
					-- are positional items already, no prefix can match at all.
					if not hasSetlist and #stores == 1 and tbl.ntAux == 0
						and encodedHashSize(#tbl.items + 1) >= tbl.ntB then
						break
					end
					if x.setlist then
						namedAt = nil
					end
				elseif sm and ((sm.target and sm.target.t == "reg" and sm.target.r == R)
					or (not sm.target and x.call.args[1].t == "reg" and x.call.args[1].r == R)) and not mentionsReg(sm.vals, R) then
					-- v12: SETLIST emulated by table.move = positional items of the constructor (R019, R020);
					-- a multret one is necessarily the last item
					table.insert(stores, m)
					lastStore = m
					namedAt = nil
					if sm.multret then
						break
					end
				elseif mentionsReg(x, R) then
					break
				end
				m += 1
			end
			if namedAt then
				-- v16k fix-r4a: no SETLIST store after it: the named store and the stores after it stay statements
				for idx = #stores, namedAt, -1 do
					table.remove(stores, idx)
				end
				lastStore = stores[#stores]
			end
			-- v12: only the shortest prefix of stores that completes the declared constructor shape belongs to it;
			-- later stores into the table (e.g. t[1] = 0 after the constructor) are ordinary statements (regress R014)
			if lastStore then
				local ac, hc = 0, 0
				for _, it in tbl.items do
					if it.positional then
						ac += 1
					else
						hc += 1
					end
				end
				local cut = nil
				-- v16k fix_62127 (AS): SETLIST only occurs inside the constructor, so its shape cannot be complete before
				-- the last SETLIST-derived store (3 and 4 hash items both encode as hash size 3: `{..., nil, a = -1, ...}`
				-- was cut before `a = -1` and its vararg tail, and printed split; the multret SETLIST changes the layout)
				local minCut = 1
				for idx, k in stores do
					if list[k].t == "callstmt" or list[k].setlist then
						minCut = idx
					end
				end
				for idx, k in stores do
					local x = list[k]
					if x.t == "callstmt" then
						ac += setlistArrayCount(x.call.setlistMulti) -- v16k fix_62127 (AS)
					else
					local key = x.targets[1].key
					if x.setlist and key.t == "k" and key.v == ac + 1 then
						ac += 1
					else
						hc += 1
					end
					end
					if idx >= minCut and ac == (tbl.ntAux or 0) and encodedHashSize(hc) == (tbl.ntB or 0) then
						cut = idx
						break
					end
				end
				if cut then
					for idx = #stores, cut + 1, -1 do
						table.remove(stores, idx)
					end
					lastStore = stores[#stores]
				end
			end
			local ok = lastStore ~= nil
			if ok then
				for k = n + 1, lastStore do
					if list[k].t == "return" or list[k].t == "break" or list[k].t == "continue" then
						ok = false
					end
				end
				for _, it in tbl.items do
					if it.v.multret then
						ok = false
					end
				end
			end
			if ok then
				-- planned shape
				local arrayCount, hashCount = 0, 0
				for _, it in tbl.items do
					if it.positional then
						arrayCount += 1
					else
						hashCount += 1
					end
				end
				local isStore = {}
				for _, k in stores do
					isStore[k] = true
				end
				local plan = {}
				for _, k in stores do
					local x = list[k]
					if x.t == "callstmt" then
						-- multret setlist must start right after the array items so far
						if x.call.setlistMulti.index ~= arrayCount + 1 then
							ok = false
						end
						arrayCount += setlistArrayCount(x.call.setlistMulti) -- v16k fix_62127 (AS)
						table.insert(plan, { k = k, multi = true })
						continue
					end
					local key = x.targets[1].key
					if x.setlist and key.t == "k" and key.v == arrayCount + 1 then
						arrayCount += 1
						table.insert(plan, { k = k, positional = true })
					else
						hashCount += 1
						table.insert(plan, { k = k })
					end
				end
				if arrayCount ~= (tbl.ntAux or 0) or encodedHashSize(hashCount) ~= (tbl.ntB or 0) then
					ok = false
				end
				if ok then
					-- any intermediate statement after a store forces that store's key/value into temporaries
					local lastPlain = n
					for k = n + 1, lastStore do
						if not isStore[k] then
							lastPlain = k
						end
					end
					local out = {}
					local items = {}
					-- v16k read2: fresh literal-only tables cannot be observed by intermediate statements;
					-- delay their allocation instead of keeping one new local per item alive (M).
					local function literal(e)
						if e.t == "k" then
							return true
						elseif e.t == "table" then
							for _, it in e.items do
								if it.k and (it.k.t ~= "k" or it.k.kind == "nil"
									or (it.k.kind == "number" and it.k.v ~= it.k.v)) then
									return false
								end
								if not literal(it.v) then
									return false
								end
							end
							return true
						end
						return false
					end
					local function temp(e, pc)
						if lastPlain == n or literal(e) then
							return e
						end
						local r = nextTemp()
						p.ctorTempOwners[r] = st.pc -- v16k read2: identify the rewrite at a real local overflow (R2).
						table.insert(out, { t = "assign", targets = { Reg(r) }, values = { e }, pc = pc })
						return Reg(r)
					end
					for _, it in tbl.items do
						-- v16k fix_62127 (AQ): bytecode order + scratch insertion when the creation moves past a statement
						local kk, vv
						if lastPlain ~= n then
							kk, vv = rejoinItemTemps(it.k, it.v, temp, st.pc, out)
						else
							kk, vv = it.k, it.v
						end
						table.insert(items, { k = kk, v = vv, positional = it.positional,
							storeOp = it.storeOp, storePc = it.storePc })
					end
					local pi = 1
					for k = n + 1, lastStore do
						local x = list[k]
						if isStore[k] and plan[pi].multi then
							pi += 1
							local vs = x.call.setlistMulti.vals
							for _, v in vs do
								-- v16k fix-r4a: same rule as a single store: the values run at the SETLIST, so all of them
								-- (the last one too) are temporaries iff an intermediate statement follows (k < lastPlain),
								-- none after it (they run after the keyed items before them). A multret SETLIST ends the
								-- scan above, so it is the last store, after lastPlain: its multi-value tail stays
								-- inline (regress R4A_A1, R4A_A2)
								if k < lastPlain then
									v = temp(v, x.pc)
								end
								table.insert(items, { v = v, positional = true, storePc = x.pc })
							end
						elseif isStore[k] then
							local pl = plan[pi]
							pi += 1
							local key, v = x.targets[1].key, x.values[1]
							if k < lastPlain then
								-- v16k fix_62127 (AQ): bytecode order + scratch insertion (rejoinItemTemps)
								key, v = rejoinItemTemps(key, v, temp, x.pc, out)
							end
							if pl.positional then
								table.insert(items, { v = v, positional = true, storePc = x.pc })
							else
								-- v16k read2 BT: later optimized indexed stores must not become O1-predicted array fields (R22).
								table.insert(items, { k = key, v = v, storeOp = p.code[x.pc] and p.code[x.pc].op, storePc = x.pc })
							end
						else
							table.insert(out, x)
						end
					end
					-- v16k read2: a full rejoin still has the original allocation kind and operands.
					-- Dropping them can turn NEWTABLE into a differently laid-out DUPTABLE (Y/AU).
					local joined = table.clone(tbl)
					joined.items = items
					table.insert(out, { t = "assign", targets = { Reg(R) }, values = { joined }, pc = st.pc })
					local newList = {}
					for k = 1, n - 1 do
						table.insert(newList, list[k])
					end
					for _, x in out do
						table.insert(newList, x)
					end
					local skip = #newList
					for k = lastStore + 1, #list do
						table.insert(newList, list[k])
					end
					table.clear(list)
					for k, x in newList do
						list[k] = x
					end
					n = skip + 1
					continue
				end
			end
		end
		n += 1
	end
end
REJOIN_CTORS, MENTIONS_REG = rejoinCtors, mentionsReg

-- v16: `a, b = b, a + 1` compiles to temporaries:  local t = b; b = a + 1; a = t  (or several temps). Rebuild the
-- multiple assignment when every temporary has exactly one use (its final move into a local), the targets are
-- distinct locals, and no later value reads a target assigned before it (all locals: assignment order is free).
-- v16i: evaluating e runs no code and cannot fail (no call, metamethod, global/field access)
local function inertValue(e)
	local t = e.t
	if t == "k" or t == "reg" or t == "regref" or t == "upval" or t == "closure" then
		return true
	elseif t == "un" then
		return e.op == "not" and inertValue(e.e)
	elseif t == "bin" then
		return (e.op == "and" or e.op == "or") and inertValue(e.l) and inertValue(e.r)
	elseif t == "ife" then
		return inertValue(e.c) and inertValue(e.a) and inertValue(e.b)
	end
	return false
end

-- #250: does a value hold a closure that captures its own register (Lifter: `dest`, the register NEWCLOSURE writes)?
-- `local function f` compiles to NEWCLOSURE R + CAPTURE VAL/REF R: Luau stores the closure in R before the captures
-- are processed, so that upvalue is the closure itself. A multiple assignment evaluates every value before it assigns
-- any target, and `local .., f = .., function .. f .. end` cannot even name the new f: joined, the capture would read
-- R's previous value (O2: `local v5, v6 = .., function(n) .. v1(n - 1) end` called a number). Captures of other
-- targets need no check here: a target assigned earlier in the window is refused by joinMultiAssign's mentionsReg test
-- (a capture is { kind = "reg", r = .. }), and one assigned later is captured before its store in both forms.
local function capturesOwnRegister(values)
	local seen = {}
	local function visit(x)
		if type(x) ~= "table" or seen[x] then
			return false
		end
		seen[x] = true
		if x.t == "closure" and x.caps and x.dest then
			for _, c in x.caps do
				if c.kind == "reg" and c.r == x.dest then
					return true
				end
			end
		end
		for _, v in x do
			if type(v) == "table" and visit(v) then
				return true
			end
		end
		return false
	end
	for _, v in values do
		if visit(v) then
			return true
		end
	end
	return false
end

local function joinMultiAssign(list, p)
	local function isRegAssign(x)
		return x and x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.targets[1].t == "reg"
			and not x.setlist and x.targets[1].r < 1000 and x.pc
			-- v16j: retained functions must remain standalone declarations (regress RDI03_only_nested_uses)
			and not x.values[1].bindPc
			-- v16k fix_k (CR): so does a definition bound as a run-time value (Lifter:bindNonConst)
			and not (p.nonConstDefs and p.nonConstDefs[x.pc])
	end
	-- a temporary: its value is read exactly once, by a later MOVE into a lower register (a local)
	local function tempUse(x)
		local t = x.targets[1].r
		local di = p.code[x.pc]
		-- v16k fix-57698: a write while a by-reference capture of the register is open (a closure created earlier
		-- shares it) assigns a captured local: the closures read that value later, so the MOVE is not its only read
		-- and its store cannot be dropped. Same rule as the lifter's inlinable (captureOpenAt). The v16 rebuild
		-- turned `x = v; local y = 6; a = x` (x captured in a loop) into `a, y = v, 6` (regress R57698_*)
		if p.captureOpenAt and p.captureOpenAt(t, x.pc) then
			return nil
		end
		-- v16i: with debug info, a register the source declared as a named local (`local old = b`) is no
		-- temporary of a multiple assignment: keep the source's statements
		if p.locvars and di then
			-- v16k perf_c1: the first of t's locals with startpc >= x.pc + di.size in the sorted index (locvarsOf) starts
			-- there iff any of them does (startpc ascending); same grouping (p.locvarsByReg) as the old scan
			local rec = locvarsOf(p, t, true)
			local lv = rec.lvs[rec.from(x.pc + di.size)]
			if lv and lv.startpc == x.pc + di.size then
				return nil
			end
		end
		local du = di and di.defUses
		local single = p.duLazy and du and du.single
		local u1
		if single then
			u1 = single(di, t)
		else
			local uses = du and du[t]
			u1 = uses and #uses == 1 and uses[1]
		end
		local ui = u1 and p.code[u1]
		if ui and ui.op == OP.MOVE and ui.b == t and ui.a < t and u1 > x.pc then
			return u1
		end
		return nil
	end
	local n = 1
	while n <= #list do
		local st = list[n]
		for _, k in { "thenB", "elseB", "body" } do
			if type(st[k]) == "table" then
				joinMultiAssign(st[k], p)
			end
		end
		local open, opened = {}, 0
		local items = {} -- { kind = "temp"/"direct"/"move", st = ... }
		local q = n
		local ok = false
		while isRegAssign(list[q]) do
			local x = list[q]
			local v = x.values[1]
			if v.t == "reg" and open[v.r] and open[v.r].use == x.pc then
				table.insert(items, { kind = "move", st = x, temp = open[v.r] })
				open[v.r] = nil
				opened -= 1
			else
				local u = tempUse(x)
				if u and not open[x.targets[1].r] then
					local tp = { r = x.targets[1].r, use = u, st = x }
					open[tp.r] = tp
					opened += 1
					table.insert(items, { kind = "temp", st = x, tp = tp })
				else
					table.insert(items, { kind = "direct", st = x })
				end
			end
			q += 1
			if opened == 0 then
				ok = true
				break
			end
		end
		local hasTemp = false
		for _, it in items do
			if it.kind == "temp" then
				hasTemp = true
			end
		end
		if not (ok and hasTemp) then
			n += 1
			continue
		end
		-- drop trailing directs: the window ends with the last move
		-- order of values = statement order of temps / directs; targets: the move destination of a temp
		local targets, values, assigned, seenT = {}, {}, {}, {}
		local dest = {}
		for _, it in items do
			if it.kind == "move" then
				dest[it.temp] = it.st.targets[1].r
			end
		end
		for _, it in items do
			if it.kind ~= "move" then
				local v = it.st.values[1]
				for r in assigned do
					if mentionsReg(v, r) then
						ok = false
					end
				end
				local tr = it.kind == "temp" and dest[it.tp] or it.st.targets[1].r
				if tr == nil or seenT[tr] then
					ok = false
					break
				end
				seenT[tr] = true
				table.insert(targets, { t = "reg", r = tr })
				table.insert(values, v)
			end
			-- what this statement assigns (for later values)
			if it.kind == "direct" then
				assigned[it.st.targets[1].r] = true
			elseif it.kind == "move" then
				assigned[it.st.targets[1].r] = true
			end
		end
		-- no target may be one of the temporaries
		for _, it in items do
			if it.kind == "temp" and seenT[it.tp.r] then
				ok = false
			end
		end
		if ok and capturesOwnRegister(values) then
			ok = false
		end
		-- v16i: Luau compiles a multiple assignment by storing each local target as soon as its value is computed
		-- (only syntactic reads of a target force a temporary). A value that can run code (call, metamethod,
		-- global/field read, error) would then observe or overwrite a target captured by reference at a different
		-- time than in the original statements: join those only when every value is inert (regress R046)
		if ok and p.refCaptured then
			local captured = false
			for _, tg in targets do
				if p.refCaptured[tg.r] then
					captured = true
				end
			end
			if captured then
				for _, v in values do
					if not inertValue(v) then
						ok = false
					end
				end
			end
		end
		if not ok or #targets < 2 then
			n += 1
			continue
		end
		local joined = { t = "assign", targets = targets, values = values, pc = list[q - 1].pc, multi = true }
		for _ = n, q - 1 do
			table.remove(list, n)
		end
		table.insert(list, n, joined)
		n += 1
	end
end
local PROFILE = nil

-- v16k fix_gij RD11 FB1: Luau threads the first test of `if A or B then` past B's re-test of the same register:
-- `J1: JUMPIF r -> T ... J2: JUMPIFNOT r -> E` with J2 ending at T (likewise JUMPIFNOT r -> T over a JUMPIF r). Along
-- the direct edge r is unchanged, so J1 -> J2 reaches T exactly as J1 -> T does. With statements in B (an O2-inlined
-- helper) Structurer:chain cannot take B into the condition and J2's exit leaves the region of J1's if: the whole
-- function fell back to the state machine. The pairs { j1, j2 } of `code` (a pc -> instruction table), or nil.
function Structurer.threadedTests(code)
	local endAt = {}
	for pc, i in code do
		if i.size then
			endAt[pc + i.size] = i
		end
	end
	local list = nil
	for pc, i in code do
		if (i.op == OP.JUMPIF or i.op == OP.JUMPIFNOT) and not i.dead then
			local t = pc + 1 + i.d
			local j2 = t > pc + i.size and endAt[t]
			if j2 and j2.pc > pc and j2.a == i.a and not j2.dead
				and ((i.op == OP.JUMPIF and j2.op == OP.JUMPIFNOT) or (i.op == OP.JUMPIFNOT and j2.op == OP.JUMPIF)) then
				list = list or {}
				table.insert(list, { j1 = pc, j2 = j2.pc })
			end
		end
	end
	return list
end

-- v16: variable webs -- definitions of a register that some read can see together form one variable;
-- a register reused for an unrelated value (no read sees both) starts a new local when printed
local function buildWebs(p)
	-- Only store links between distinct roots. Most definitions are singletons.
	local parent = {}
	local function find(x)
		local nextKey = parent[x]
		while nextKey do
			local grand = parent[nextKey]
			if not grand then
				return nextKey
			end
			parent[x] = grand
			x = grand
			nextKey = parent[x]
		end
		return x
	end
	local function key(pc, r)
		return r * 1048576 + pc + 1
	end
	-- v16k perf_c1 (CB): a lazily analyzed function has no useDefs lists to join: its run joins the same partition
	local duRun = p.duLazy
	if duRun and duRun.insns ~= p.insns then
		duRun = nil
	end
	if duRun then
		duRun.webs(parent, find)
	end
	for _, j in (not duRun and p.insns) or NO_REGS do
		for r, defs in j.useDefs do
			if #defs > 1 then
				local base = r * 1048576
				local a = find(base + defs[1] + 1)
				for k = 2, #defs do
					local b = find(base + defs[k] + 1)
					if a ~= b then
						parent[a] = b
						a = b
					end
				end
			end
		end
	end
	-- v16i: also captures inside collapsed value regions (regress R056)
	local refCaptured = refCapturedSet(p)
	p.refCaptured = refCaptured
	-- pc range (defs and uses) of every web, and the loops (backward jumps) of the function
	local lo, hi = {}, {}
	local back = {}
	for _, j in p.insns do
		local jpc = j.pc
		-- v16k perf_c1 (CB): lazily analyzed: each read's web gets the read's pc (the definitions' pcs come from the
		-- writes below, the parameter's 0 after the loop) -- what the two loops below give from the lists
		if duRun then
			for _, r in j.reads do
				local w = duRun.readWeb(j, r, find)
				if w ~= nil then
					local l, h = lo[w], hi[w]
					if not l or jpc < l then
						lo[w] = jpc
					end
					if not h or jpc > h then
						hi[w] = jpc
					end
				end
			end
		end
		-- All reaching definitions share a web. Their writes contribute their own
		-- pcs below; only the parameter (-1, appended last) has no write.
		for r, defs in (not duRun and j.useDefs) or NO_REGS do
			local w = find(r * 1048576 + defs[1] + 1)
			local mn = defs[#defs] == -1 and 0 or jpc
			local l, h = lo[w], hi[w]
			if not l or mn < l then
				lo[w] = mn
			end
			if not h or jpc > h then
				hi[w] = jpc
			end
		end
		for _, r in j.writes do -- v16k perf_c1 (CB): = the keys of j.defUses (a lazy table has none yet)
			local k = r * 1048576 + jpc + 1
			local w = find(k)
			local l, h = lo[w], hi[w]
			if not l or jpc < l then
				lo[w] = jpc
			end
			if not h or jpc > h then
				hi[w] = jpc
			end
		end
		local t = jumpTarget(j)
		if t and t <= j.pc then
			table.insert(back, { t, j.pc })
		end
	end
	if duRun then
		for r = 0, p.numparams - 1 do
			if duRun.paramLive(r) then
				local w = find(r * 1048576)
				if not lo[w] or 0 < lo[w] then
					lo[w] = 0
				end
				if not hi[w] or 0 > hi[w] then
					hi[w] = 0
				end
			end
		end
	end
	p.webOf = function(pc, r)
		if not pc then
			return nil
		end
		return find(key(pc, r))
	end
	-- v16k fix_scopes D2b: the pc range of a web's definitions and uses
	p.webSpan = function(w)
		return lo[w], hi[w]
	end
	-- the old web is over before the new one starts, and no loop contains both
	-- v16k perf_c1 (CB, r18): `back` sorted by target with the prefix maximum of the sources (built on the first call):
	-- some back jump has target <= hi[old] and source >= lo[new] iff the largest source among the targets <= hi[old]
	-- is >= lo[new] -- the scan of every back jump per call was O(#loops) per assignment
	local backT, backMax = nil, nil
	p.websSequential = function(old, new)
		if not (hi[old] and lo[new]) or hi[old] >= lo[new] then
			return false
		end
		if #back == 0 then
			return true
		end
		if not backT then
			local sorted = table.clone(back)
			table.sort(sorted, function(a, b)
				return a[1] < b[1]
			end)
			backT, backMax = {}, {}
			local m = nil
			for k, b in sorted do
				backT[k] = b[1]
				if m == nil or b[2] > m then
					m = b[2]
				end
				backMax[k] = m
			end
		end
		local h = hi[old]
		local lo2, hi2 = 1, #backT
		while lo2 <= hi2 do
			local mid = (lo2 + hi2) // 2
			if backT[mid] <= h then
				lo2 = mid + 1
			else
				hi2 = mid - 1
			end
		end
		if hi2 >= 1 and backMax[hi2] >= lo[new] then
			return false
		end
		return true
	end
end

local function rejoinBlockCtors(p)
	-- temporaries for rejoined constructors (block statements first, then the structured AST)
	local tempReg = 1000
	-- v16k read2: ordinary assignments and Structurer temps do not consume a guessed budget (R2).
	p.ctorTempOwners = {}
	p.nextTemp = function()
		tempReg += 1
		return tempReg
	end
	for _, b in p.blocks do
		rejoinCtors(b.stmts, p.nextTemp, p)
		-- v16k integ: read2's rejoinCtors needs p (p.ctorSkip refusal, p.ctorTempOwners): also for the copy
		if b.dispatchLift then
			rejoinCtors(b.dispatchLift.stmts, p.nextTemp, p) -- v16k fix_close: the dispatch printer's copy (buildBlocks)
		end
	end
end

local function structureWithRecovery(chunk, p)
	local st = Structurer.new(chunk, p)
	p.ast = st:range(0, p.sizecode, {})
	-- v16i: try condition temporaries only after ordinary structuring fails; successful existing output and
	-- forced dispatch are unchanged. An unsuccessful recovery still uses the original fallback.
	-- v16j: dispatchOnly is never assigned; forced dispatch is selected by the printer (regress R047-R058).
	if st.errors > 0 then
		local retry = Structurer.new(chunk, p)
		retry.conditionTemps = true
		retry.stageAt = st.failedConditions
		local ast = retry:range(0, p.sizecode, {})
		-- v16j: prefer staging only failing regions, but retain the exhaustive retry if a changed boundary
		-- exposes a new failure. This cannot lose a previously recovered function (regress RF12, R058).
		if retry.errors > 0 and retry.stageAt then
			retry = Structurer.new(chunk, p)
			retry.conditionTemps = true
			ast = retry:range(0, p.sizecode, {})
		end
		-- v16j merge: value regions refused for a live debug local (names) are collapsed again by the second
		-- analysis below when structuring fails; the loop-exit / single-exit recoveries run there
		-- (style_add S013_M001_live_local_refusal_reanalyzed_before_recovery)
		local deferRecovery = p.liveRegionRefused and not p.noLiveRegionRefusal and not p.dispatchOnly
		-- v16j: preserve successful condition-temporary output too; try loop-exit recovery only when
		-- the existing attempts fail. If recovery also fails, retain the original dispatch (regress RF01-RF08).
		if retry.errors > 0 and not deferRecovery then
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery = true, true
			ast = retry:range(0, p.sizecode, {})
		end
		-- v16j: converging-edge recovery must not change any function the earlier attempts structured
		-- successfully, including those rescued by the loop-exit pass (regress RF09-RF11).
		if retry.errors > 0 and not deferRecovery then
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			ast = retry:range(0, p.sizecode, {})
		end
		-- v16k fix_s22: a for loop's jump past the code after it (Structurer:skippedTail) and an effectful condition
		-- tail holding a collapsed value region (Structurer:stageCondition) are tried last, so every function an earlier
		-- attempt structured keeps its output (regress S22_*)
		if retry.errors > 0 and not deferRecovery then
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging = true, true
			ast = retry:range(0, p.sizecode, {})
		end
		-- v16k fix_gij: the copy of an enclosing else part for a fall-through edge into it (Structurer:conditionalBody, bug
		-- BA) is tried in a final attempt of its own, so every function an earlier attempt structured keeps its output
		if retry.errors > 0 and not deferRecovery and retry.elseCopyWanted then
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging, retry.elseCopyRecovery = true, true, true
			ast = retry:range(0, p.sizecode, {})
		end
		-- Only reconsider short-circuit boundaries that still failed after the ordinary recoveries.
		if retry.errors > 0 and not deferRecovery and retry.failedBoundaries then
			local boundaries = retry.failedBoundaries
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging, retry.elseCopyRecovery = true, true, true
			retry.boundaries = boundaries
			ast = retry:range(0, p.sizecode, {})
		end
		if retry.errors > 0 and not deferRecovery and retry.earlyExitWanted then
			local boundaries = retry.boundaries
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging, retry.elseCopyRecovery = true, true, true
			retry.boundaries, retry.earlyExitRecovery = boundaries, true
			ast = retry:range(0, p.sizecode, {})
		end
		-- Stage the shared condition instead of duplicating an oversized else arm.
		if retry.errors > 0 and not deferRecovery and retry.sharedElseWanted then
			local previous = retry
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging, retry.elseCopyRecovery = true, true, true
			retry.boundaries, retry.earlyExitRecovery = previous.boundaries, previous.earlyExitRecovery
			retry.sharedElse = previous.sharedElseWanted
			ast = retry:range(0, p.sizecode, {})
		end
		if retry.errors > 0 and not deferRecovery and retry.failedConditions then
			local previous = retry
			retry = Structurer.new(chunk, p)
			retry.conditionTemps, retry.loopExitRecovery, retry.singleExitRecovery = true, true, true
			retry.tailExitRecovery, retry.valueTailStaging, retry.elseCopyRecovery = true, true, true
			retry.boundaries, retry.earlyExitRecovery = previous.boundaries, previous.earlyExitRecovery
			retry.sharedElse, retry.forwardRecovery = previous.sharedElse, previous.failedConditions
			ast = retry:range(0, p.sizecode, {})
		end
		if retry.errors == 0 then
			st, p.ast = retry, ast
		end
	end
	return st
end

-- fresh: give p a new code table, so a clone of p taken before the reset keeps the old one (the unthread rollback)
local function resetToOriginalCode(p, fresh)
	if fresh then
		p.code = {}
	end
	for pc, i in p.origCode do
		p.code[pc] = table.clone(i)
	end
	p.locvars = p.locvarsBefore.list and table.clone(p.locvarsBefore.list)
	p.locvarsByReg, p.inlinedLvCache, p.inlinedLvPreps, p.kvInfo, p.insns = nil, nil, nil, nil, nil
	p.nonConstDefs = nil
end

local function analyzeProto(chunk, p)
	p.bufferedStores = nil
	for _, i in p.code do
		if i.unsupported then
			error(("uses opcode %s at pc %d, which this decompiler does not support"):format(i.unsupported, i.pc), 0)
		end
	end
	-- v16j: debug locals before analysis (de-inlining removes some), for a second analysis (see the end)
	if not p.locvarsBefore then
		p.locvarsBefore = { list = p.locvars and table.clone(p.locvars) }
	end
	local t = os.clock()
	local function lap(name)
		if PROFILE then
			PROFILE[name] = (PROFILE[name] or 0) + os.clock() - t
			t = os.clock()
		end
	end
	linkMultret(p)
	if p.deinlineOn then
		chunk.inlineCallers[p.id] = nil -- v16k deinline2 BQ4.1: coverage belongs to the final per-proto analysis.
		if deinline(chunk, p) then
			linkMultret(p)
		end
	end
	local leaders0 = computeLeaders(p)
	markConstructors(p, leaders0)
	lap("prep")
	local leaders = collapseValueRegions(chunk, p, leaders0) or computeLeaders(p)
	lap("regions")
	-- v16k fix_gij RD11 FB1: the retry at the end: J1 jumps to its re-test J2 (Structurer.threadedTests), J2 starts a block
	if p.unthreadOn then
		for _, pr in Structurer.threadedTests(p.code) or EMPTY_LIST do
			local i = table.clone(p.code[pr.j1])
			i.d = pr.j2 - pr.j1 - 1
			i.jt = nil
			p.code[pr.j1] = i
			leaders[pr.j2] = true
		end
	end
	markConstructors(p, leaders)
	linkMultret(p)
	computeDefUse(p, leaders, true)
	buildWebs(p)
	lap("defuse")
	p.closureSites, p.hasUnusedHome = nil, nil
	buildBlocks(chunk, p, leaders)
	rejoinBlockCtors(p)
	lap("lift")
	local st = structureWithRecovery(chunk, p)
	rejoinCtors(p.ast, p.nextTemp, p) -- v16k read2: share constructor ownership across passes (M/R2).
	joinMultiAssign(p.ast, p)
	p.structErrors = st.errors
	if p.closureSites then
		p.closureReachable = st.reachable
	end
	lap("structure")
	-- v16j: value regions kept as statements because they assign a live debug local (tryValueRegion) can leave
	-- control flow the structurer cannot express, which would print the state machine: analyze the function again
	-- from its original code with those regions collapsed as before
	if st.errors > 0 and p.liveRegionRefused and not p.noLiveRegionRefusal and not p.dispatchOnly then
		resetToOriginalCode(p, false)
		p.noLiveRegionRefusal = true
		return analyzeProto(chunk, p)
	end
	-- v16k fix_gij RD11 FB1: structuring failed: analyze once more from the original code with the threaded test pairs
	-- un-threaded (above); keep that analysis only if it structures the function, else restore this one exactly (its
	-- fields; the retry works on fresh code and locvars tables). Not for forced dispatch (its output stays the same).
	if st.errors > 0 and not p.unthreadOn and not chunk.noUnthread and Structurer.threadedTests(p.origCode) then
		local saved = table.clone(p)
		local callers, hasUnusedHome = chunk.inlineCallers[p.id], chunk.hasUnusedHome
		resetToOriginalCode(p, true)
		p.unthreadOn = true
		local ok = pcall(analyzeProto, chunk, p)
		if not ok or (p.structErrors or 0) > 0 then
			chunk.inlineCallers[p.id], chunk.hasUnusedHome = callers, hasUnusedHome
			for k in p do
				if saved[k] == nil then
					p[k] = nil
				end
			end
			for k, v in saved do
				p[k] = v
			end
		end
	end
end

function Decompiler._profile(on)
	PROFILE = on and {} or nil
	return PROFILE
end

local function collectGlobals(chunk)
	local g = {}
	-- v16k read1: also the globals in the trees of pseudo instructions: a collapsed value region's own GETGLOBAL /
	-- GETIMPORT instructions are dead, but the printed expression still reads the global (`c and self or nil`), so
	-- no local or `:` receiver may hide it either (out/regress_opt_nodeinline.luau RR1O_05-RR1O_07)
	local seen = {}
	local function walk(e)
		if seen[e] then
			return
		end
		seen[e] = true
		if e.t == "global" and type(e.name) == "string" then
			g[e.name] = true
		end
		for _, x in e do
			if type(x) == "table" then
				walk(x)
			end
		end
	end
	-- v16k perf_c1 (P1): eachInsn's walk inline (same pcs, order, `i.size` step and dead skip), opcode numbers and
	-- p.code / p.sizecode / p.k in locals (nothing here writes them), and an import's root name read directly:
	-- importPath(p, id)[1] = the value of p.k[band(rshift(id, 20), 1023)] (or "?") when the path has a name, else nil
	local OP_GETGLOBAL, OP_SETGLOBAL, OP_GETIMPORT = OP.GETGLOBAL, OP.SETGLOBAL, OP.GETIMPORT
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		local code, sizecode, pk = p.code, p.sizecode, p.k
		local pc = 0
		while pc < sizecode do
			local i = code[pc]
			pc += i.size
			if i and not i.dead then
				local op = i.op
				if op == OP_GETGLOBAL or op == OP_SETGLOBAL then
					local k = pk[i.aux]
					if k and k.value then
						g[k.value] = true
					end
				elseif op == OP_GETIMPORT then
					local k = pk[i.d]
					if k and k.type == "import" then
						local kid = k.id
						local first = nil
						if bit32.rshift(kid, 30) >= 1 then
							local kk = pk[bit32.band(bit32.rshift(kid, 20), 1023)]
							first = kk and kk.value or "?"
						end
						g[first] = true
					end
				elseif i.tree then
					walk(i.tree)
				end
			end
		end
	end
	return g
end

-- Roblox client opcode encoding (op * 227 mod 256): pick the decoding with fewer impossible instructions
local ROBLOX_OPCODE_KEY = 227
do --[[v16k integ: open R3]] local function badInsnCount(chunk)
	local bad = 0
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		for pc, i in p.code do
			if i.unsupported then
				bad += 1
			else
				local t = jumpTarget(i)
				if t and (t < 0 or t >= p.sizecode) then
					bad += 1
				end
			end
		end
	end
	return bad
end
-- opt1: badInsnCount of the chunk parseChunk would produce with opcode key inverse `inv`, computed from the raw
-- words of an already parsed chunk (constants / debug info do not depend on opcodes). math.huge when that parse
-- would fail (userdata ops normalize aux = words[pc + 2], which is nil for the last word).
local NUM_OPS = #OPNAMES
local UDATA_OPS = { [OP.GETUDATAKS] = true, [OP.SETUDATAKS] = true, [OP.NAMECALLUDATA] = true }
local function badCountWithKey(chunk, inv)
	local bad = 0
	local OP_CMPPROTO = OP.CMPPROTO
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		local words, n = p.words, p.sizecode
		local pc = 0
		while pc < n do
			local w = words[pc + 1]
			local op = band(w, 0xff)
			if inv then
				op = (op * inv) % 256
			end
			local size = 1
			if HAS_AUX[op] then
				size = 2
				if UDATA_OPS[op] and words[pc + 2] == nil then
					return math.huge
				end
			end
			if op == OP_CMPPROTO then
				op = OP.JUMP
			end
			if CLASS_OPS[op] or op > NUM_OPS then
				bad += 1
			else
				local t = nil
				if JT_D[op] then
					local d = rshift(w, 16)
					if d >= 0x8000 then
						d -= 0x10000
					end
					t = pc + 1 + d
				elseif op == OP_JUMPX then
					local e = rshift(w, 8)
					if e >= 0x800000 then
						e -= 0x1000000
					end
					t = pc + 1 + e
				elseif op == OP_LOADB then
					local c = rshift(w, 24)
					if c ~= 0 then
						t = pc + 1 + c
					end
				end
				if t and (t < 0 or t >= n) then
					bad += 1
				end
			end
			pc += size
		end
	end
	return bad
end

parseAuto = function(bytecode, options)
	if options.opcodeKey ~= nil then
		local o = options
		if options.opcodeKey == false then
			o = table.clone(options)
			o.opcodeKey = nil
		end
		local c = parseChunk(bytecode, o)
		c.detection = "explicit"
		return c
	end
	-- v16k opt: only the instructions depend on the opcode encoding. Parse the rest once, compare both decodings by
	-- their exact bad-instruction counts (badCountWithKey: math.huge = that decoding fails), decode once. Same
	-- decisions as the two full parses below, which remain for inputs where neither decoding works (exact error).
	local okS, chunk = pcall(parseChunk, bytecode, options, true)
	-- #206: if this structural parse fails, both full parses below fail too (they only add opcode decoding) and the
	-- result is error(plain): raise it from one plain parse without the unused JUMPX threading. One that succeeds
	-- falls through to the full path.
	if not okS then
		local okE, e = pcall(parseChunk, bytecode, options, nil, true)
		if not okE then
			error(e, 0)
		end
	end
	if okS then
		local inv = inverseMod256(ROBLOX_OPCODE_KEY)
		local bP, bR = badCountWithKey(chunk, nil), badCountWithKey(chunk, inv)
		local useKey = nil
		if bP ~= math.huge and bP == 0 then
			if bR == 0 then
				if options.strict then
					error("opcode encoding is ambiguous (plain and opcodeKey=227 both decode cleanly); pass opcodeKey", 0)
				end
				chunk.detection = "ambiguous"
			else
				chunk.detection = "plain"
			end
		elseif bR ~= math.huge and bR < bP then
			useKey = inv
			chunk.robloxEncoded = true
			chunk.detection = "roblox"
		elseif bP ~= math.huge then
			chunk.detection = "plain"
		end
		if chunk.detection then
			for id = 0, #chunk.protos do
				local p = chunk.protos[id]
				p.code = decodeCode(p.words, p.sizecode, useKey)
			end
			return chunk
		end
	end
	local okPlain, plain = pcall(parseChunk, bytecode, options)
	local badPlain = okPlain and badInsnCount(plain) or math.huge
	local o = table.clone(options)
	o.opcodeKey = ROBLOX_OPCODE_KEY
	-- opt1: the keyed decoding is only counted (from the plain parse's words) unless it is actually needed
	local okRbx, rbx, badRbx
	if okPlain then
		badRbx = badCountWithKey(plain, inverseMod256(ROBLOX_OPCODE_KEY))
		okRbx = badRbx ~= math.huge
		if okRbx and badPlain ~= 0 and badRbx < badPlain then
			okRbx, rbx = pcall(parseChunk, bytecode, o)
			badRbx = okRbx and badInsnCount(rbx) or math.huge
		end
	else
		okRbx, rbx = pcall(parseChunk, bytecode, o)
		badRbx = okRbx and badInsnCount(rbx) or math.huge
	end
	if okPlain and badPlain == 0 then
		-- v11: both decodings plausible -> keep plain but say so (strict mode refuses to guess)
		if badRbx == 0 then
			if options.strict then
				error("opcode encoding is ambiguous (plain and opcodeKey=227 both decode cleanly); pass opcodeKey", 0)
			end
			plain.detection = "ambiguous"
		else
			plain.detection = "plain"
		end
		return plain
	end
	if okRbx and badRbx < badPlain then
		rbx.robloxEncoded = true
		rbx.detection = "roblox"
		return rbx
	end
	if not okPlain then
		error(plain, 0)
	end
	plain.detection = "plain"
	return plain
end end --[[v16k integ: close R3]]

-- O2 can inline a chain of calls but leave a used copy at each depth limit.
-- Printing both that copy and its unused definition doubles nested bodies.
local function pruneUnusedHomes(chunk, options)
	local refused = chunk.forceRefusals and chunk.forceRefusals.known
	local printed, live, drop = { [chunk.main.id] = true }, {}, {}
	local work = { chunk.main }
	while #work > 0 do
		local p = table.remove(work)
		if p.failed or not p.closureSites then
			continue
		end
		-- Dispatch emits even unreachable blocks, except on a structured retry.
		local all = options.dispatchFallback ~= false and ((p.structErrors or 0) > 0
			or (options.forceDispatch and not (refused and refused[p.id] ~= nil)))
		for _, site in p.closureSites do
			local block = p.blockOf[site.pc]
			if block and (all or p.closureReachable[block]) then
				local id = site.proto
				if not site.home then
					live[id] = true
					local home = chunk.protoHome[id]
					if home and chunk.protos[home].hasUnusedHome then
						drop[home] = true
					end
				end
				if not printed[id] and chunk.protos[id] then
					printed[id] = true
					table.insert(work, chunk.protos[id])
				end
			end
		end
	end
	local function prune(list)
		for n = #list, 1, -1 do
			local s = list[n]
			local v = s.t == "assign" and #s.targets == 1 and #s.values == 1 and s.values[1]
			if v and v.unusedHome and live[v.proto] then
				if v.keepBinding then
					s.values[1] = K(nil, "nil")
				else
					table.remove(list, n)
				end
			else
				if s.thenB then prune(s.thenB) end
				if s.elseB then prune(s.elseB) end
				if s.body then prune(s.body) end
			end
		end
	end
	for id in drop do
		local p = chunk.protos[id]
		if printed[id] and not p.failed then
			prune(p.ast)
			for _, b in p.blocks do
				prune(b.stmts)
				if b.dispatchLift then
					prune(b.dispatchLift.stmts)
				end
			end
		end
	end
end

-- #192: BQ4.1 attributes original instructions to functions by source line. A caller instruction can share a line with
-- another function's first or last line, or keep an inlined callee's last line just past a restored site, without being
-- inlined code of it. These helpers exempt such (caller pc, owner) pairs from the coverage check only: the check stays
-- negative evidence, nothing is removed from the output, and every other owner of the line is still tested.
local BQ_LEAF = {}
for _, n in { "LOADNIL", "LOADB", "LOADN", "LOADK", "LOADKX", "MOVE", "GETIMPORT", "GETGLOBAL", "GETUPVAL", "GETTABLE",
	"GETTABLEKS", "GETTABLEN", "ADD", "SUB", "MUL", "DIV", "MOD", "POW", "IDIV", "ADDK", "SUBK", "MULK", "DIVK", "MODK",
	"POWK", "IDIVK", "SUBRK", "DIVRK", "CONCAT", "NOT", "MINUS", "LENGTH" } do
	BQ_LEAF[OP[n]] = true -- straight-line computation: no call, branch, closure or store
end
local BQ_COMPARE = {}
for op in COND_JUMPS do
	if op ~= OP.JUMPIF and op ~= OP.JUMPIFNOT then
		BQ_COMPARE[op] = true
	end
end

-- Non-main [linedefined, sourceEnd] intervals in start order. skip = the nearest earlier interval that reaches this
-- start. A lookup still filters visited intervals by iv.e >= line.
local function bqOwnerIndex(chunk, sourceEnd)
	local list = {}
	for id = 0, #chunk.protos do
		local owner = chunk.protos[id]
		local last = sourceEnd(owner)
		if owner ~= chunk.main and last then
			table.insert(list, { owner = owner, id = id, s = owner.linedefined, e = last })
		end
	end
	table.sort(list, function(a, b)
		if a.s ~= b.s then
			return a.s < b.s
		end
		return a.id < b.id
	end)
	for k, iv in list do
		local j = k - 1
		while j > 0 and list[j].e < iv.s do
			j = list[j].skip or 0
		end
		iv.skip = if j > 0 then j else nil
	end
	return list
end

-- The owners of a line in proto id order: the same list as testing every proto.
local function bqOwnersAt(list, line)
	local lo, hi, k = 1, #list, nil
	while lo <= hi do
		local mid = (lo + hi) // 2
		if list[mid].s <= line then
			k, lo = mid, mid + 1
		else
			hi = mid - 1
		end
	end
	local found = {}
	while k do
		local iv = list[k]
		if iv.e >= line then
			table.insert(found, iv)
		end
		k = iv.skip
	end
	table.sort(found, function(a, b)
		return a.id < b.id
	end)
	local owners = {}
	for n, iv in found do
		owners[n] = iv.owner
	end
	return owners
end

-- All creation sites of F in p, indexed once per caller.
local function bqCreationPc(p, F)
	local at = p.bqCreated
	if not at then
		at = {}
		for pc, i in p.origCode do
			local pid = i.op == OP.NEWCLOSURE and p.p[i.d] or (i.op == OP.DUPCLOSURE and p.k[i.d] and p.k[i.d].proto)
			if pid then
				local sites = at[pid]
				if not sites then
					sites = {}
					at[pid] = sites
				end
				table.insert(sites, pc)
			end
		end
		p.bqCreated = at
	end
	return at[F.id]
end

local bqClosureFlow, bqLeafKind

-- H: an earlier inline copy may precede the first materialized closure.
-- compileExprTable sets the next field's line before flushing its array chunk.
-- Require the next closure to be stored directly in that same table.
local function bqBoundaryExempt(p, pc, F)
	local i = p.origCode[pc]
	if i.op == OP.SETLIST and i.c > 1 and p.lines[pc] == F.linedefined then
		local c = p.origCode[pc + i.size]
		local store = c and p.origCode[c.pc + c.size]
		if F.nups == 0 and c and store and store.op == OP.SETTABLEKS and store.b == i.a and store.a == c.a
			and (c.op == OP.NEWCLOSURE and p.p[c.d] == F.id
				or c.op == OP.DUPCLOSURE and p.k[c.d] and p.k[c.d].proto == F.id) and bqLeafKind(F) then
			return true
		end
	end
	return bqClosureFlow(p, F)[pc] == true
end

-- Check lines outside F's recorded range and non-exempt lines in the child ranges in F.p.
-- A copy of F can inline differently (e.g. at the depth limit), so such lines prove nothing.
local function bqHoldsInline(chunk, F, sourceEnd)
	local holds = F.bqHoldsInline
	if holds == nil then
		holds = false
		local last = sourceEnd(F)
		for pc in F.origCode do
			local line = F.lines[pc]
			if not line or line < F.linedefined or line > last then
				holds = true
			else
				-- A grandchild can be created by an inlined child. Only that child's
				-- own creation and captures qualify for its closure-flow exemption.
				for _, id in F.p do
					local child = chunk.protos[id]
					local childEnd = child and sourceEnd(child)
					if not childEnd or (line >= child.linedefined and line <= childEnd
						and not bqBoundaryExempt(F, pc, child)) then
						holds = true
						break
					end
				end
			end
			if holds then
				break
			end
		end
		F.bqHoldsInline = holds
	end
	return holds
end

-- A single-return leaf F: "plain" = straight-line BQ_LEAF code then RETURN of one value, "compare" = that code ending
-- in compare, LOADB T,0,1, LOADB T,1,0, RETURN T; false = anything else (calls, other branches, stores, closures).
function bqLeafKind(F)
	local kind = F.bqLeaf
	if kind == nil then
		kind = false
		local starts, pc = {}, 0
		while pc < F.sizecode do
			local i = F.origCode[pc]
			if not i then
				starts = nil
				break
			end
			table.insert(starts, i)
			pc += i.size
		end
		local n = starts and #starts or 0
		local ret = n > 0 and starts[n]
		if ret and ret.op == OP.RETURN and ret.b == 2 then
			local body = n - 1
			local l0, l1 = starts[n - 2], starts[n - 1]
			local cmp = n >= 4 and starts[n - 3]
			if cmp and BQ_COMPARE[cmp.op] and jumpTarget(cmp) == l1.pc and l0.op == OP.LOADB and l0.b == 0
				and l0.c == 1 and l1.op == OP.LOADB and l1.b == 1 and l1.c == 0 and l0.a == ret.a and l1.a == ret.a then
				kind, body = "compare", n - 4
			else
				kind = "plain"
			end
			for k = 1, body do
				if not BQ_LEAF[starts[k].op] or (starts[k].op == OP.LOADB and starts[k].c ~= 0) then
					kind = false
					break
				end
			end
		end
		F.bqLeaf = kind
	end
	return kind
end

local function bqJumpsInto(p, target, lo, hi)
	local into = p.bqJumpsInto
	if not into then
		into = {}
		for pc, i in p.origCode do
			local t = jumpTarget(i)
			if t then
				into[t] = into[t] or {}
				table.insert(into[t], pc)
			end
		end
		p.bqJumpsInto = into
	end
	for _, from in into[target] or EMPTY_LIST do
		if from < lo or from >= hi then
			return true
		end
	end
	return false
end

-- Store families, and whether F's own code (with any call that a copy could inline differently) can emit one.
local BQ_STORE = { [OP.SETTABLE] = "table", [OP.SETTABLEKS] = "table", [OP.SETTABLEN] = "table",
	[OP.SETGLOBAL] = "global", [OP.SETUPVAL] = "upvalue" }
local function bqMayStore(F, family)
	local may = F.bqMayStore
	if not may then
		may = {}
		for _, j in F.origCode do
			if BQ_STORE[j.op] then
				may[BQ_STORE[j.op]] = true
			elseif j.op == OP.CALL then
				may.call = true
			end
		end
		F.bqMayStore = may
	end
	return may[family] or may.call or false
end

-- The store, CALL or SETLIST j that consumes the closure value held in one of the `held` registers.
local function bqConsumes(F, j, held)
	if BQ_STORE[j.op] then
		-- A copy can read a closure held in a local through an aliased argument or upvalue, but only to store it with
		-- one of F's own stores (or one of a callee's, inlined).
		return held[j.a] == true and not bqMayStore(F, BQ_STORE[j.op])
	elseif j.op == OP.CALL or j.op == OP.SETLIST then
		local first = if j.op == OP.CALL then j.a + 1 else j.b
		local count = if j.op == OP.CALL then j.b - 1 else j.c - 1
		if held[j.a] or count <= 0 or (j.op == OP.CALL and j.c == 0) then
			return false
		end
		for r in held do
			if r >= first and r < first + count then
				return true
			end
		end
	end
	return false
end

-- The pcs of p that build or store F's closure, by data flow from each creation: the NEWCLOSURE / DUPCLOSURE, its
-- CAPTUREs, MOVEs of the closure value, and the store, CALL or SETLIST right after them that consumes it, with no jump
-- into the sequence. None of these can be inlined code of F:
-- - A copy runs F's body, which creates neither F nor its captures.
-- - A CALL or SETLIST consumes a frame or table made before the closure. A copy makes its own after the creation, so
--   a load would come between.
-- - A copy can reach the closure register only when the closure is held in a named local (through an aliased
--   argument or upvalue), and then only to store it with one of F's own stores. So a store is exempt only when F has
--   no store of that family and no call.
-- - A copy's MOVE of the closure has no effect of its own; the copy's next instruction ends the sequence.
function bqClosureFlow(p, F)
	local cache = p.bqClosureFlow
	if not cache then
		cache = {}
		p.bqClosureFlow = cache
	end
	local flow = cache[F.id]
	if flow then
		return flow
	end
	flow = {}
	local sites = bqCreationPc(p, F)
	if sites then
		for _, c in sites do
			local i = p.origCode[c]
			flow[c] = true
			local held, q = { [i.a] = true }, c + i.size
			local captures = F.nups
			while q < p.sizecode do
				local j = p.origCode[q]
				if not j or bqJumpsInto(p, q, c, q) then
					break
				elseif captures > 0 then
					if j.op ~= OP.CAPTURE then
						break
					end
					captures -= 1
					flow[q] = true
				elseif j.op == OP.MOVE and held[j.b] then
					flow[q], held[j.a] = true, true
				else
					flow[q] = bqConsumes(F, j, held) or nil
					break
				end
				q += j.size
			end
		end
	end
	cache[F.id] = flow
	return flow
end

-- T: the caller's conditional jump at exactly site.endpc keeps the inlined callee's last line (Luau sets no new line
-- after an inline body). Certified only when the site delivers one result register that the jump tests, nothing
-- outside the site jumps there, the line is the callee's RETURN and last line, and no copy of the callee (a single-
-- return leaf) can emit this jump: a test after any leaf, a comparison only after a comparison-free leaf (with the
-- caller's LOADB pair of a comparison used as a value). Marks tails[pc] = callee for the certified pcs.
local function bqInlineTail(chunk, p, site, sourceEnd, tails)
	local F, T, E = chunk.protos[site.callee], site.target, site.endpc
	local i = p.origCode[E]
	if not F or type(T) ~= "number" or not i or not F.lines or bqHoldsInline(chunk, F, sourceEnd) then
		return
	end
	local kind = bqLeafKind(F)
	local line, last = p.lines[E], sourceEnd(F)
	local ret = F.origCode[F.sizecode - 1]
	if not kind or line ~= last or not ret or F.lines[F.sizecode - 1] ~= last then
		return
	end
	local prev = if p.origCode[E - 1] then E - 1 elseif p.origCode[E - 2] and p.origCode[E - 2].size == 2 then E - 2 else nil
	if not prev or prev < site.pc or p.lines[prev] ~= line or bqJumpsInto(p, E, site.pc, E) then
		return
	end
	if (i.op == OP.JUMPIF or i.op == OP.JUMPIFNOT) and i.a == T then -- a leaf copy has no test
		tails[E] = F
	elseif BQ_COMPARE[i.op] and kind == "plain" and table.find((readsWrites(i)), T) then
		tails[E] = F
		local l0 = p.origCode[E + i.size]
		local l1 = l0 and p.origCode[E + i.size + 1]
		if l1 and l0.op == OP.LOADB and l0.b == 0 and l0.c == 1 and l1.op == OP.LOADB and l1.b == 1 and l1.c == 0
			and l0.a == l1.a and jumpTarget(i) == l1.pc and p.lines[l0.pc] == line and p.lines[l1.pc] == line
			and not bqJumpsInto(p, l0.pc, E, E) and not bqJumpsInto(p, l1.pc, E, E + 1) then
			tails[l0.pc], tails[l1.pc] = F, F -- a plain leaf has no LOADB that skips
		end
	end
end

-- v16k deinline2 BQ4.1: unmatched/specialized inline bodies also make a partially restored chunk unsafe.
local function installInlineCoverage(chunk)
	local parents, byLine, ancestorCache = {}, {}, {}
	local function sourceEnd(p)
		if p.diMaxLine ~= nil then
			return p.diMaxLine
		end
		p.diMaxLine = false
		if not p.lines then
			return false
		end
		local last = p.linedefined
		for _, line in p.lines do
			last = math.max(last, line)
		end
		for _, id in p.p do
			local child = chunk.protos[id]
			local bound = child and sourceEnd(child)
			if not bound then
				return false
			end
			last = math.max(last, bound)
		end
		p.diMaxLine = last
		return last
	end
	for id = 0, #chunk.protos do
		for _, child in chunk.protos[id].p do
			parents[child] = parents[child] or {}
			table.insert(parents[child], chunk.protos[id])
		end
	end
	local function ancestorsOf(p)
		local ancestors = ancestorCache[p]
		if not ancestors then
			local stack = { p }
			ancestors = { [p] = true }
			while #stack > 0 do
				local child = table.remove(stack)
				for _, parent in parents[child.id] or EMPTY_LIST do
					if not ancestors[parent] then
						ancestors[parent] = true
						table.insert(stack, parent)
					end
				end
			end
			ancestorCache[p] = ancestors
		end
		return ancestors
	end
	local ownerIndex = nil
	local function ownersOf(line)
		local owners = byLine[line]
		if not owners then
			ownerIndex = ownerIndex or bqOwnerIndex(chunk, sourceEnd) -- #192: was a scan of every proto per line
			owners = bqOwnersAt(ownerIndex, line)
			byLine[line] = owners
		end
		return owners
	end
	-- v16k deinline2 R17: only this function's own text can witness its identity, never an inner inline body.
	chunk.inlineOwnLine = function(p, line)
		local last = sourceEnd(p)
		if not last or line < p.linedefined or line > last then
			return false
		end
		local ancestors = ancestorsOf(p)
		for _, owner in ownersOf(line) do
			if not ancestors[owner] then
				return false
			end
		end
		return true
	end
	chunk.inlineCoverageComplete = function()
		for id = 0, #chunk.protos do
			local p = chunk.protos[id]
			if p.failed or not sourceEnd(p) then
				return false
			end
		end
		for id = 0, #chunk.protos do
			local p = chunk.protos[id]
			local ancestors, covered, tails = ancestorsOf(p), {}, {}
			for _, site in chunk.inlineCallers[id] or EMPTY_LIST do
				for pc = site.pc, site.endpc - 1 do
					covered[pc] = true
				end
				bqInlineTail(chunk, p, site, sourceEnd, tails) -- #192 T: the consumer after an inline body
			end
			local created, createdReg = nil, nil
			for pc = 0, p.sizecode - 1 do
				local i = p.origCode[pc]
				if not i then
					continue
				end
				if i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE then
					local pid = i.op == OP.NEWCLOSURE and p.p[i.d] or (p.k[i.d] and p.k[i.d].proto)
					created = pid and chunk.protos[pid]
					createdReg = i.a
				elseif i.op == OP.SETGLOBAL and created and i.a == createdReg then
					-- v16k deinline2: naming the just-created global closure still does not execute its body.
				elseif i.op ~= OP.CAPTURE then
					created, createdReg = nil, nil
				end
				-- An inline return never emits RETURN, and vararg functions cannot be inlined.
				if covered[pc] or i.op == OP.RETURN or i.op == OP.PREPVARARGS then
					continue
				end
				local line = p.lines[pc]
				if not line or line <= 0 then
					return false
				end
				for _, owner in ownersOf(line) do
					-- Creating a closure is not executing its body. Ancestors are not available for inlining.
					if not owner.isvararg and not ancestors[owner] and owner ~= created and tails[pc] ~= owner
						and not bqBoundaryExempt(p, pc, owner) then
						chunk.inlineGap = { caller = id, pc = pc, line = line, owner = owner.id }
						return false
					end
				end
			end
		end
		return true
	end
end

-- upvalue u of a function -> the local function it refers to (closure of a register written exactly once)
local function indexClosureCreators(chunk)
	local creators = {} -- child proto -> list of { parent, pc, caps }
	local wcount = {}
	-- v16k perf: X -> register -> pcs of X's NEWCLOSURE / DUPCLOSURE instructions writing it (see upFunc)
	local closuresOf = {}
	for id = 0, #chunk.protos do
		local X = chunk.protos[id]
		local wc = {}
		for pc, i in X.code do
			-- v16j perf: counted without building rawRW's lists
			countWrites(i, wc)
			if i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE then
				local byReg = closuresOf[X]
				if not byReg then
					byReg = {}
					closuresOf[X] = byReg
				end
				local l = byReg[i.a]
				if not l then
					l = {}
					byReg[i.a] = l
				end
				table.insert(l, pc)
				local pid = i.op == OP.NEWCLOSURE and X.p[i.d] or (X.k[i.d] and X.k[i.d].proto)
				if pid then
					local caps = {}
					local x = pc + i.size
					while X.code[x] and X.code[x].op == OP.CAPTURE do
						table.insert(caps, X.code[x])
						x += 1
					end
					creators[pid] = creators[pid] or {}
					-- v16j: keep the creation site with its unique creator (regress RDI06, RDI10)
					table.insert(creators[pid], { X = X, pc = pc, caps = caps })
				end
			end
		end
		wcount[X] = wc
	end
	local idOf = {}
	for id = 0, #chunk.protos do
		idOf[chunk.protos[id]] = id
	end
	return creators, wcount, closuresOf, idOf
end

local function installUpFunc(chunk, creators, wcount, closuresOf, idOf)
	local function upFunc(Q, u, depth)
		depth = depth or 0
		local cr = creators[idOf[Q]]
		if depth > 8 or not cr or #cr ~= 1 then
			return nil
		end
		local X, cap = cr[1].X, cr[1].caps[u + 1]
		if not cap then
			return nil
		end
		if cap.a == 2 then
			return upFunc(X, cap.b, depth + 1)
		end
		local r = cap.b
		if wcount[X][r] ~= 1 then
			return nil
		end
		-- v16k perf: only the entries of X.code at the pcs indexed above instead of all of X.code. Entries are
		-- only ever replaced by pseudo instructions (op -1) or, when analyzeProto restarts from p.origCode, by a
		-- clone of the instruction that was at the same pc when the index was built (origCode is snapshotted just
		-- before), and operands never change: so the closures writing r in X.code are exactly the current
		-- entries at those pcs that are still closures writing r. r is written once (wcount), so there is at most
		-- one such pc and the iteration order does not matter; the conditions are tested as before.
		for _, cpc in (closuresOf[X] and closuresOf[X][r]) or EMPTY_LIST do
			local i = X.code[cpc]
			-- v16j: a real capture must also refer to the immutable closure available at creation,
			-- not one replaced via an upvalue (regress RDI18_mutable_candidate_also_captured).
			if i and (i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE) and i.a == r
				and keepsValueFrom(X, i.pc, r) and dominatesCreation(X, i.pc, cr[1].pc) then
				local pid = i.op == OP.NEWCLOSURE and X.p[i.d] or (X.k[i.d] and X.k[i.d].proto)
				return pid and chunk.protos[pid]
			end
		end
		return nil
	end
	chunk.upFunc = function(Q, u)
		return upFunc(Q, u, 0)
	end
end

local function installCaptureChecks(chunk, creators, idOf)
	-- v16k deinline2: identify the cell/value captured at a unique creation site, through UPVAL captures.
	local captureSources, captureViews, captureMaps = {}, {}, {}
	local function captureSource(Q, u, depth)
		if depth >= 8 then
			return nil
		end
		local row = captureSources[Q]
		if not row then
			row = {}
			captureSources[Q] = row
		end
		if row[u] ~= nil then
			return row[u] or nil
		end
		row[u] = false
		local cr = creators[idOf[Q]]
		if not cr or #cr ~= 1 then
			return nil
		end
		local X, cap = cr[1].X, cr[1].caps[u + 1]
		if not cap then
			return nil
		end
		local source
		if cap.a == 2 then
			source = captureSource(X, cap.b, depth + 1)
		elseif cap.a == 0 or cap.a == 1 then
			source = { X = X, r = cap.b, pc = cr[1].pc, ref = cap.a == 1 }
		end
		row[u] = source or false
		return source
	end
	-- v16k deinline2 R20: index original close/back-edge positions once, not once per accepted call.
	local captureRanges = {}
	local function captureLowerBound(pcs, pc)
		local lo, hi = 1, #pcs + 1
		while lo < hi do
			local mid = (lo + hi) // 2
			if pcs[mid] < pc then
				lo = mid + 1
			else
				hi = mid
			end
		end
		return lo
	end
	local function sameCapture(a, b)
		if not a or not b then
			return nil
		elseif a == b then
			return "cell"
		elseif a.X ~= b.X or a.r ~= b.r then
			return nil
		end
		local X, lo, hi = a.X, math.min(a.pc, b.pc), math.max(a.pc, b.pc)
		if a.ref and b.ref then
			-- v16k deinline2: separate REF captures share a cell only without closing or repeated creation.
			local info = captureRanges[X]
			if not info then
				local closes, backPcs, backMin = {}, {}, {}
				for pc = 0, X.sizecode - 1 do
					local i = X.origCode[pc]
					if not i then
						continue
					end
					if i.op == OP.CLOSEUPVALS then
						table.insert(closes, { pc = pc, r = i.a })
					end
					local t = jumpTarget(i)
					if t and t <= pc then
						table.insert(backPcs, pc)
						table.insert(backMin, t)
					end
				end
				-- The earliest target among edges ending at/after lo detects every overlap with [lo, hi].
				for n = #backMin - 1, 1, -1 do
					backMin[n] = math.min(backMin[n], backMin[n + 1])
				end
				info = { closes = closes, byReg = {}, backPcs = backPcs, backMin = backMin }
				captureRanges[X] = info
			end
			local pcs = info.byReg[a.r]
			if not pcs then
				pcs = {}
				for _, close in info.closes do
					if close.r <= a.r then
						table.insert(pcs, close.pc)
					end
				end
				info.byReg[a.r] = pcs
			end
			local close = pcs[captureLowerBound(pcs, lo + 1)]
			if close and close < hi then
				return nil
			end
			local target = info.backMin[captureLowerBound(info.backPcs, lo)]
			if target and target <= hi then
				return nil
			end
			return "cell"
		elseif not a.ref and not b.ref then
			-- v16k deinline2: do not prepopulate the live proto's timing-sensitive keepsValueFrom cache.
			local view = captureViews[X]
			if not view then
				view = { code = X.origCode }
				captureViews[X] = view
			end
			if keepsValueFrom(view, lo, a.r) then
				return "value"
			end
		end
		return nil
	end
	-- v16k deinline2 CD: a CAPTURE register must still denote that captured cell/value at the inline site.
	chunk.inlineBindingSafe = function(Q, P, defpc, caps, sitepc)
		if not dominatesCreation(Q, defpc, sitepc) then
			return false
		end
		local needs = P.diCaptureNeeds
		if not needs then
			needs = {}
			for _, i in P.origCode do
				if i.op == OP.GETUPVAL or i.op == OP.SETUPVAL then
					needs[i.b] = needs[i.b] or i.op == OP.SETUPVAL
				end
			end
			P.diCaptureNeeds = needs
		end
		for u, writes in needs do
			local cap = caps[u + 1]
			if not cap then
				return false
			elseif cap.kind == "up" then
				-- The caller operand is checked against this CAPTURE_UPVAL index, never the callee's u.
				if cap.i < 0 or cap.i >= Q.nups then
					return false
				end
			else
				local source = { X = Q, r = cap.r, pc = defpc, ref = cap.ref }
				local current = { X = Q, r = cap.r, pc = sitepc, ref = cap.ref }
				local kind = sameCapture(source, current)
				if not kind or (writes and kind ~= "cell") then
					return false
				end
			end
		end
		return true
	end
	chunk.outerCaps = function(Q, P)
		if P.nups == 0 then
			return EMPTY_LIST
		end
		local row = captureMaps[Q]
		if not row then
			row = {}
			captureMaps[Q] = row
		end
		if row[P] ~= nil then
			return row[P] or nil
		end
		row[P] = false
		local needs, caps = {}, {}
		for _, i in P.origCode do
			if i.op == OP.GETUPVAL or i.op == OP.SETUPVAL then
				needs[i.b] = needs[i.b] or i.op == OP.SETUPVAL
			end
		end
		-- v16k deinline2: folded-away captures need no counterpart; SETUPVAL needs the same cell, not a copy.
		for u, writes in needs do
			local source = captureSource(P, u, 0)
			local found = false
			for v = 0, Q.nups - 1 do
				local kind = sameCapture(source, captureSource(Q, v, 0))
				if kind and (not writes or kind == "cell") then
					caps[u + 1] = { kind = "up", i = v }
					found = true
					break
				end
			end
			if not found then
				return nil
			end
		end
		row[P] = caps
		return caps
	end
end

local function installOuterFuncs(chunk, creators, idOf)
	-- local functions of enclosing functions that Q can see without capturing them (the compiler inlines
	-- calls without necessarily retaining an upvalue for the function itself)
	-- v16k deinline2: used callee upvalues are mapped separately by outerCaps.
	local localFuncsOf = {} -- X -> { {pc, r, P} } closures whose register keeps the function
	local function localFuncs(X)
		local l = localFuncsOf[X]
		if not l then
			l = {}
			for pc, i in X.code do
				if (i.op == OP.NEWCLOSURE or i.op == OP.DUPCLOSURE) and keepsValueFrom(X, pc, i.a) then
					local pid = i.op == OP.NEWCLOSURE and X.p[i.d] or (X.k[i.d] and X.k[i.d].proto)
					local P = pid and chunk.protos[pid]
					if P then -- v16k deinline2: outerCaps checks captured callees for this particular caller.
						table.insert(l, { pc = pc, r = i.a, P = P, pid = pid })
					end
				end
			end
			localFuncsOf[X] = l
		end
		return l
	end
	chunk.outerFuncs = function(Q)
		local out = {}
		local cur, depth = Q, 0
		while depth < 8 do
			depth += 1
			local cr = creators[idOf[cur]]
			if not cr or #cr ~= 1 then
				break
			end
			local X = cr[1].X
			local createPc = cr[1].pc
			if createPc then
				for _, lf in localFuncs(X) do
					if lf.P ~= Q and dominatesCreation(X, lf.pc, createPc) then
						-- v16k deinline2: only expose enclosing functions whose used captures are available here.
						local caps = chunk.outerCaps(Q, lf.P)
						if caps then
							table.insert(out, { X = X, pc = lf.pc, r = lf.r, P = lf.P, caps = caps })
						end
					end
				end
			end
			cur = X
		end
		return out
	end
	-- v16j perf: the levels chunk.outerFuncs(Q) walks (same order, same stop conditions; localFuncs(X) is built at
	-- the same moment), for deinline's indexed fast path, which applies lf.P ~= Q and dominatesCreation itself.
	-- Keep in sync with outerFuncs (diFastCands relies on it).
	chunk.outerLevels = function(Q)
		local out = {}
		local cur, depth = Q, 0
		while depth < 8 do
			depth += 1
			local cr = creators[idOf[cur]]
			if not cr or #cr ~= 1 then
				break
			end
			local X = cr[1].X
			local createPc = cr[1].pc
			if createPc then
				table.insert(out, { X = X, createPc = createPc, funcs = localFuncs(X) })
			end
			cur = X
		end
		return out
	end
end

local function reservePrintedGlobals(chunk, printer, options)
	printer.globals = collectGlobals(chunk)
	-- v16k read1: globals that only the decompiler's own code references (not the bytecode) must not be hidden by a
	-- debug-named local either (a `local table` / `local select` / `local vector` kept its name and captured them):
	-- the multret emulation's table.pack / table.unpack and the SETLIST emulation's table.move / select (Lifter),
	-- options.vectorCtor's root for vector constants (Printer:expr), the error(...) stub of a function that could not
	-- be decompiled (Printer:functionBody); the dispatch fallback's names are reserved below (regress RR1_03-RR1_05)
	printer.globals.table = true
	printer.globals.select = true
	local vroot = string.match(options.vectorCtor or "Vector3.new", "^[A-Za-z_][A-Za-z0-9_]*")
	local rtBlocked = {}
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		if p.nups >= 200 and p ~= chunk.main then
			rtBlocked[p] = true
		end
		if p.failed then
			printer.globals.error = true
		end
		for _, k in p.k or EMPTY_LIST do
			if vroot and k.type == "vector" then
				printer.globals[vroot] = true
			end
		end
	end
	-- v16k read1: a global whose name is no identifier is printed `_G["name"]` (Printer:expr), a reference to the
	-- global `_G` the bytecode does not make (crafted bytecode only; out/regress_crafted_g.py)
	local quoted = false
	for name in printer.globals do
		if not isIdent(name) then
			quoted = true
		end
	end
	if quoted then
		printer.globals._G = true
	end
	-- v16j: the state-machine fallback emulates loops with these globals: no printed local may hide them
	-- (only when some function will be printed that way, so other output is unchanged; regress RD001-RD005)
	if options.dispatchFallback ~= false then
		for id = 0, #chunk.protos do
			local p = chunk.protos[id]
			if not p.failed and ((p.structErrors or 0) > 0 or options.forceDispatch) then
				local loops = false
				for i in eachInsn(p) do
					if i.op == OP.FORNPREP or i.op == OP.FORGPREP or i.op == OP.FORGPREP_NEXT or i.op == OP.FORGPREP_INEXT then
						loops = true
						break
					end
				end
				if loops then
					-- DK2: exact function names may otherwise shadow type / typeof in dispatch loop checks.
					for _, n in { "tonumber", "getmetatable", "setmetatable", "rawget", "pcall", "error", "coroutine", "table",
						"type", "typeof" } do
						printer.globals[n] = true
					end
					break
				end
			end
		end
	end
	return rtBlocked
end

local function planRuntimeTable(chunk, printer, options, outerSkip, rtBlocked)
	-- v16k fix-r4a: the runtime table of the printed helpers (Printer:rtRef) is needed when the analysis created a
	-- helper (p.rtHelpers) or a function with a pairs / ipairs form (FORGPREP_NEXT / _INEXT: its type check) will be
	-- printed as a state machine (a single-entry generic `for` is a native loop there and needs none). Its name is
	-- reserved (no printed local can hide it) and it is declared in the main function's top scope (counted against
	-- the local limit when blocks are wrapped)
	local needRt = outerSkip.needRt == true and not outerSkip.noRt -- v16k fix-r4a R3b (below)
	-- v16k fix-r4a R3: Luau allows 200 upvalues; a function that uses the runtime table captures it, and so does every
	-- enclosing function up to the main one. A function on whose path (itself or an enclosing function, not the main
	-- one) a function already has 200 cannot: it prints the base forms (Printer:rtRef; regress R4A_R3_*)
	local blockedUse = false
	-- v16k fix-r4a R3b: Luau also allows 200 active locals per function, and the runtime table is a local of the main
	-- function for its whole body. A chunk whose printed main function needed exactly one local too many with it is
	-- printed again (outerSkip.noRt, below) with R3's base forms in every function (regress R282_*)
	if outerSkip.noRt then
		for id = 0, #chunk.protos do
			rtBlocked[chunk.protos[id]] = true
		end
	elseif next(rtBlocked) then
		-- Shared children keep the highest-id parent. The parser requires child < parent, so a
		-- descending pass propagates each parent's final decision without walking back to main.
		local parentOf = {}
		for id = 0, #chunk.protos do
			for _, cid in chunk.protos[id].p do
				parentOf[cid] = chunk.protos[id]
			end
		end
		for id = #chunk.protos, 0, -1 do
			local p = chunk.protos[id]
			if p ~= chunk.main and rtBlocked[parentOf[id]] then
				rtBlocked[p] = true
			end
		end
	end
	printer.rtBlocked = rtBlocked
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		local uses = p.rtHelpers
		if not uses and (rtBlocked[p] or not needRt) and options.dispatchFallback ~= false and not p.failed
			and ((p.structErrors or 0) > 0 or options.forceDispatch) then
			for i in eachInsn(p) do
				if i.op == OP.FORGPREP_NEXT or i.op == OP.FORGPREP_INEXT then
					uses = true
					break
				end
			end
		end
		if uses and rtBlocked[p] then
			blockedUse = true
		elseif uses then
			needRt = true
		end
	end
	if blockedUse or needRt then
		-- v16k fix-r4a R1/R3: the fallback lookups name these globals (Printer:rtRef): no printed local may hide them
		for _, name in { "table", "select", "type", "typeof", "error" } do
			printer.globals[name] = true
		end
	end
	return needRt
end

local function hasTailGuard(list)
	for _, st in list do
		if (st.t == "if" and st.guard) or (st.thenB and hasTailGuard(st.thenB)) or (st.elseB and hasTailGuard(st.elseB))
			or (type(st.body) == "table" and hasTailGuard(st.body))
		then
			return true
		end
	end
	return false
end

local function outputHeader(chunk, options, printer, clock0)
	local structErrors = 0
	for id = 0, #chunk.protos do
		local pr = chunk.protos[id]
		if not pr.usedDispatch then
			structErrors += pr.structErrors or 0
		end
	end
	Decompiler.lastErrorCount = printer.errors + structErrors
	local ms = (os.clock() - clock0) * 1000
	Decompiler.lastInfo = {
		ms = ms,
		trailingBytes = chunk.trailingBytes,
		opcodeKey = chunk.robloxEncoded and ROBLOX_OPCODE_KEY or nil,
		detection = chunk.detection,
		warnings = Decompiler.lastErrorCount,
	}
	local header = ""
	if options.header ~= false then
		header = ("-- Decompiled in %.1f ms\n"):format(ms)
		header ..= ("-- Decompiled with LuauDecompiler (bytecode v%d, %d functions, %d warnings)\n"):format(
			chunk.version, #chunk.protos + 1, Decompiler.lastErrorCount)
		if chunk.robloxEncoded then
			header ..= "-- Roblox client opcode encoding detected (opcodeKey = 227)\n"
		elseif chunk.detection == "ambiguous" then
			header ..= "-- note: opcode encoding ambiguous; decoded as plain (pass opcodeKey = 227 to override)\n"
		end
	end
	-- v11: ignored input is never silent, even with header = false (a short parse of corrupt input looks like this)
	if chunk.trailingBytes and chunk.trailingBytes > 0 then
		header ..= ("-- note: %d trailing bytes after the chunk were ignored\n"):format(chunk.trailingBytes)
	end
	return header
end

-- v16j: a print-time scope failure retries from bytecode with only the unsafe outer call sites disabled.
-- No placeholder from that attempt is returned (regress RDI11_definition_outside_printed_scope).
local function decompileOnce(bytecode, options, outerSkip, clock0, ctorSkip, forceRefusals)
	options = options or {}
	if options.disassemble then
		return Decompiler.disassemble(bytecode, options)
	end
	local chunk = parseAuto(bytecode, options)
	chunk.outerSkip = outerSkip
	chunk.buOff = outerSkip.buOff -- v16k fix_62127 (BU2): set by a retry below
	chunk.ctorSkip = ctorSkip -- v16k read2: measured-overflow refusals survive a fresh analysis (R2).
	chunk.forceRefusals = forceRefusals -- v16k fix_p (rollback): separate from inline/constructor retry policy.
	chunk.inlineUsers, chunk.inlineLiterals, chunk.inlineCallers = {}, {}, {} -- v16k deinline2 BQ: accepted-site dependencies.
	chunk.btTargetOnly = outerSkip.btTargetOnly -- v16k read2 R29: monotone whole-chunk endpoint choice.
	if options.strict and chunk.trailingBytes > 0 then
		error(("%d unexpected trailing bytes after the chunk (strict mode)"):format(chunk.trailingBytes), 0)
	end
	DI_CHUNK = chunk
	-- v16k fix_k (CS v11): every function printed as a state machine (boxes for captured variables): no CS late pass
	chunk.csDispatchAll = options.forceDispatch == true and options.dispatchFallback ~= false
	ENV_DYNAMIC = false
	for _, str in chunk.strings or EMPTY_LIST do
		if str == "getfenv" or str == "setfenv" then
			ENV_DYNAMIC = true
		end
	end
	-- v16: original code of every function, before analysis changes it (de-inlining compares against it)
	local ambiguousLines = {} -- v16k deinline2 BQ: a definition/last-code line can also contain code outside that function.
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		snapshotCode(p)
		-- v16k deinline2 BQ: dispatch bodies/capture wrappers cannot preserve an inlined call's stack identity.
		p.deinlineOn = options.deinline ~= false
			and not outerSkip.noInline -- v16k deinline2 BQ4.1: a mixed chunk retries with all restorations disabled.
			and not (options.forceDispatch and options.dispatchFallback ~= false)
			and p.lines ~= nil -- v16k deinline2 BQ/R13: g0 has no inlining provenance proof.
		p.ctorSkip = ctorSkip[id]
		p.diAmbiguousLines = ambiguousLines
		if p.lines then
			local last = p.linedefined
			for _, line in p.lines do
				last = math.max(last, line)
			end
			ambiguousLines[p.linedefined], ambiguousLines[last] = true, true
		end
	end
	-- v16k deinline2 BQ4.1: unmatched/specialized inline bodies also make a partially restored chunk unsafe.
	installInlineCoverage(chunk)
	-- upvalue u of a function -> the local function it refers to (closure of a register written exactly once)
	do
		local creators, wcount, closuresOf, idOf = indexClosureCreators(chunk)
		installUpFunc(chunk, creators, wcount, closuresOf, idOf)
		installCaptureChecks(chunk, creators, idOf)
		installOuterFuncs(chunk, creators, idOf)
	end
	chunk.noUnthread = options.forceDispatch and true or nil -- v16k fix_gij RD11 FB1: normal printing only
	for id = 0, #chunk.protos do
		local p = chunk.protos[id]
		-- v16k fix_scopes AO-f: structured without tail guards (set by an earlier attempt, below)
		p.noTailGuards = outerSkip.noTailGuards and outerSkip.noTailGuards[id] or nil
		local ok, err = pcall(analyzeProto, chunk, p)
		if not ok then
			p.failed = tostring(err)
		end
	end
	-- v16k deinline2 BQ4.1: every possible inline region must be restored, including nested callees.
	if next(chunk.inlineCallers) and not chunk.inlineCoverageComplete() then
		outerSkip.noInline, outerSkip.inlineGap = true, chunk.inlineGap
		return nil
	end
	if chunk.hasUnusedHome then
		pruneUnusedHomes(chunk, options)
	end
	local printer = Printer.new(chunk, options)
	local rtBlocked = reservePrintedGlobals(chunk, printer, options)
	local needRt = planRuntimeTable(chunk, printer, options, outerSkip, rtBlocked)
	local fctx = FuncCtx.new(printer, chunk.main, nil, {})
	fctx:pushScope()
	local rtVar = nil -- v16k fix-r4a R3b
	if needRt then
		local name, n = "__rt", 1
		while printer.globals[name] do
			n += 1
			name = "__rt" .. n
		end
		printer.globals[name] = true
		printer.rtName, printer.rtUsed = name, {}
		rtVar = fctx:declare(-3, name)
		fctx.rtLocal = true
	end
	local body = printer:functionBody(chunk.main, fctx)
	-- v16k fix_p (rollback): no policy decision or final output may consume a refused attempt's state.
	if forceRefusals and #forceRefusals.pending > 0 then
		return nil
	end
	if printer.retryOuter then
		outerSkip.noInline = true -- v16k deinline2 BQ4.1: printed-binding/cost refusals invalidate the entire chunk.
	end
	if printer.retryOuter or printer.retryCtor then
		return nil
	end
	-- v16k fix_scopes AO-f: a function printed over Luau's 200 active locals whose structure holds tail guards
	-- (Structurer:markGuard) is analysed once more without them (Structurer:conditionalBody); one that still exceeds
	-- the limit without them gets them back (tailGuardsKept: its text stays exactly the first attempt's). Monotone:
	-- each function goes unflagged -> flagged -> kept at most once; every other function prints exactly as before
	local undo = false
	for id in outerSkip.noTailGuards or EMPTY_LIST do
		if printer.overLimit and printer.overLimit[id] then
			outerSkip.noTailGuards[id] = nil
			outerSkip.tailGuardsKept = outerSkip.tailGuardsKept or {}
			outerSkip.tailGuardsKept[id] = true
			undo = true
		end
	end
	if undo then
		return nil
	end
	if printer.overLimit then
		local again = false
		for id in printer.overLimit do
			local p = chunk.protos[id]
			if p and p.ast and not (outerSkip.noTailGuards and outerSkip.noTailGuards[id])
				and not (outerSkip.tailGuardsKept and outerSkip.tailGuardsKept[id]) and hasTailGuard(p.ast)
			then
				outerSkip.noTailGuards = outerSkip.noTailGuards or {}
				outerSkip.noTailGuards[id] = true
				again = true
			end
		end
		if again then
			return nil
		end
	end
	-- v16k read2 R29: implicit local prediction and CG follow target sizing; do not mix them with BT input pins.
	if chunk.btPinned and (chunk.btTargetFollowing or chunk.cgUsed) and not outerSkip.btTargetOnly then
		outerSkip.btTargetOnly = true
		return nil
	end
	-- v16k fix_62127 (BU2): one endpoint for the whole program -- a BU refusal follows the target O level, an
	-- input-anchored table the input level: with both in this output, decompile again with the refusals off
	if (chunk.buRefused or chunk.cgUsed) and chunk.buAnchored and not outerSkip.buOff then -- v16k fix_62127 (CG): + cgUsed
		outerSkip.buOff = true
		return nil
	end
	-- v16k integ (#43 BU2 x #33 F): BU2's whole-program retry before F's body transform (independent insertions)
	body = printer:fixfResolve(body) -- v16k fix-f: `: any` where Luau would swap a printed `k + e` / `k * e`
	body = printer:resolveSingleResults(body) -- v16k fix_wx: every program write/escape is now known.
	-- v16k fix-r4a R3b: the runtime table is printed when a helper used it (Printer:rtPrelude) and is then active from
	-- the main function's first line to its last, so without it the printed peak is one lower: exactly 201 -> print
	-- the chunk again without it (above); a higher peak exceeds Luau's limit either way and keeps it
	if rtVar and next(printer.rtUsed) ~= nil and printer:localPeak(fctx, rtVar.localRoot) == Printer.LOCAL_LIMIT + 1 then -- v16k integ (#28.2 x kH): LOCAL_LIMIT is local to kH block H7 (Printer.LOCAL_LIMIT below it)
		outerSkip.noRt = true
		return nil
	end
	local prelude = printer:rtPrelude()
	if prelude then
		body = prelude .. body
	end
	body = printer:nilDeclResolve(body) -- v16k read1 (C4 k-line port, #62): `local x = nil` -> `local x` after planning
	return outputHeader(chunk, options, printer, clock0) .. body
end

-- v16k fix_p (rollback): clone the retry data graph without adding a chunk-level binding.
function Printer.copyAttemptState(x, seen)
	if type(x) ~= "table" then
		return x
	end
	seen = seen or {}
	if seen[x] then
		return seen[x]
	end
	local result = {}
	seen[x] = result
	for k, v in x do
		result[k] = Printer.copyAttemptState(v, seen)
	end
	return result
end

function Decompiler.decompile(bytecode, options)
	-- v16j: keep public argument-error locations and include all retry work in lastInfo.ms (regress RDI11)
	if type(bytecode) ~= "string" then
		error("bytecode must be a string", 2)
	end
	local clock0 = os.clock()
	-- v16j: refusals are monotone and call-site-specific; retry until every emitted binding is real
	-- (regress RDI11_definition_outside_printed_scope).
	local outerSkip, ctorSkip = { inline = {} }, {} -- v16k deinline2 BQ: print-time frame refusals survive reparsing.
	-- v16k fix_p (rollback): only refusal decisions survive an abandoned forced attempt.
	local forceRefusals = options and options.forceDispatch and { known = {}, pending = {} } or nil
	for _ = 1, 256 do
		local source
		if forceRefusals then
			forceRefusals.pending = {}
			local attempt = Printer.copyAttemptState({ outerSkip, ctorSkip })
			local ok, result = pcall(decompileOnce, bytecode, options, attempt[1], clock0, attempt[2], forceRefusals)
			if #forceRefusals.pending > 0 then
				local added = false
				for _, refusal in forceRefusals.pending do
					if forceRefusals.known[refusal.id] == nil then
						forceRefusals.known[refusal.id] = refusal.reason
						added = true
					end
				end
				if not added then
					error("internal error: repeated forced-dispatch refusal", 0)
				end
			else
				if not ok then
					error(result, 0)
				end
				outerSkip, ctorSkip = attempt[1], attempt[2]
				source = result
			end
		else
			source = decompileOnce(bytecode, options, outerSkip, clock0, ctorSkip)
		end
		if source then
			return source
		end
	end
	-- Each retry adds a refusal or advances an existing policy; never loop forever.
	error("internal error: printed bindings or constructor locals did not converge", 0)
end end --[[v16k integ (kH): close H8]]

do (function(...) ----------------------------------------------------------------------------------------------------
-- Fallback for control flow that cannot be expressed with if/while/repeat/for (e.g. a `return` inside a
-- loop of a function the optimizer inlined): the function is emitted as an explicit state machine over
-- its basic blocks. Every block keeps its original statements and jumps, so behaviour is preserved.
-- Only used for functions where structuring reported a problem.
----------------------------------------------------------------------------------------------------
do --[[v16k integ (kH): open H9]] local baseFunctionBody = Printer.functionBody
local DISPATCH_GROUP = 200
local baseClosure = Printer.closure
local MAX_DISPATCH_LOCALS = 180

-- a long-lived variable per register cannot give each loop iteration a fresh captured local
local function hasLoopScopedCaptures(p)
	local loops = {}
	for i in eachInsn(p) do
		local t = jumpTarget(i)
		if t and t <= i.pc then
			table.insert(loops, { t, i.pc })
		end
	end
	local refCap = false
	for i in eachInsn(p) do
		-- v16i: also captures inside value regions (regress R056); v16j perf: refCapsOf(i) ~= nil without the call
		if (i.op == OP.CAPTURE and i.a == 1) or (i.op ~= OP.CAPTURE and i.capRefs) then
			refCap = true
		end
	end
	if not refCap then
		return false
	end
	for i in eachInsn(p) do
		if i.op == OP.CLOSEUPVALS then
			for _, l in loops do
				if i.pc >= l[1] and i.pc <= l[2] then
					return true
				end
			end
		end
	end
	return false
end

function Printer:functionBody(p, fctx)
	-- v16k fix_p: a failed structuring attempt is never executable output, even if dispatch is disabled or fails.
	local broken = (p.structErrors or 0) > 0
	if not p.failed and (broken or self.options.forceDispatch) then
		if self.options.dispatchFallback ~= false then
			if broken then
				local res = self:dispatchBody(p, fctx)
				-- keep structErrors: the same function can be printed more than once (inlined copies)
				p.usedDispatch = true
				-- v16k deinline2 BQ/BS: automatic fallback must retain every original inlined body too.
				self:refuseInlineSites(self.chunk.inlineCallers[p.id])
				fctx:noteUnknown() -- v16k fix_scopes D1: its helper templates name globals
				self:checkCtorLocals(fctx) -- v16k integ: read2 R2: measure the successful printed function.
				return res
			end
			-- v16k fix_p (rollback): a fresh attempt prints the known-safe alternative without speculative state.
			local refusal = self.chunk.forceRefusals.known[p.id]
			if refusal ~= nil then
				self.errors += 1
				local note = string.rep("\t", fctx.indent) .. "-- note: forced dispatch refused: " .. refusal .. "\n"
				local body = baseFunctionBody(self, p, fctx)
				self:checkCtorLocals(fctx)
				return note .. body
			end
			-- v16k fix_p: forced-only refusal may use the known structured body, with an explicit warning.
			-- Preserve that AST before dispatch constructor moves mutate statements shared with basic blocks.
			local copy = Printer.copyAttemptState
			p.dispatchStructuredAst = p.dispatchStructuredAst or copy(p.ast)
			local saved = table.clone(fctx)
			saved.scopes, saved.counts = table.clone(fctx.scopes), table.clone(fctx.counts)
			saved.closureVars = table.clone(fctx.closureVars)
			saved.nameHint = fctx.nameHint and copy(fctx.nameHint)
			local vars, c = {}, fctx
			while c do
				for _, scope in c.scopes do
					for _, v in scope.vars do
						vars[v] = table.clone(v)
					end
				end
				c = c.parent
			end
			local savedErrors, savedRetry = self.errors, self.retryOuter
			local savedSkip = copy(self.chunk.outerSkip)
			local savedLocals = #fctx.printedLocals -- v16k integ: read2 R2 (rollback below).
			local savedSites = #self.fixfSites -- v16k fix-f: the discarded attempt's operands do not exist
			local pending = self.chunk.forceRefusals.pending
			local savedRefusals = #pending -- v16k fix_p (rollback): discard nested decisions with their parent text.
			local ok, res = pcall(self.dispatchBody, self, p, fctx)
			if ok then
				p.usedDispatch = true
				-- v16k deinline2 BQ/BS: automatic fallback must retain every original inlined body too.
				self:refuseInlineSites(self.chunk.inlineCallers[p.id])
				fctx:noteUnknown() -- v16k fix_scopes D1: its helper templates name globals
				self:checkCtorLocals(fctx) -- v16k integ: read2 R2: measure the successful printed function.
				return res
			end
			-- v16k fix_p (rollback): collect all refusals; the local repair only lets this discarded pass continue.
			for n = #pending, savedRefusals + 1, -1 do
				pending[n] = nil
			end
			table.insert(pending, { id = p.id, reason = string.gsub(tostring(res), "[\r\n]", " ") })
			table.clear(fctx)
			for k, v in saved do
				fctx[k] = v
			end
			-- v16k integ: read2 R2: the refused attempt's printed locals must not count (k12 dropped them too).
			for n = #fctx.printedLocals, savedLocals + 1, -1 do
				fctx.printedLocals[n] = nil
			end
			for k = #self.fixfSites, savedSites + 1, -1 do
				self.fixfSites[k] = nil
			end
			for v, state in vars do
				table.clear(v)
				for k, value in state do
					v[k] = value
				end
			end
			table.clear(self.chunk.outerSkip)
			for k, v in savedSkip do
				self.chunk.outerSkip[k] = v
			end
			self.errors, self.retryOuter = savedErrors + 1, savedRetry
			p.ast = p.dispatchStructuredAst
			local reason = string.gsub(tostring(res), "[\r\n]", " ")
			local note = string.rep("\t", fctx.indent) .. "-- note: forced dispatch refused: " .. reason .. "\n"
			local body = baseFunctionBody(self, p, fctx)
			self:checkCtorLocals(fctx) -- v16k integ: read2 R2 measures every printed body (k12's fallthrough).
			return note .. body
		elseif broken then
			error(("function %d could not be structured and dispatch fallback is disabled"):format(p.id), 0)
		end
	end
	local res = baseFunctionBody(self, p, fctx)
	self:checkCtorLocals(fctx)
	return res
end

-- In dispatch mode registers are long-lived variables, so a closure that captured a register *by value*
-- must not observe later writes to it: bind the captured values through a wrapper function.
function Printer:closure(e, fctx, header, selfMethod, rename)
	if not fctx.dispatch then
		return baseClosure(self, e, fctx, header, selfMethod, rename) -- v16k fix-self: alias names (Printer:selfAliases)
	end
	local valRegs, seen, boxed = {}, {}, {}
	for _, c in e.caps do
		if c.kind == "reg" and not seen[c.r] then
			local outerVar = fctx:lookup(c.r)
			if outerVar then
				outerVar.lastUse = fctx.seq
			end
			local isBox = c.ref and outerVar and string.sub(outerVar.name, -2) == ".v"
			if not c.ref or isBox then
				seen[c.r] = true
				boxed[c.r] = isBox
				table.insert(valRegs, c.r)
			end
		end
	end
	-- DJ: check shadowing inside the closure, including the root of a box or packed field.
	-- The wrapper gives captured registers in valRegs fresh names below.
	local proto = self.chunk.protos[e.proto]
	local djName = proto and proto.lines and proto.debugname
	if djName then
		local roots = {}
		for n, c in e.caps do
			local name
			if c.kind ~= "reg" then
				name = fctx.upNames[c.i]
			elseif not seen[c.r] then
				local v = fctx:lookup(c.r)
				name = v and v.name
			end
			roots[n] = name and string.match(name, "^[^.]+")
		end
		if djName == "_" or not FuncCtx.new(self, proto, fctx, roots):canShadow(djName, true) then
			djName = nil
		end
	end
	if #valRegs == 0 then
		-- Limit the extra local to this assignment and leave its target accessible.
		local djTarget = djName and header and string.match(header, "^([A-Za-z_][A-Za-z0-9_%.]*) = function$")
		if djTarget and string.match(djTarget, "^[A-Za-z_][A-Za-z0-9_]*") ~= djName and fctx.dispatchLocals
			and fctx.dispatchLocals + 1 <= 200 then
			local ind = string.rep("\t", fctx.indent)
			fctx.indent += 1
			local inner = baseClosure(self, e, fctx, "local function " .. djName, selfMethod)
			fctx.indent -= 1
			return "do\n" .. ind .. "\t" .. inner .. "\n" .. ind .. "\t" .. djTarget .. " = " .. djName .. "\n" .. ind .. "end"
		end
		return baseClosure(self, e, fctx, header, selfMethod)
	end
	if header and string.find(header, ":", 1, true) then
		-- `function a.b:m(...)` becomes `a.b.m = <wrapper>` with an explicit self parameter
		header = string.gsub(header, ":", ".")
		selfMethod = false
	end
	-- v16k read1 (CP): an anonymous definition's header is `NAME = function` (Printer:namedDef)
	local targetName = header and (string.match(header, "^function ([A-Za-z0-9_%.]+)$")
		or string.match(header, "^([A-Za-z0-9_%.]+) = function$"))
	local targetReg = nil
	if targetName then
		for n = #fctx.scopes, 1, -1 do
			for r, v in fctx.scopes[n].vars do
				if v.name == targetName and targetReg == nil then
					targetReg = r
				end
			end
		end
	end
	-- v16k fix_p: a keyed record snapshots arbitrarily many values/boxes without one argument register per capture.
	local packed = fctx.dispatchSpill or (fctx.dispatchLocals and fctx.dispatchLocals + #valRegs > 200)
	local args, params = {}, {}
	local selfName = nil
	fctx:pushScope(true) -- v16k read2: these are wrapper parameters, not caller locals (R2).
	fctx.indent += 1
	if djName then
		-- Reserve the name before allocating capN, capboxN or the packed record.
		fctx.counts[djName] = (fctx.counts[djName] or 0) + 1
		table.insert(fctx.scopes[#fctx.scopes].names, djName)
	end
	local capRecord = nil
	if packed then
		capRecord = fctx:uniqueName("_caps")
		fctx:declare(-4, capRecord)
		table.insert(params, capRecord)
	end
	for n, r in valRegs do
		-- v16k fix_k (AP): only a closure made in r refers to itself through r; one made elsewhere and moved into r
		-- (MOVE coalescing) captured r's previous value
		if r == targetReg and not boxed[r] and (e.dest == nil or e.dest == r) then
			selfName = djName or fctx:uniqueName("self_fn")
			fctx:declare(r, selfName)
		else
			local outer = nil
			for n = #fctx.scopes - 1, 1, -1 do
				outer = outer or fctx.scopes[n].vars[r]
			end
			if boxed[r] then
				-- bind the box that exists now (a later CLOSEUPVALS replaces the outer box)
				table.insert(args, (packed and ("c" .. n .. " = ") or "") .. string.sub(outer.name, 1, -3))
				local nm = packed and (capRecord .. ".c" .. n) or fctx:uniqueName("capbox", true)
				if not packed then
					fctx.counts[nm] = (fctx.counts[nm] or 0) + 1
					-- v16k read1: listed in the wrapper's scope like dispatchBody's boxes, so popScope frees it; unfreed,
					-- every render took a new number: a closure nested d multi-line tables deep (rendered 2^d times by the
					-- table's second pass) printed capbox<2^d> (ledger BD)
					table.insert(fctx.scopes[#fctx.scopes].names, nm)
					table.insert(params, nm)
				end
				fctx:declare(r, nm .. ".v")
				fctx:lookup(r).field = packed or nil -- v16k integ (rev_fix_p R19, 5th resolution): a record slot is not a local.
			else
				table.insert(args, (packed and ("c" .. n .. " = ") or "") .. (outer and outer.name or "nil"))
				local nm = packed and (capRecord .. ".c" .. n) or fctx:uniqueName("cap", true)
				fctx:declare(r, nm)
				fctx:lookup(r).field = packed or nil -- v16k integ (rev_fix_p R19, 5th resolution): a record slot is not a local.
				if not packed then
					table.insert(params, nm)
				end
			end
		end
	end
	local inner = baseClosure(self, e, fctx, djName and ("local function " .. djName) or nil, selfMethod)
	fctx.indent -= 1
	fctx:popScope()
	local ind = string.rep("\t", fctx.indent)
	local body
	if djName then
		body = ind .. "\t" .. inner .. "\n" .. ind .. "\treturn " .. djName
	elseif selfName then
		body = ind .. "\tlocal " .. selfName .. "\n" .. ind .. "\t" .. selfName .. " = " .. inner .. "\n" .. ind .. "\treturn " .. selfName
	else
		body = ind .. "\treturn " .. inner
	end
	local arguments = table.concat(args, ", ")
	if packed then
		arguments = "{" .. arguments .. "}"
	end
	local wrapper = "(function(" .. table.concat(params, ", ") .. ")\n" .. body .. "\n" .. ind .. "end)(" .. arguments .. ")"
	if targetName then
		return targetName .. " = " .. wrapper
	end
	return wrapper
end

-- v16k fix_62127 (review R1): can storing key e into a table raise? Only a nil or NaN key does ("table index is
-- nil / NaN"); any key that is not a string / boolean / non-NaN number constant may be one at run time.
local function ctorKeyMayRaise(e)
	if e.t ~= "k" then
		return true
	end
	return not (e.kind == "string" or e.kind == "boolean" or (e.kind == "number" and e.v == e.v))
end
-- v16k fix_62127 (review R2, bug AF): is constructor / store key e a register that the SETTABLE itself reads, i.e.
-- after the item's value was evaluated (a local variable; with a by-reference capture the value's code can change
-- it)? A computed key -- and a copy with its own evaluation position (seq / copied) -- was evaluated before the value.
local function ctorKeyReadLate(e)
	return e.t == "reg" and not e.seq and not e.copied
end
-- move cut table constructors to the block that fills them (see fix_dispatch_ctor_move.py)
-- v16k fix_62127 (review R6, AB11; AB14): split = splitDispatchCtors, which runs after this pass (splitNeed counts the
-- temporaries it will make); canSpill = the printer stores registers in a frame record when they do not fit in locals
-- (fix_p's dispatch printer decides that on the final IR, after this pass): then no move is limited by the local budget.
-- AB14: the helpers are local to this function (no new chunk-level locals: the decompiler's main chunk is near Luau's
-- 200-local limit)
local ctorKeyProbeShared, dispatchUsedCountShared, dispatchRefOpenShared local function moveDispatchCtors(p, split, canSpill) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	if p.dispatchCtorsMoved or not p.nextTemp then
		return
	end
	p.dispatchCtorsMoved = true
	-- v16k fix_62127 (NEW1): review R1's scratch insertion `rN = {[kk] = true}` for key kk (a constant or a move temporary)
	-- at pc, or nil when kk cannot raise or was already checked where it was evaluated (a later move of the same
	-- constructor copies the checked temporary into a new one: keyChecked travels with it)
	local ctorKeyProbe = ctorKeyProbeShared if not ctorKeyProbe then function ctorKeyProbe(p, kk, pc)
		if not ctorKeyMayRaise(kk) or kk.keyChecked then
			return nil
		end
		if kk.t ~= "k" then
			kk.keyChecked = true -- only on our own temporaries (constant nodes may be shared; a nil / NaN one always raises)
		end
		-- v16k fix_62127 (review R6): the scratch table is never read, so one register serves every probe of the function
		p.ctorProbeReg = p.ctorProbeReg or p.nextTemp()
		return { t = "assign", targets = { Reg(p.ctorProbeReg) },
			values = { { t = "table", items = { { k = kk, v = K(true, "boolean") } } } }, pc = pc }
	end ctorKeyProbeShared = ctorKeyProbe end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k fix_62127 (bug AB): does statement x fill the cut constructor in register R? An index store into R, or a
	-- SETLIST emulated as a call (call.setlistMulti: the multret `(function(t, ...) table.move(...) end)(R, ...)` or
	-- `table.move({...}, 1, n, i, R)`) -- the same test rejoinCtors uses to take it into the constructor. Before, only
	-- the index store counted: a constructor whose positional tail ends in a multret call, cut by an O2-inlined call,
	-- stayed split (fuzz_r1 60713 forced) and table.move's rawsets left the array part at the printed constructor's
	-- size (SETLIST grows it), so #t differed.
	local function dispatchCtorFiller(x, R)
		if not x then
			return false
		end
		if x.t == "assign" and #x.targets == 1 then
			local tg = x.targets[1]
			return tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == R
		end
		local sm = x.t == "callstmt" and x.call.setlistMulti
		if not sm then
			return false
		end
		local tgt = sm.target or x.call.args[1]
		return type(tgt) == "table" and tgt.t == "reg" and tgt.r == R and not MENTIONS_REG(sm.vals, R)
	end
	-- v16k fix_62127 (bug AB): where the moved creation goes in the first block that uses register R: right before the
	-- block's first statement that mentions R, if that statement fills the constructor (statements before it, e.g. an
	-- O2-inlined call's own stores, do not touch the table, which nothing else can reach yet). nil = no move. A close
	-- of R's box (CLOSEUPVALS a <= R -> rebox) before it would hand the moved table to a different box: no move then.
	local function dispatchCtorFillAt(user, R)
		for k, x in user.stmts do
			if x.t == "close" and x.r <= R then
				return nil
			end
			if MENTIONS_REG(x, R) then
				return dispatchCtorFiller(x, R) and k or nil
			end
		end
		return nil
	end
	-- v16k fix_62127 (review R6): the registers Printer:dispatchBody declares as locals (its `used` set: registers in the
	-- blocks' statements / conditions / loop headers, numeric / generic for registers, captures), counted the same way
	local dispatchUsedCount = dispatchUsedCountShared if not dispatchUsedCount then function dispatchUsedCount(p)
		local used, seen = {}, {}
		local function collect(x)
			if type(x) ~= "table" or seen[x] then
				return
			end
			seen[x] = true
			if (x.t == "reg" or x.t == "regref" or x.kind == "reg") and type(x.r) == "number" then
				used[x.r] = true
			end
			for _, v in x do
				if type(v) == "table" then
					collect(v)
				end
			end
		end
		for _, b in p.blocks do
			collect(b.stmts)
			collect(b.cond)
			collect(b.forn)
			collect(b.forg)
			local term = b.term
			if term then
				local op = term.op
				if op == OP.FORNPREP or op == OP.FORNLOOP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT
					or op == OP.FORGPREP_NEXT then
					for r = term.a, term.a + 2 do
						used[r] = true
					end
				elseif op == OP.FORGLOOP then
					for r = term.a, term.a + 2 + bit32.band(term.aux, 0xff) do
						used[r] = true
					end
				end
			end
		end
		for i in eachInsn(p) do
			if i.op == OP.CAPTURE and i.a ~= 2 then
				used[i.b] = true
			end
			for r in i.capRefs or EMPTY_LIST do
				used[r] = true
			end
		end
		local n = 0
		for _ in used do
			n += 1
		end
		return n
	end dispatchUsedCountShared = dispatchUsedCount end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k fix_62127 (restack on AB14): dispatchRefOpen is local to moveDispatchCtors (no new chunk-level locals)
	-- v16k fix_62127 (NEW5): may a closure that captured register R by reference be open at the creation (pc cpc, block
	-- cb) of a constructor in R? A capture before cpc: open until a later CLOSEUPVALS a <= R (pc order, as before). A
	-- capture at or after cpc: only if cb can be reached from it (a loop) without passing a CLOSEUPVALS a <= R. Before,
	-- every later capture counted, so a cut constructor whose register is reused later by a by-reference captured local
	-- kept its stores out of the move and stayed split (fuzz_r1 78854 forced: #t 0 instead of 5).
	local dispatchRefOpen = dispatchRefOpenShared if not dispatchRefOpen then function dispatchRefOpen(p, R, cpc, cb)
		local function closes(ii)
			return ii.op == OP.CLOSEUPVALS and ii.a <= R
		end
		local function closesIn(x, upto)
			for _, ii in x.insns do
				if upto and ii.pc >= upto then
					return false
				end
				if closes(ii) then
					return true
				end
			end
			return false
		end
		local function reachesCreation(ci)
			local cbk = p.blockOf and p.blockOf[ci.pc]
			if not cbk then
				return true
			end
			local after = false
			for _, ii in cbk.insns do
				if after and closes(ii) then
					return false
				end
				after = after or ii == ci
			end
			local seen, stack = {}, {}
			for _, sb in cbk.succ do
				table.insert(stack, sb)
			end
			while #stack > 0 do
				local x = table.remove(stack)
				if not seen[x] then
					seen[x] = true
					if x == cb then
						if not closesIn(x, cpc) then
							return true
						end
					elseif not closesIn(x) then
						for _, sb in x.succ do
							table.insert(stack, sb)
						end
					end
				end
			end
			return false
		end
		local open = false
		for ii in eachInsn(p) do
			local caps = refCapsOf(ii)
			local capR = caps and table.find(caps, R) ~= nil
			if ii.pc >= cpc then
				if capR and reachesCreation(ii) then
					return true
				end
			elseif capR then
				open = true
			elseif closes(ii) then
				open = false
			end
		end
		return open
	end dispatchRefOpenShared = dispatchRefOpen end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- DW: an open capture can observe the old table without mentioning its register.
	-- Only cross instructions that cannot call Lua (including metamethods), raise or exit.
	local function dispatchRefMayRun(cb, cpc, region, user, fillAt)
		local safe = {}
		for _, n in { "NOP", "LOADNIL", "LOADB", "LOADN", "LOADK", "LOADKX", "MOVE", "GETUPVAL", "SETUPVAL", "CLOSEUPVALS",
			"NEWTABLE", "DUPTABLE", "SETLIST", "NEWCLOSURE", "DUPCLOSURE", "CAPTURE", "JUMP", "JUMPBACK", "JUMPX", "JUMPIF",
			"JUMPIFNOT", "JUMPXEQKNIL", "JUMPXEQKB", "JUMPXEQKN", "JUMPXEQKS", "NOT", "AND", "OR", "ANDK", "ORK", "COVERAGE",
			"FORNLOOP", "GETVARARGS", "PREPVARARGS" } do
			safe[OP[n]] = true
		end
		local function runs(x, from, upto)
			for _, ii in x.insns do
				if not ii.dead and (from == nil or ii.pc > from) and (upto == nil or ii.pc <= upto) and not safe[ii.op] then
					return true
				end
			end
			return false
		end
		if runs(cb, cpc, nil) then
			return true
		end
		for x in region do
			if x ~= cb and x ~= user and runs(x, nil, nil) then
				return true
			end
		end
		-- A statement's pc is its last defining instruction. The filler itself stays after the creation.
		local last = nil
		for k = 1, fillAt - 1 do
			local pc = user.stmts[k].pc
			if not pc then
				return runs(user, nil, nil)
			end
			last = math.max(last or pc, pc)
		end
		return last ~= nil and runs(user, nil, last)
	end
	-- v16k fix_62127 (review R6, AB11): the temporaries split (= splitDispatchCtors) makes in one statement list (all blocks if list
	-- is nil). AB12 (speed): the pass treats each statement on its own (its temporaries are fresh registers that only that
	-- statement's rewrite reads, its scratch insertions are deduplicated only on those), so the count of a list is the sum
	-- over its statements, and a statement's count is computed once (statements are never changed in place: a move
	-- builds new ones) -- a move then costs only its new statements. A statement's count: the pass itself, run on a
	-- one-statement copy through a proxy of p whose nextTemp counts (and hands out negative register numbers, so no real
	-- register is mistaken for one of its temporaries); 0 without running it unless the statement holds a constructor item
	-- `[K] = V` whose key K is a register captured by reference (the only thing the pass rewrites).
	local function splitNeed(p, list)
		local boxed = p.dispatchSplitBoxed
		if boxed == nil then
			boxed = false
			for i in eachInsn(p) do
				for _, r in refCapsOf(i) or EMPTY_LIST do
					boxed = boxed or {}
					boxed[r] = true
				end
			end
			p.dispatchSplitBoxed = boxed
		end
		if not boxed then
			return 0
		end
		local cache = p.dispatchSplitNeedOf
		if not cache then
			cache = {}
			p.dispatchSplitNeedOf = cache
		end
		local function boxKeyItem(x, seen)
			-- v16k fix_62127 (AB13, speed): a constant or a register read holds no constructor (K() / Reg() nodes carry only
			-- scalar fields and annotations -- seq / outer stamps, flags -- plus orderParent, which is not followed)
			if type(x) ~= "table" or seen[x] or x.t == "k" or x.t == "reg" then
				return false
			end
			seen[x] = true
			if x.t == "table" and type(x.items) == "table" then
				for _, it in x.items do
					if type(it) == "table" and type(it.k) == "table" and it.k.t == "reg" and boxed[it.k.r] then
						return true
					end
				end
			end
			for k, v in x do
				if type(v) == "table" and k ~= "orderParent" and boxKeyItem(v, seen) then
					return true
				end
			end
			return false
		end
		local function need(st)
			local c = cache[st]
			if c == nil then
				c = 0
				if boxKeyItem(st, {}) then
					local q = setmetatable({ blocks = { { stmts = { st } } }, dispatchCtorsSplit = false, nextTemp = function()
						c += 1
						return -c
					end }, { __index = p })
					split(q)
				end
				cache[st] = c
			end
			return c
		end
		local n = 0
		if list then
			for _, st in list do
				n += need(st)
			end
		else
			for _, b in p.blocks do
				for _, st in b.stmts do
					n += need(st)
				end
			end
		end
		return n
	end
	local blocks = p.blocks
	-- v16k fix_62127 (review R6): every temporary a move makes is a local of the printed function (Luau: 200 active
	-- locals, 255 registers; the dispatch printer allows MAX_DISPATCH_LOCALS and p.maxstack + its locals <= 240). A
	-- move that would take the function past that is undone: the table stays split there, as without the move.
	-- AB11: the room left for the moves is that limit minus the registers already used minus EVERYTHING
	-- splitDispatchCtors will add afterwards (exact, per statement list; was a fixed reserve of 8 locals); a move pays
	-- its own temporaries plus the change of that need in the two lists it rewrites (a constructor rejoined in the using
	-- block can give splitDispatchCtors more to do, a moved one less)
	local budget, needOf = nil, {}
	-- v12: blocks reachable from the entry; dead blocks left by the optimizer are not real predecessors (R014)
	local live = {}
	do
		local stack = { p.blockAt[0] }
		while #stack > 0 do
			local x = table.remove(stack)
			if x and not live[x] then
				live[x] = true
				for _, sb in x.succ do
					table.insert(stack, sb)
				end
			end
		end
	end
	local function blockMentions(b, R)
		return MENTIONS_REG(b.stmts, R) or MENTIONS_REG(b.cond, R) or MENTIONS_REG(b.forn, R) or MENTIONS_REG(b.forg, R)
			or (b.term and (b.term.op == OP.FORNPREP or b.term.op == OP.FORGPREP or b.term.op == OP.FORGPREP_INEXT
				or b.term.op == OP.FORGPREP_NEXT or b.term.op == OP.FORNLOOP or b.term.op == OP.FORGLOOP)
				and R >= b.term.a and R <= b.term.a + 3 + (b.term.aux and bit32.band(b.term.aux, 0xff) or 0))
	end
	for _, b in blocks do
		local list = b.stmts
		for n = #list, 1, -1 do
			local st = list[n]
			local tbl = st.t == "assign" and #st.targets == 1 and #st.values == 1 and st.targets[1].t == "reg"
				and st.values[1]
			local hasMulti = false
			if tbl and tbl.t == "table" then
				for _, it in tbl.items do
					if it.v.multret then
						hasMulti = true -- a temporary would truncate it to one value (regress R022)
					end
				end
			end
			if tbl and tbl.t == "table" and tbl.ntB ~= nil and not hasMulti
				and not (p.ctorSkip and p.ctorSkip[st.pc]) then
				local R = st.targets[1].r
				local laterUse = false
				-- v16k fix_62127: plain keyed stores into the table left as statements in this block move with it (their
				-- keys / values are still evaluated here, into temporaries), so the using block can rejoin the whole
				-- constructor. markConstructors leaves the [k] items of a constructor cut before its SETLIST as
				-- statements (fuzz_r1 62127 forced: `[4] = v36` before an O2-inlined call); printed split, the table's
				-- `_ = nil` hash padding is a real dead key, and the extra rehash changed #t.
				local laterStores = {}
				-- a closure that captured R by reference and is still open could observe the table between its
				-- creation and the moved stores: then nothing moves (R reused after its captured variable was
				-- closed is fine: fuzz_r1 62127 reuses the register of a loop's captured local)
				local refOpen = false
				if p.refCaptured and p.refCaptured[R] then
					refOpen = dispatchRefOpen(p, R, st.pc or 0, b) -- v16k fix_62127 (NEW5)
				end
				for k = n + 1, #list do
					local x = list[k]
					if MENTIONS_REG(x, R) then
						local tg = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.targets[1]
						-- v16k fix_62127 (NEW1): any key not mentioning R; one that may raise (nil / NaN) is inserted into a
						-- scratch table where the store was (ctorKeyProbe), so the error stays there
						local kc = tg and tg.t == "index" and not MENTIONS_REG(tg.key, R)
						if kc and tg.obj.t == "reg" and tg.obj.r == R and not MENTIONS_REG(x.values[1], R)
							and x.values[1].t ~= "closure" and not refOpen and st.pc then
							table.insert(laterStores, k)
						elseif x.t == "callstmt" and not refOpen and st.pc and x.call.setlistMulti
							and not x.call.setlistMulti.multret and dispatchCtorFiller(x, R) then
							-- A fixed SETLIST can cross another cut with the constructor. A multret
							-- tail cannot: saving it in individual temporaries would truncate it.
							table.insert(laterStores, k)
						else
							laterUse = true
						end
					end
				end
				if not laterUse and not MENTIONS_REG(b.cond, R) and not MENTIONS_REG(b.forn, R)
					and not MENTIONS_REG(b.forg, R) then
					-- blocks reachable from b without passing a block that mentions R: none of them may use R except
					-- the single first user, and every way into that user must come from this region
					local region, user, ok = { [b] = true }, nil, true
					local stack = {}
					for _, sb in b.succ do
						table.insert(stack, sb)
					end
					while #stack > 0 do
						local x = table.remove(stack)
						if x == b then
							ok = false -- loops back to the creation: a later iteration would see the moved table
						elseif not region[x] then
							region[x] = true
							if blockMentions(x, R) then
								if user and user ~= x then
									ok = false
								end
								user = x
							else
								for _, sb in x.succ do
									table.insert(stack, sb)
								end
							end
						end
					end
					if ok and user then
						for _, pb in user.preds do
							if live[pb] and (not region[pb] or pb == user) then
								ok = false
							end
						end
					end
					if ok and user then
						-- v16k fix_p (CM): creation must dominate the user, including entry's implicit incoming path.
						local seenD, stD = { [b] = true }, { p.blockAt[0] }
						while #stD > 0 do
							local x = table.remove(stD)
							if x == user then
								ok = false
								break
							end
							if x and not seenD[x] then
								seenD[x] = true
								for _, sb in x.succ do
									table.insert(stD, sb)
								end
							end
						end
					end
					if ok and user then
						-- v12m: the user block must not lie on a cycle, or the moved creation would run once per
						-- iteration instead of once (regress R025)
						local seen, st2 = {}, {}
						for _, sb in user.succ do
							table.insert(st2, sb)
						end
						-- a cycle that goes back through the creation block b is fine: the table is re-created every
						-- iteration in the original as well
						seen[b] = true
						while #st2 > 0 and ok do
							local x = table.remove(st2)
							if x == user then
								ok = false
							elseif not seen[x] then
								seen[x] = true
								for _, sb in x.succ do
									table.insert(st2, sb)
								end
							end
						end
					end
					-- v16k fix_62127 (bug AB): the filling statement may be a SETLIST-emulation call and need not be the
					-- block's first statement (dispatchCtorFillAt); the creation goes right before it
					local fillAt = ok and user and dispatchCtorFillAt(user, R)
					if fillAt and refOpen and dispatchRefMayRun(b, st.pc or -1, region, user, fillAt) then
						fillAt = nil
					end
					if fillAt and not budget and not canSpill then -- v16k fix_62127 (AB14): no local budget when P spills
						-- v16k fix_62127 (review R6, AB11): splitDispatchCtors' temporaries reserved exactly (see above)
						budget = math.min(MAX_DISPATCH_LOCALS, 240 - p.maxstack) - dispatchUsedCount(p) - splitNeed(p)
					end
					if fillAt and not canSpill and budget <= 0 then
						fillAt = nil -- v16k fix_62127 (review R6): no locals left for temporaries
					end
					local savedList, savedUser, nextTemp, made, probeReg = nil, nil, p.nextTemp, 0, p.ctorProbeReg
					local needB, needU -- v16k fix_62127 (review R6, AB11): splitNeed of the two lists before the move
					if fillAt and not canSpill then
						-- v16k fix_62127 (review R6): count the move's temporaries; keep both lists to undo it
						savedList, savedUser = table.clone(list), table.clone(user.stmts)
						needB = needOf[b] or splitNeed(p, list)
						needU = needOf[user] or splitNeed(p, user.stmts)
						p.nextTemp = function()
							made += 1
							return nextTemp()
						end
					end
					if fillAt then
						-- evaluate the existing entries here, create the table in the using block
						local repl, items = {}, {}
						local function temp(e)
							-- v16k fix_62127 (review R6): a temporary of an earlier move of this constructor is not copied
							-- again (it is assigned once; each move copied every item: n cuts made ~n^2/2 temporaries)
							if e.t == "k" or e.ctorTemp then
								return e
							end
							local r = p.nextTemp()
							p.ctorTempOwners[r] = st.pc -- v16k read2: dispatch snapshots share exact-local refusal (R2).
							table.insert(repl, { t = "assign", targets = { Reg(r) }, values = { e }, pc = st.pc })
							local nr = Reg(r)
							nr.keyChecked = e.keyChecked -- v16k fix_62127 (NEW1)
							nr.ctorTemp = true -- v16k fix_62127 (review R6)
							return nr
						end
						for _, it in tbl.items do
							-- v16k fix_62127 (review R2): in the bytecode's order: a register key is read by the SETTABLE,
							-- after the value (the value's code may change a captured one), a computed key before it
							local kk, vv
							if it.k and ctorKeyReadLate(it.k) then
								vv = temp(it.v)
								kk = temp(it.k)
							else
								kk = it.k and temp(it.k) or nil
								vv = temp(it.v)
							end
							table.insert(items, { k = kk, v = vv, positional = it.positional,
								storeOp = it.storeOp, storePc = it.storePc })
							-- v16k fix_62127 (review R1): the original inserts this key here and raises here if it is nil /
							-- NaN, before the later entries and the code up to the moved creation run: insert it into a
							-- scratch table here (same error, same place)
							local probe = kk and ctorKeyProbe(p, kk, st.pc)
							if probe then
								table.insert(repl, probe)
							end
						end
						local moved = table.clone(tbl)
						moved.items = items
						-- v16k fix_62127: the later stores (from the last, so the earlier indices stay valid): temporaries in
						-- place, the stores themselves after the moved creation
						local movedStores = {}
						for si = #laterStores, 1, -1 do
							local k = laterStores[si]
							local x = list[k]
							local rs = {}
							local function tempAt(e)
								if e.t == "k" or e.ctorTemp then -- v16k fix_62127 (review R6): see temp
									return e
								end
								local r = p.nextTemp()
								table.insert(rs, { t = "assign", targets = { Reg(r) }, values = { e }, pc = x.pc })
								local nr = Reg(r)
								nr.keyChecked = e.keyChecked -- v16k fix_62127 (NEW1)
								nr.ctorTemp = true -- v16k fix_62127 (review R6)
								return nr
							end
							local ms = table.clone(x)
							if x.t == "callstmt" then
								-- Snapshot at the original SETLIST, before later branches reuse its registers.
								-- Keep the helper and rejoin's view of its values in sync if another cut remains.
								local sm = x.call.setlistMulti
								local vals, fields = {}, {}
								for j, v in sm.vals do
									vals[j] = tempAt(v)
									fields[j] = { v = vals[j], positional = true }
								end
								ms.call = table.clone(x.call)
								ms.call.args = table.clone(x.call.args)
								ms.call.args[1] = { t = "table", items = fields }
								ms.call.setlistMulti = { index = sm.index, vals = vals, target = sm.target }
							else
								local ntg = table.clone(x.targets[1])
								-- A register key is read by SETTABLE after the value.
								if ctorKeyReadLate(ntg.key) then
									ms.values = { tempAt(x.values[1]) }
									ntg.key = tempAt(ntg.key)
								else
									ntg.key = tempAt(ntg.key)
									ms.values = { tempAt(x.values[1]) }
								end
								ms.targets = { ntg }
								local probe = ctorKeyProbe(p, ntg.key, x.pc)
								if probe then
									table.insert(rs, probe)
								end
							end
							table.insert(movedStores, 1, ms)
							table.remove(list, k)
							for q = #rs, 1, -1 do
								table.insert(list, k, rs[q])
							end
						end
						table.remove(list, n)
						for k = #repl, 1, -1 do
							table.insert(list, n, repl[k])
						end
						for q = #movedStores, 1, -1 do
							table.insert(user.stmts, fillAt, movedStores[q])
						end
						table.insert(user.stmts, fillAt, { t = "assign", targets = { Reg(R) }, values = { moved }, pc = st.pc })
						REJOIN_CTORS(user.stmts, p.nextTemp, p) -- v16k read2: retain ownership in dispatch (M/R2).
						if not canSpill then -- v16k fix_62127 (AB14): the move is kept when P spills
							-- v16k fix_62127 (review R6): over the budget -> undo the move
							p.nextTemp = nextTemp
							-- v16k fix_62127 (review R6, AB11): the move's temporaries + the change of splitDispatchCtors' need
							local nb, nu = splitNeed(p, list), splitNeed(p, user.stmts)
							local cost = made + (nb - needB) + (nu - needU)
							if cost > budget then
								table.clear(list)
								table.move(savedList, 1, #savedList, 1, list)
								table.clear(user.stmts)
								table.move(savedUser, 1, #savedUser, 1, user.stmts)
								p.ctorProbeReg = probeReg
							else
								budget -= cost
								needOf[b], needOf[user] = nb, nu
							end
						end
					end
				end
			end
		end
	end
end
-- v16k fix_62127 (review R3, bug AF): a constructor item `[K] = V` whose key K is a direct read of a register captured
-- by reference (a box in the state machine) and whose value V runs code. The VM runs each item in the bytecode's
-- order -- a computed key, then the value, then the SETTABLE reads a register key and inserts (a nil / NaN key raises
-- there, before the next item) -- while printed Luau reads `box.v` before V (k5 read every box key after ALL values).
-- splitDispatchCtors evaluates the items up to the last such one into temporaries with plain statements in the
-- function itself, before the statement holding the constructor (user calls keep their call sites, so their caller
-- is unchanged: review R3), in that order, with a scratch insertion `rN = {[key] = true}` after a key that may raise;
-- operands of the statement that run before the constructor go into temporaries first (callee / method object and
-- earlier arguments, earlier values; register and constant operands of a store target are read by the store itself).
-- Positions it does not handle (and / or right operands, if-expression branches, ...) keep the constructor for
-- dispatchCtorArgs. Runs in Printer:dispatchBody right after moveDispatchCtors, before the registers are collected.
local function splitDispatchCtors(p)
	if p.dispatchCtorsSplit or not p.nextTemp then
		return
	end
	p.dispatchCtorsSplit = true
	-- v16k fix_62127 (AB15, speed): the registers captured by reference, computed once per function and shared with the
	-- dry runs of moveDispatchCtors' splitNeed (each ran this pass, which scanned every instruction); false if none
	local boxed = p.dispatchSplitBoxed
	if boxed == nil then
		boxed = false
		for i in eachInsn(p) do
			for _, r in refCapsOf(i) or EMPTY_LIST do
				boxed = boxed or {}
				boxed[r] = true
			end
		end
		p.dispatchSplitBoxed = boxed
	end
	if not boxed then
		return
	end
	local function lastLate(c)
		if type(c) ~= "table" or c.t ~= "table" or type(c.items) ~= "table" then
			return nil
		end
		local last = nil
		for n, it in c.items do
			local k = it.k
			if k and ctorKeyReadLate(k) and boxed[k.r] and summarize(it.v).side then
				last = n
			end
		end
		return last
	end
	local function has(e, seen)
		if type(e) ~= "table" then
			return false
		end
		seen = seen or {}
		if seen[e] then
			return false
		end
		seen[e] = true
		if e.t == "closure" or e.t == "iife" or e.t == "raw" then
			return false
		end
		if lastLate(e) then
			return true
		end
		for k, v in e do
			-- orderParent is a back link to an enclosing value (evalOrder), not an operand
			if type(v) == "table" and k ~= "orderParent" and has(v, seen) then
				return true
			end
		end
		return false
	end
	local temps, probed = {}, {}
	local out, pc
	local function spill(e)
		if e.t == "k" or (e.t == "reg" and temps[e.r]) then
			return e
		end
		local r = p.nextTemp()
		temps[r] = true
		table.insert(out, { t = "assign", targets = { Reg(r) }, values = { e }, pc = pc })
		return Reg(r)
	end
	local function probe(k)
		if ctorKeyMayRaise(k) and not (k.t == "reg" and probed[k.r]) then
			if k.t == "reg" then
				probed[k.r] = true
			end
			local r = p.nextTemp()
			temps[r] = true
			table.insert(out, { t = "assign", targets = { Reg(r) },
				values = { { t = "table", items = { { k = k, v = K(true, "boolean") } } } }, pc = pc })
		end
	end
	local function directReg(e)
		return e.t == "k" or (e.t == "reg" and not e.seq and not e.copied)
	end
	local lin
	local function val(e)
		if has(e) then
			e = lin(e)
			if not e then
				return nil
			end
		end
		return spill(e)
	end
	-- items 1..upto of table c into temporaries, scratch insertions for those up to probeUpto
	local function expand(c, upto, probeUpto)
		local items = table.clone(c.items)
		for n = 1, upto do
			local it = c.items[n]
			local ni = table.clone(it)
			if it.k and ctorKeyReadLate(it.k) then
				ni.v = val(it.v)
				ni.k = ni.v and val(it.k)
			else
				ni.k = it.k and val(it.k) or nil
				ni.v = (ni.k or not it.k) and val(it.v) or nil
			end
			if not ni.v or (it.k and not ni.k) then
				return nil
			end
			if ni.k and n <= probeUpto then
				probe(ni.k)
			end
			items[n] = ni
		end
		local nc = table.clone(c)
		nc.items = items
		return nc
	end
	function lin(e)
		local t = e.t
		local last = lastLate(e)
		if last then
			return expand(e, last, last - 1)
		elseif t == "table" then
			for j, it in e.items do
				local inKey = it.k and has(it.k)
				if inKey or has(it.v) then
					local nc = expand(e, j - 1, j - 1)
					if not nc then
						return nil
					end
					local ni = table.clone(it)
					if inKey then
						ni.k = lin(it.k)
						if not ni.k then
							return nil
						end
					else
						if it.k and not ctorKeyReadLate(it.k) then
							ni.k = spill(it.k)
						end
						ni.v = lin(it.v)
						if not ni.v then
							return nil
						end
					end
					nc.items[j] = ni
					return nc
				end
			end
			return nil
		elseif t == "call" and type(e.args) == "table" then
			local nc = table.clone(e)
			if e.obj ~= nil then
				if has(e.obj) then
					nc.obj = lin(e.obj)
					return nc.obj and nc or nil
				end
			elseif has(e.fn) then
				nc.fn = lin(e.fn)
				return nc.fn and nc or nil
			end
			for i, a in e.args do
				if has(a) then
					if e.obj ~= nil then
						-- review R5: NAMECALL uses a local receiver's own register, read after the arguments; any other
						-- receiver (upvalue, global, computed, copy) is evaluated into the call's base register first
						if not directReg(e.obj) or e.obj.t == "k" then
							nc.obj = spill(e.obj)
						end
					else
						nc.fn = spill(e.fn)
					end
					local args = table.clone(e.args)
					for q = 1, i - 1 do
						args[q] = spill(e.args[q])
					end
					args[i] = lin(a)
					if not args[i] then
						return nil
					end
					nc.args = args
					return nc
				end
			end
			return nil
		elseif t == "un" and e.e then
			local x = lin(e.e)
			if not x then
				return nil
			end
			local nc = table.clone(e)
			nc.e = x
			return nc
		end
		return nil
	end
	local function splitValues(ns, key)
		for i, v in ns[key] do
			if has(v) then
				local vals = table.clone(ns[key])
				for q = 1, i - 1 do
					vals[q] = spill(ns[key][q])
				end
				vals[i] = lin(v)
				if not vals[i] then
					return nil
				end
				ns[key] = vals
				return ns
			end
		end
		return nil
	end
	local function splitStmt(st)
		out, pc = {}, st.pc
		local ns = table.clone(st)
		if st.t == "assign" then
			for _, tg in st.targets do
				if has(tg) or not (tg.t == "reg" or tg.t == "global" or tg.t == "upval"
					or (tg.t == "index" and directReg(tg.obj) and directReg(tg.key))) then
					return nil
				end
			end
			return splitValues(ns, "values")
		elseif st.t == "return" then
			return splitValues(ns, "values")
		elseif st.t == "callstmt" and st.call then
			ns.call = lin(st.call)
			return ns.call and ns or nil
		end
		return nil
	end
	for _, b in p.blocks do
		local list = b.stmts
		local n, guard = 1, 0
		while n <= #list do
			local st = list[n]
			local ns = guard < 64 and has(st) and splitStmt(st)
			if ns then
				guard += 1
				list[n] = ns
				-- a return's values were computed before the CLOSEUPVALS right before it (dispatchBody prints no rebox
				-- for a close directly before a return): the temporaries go before those closes
				local at = n
				if ns.t == "return" then
					while at > 1 and list[at - 1].t == "close" do
						at -= 1
					end
				end
				for q = #out, 1, -1 do
					table.insert(list, at, out[q])
				end
				n += #out -- look at the rewritten statement again: it may hold another such constructor
			else
				guard = 0
				n += 1
			end
		end
	end
end
-- v16k fix_62127 (review R3, bug AF): what splitDispatchCtors could not reach, in place: every item operand is an
-- argument of a function that only assembles the table, so user code runs in the printed function itself; the
-- arguments follow the bytecode's per-item order (a register key after its value) and a key that may raise is
-- inserted into a scratch table by the next argument (a box or constant key is read again: nothing runs in between).
-- Not exact for a computed key that may raise there: its error comes when the table is assembled. nil = nothing to do.
local function dispatchCtorArgs(self, x, fctx, isBoxRead, runsCode)
	local last = nil
	for n, it in x.items do
		if it.k and isBoxRead(it.k) and runsCode(it.v) then
			last = n
		end
	end
	if not last then
		return nil
	end
	local params, args, items, tail = {}, {}, {}, nil
	local function arg(e)
		if e.t == "k" then
			return e
		end
		local nm = "p" .. (#params + 1)
		table.insert(params, nm)
		table.insert(args, e)
		return { t = "raw", code = nm }
	end
	local function check(k)
		table.insert(params, "p" .. (#params + 1))
		table.insert(args, { t = "table", items = { { k = k, v = K(true, "boolean") } } })
	end
	for n, it in x.items do
		local ni = table.clone(it)
		if n == #x.items and it.positional and it.v.multret then
			tail = it.v
			ni.v = { t = "raw", code = "..." }
		elseif it.k and ctorKeyReadLate(it.k) then
			ni.v = arg(it.v)
			ni.k = arg(it.k)
			if isBoxRead(it.k) and n < #x.items then
				check(it.k)
			end
		else
			ni.k = it.k and arg(it.k) or nil
			ni.v = arg(it.v)
			if it.k and it.k.t == "k" and ctorKeyMayRaise(it.k) and n < #x.items then
				check(it.k)
			end
		end
		items[n] = ni
	end
	if #params > 150 then
		error("constructor too large for the dispatch fallback", 0)
	end
	if tail then
		table.insert(params, "...")
		table.insert(args, tail)
	end
	local tbl = table.clone(x)
	tbl.items = items
	return { t = "call", fn = { t = "raw", code = "function(" .. table.concat(params, ", ") .. ") return "
		.. self:expr(tbl, fctx, 0) .. " end" }, args = args }
end
local runsCodeShared function Printer:dispatchBody(p, fctx) -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	-- v16k fix_close: here a close becomes a new box, so the blocks print from the lift that evaluated every value
	-- computed before a CLOSEUPVALS ahead of it (buildBlocks; ledger AW)
	if not p.dispatchLiftUsed then
		p.dispatchLiftUsed = true
		for _, b in p.blocks do
			local d = b.dispatchLift
			if d then
				b.cond, b.forn, b.forg, b.stmts = d.cond, d.forn, d.forg, d.stmts
			end
		end
	end
	moveDispatchCtors(p, splitDispatchCtors, true) -- v16k fix_62127 (AB14 on fix_p): this printer spills the register file when locals do not suffice, so no local budget limits a move
	p.dispatchSplitNeedOf = nil -- v16k fix_62127 (AB12): splitNeed's per-statement counts are not needed any more
	splitDispatchCtors(p) -- v16k fix_62127 (review R3, bug AF)
	-- v16k fix_62127 (CG): a register table created empty and filled only by stores of its creation block is printed in
	-- Luau's predicted local form `do local tbl = <ctor> tbl.k = v .. rN = tbl end` (the block loop below): recompiled,
	-- Luau sizes it from those stores as it sized the source local (TableShape: an empty `{}` / `setmetatable({}, x)`
	-- local, distinct `t.name` fields, `t[k]` in sequence; O1+ only), so it follows the target level like the chunk's
	-- other tables instead of the input's size (registers get no prediction; padding leaves a dead `_` key). O1+ input
	-- (a SETTABLEKS / SETTABLEN store): only when that prediction is the input NEWTABLE's (B, aux). O0 input: only when
	-- the run holds every store into the table value. Never for a captured value or a by-reference captured register.
	-- (CG) forced output only (lead 04:3x: normal-mode output unchanged); off in the gate's retry, like BU's refusals
	if self.options.forceDispatch and not (self.chunk and self.chunk.buOff) then
		-- v16k fix_62127 (CG speed, review R12): the by-reference capture set is built only when a candidate needs it
		local refd = nil
		local function isRefd(r)
			if not refd then
				refd = {}
				for i in eachInsn(p) do
					for _, x in refCapsOf(i) or EMPTY_LIST do
						refd[x] = true
					end
				end
			end
			return refd[r] == true
		end
		local function emptyCtor(v)
			if v.t == "table" and #v.items == 0 and v.ntB ~= nil then
				return v
			end
			if v.t == "call" and not v.method and type(v.fn) == "table" and v.fn.t == "global" and v.fn.name == "setmetatable"
				and type(v.args) == "table" and #v.args == 2 and v.args[1].t == "table" and #v.args[1].items == 0
				and v.args[1].ntB ~= nil then
				return v.args[1]
			end
			return nil
		end
		-- input level (once per chunk): Luau O1+ reads every global the chunk never assigns with GETIMPORT unless
		-- getfenv / setfenv disable imports; O0 never emits GETIMPORT (all.luau: GETIMPORT at O1 / O2 in 570/570
		-- programs, at O0 in 0/570). cgLevel: 1 = O1+, 0 = O0, -1 = unknown
		local ch = self.chunk
		if ch and ch.cgLevel == nil then
			local imp, written, reads = false, {}, {}
			for id = 0, #ch.protos do
				local pr = ch.protos[id]
				for i in eachInsn(pr) do
					if i.op == OP.GETIMPORT then
						imp = true
						break -- v16k fix_62127 (CG speed, review R12): O1+ decided; the reads / writes decide nothing then
					elseif i.op == OP.SETGLOBAL and pr.k[i.aux] then
						written[pr.k[i.aux].value] = true
					elseif i.op == OP.GETGLOBAL and pr.k[i.aux] then
						reads[pr.k[i.aux].value] = true
					end
				end
				if imp then
					break
				end
			end
			local o0 = false
			if not imp and not ENV_DYNAMIC then
				for nm in reads do
					if not written[nm] then
						o0 = true
						break
					end
				end
			end
			ch.cgLevel = imp and 1 or (o0 and 0 or -1)
		end
		local chunkO0 = ch ~= nil and ch.cgLevel == 0
		-- v16k fix_62127 (CG speed, review R12): once the chunk holds an input-anchored form, a conversion could only make
		-- BU2's G5 decompile it again with buOff, which prints no conversion: convert nothing (same text, no second pass)
		for _, b in (ch and ch.buAnchored) and EMPTY_LIST or p.blocks do
			local list = b.stmts
			local n = 1
			while n <= #list do
				local st = list[n]
				local tgt = st.t == "assign" and #st.targets == 1 and #st.values == 1 and st.targets[1]
				local ctor = tgt and tgt.t == "reg" and st.pc and emptyCtor(st.values[1]) or nil
				-- v16k fix_62127 (CG speed, review R12): an UNSIZED constructor is never converted here (the unsized branch below
				-- refuses every one): drop it before any scan
				if ctor and (ctor.ntB or 0) == 0 and (ctor.ntAux or 0) == 0 then
					ctor = nil
				end
				if ctor and isRefd(tgt.r) then
					ctor = nil
				end
				local R = ctor and tgt.r
				local run = {}
				if ctor and not (st.values[1].t == "call" and MENTIONS_REG(st.values[1].args[2], R)) then
					local m = n + 1
					while m <= #list do
						local x = list[m]
						local xt = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.targets[1]
						if not (xt and xt.t == "index" and xt.obj.t == "reg" and xt.obj.r == R and xt.key.t == "k"
							and (xt.key.kind == "string" or xt.key.kind == "number") and not MENTIONS_REG(x.values[1], R)
							and x.pc and p.code[x.pc]) then
							break
						end
						table.insert(run, x)
						m += 1
					end
				end
				-- v16k fix_62127 (CG E1): an O1+-sized empty constructor needs no run (its hints carry the prediction)
				local ok = #run > 0 or (ctor ~= nil and ((ctor.ntB or 0) > 0 or (ctor.ntAux or 0) > 0))
				local hn, an = 0, 0
				local hints = {} -- v16k fix_62127 (CG hints)
				if ok then
					local inRun, seen = {}, {}
					for _, x in run do
						inRun[x.pc] = true
						local key = x.targets[1].key
						if key.kind == "string" and isIdent(key.v) then
							if not seen[key.v] then
								seen[key.v] = true
								hn += 1
							end
						elseif key.kind == "number" and key.v == an + 1 then
							an += 1
						end
					end
					local def = p.code[st.pc]
					local uses = def and def.defUses and def.defUses[R]
					local allIn = true
					local later = {} -- v16k fix_62127 (CG hints): constant-key stores of the value outside the run
					if not uses then
						ok = false
					else
						for _, u in uses do
							local j = p.code[u]
							if j and not j.dead then
								if j.op == OP.CAPTURE and j.a ~= 2 and j.b == R then
									ok = false
								elseif (j.op == OP.SETTABLEKS or j.op == OP.SETTABLEN or j.op == OP.SETTABLE) and j.b == R
									and not inRun[u] then
									allIn = false
									local key
									if j.op == OP.SETTABLEKS then
										key = p.k[j.aux] and p.k[j.aux].value
									elseif j.op == OP.SETTABLEN then
										key = j.c + 1
									elseif j.c ~= R then
										local kd = j.useDefs and j.useDefs[j.c]
										local ki = kd and #kd == 1 and p.code[kd[1]]
										if ki and ki.op == OP.LOADN then
											key = ki.d
										elseif ki and (ki.op == OP.LOADK or ki.op == OP.LOADKX) then
											local kk = p.k[ki.op == OP.LOADK and ki.d or ki.aux]
											key = kk and kk.value
										end
									end
									if key ~= nil then
										table.insert(later, { pc = u, key = key })
									end
								end
							end
						end
					end
					-- v16k fix_62127 (CG1b B): a plain `{}` holding a stored closure may be a split source literal (twin): refuse
					if st.values[1].t ~= "call" then
						for _, x in run do
							if x.values[1].t == "closure" then
								ok = false
							end
						end
						for _, u in uses or EMPTY_LIST do
							local j = p.code[u]
							if j and not j.dead and (j.op == OP.SETTABLEKS or j.op == OP.SETTABLEN or j.op == OP.SETTABLE) and j.b == R then
								for _, d in (j.useDefs and j.useDefs[j.a]) or EMPTY_LIST do
									local di = p.code[d]
									if di and (di.op == OP.NEWCLOSURE or di.op == OP.DUPCLOSURE) then
										ok = false
									end
								end
							end
						end
					end
					if (ctor.ntB or 0) > 0 or (ctor.ntAux or 0) > 0 then
						-- sized by Luau's O1+ prediction (O0 never sizes an empty constructor): exactly that prediction.
						-- v16k fix_62127 (CG hints): the value's other constant-key stores (later blocks) count too, as dead
						-- hint stores after the run's (identifier names first seen, then the array sequence in key order)
						table.sort(later, function(x, y) return x.pc < y.pc end)
						local seenH = {}
						for _, x in run do
							local key = x.targets[1].key
							if key.kind == "string" then
								seenH[key.v] = true
							end
						end
						for _, l in later do
							if type(l.key) == "string" and isIdent(l.key) and not seenH[l.key] then
								seenH[l.key] = true
								hn += 1
								table.insert(hints, K(l.key, "string"))
							end
						end
						local nums = {}
						for _, l in later do
							if type(l.key) == "number" then
								nums[l.key] = true
							end
						end
						while nums[an + 1] do
							an += 1
							table.insert(hints, K(an, "number"))
						end
						-- v16k fix_62127 (CG R2): the source local's other values' stores count too (a reassigned local):
						-- synthetic names (dead stores; only their number matters) up to exactly the input's size
						local extra = 0
						while ok and encodedHashSize(hn) < (ctor.ntB or 0) and extra < 64 do
							extra += 1
							local nm = "_" .. extra
							if not seenH[nm] then
								seenH[nm] = true
								hn += 1
								table.insert(hints, K(nm, "string"))
							end
						end
						while ok and an < (ctor.ntAux or 0) and extra < 64 do
							extra += 1
							an += 1
							table.insert(hints, K(an, "number"))
						end
						ok = ok and encodedHashSize(hn) == (ctor.ntB or 0) and an == (ctor.ntAux or 0)
					else
						-- unsized: O0 input (proved by the chunk) and every store of the value in the run; an O1+ value Luau
						-- did not predict must stay unpredicted (the register form)
						ok = false -- v16k fix_62127 (CG1b): no O0 conversion (an unsized O0 table may be an assignment `t = {}` source:
						-- never predicted; the predicted form is then wrong at O1 / O2 -- cg_forms_probe M1_REG, fuzz_ctor NEW)
					end
				end
				if ok then
					local t2 = table.clone(ctor)
					t2.predHash, t2.predArr = hn, an -- the stores re-create the size: no padding
					t2.predLocalHash, t2.predShapeArr, t2.predUnmodeled = hn, an, false -- #272: exactEmptyPrediction
					t2.localDecl = true -- #254: printed as the single-name `local tbl = ...` of the cglocal block
					local init = st.values[1]
					if init.t == "call" then
						init = table.clone(init)
						init.args = { t2, init.args[2] }
					else
						init = t2
					end
					for _, x in run do
						p.code[x.pc].cgLocal = true
					end
					for _ = 1, #run + 1 do
						table.remove(list, n)
					end
					table.insert(list, n, { t = "cglocal", r = R, init = init, stores = run, assign = st, pc = st.pc, hints = hints })
					if self.chunk then
						self.chunk.cgUsed = true -- (CG) a target-following form for BU2's chunk-wide gate (G5)
					end
				end
				n += 1
			end
		end
	end
	-- v16k fix_62127 (BU2): an empty constructor (NEWTABLE 0 0) whose value reaches a keyed store -- directly, through
	-- a call taking it as first argument (setmetatable returns it) or a MOVE -- keeps the input's unpredicted size at
	-- every O level when printed here (registers are never Luau's predicted `local t = {}` form): input-anchored.
	-- Followed by value (def-use), not by register number: registers are reused for unrelated values.
	if self.chunk and not self.chunk.buAnchored then
		local function keyedStore(j, r)
			if j.b ~= r or j.cgLocal then -- v16k fix_62127 (CG): printed in the predicted local form
				return false
			end
			if j.op == OP.SETTABLEKS or j.op == OP.SETTABLEN then
				return true
			end
			if j.op == OP.SETTABLE and j.c ~= r then
				local kd = j.useDefs and j.useDefs[j.c]
				local ki = kd and #kd == 1 and p.code[kd[1]]
				return ki and (ki.op == OP.LOADK or ki.op == OP.LOADN or ki.op == OP.LOADKX) or false
			end
			return false
		end
		local function reachesStore(i, r, depth)
			for _, u in (i.defUses and i.defUses[r]) or EMPTY_LIST do
				local j = p.code[u]
				if j and not j.dead then
					if keyedStore(j, r) then
						return true
					end
					if depth < 2 and ((j.op == OP.CALL and j.a + 1 == r) or (j.op == OP.MOVE and j.b == r))
						and reachesStore(j, j.a, depth + 1) then
						return true
					end
				end
			end
			return false
		end
		for i in eachInsn(p) do
			-- v16k fix_62127 (CG R1): at O1+ input (chunk.cgLevel 1) an UNSIZED empty constructor is not Luau's predicted
			-- local form (that would be sized): its register form is unpredicted at every level, like the source (no anchor)
			if i.op == OP.NEWTABLE and i.b == 0 and (i.aux or 0) == 0 and self.chunk.cgLevel ~= 1 and reachesStore(i, i.a, 0) then
				self.chunk.buAnchored = true
				break
			end
		end
	end
	fctx.dispatch = true
	fctx:pushScope()
	local out = {}
	-- v16k fix_wx: native generic-for regions keep __iter, iterator calls and the body on the caller's thread.
	-- Their bodies still dispatch by pc; an exit pc unwinds the native loops without moving returns or varargs
	-- into a callback. In particular, protected/frozen metatables need no inspection or coroutine helper.
	-- v16k fix_wx: only remove a region from its enclosing dispatcher when every entry is through its prep.
	-- Hand-patched multi-entry loops must keep the flat dispatcher, including their original emulation limits.
	local blockIndex, nativeLoops, nativeEnds = {}, {}, {}
	for bi, b in p.blocks do
		blockIndex[b.start] = bi
	end
	local needsIterHelper = false
	for bi, b in p.blocks do
		local prep = b.term
		if prep and (prep.op == OP.FORGPREP or prep.op == OP.FORGPREP_NEXT or prep.op == OP.FORGPREP_INEXT) then
			-- v16k fix_wx: native ranges must nest or be disjoint; crossing ranges keep flat dispatch.
			while #nativeEnds > 0 and bi > nativeEnds[#nativeEnds] do
				table.remove(nativeEnds)
			end
			local loopPc = jumpTarget(prep)
			local li, last = p.code[loopPc], blockIndex[loopPc]
			local single = li and li.op == OP.FORGLOOP and li.a == prep.a and last and bi < last
			if single and #nativeEnds > 0 and last > nativeEnds[#nativeEnds] then
				single = false
			end
			if single then
				for k = bi + 1, last do
					for _, pb in p.blocks[k].preds do
						local pk = blockIndex[pb.start]
						if not (pk and ((pk > bi and pk <= last) or (pk == bi and k == last))) then
							single = false
							break
						end
					end
					if not single then
						break
					end
				end
			end
			if single then
				nativeLoops[b] = { first = bi + 1, last = last, loop = li }
				table.insert(nativeEnds, last)
			elseif prep.op == OP.FORGPREP then
				needsIterHelper = true
			end
		end
	end

	-- v16k fix_p: reserve the peak nested native-for variables and control registers before selecting storage.
	local nativeEvents, namedEvents = {}, {}
	for _, region in nativeLoops do
		local vars = bit32.band(region.loop.aux, 0xff)
		local slots = vars + 3
		nativeEvents[region.first] = (nativeEvents[region.first] or 0) + slots
		nativeEvents[region.last + 1] = (nativeEvents[region.last + 1] or 0) - slots
		namedEvents[region.first] = (namedEvents[region.first] or 0) + vars
		namedEvents[region.last + 1] = (namedEvents[region.last + 1] or 0) - vars
	end
	local nativePeak, nativeLive, namedPeak, namedLive = 0, 0, 0, 0
	for bi = 1, #p.blocks do
		nativeLive += nativeEvents[bi] or 0
		nativePeak = math.max(nativePeak, nativeLive)
		namedLive += namedEvents[bi] or 0
		namedPeak = math.max(namedPeak, namedLive)
	end
	-- registers that appear in the printed statements / conditions / loop headers
	local used = {}
	local seen = {}
	local maxCaptures = 0 -- v16k fix_p: reserve the transient registers needed by capture wrappers too.
	local function collect(x)
		if type(x) ~= "table" or seen[x] then
			return
		end
		seen[x] = true
		if (x.t == "reg" or x.t == "regref") and type(x.r) == "number" then
			used[x.r] = true
		elseif x.kind == "reg" and type(x.r) == "number" then
			used[x.r] = true -- closure capture of a register
		end
		if x.t == "closure" then
			maxCaptures = math.max(maxCaptures, #x.caps)
		end
		for _, v in x do
			if type(v) == "table" then
				collect(v)
			end
		end
	end
	for _, b in p.blocks do
		collect(b.stmts)
		collect(b.cond)
		collect(b.forn)
		collect(b.forg)
		local term = b.term
		if term then
			local op = term.op
			if op == OP.FORNPREP or op == OP.FORNLOOP or op == OP.FORGPREP or op == OP.FORGPREP_INEXT
				or op == OP.FORGPREP_NEXT then
				for r = term.a, term.a + 2 do
					used[r] = true
				end
			elseif op == OP.FORGLOOP then
				for r = term.a, term.a + 2 + bit32.band(term.aux, 0xff) do
					used[r] = true
				end
			end
		end
	end
	for i in eachInsn(p) do
		if i.op == OP.CAPTURE and i.a ~= 2 then
			used[i.b] = true
		end
		for r in i.capRefs or EMPTY_LIST do -- v16i: captures inside value regions (regress R056)
			used[r] = true
		end
	end
	-- v16k fix_p: even unused named parameters consume locals in the original function signature.
	local nLocals = p.numparams
	for r in used do
		if r >= p.numparams then
			nLocals += 1
		end
	end
	-- v16k fix_p: spill the register file, not the control flow, when locals plus expression temporaries are large.
	local spill = nLocals + p.maxstack + nativePeak > 240 or nLocals + nativePeak > MAX_DISPATCH_LOCALS or nLocals + maxCaptures + 2 > 200
	fctx.dispatchSpill = spill
	local refCap = {}
	for i in eachInsn(p) do
		for _, r in refCapsOf(i) or EMPTY_LIST do -- v16i: also captures inside value regions (regress R056)
			refCap[r] = true
		end
	end
	local names, boxes, boxOf = {}, {}, {}
	local frame, initial, reusedPc = nil, {}, nil
	-- v16k fix_p: reserve native loop locals too; reuse copied parameters if adding frame/pc would exceed 200.
	local reuseParams = spill and (p.numparams > MAX_DISPATCH_LOCALS
		or (p.numparams >= 2 and p.numparams + 2 + namedPeak > 200))
	if spill then
		-- v16k fix_p: keep the original call frame. At the parameter limit reuse two locals only after
		-- the initializer has copied their logical values, rather than adding an inner dispatcher call.
		if reuseParams then
			frame, reusedPc = fctx:lookup(0).name, fctx:lookup(1).name
		else
			frame = fctx:uniqueName("_regs")
		end
		fctx:declare(-3, frame)
		fctx:lookup(-3).field = reuseParams or nil -- v16k integ (rev_fix_p R19, 5th resolution): parameter 0's local, already counted.
	end
	local usedList = {}
	for r in used do
		if type(r) == "number" and r >= 0 then
			table.insert(usedList, r)
		end
	end
	table.sort(usedList)
	for _, r in usedList do
		-- v16k fix_p: parameters are copied into the frame at entry; reference boxes still have distinct lifetimes.
		local param = fctx:lookup(r)
		if spill then
			if refCap[r] then
				local box = frame .. ".b" .. r
				fctx:declare(r, box .. ".v")
				fctx:lookup(r).field = true -- v16k integ (rev_fix_p R19, 5th resolution): a frame field, not a printed local.
				boxOf[r] = box
				if param then
					table.insert(initial, "b" .. r .. " = {v = " .. param.name .. "}")
				else
					table.insert(boxes, box)
				end
			else
				fctx:declare(r, frame .. ".r" .. r)
				fctx:lookup(r).field = true -- v16k integ (rev_fix_p R19, 5th resolution): a frame field, not a printed local.
				if param then
					table.insert(initial, "r" .. r .. " = " .. param.name)
				end
			end
		elseif not param then
			if refCap[r] then
				local box = fctx:uniqueName("box" .. r)
				fctx.counts[box] = (fctx.counts[box] or 0) + 1
				table.insert(fctx.scopes[#fctx.scopes].names, box)
				fctx:declare(r, box .. ".v")
				table.insert(boxes, box)
				boxOf[r] = box
			else
				local nm = fctx:uniqueName("r" .. r)
				fctx:declare(r, nm)
				table.insert(names, nm)
			end
		end
	end
	-- v16k fix-r4a: + the runtime table when this is the main function (declared by decompileOnce)
	fctx.dispatchLocals = (spill and (p.numparams + (reuseParams and 0 or 2)) or (#names + #boxes + p.numparams + 2))
		+ (fctx.rtLocal and 1 or 0)
	local function R(r)
		local v = fctx:lookup(r)
		if not v then
			error("unknown register in dispatch: " .. r, 0)
		end
		v.lastUse = fctx.seq
		return v.name
	end
	-- v16k fix_p: spilling removes persistent locals, not expression temporaries. Bound emitted operands
	-- conservatively, with 15 spare registers for compiler bookkeeping; reject rather than return unloadable code.
	local exprNeed, stmtNeed
	local function budget(need, locals, pc)
		if spill and need + locals > 240 then
			error(("dispatch register budget exceeded in function %d at pc %s: %d > 240"):format(
				p.id, tostring(pc or "?"), need + locals), 0)
		end
	end
	local function listNeed(list)
		local need = #list
		for n, e in list do
			need = math.max(need, n - 1 + exprNeed(e))
		end
		return need
	end
	function exprNeed(e)
		local t = e.t
		if t == "k" then
			return e.kind == "vector" and 5 or 2
		elseif t == "reg" or t == "upval" or t == "outerlocal" or t == "global" or t == "vararg"
			or t == "raw" or t == "self" or t == "groupcont" or t == "helper" then
			-- v16k fix-r4a #28.1 (rev_fix_p R20 suggest_3): CDEH's helper (Printer:rtRef) is only ever a call's function;
			-- each printed form needs at most 2 registers (its own + one temporary for GETUPVAL / GETGLOBAL): a leaf's 3
			return 3
		elseif t == "closure" then
			return 8 -- the spilled capture wrapper takes one keyed record, regardless of capture count
		elseif t == "bin" then
			if e.op == ".." then
				local leaves = {}
				local function flatten(x)
					if x.t == "bin" and x.op == ".." then
						flatten(x.l)
						flatten(x.r)
					else
						table.insert(leaves, x)
					end
				end
				flatten(e)
				return listNeed(leaves) + 1
			end
			return math.max(exprNeed(e.l), 1 + exprNeed(e.r)) + 1
		elseif t == "un" then
			return exprNeed(e.e) + 1
		elseif t == "index" then
			return math.max(exprNeed(e.obj), 1 + exprNeed(e.key)) + 1
		elseif t == "method" then
			return exprNeed(e.obj) + 1
		elseif t == "ife" then
			return math.max(exprNeed(e.c), exprNeed(e.a), exprNeed(e.b)) + 1
		elseif t == "call" or t == "rawcall" then
			local head = e.obj and 2 or 1
			local need = head + listNeed(e.args)
			if e.fn or e.obj then
				need = math.max(need, exprNeed(e.obj or e.fn) + head)
			end
			return need
		elseif t == "table" then
			local need, pending, positional = 3, 0, 0
			for _, it in e.items do
				if it.positional then
					need = math.max(need, 1 + pending + exprNeed(it.v))
					pending = (pending + 1) % 50
					positional += 1
				else
					need = math.max(need, 1 + pending + math.max(it.k and exprNeed(it.k) or 2, 1 + exprNeed(it.v)))
				end
			end
			-- constructor padding may add another array batch or a fresh-table dummy key
			local pad = math.max(0, (e.ntAux or 0) - positional)
			return math.max(need, 4 + math.min(50, pending + pad))
		elseif t == "iife" then
			for _, st in e.stmts do
				budget(stmtNeed(st), 0, st.pc)
			end
			budget(exprNeed(e.value), 0)
			return 3
		end
		error("unsupported expression in dispatch register budget: " .. tostring(t), 0)
	end
	function stmtNeed(st)
		if st.t == "assign" then
			local held, need = 0, 0
			for _, tg in st.targets do
				if tg.t == "index" then
					need = math.max(need, held + exprNeed(tg))
					held += 2
				elseif tg.t == "reg" then
					local v = fctx:lookup(tg.r)
					if v and string.sub(v.name, -2) == ".v" then
						held += 1
					end
				elseif tg.t == "upval" then
					held += 2
				else
					held += 1
				end
			end
			return math.max(need, held + math.max(#st.targets, listNeed(st.values)))
		elseif st.t == "return" then
			return listNeed(st.values)
		elseif st.t == "callstmt" then
			return exprNeed(st.call)
		elseif st.t == "rebox" then
			return 5
		end
		error("unsupported statement in dispatch register budget: " .. tostring(st.t), 0)
	end
	-- v16j: a register captured by reference is a box here (`box.v`), and Luau reads `box.v` where the expression
	-- names it. The VM reads an instruction's register operands when the instruction runs, i.e. after the
	-- instruction's other operands were computed: `ACC + BUMP(2)` adds ACC's value after BUMP changed it. An
	-- operand that is such a direct read (no evaluation position of its own: not a copied value `seq` / `copied`)
	-- followed by an operand that can run code is therefore passed to a small function as the box itself and read
	-- inside, after every operand was evaluated: `(function(b1, x2) return b1.v + x2 end)(box0, f(2))`.
	-- Arithmetic, comparisons, concatenation, indexing, the object / key of a store, the key of a constructor item
	-- and the object of a method call (NAMECALL is emitted after the arguments) read their registers that way;
	-- call arguments and return values are copies (regress RD007).
	local function boxName(x)
		if type(x) == "table" and x.t == "reg" and not x.seq and not x.copied then
			local v = fctx:lookup(x.r)
			if v and string.sub(v.name, -2) == ".v" then
				return string.sub(v.name, 1, -3)
			end
			-- v16k fix_p: an iife can write a plain spilled register too; pass its frame and read the field late.
			if spill and v and v.name == frame .. ".r" .. x.r then
				return frame, ".r" .. x.r
			end
		end
		return nil
	end
	-- ops: operands in evaluation order (a trailing `rest` list is passed through `...`); body(refs) -> code
	local function lateCall(ops, body, rest, multret)
		local params, args, refs = {}, {}, {}
		for n, x in ops do
			local bx, field = boxName(x) -- v16k fix_p: boxes and direct spilled fields share late-read lowering.
			local nm = (bx and "b" or "x") .. n
			params[n] = nm
			if bx then
				args[n] = { t = "raw", code = bx }
				refs[n] = nm .. (field or ".v")
			else
				args[n] = x
				refs[n] = nm
			end
		end
		if rest then
			table.insert(params, "...")
			for _, x in rest do
				table.insert(args, x)
			end
		end
		return { t = "call", fn = { t = "raw", code = "function(" .. table.concat(params, ", ") .. ") " .. body(refs) .. " end" },
			args = args, multret = multret }
	end
	local runsCode = runsCodeShared if not runsCode then function runsCode(x)
		return summarize(x).side
	end runsCodeShared = runsCode end -- v16k modsplit: cache the callback (module wrappers lose DUPCLOSURE sharing)
	local fixExpr, fixStmt
	function fixExpr(e)
		if type(e) ~= "table" then
			return e
		end
		local t = e.t
		if t == "k" or t == "reg" or t == "closure" or t == "global" or t == "upval" or t == "vararg" then
			return e
		end
		local copy = nil
		local function set(k, v)
			if v ~= e[k] then
				copy = copy or table.clone(e)
				copy[k] = v
			end
		end
		local function list(k)
			local l = e[k]
			if type(l) ~= "table" then
				return
			end
			local nl = nil
			for n, x in l do
				local y = fixExpr(x)
				if y ~= x then
					nl = nl or table.clone(l)
					nl[n] = y
				end
			end
			if nl then
				set(k, nl)
			end
		end
		if t == "bin" then
			set("l", fixExpr(e.l))
			set("r", fixExpr(e.r))
		elseif t == "un" then
			set("e", fixExpr(e.e))
		elseif t == "index" then
			set("obj", fixExpr(e.obj))
			set("key", fixExpr(e.key))
		elseif t == "ife" then
			set("c", fixExpr(e.c))
			set("a", fixExpr(e.a))
			set("b", fixExpr(e.b))
		elseif t == "call" or t == "rawcall" then
			if e.fn then
				set("fn", fixExpr(e.fn))
			end
			if e.obj then
				set("obj", fixExpr(e.obj))
			end
			list("args")
		elseif t == "method" then
			set("obj", fixExpr(e.obj))
		elseif t == "table" then
			local items = nil
			for n, it in e.items do
				local k2 = it.k and fixExpr(it.k)
				local v2 = fixExpr(it.v)
				if k2 ~= it.k or v2 ~= it.v then
					items = items or table.clone(e.items)
					local ni = table.clone(it)
					ni.k, ni.v = k2, v2
					items[n] = ni
				end
			end
			if items then
				set("items", items)
			end
		elseif t == "iife" then
			local stmts = nil
			for n, st in e.stmts do
				local s2 = fixStmt(st)
				if s2 ~= st then
					stmts = stmts or table.clone(e.stmts)
					stmts[n] = s2
				end
			end
			if stmts then
				set("stmts", stmts)
			end
			set("value", fixExpr(e.value))
		end
		local x = copy or e
		if t == "bin" and x.op ~= "and" and x.op ~= "or" and boxName(x.l) and runsCode(x.r) then
			local op = x.op
			return lateCall({ x.l, x.r }, function(r)
				return "return " .. r[1] .. " " .. op .. " " .. r[2]
			end)
		elseif t == "index" and boxName(x.obj) and runsCode(x.key) then
			return lateCall({ x.obj, x.key }, function(r)
				return "return " .. r[1] .. "[" .. r[2] .. "]"
			end)
		elseif t == "call" and x.obj and x.method and boxName(x.obj) then
			-- `obj:m(args)` with a local obj: NAMECALL comes after the arguments and reads obj's register then
			local late = false
			for _, a in x.args do
				if runsCode(a) then
					late = true
				end
			end
			if late then
				local m = x.method
				return lateCall({ x.obj }, function(r)
					if isIdent(m) then
						return "return " .. r[1] .. ":" .. m .. "(...)"
					end
					return "local o = " .. r[1] .. " return o[" .. fmtString(m) .. "](o, ...)"
				end, x.args, x.multret)
			end
		elseif t == "table" then
			-- v16k fix_62127 (review R3, bug AF): what splitDispatchCtors left in place (dispatchCtorArgs); k5 passed
			-- every box key to a function and read it after all values, and ran the later items inside it
			local y = dispatchCtorArgs(self, x, fctx, boxName, runsCode)
			if y then
				return y
			end
		end
		return x
	end
	function fixStmt(st)
		local t = st.t
		local copy = nil
		local function list(k)
			local l = st[k]
			local nl = nil
			for n, x in l do
				local y
				if x.t == "index" then
					y = fixExpr(x)
					if y.t ~= "index" then
						-- the target itself is a store, not a read: only its object and key are expressions
						y = table.clone(x)
						y.obj, y.key = fixExpr(x.obj), fixExpr(x.key)
					end
				else
					y = fixExpr(x)
				end
				if y ~= x and not (x.t == "index" and y.obj == x.obj and y.key == x.key) then
					nl = nl or table.clone(l)
					nl[n] = y
				end
			end
			if nl then
				copy = copy or table.clone(st)
				copy[k] = nl
			end
		end
		if t == "assign" then
			list("targets")
			list("values")
		elseif t == "return" then
			list("values")
		elseif t == "callstmt" then
			local c = fixExpr(st.call)
			if c ~= st.call then
				copy = table.clone(st)
				copy.call = c
			end
		end
		local s = copy or st
		if t == "assign" then
			-- the store reads the target's object and key registers after the value was computed
			local late = false
			for n, tg in s.targets do
				if tg.t == "index" then
					local rest = { tg.key }
					for k = n + 1, #s.targets do
						table.insert(rest, s.targets[k])
					end
					for _, v in s.values do
						table.insert(rest, v)
					end
					for k, x in rest do
						if runsCode(x) and (boxName(tg.obj) or (k > 1 and boxName(tg.key))) then
							late = true
						end
					end
				end
			end
			if late then
				local tg = s.targets[1]
				if #s.targets ~= 1 or #s.values ~= 1 then
					error("late box read in a multiple assignment", 0)
				end
				return { t = "callstmt", pc = s.pc, call = lateCall({ tg.obj, tg.key, s.values[1] }, function(r)
					return r[1] .. "[" .. r[2] .. "] = " .. r[3]
				end) }
			end
		end
		return s
	end
	self:line(out, fctx, "-- note: control flow could not be fully structured; emitted as a state machine")
	if spill then -- v16k fix_p: initialize storage in the original function, without changing recursion depth or ... .
		self:line(out, fctx, (reuseParams and "" or "local ") .. frame .. " = {" .. table.concat(initial, ", ") .. "}")
	end
	for n = 1, #names, 20 do
		self:line(out, fctx, "local " .. table.concat(names, ", ", n, math.min(n + 19, #names)))
	end
	for _, box in boxes do
		self:line(out, fctx, (spill and "" or "local ") .. box .. " = {}") -- v16k fix_p: spilled boxes are frame fields.
	end
	-- v16k fix_wx: retain k5's helper only for a multi-entry plain FORGPREP; compiler-generated loops use none.
	local iterHelper = nil
	do
		local nvars = 0
		for _, b in p.blocks do
			local term = b.term
			if term and term.op == OP.FORGLOOP then
				nvars = math.max(nvars, bit32.band(term.aux, 0xff))
			end
		end
		local generic = needsIterHelper -- v16k fix_p: retain WX's multi-entry-only helper gate.
		if generic then
			nvars = math.max(nvars, 1)
			-- v16k fix_p: pack wide iterator yields with keyed stores instead of another register per loop variable.
			if nvars > 197 then
				error("generic for exceeds the dispatch helper's local-variable limit", 0)
			end
			local packedIter = nvars > 100
			iterHelper = reuseParams and (frame .. ".iter") or fctx:uniqueName("_iter")
			fctx:declare(-2, iterHelper)
			fctx:lookup(-2).field = reuseParams or nil -- v16k integ (rev_fix_p R19, 5th resolution; fix_p audit): a frame field there.
			if not reuseParams then -- v16k fix_p: a frame field adds no local at the parameter limit.
				fctx.dispatchLocals += 1
			end
			local vs = {}
			for n = 1, nvars do
				vs[n] = "v" .. n
			end
			local vlist = table.concat(vs, ", ")
			local yielded, unpacked = vlist, nil
			if packedIter then
				local fields, reads = {}, {}
				for n, v in vs do
					fields[n] = "[" .. n .. "] = " .. v
					reads[n] = "values[" .. n .. "]"
				end
				yielded = "{" .. table.concat(fields, ", ") .. "}"
				-- v16k fix_p: the result count is known; do not read a program-replaced table.unpack.
				unpacked = table.concat(reads, ", ")
			end
			for _, l in {
				(reuseParams and "function " or "local function ") .. iterHelper .. "(o, s, c)",
				"\tif type(o) == \"table\" then",
				"\t\tlocal mt = getmetatable(o)",
				"\t\tif mt ~= nil and pcall(setmetatable, o, mt) then",
				"\t\t\tlocal it = rawget(mt, \"__iter\")",
				"\t\t\tif it ~= nil then",
				"\t\t\t\t-- called the way FORGPREP calls it: as a metamethod (which cannot yield)",
				"\t\t\t\tlocal _ = setmetatable({}, {__index = function()",
				"\t\t\t\t\to, s, c = it(o)",
				"\t\t\t\tend}).x",
				"\t\t\t\tif o == nil then",
				"\t\t\t\t\to() -- the VM's own error for a missing generator",
				"\t\t\t\tend",
				"\t\t\t\treturn o, s, c",
				"\t\t\telseif rawget(mt, \"__call\") ~= nil then",
				"\t\t\t\treturn o, s, c",
				"\t\t\tend",
				"\t\tend",
				"\tend",
				"\tlocal tag = {}",
				"\tlocal co = coroutine.create(function()",
				"\t\tfor " .. vlist .. " in o, s, c do",
				"\t\t\tcoroutine.yield(tag, " .. yielded .. ")",
				"\t\tend",
				"\tend)",
				"\tlocal function step(ok, t, ...)",
				"\t\tif ok and t == tag then",
				packedIter and ("\t\t\tlocal values = ...; return " .. unpacked) or "\t\t\treturn ...",
				"\t\tend",
				"\t\tlocal r = table.pack(ok, t, ...)",
				"\t\twhile r[1] and r[2] ~= tag and coroutine.status(co) ~= \"dead\" do",
				"\t\t\tr = table.pack(coroutine.resume(co, coroutine.yield(table.unpack(r, 2, r.n))))",
				"\t\tend",
				"\t\tif not r[1] then",
				"\t\t\terror(r[2], 0)",
				"\t\telseif r[2] == tag then",
				packedIter and ("\t\t\tlocal values = r[3]; return " .. unpacked) or "\t\t\treturn table.unpack(r, 3, r.n)",
				"\t\tend",
				"\t\treturn nil",
				"\tend",
				"\treturn function()",
				"\t\treturn step(coroutine.resume(co))",
				"\tend",
				"end",
			} do
				self:line(out, fctx, l)
			end
		end
	end
	local pcVar = reusedPc or fctx:uniqueName("_pc") -- v16k fix_p: reuse copied parameter storage.
	fctx:declare(-1, pcVar)
	fctx:lookup(-1).field = reusedPc and true or nil -- v16k integ (rev_fix_p R19, 5th resolution): parameter 1's local, already counted.
	self:line(out, fctx, (reusedPc and "" or "local ") .. pcVar .. " = 0")
	local function go(t)
		self:line(out, fctx, pcVar .. " = " .. t)
	end
	local function branch(cond, yes, no)
		self:line(out, fctx, "if " .. cond .. " then")
		fctx.indent += 1
		go(yes)
		fctx.indent -= 1
		self:line(out, fctx, "else")
		fctx.indent += 1
		go(no)
		fctx.indent -= 1
		self:line(out, fctx, "end")
	end
	-- v16k fix_wx: split only proven single-entry regions; all other blocks stay in their flat dispatcher.
	local function dispatch(firstBlock, lastBlock, loop)
		local blocks, bodies = {}, {}
		local bi = firstBlock
		while bi <= lastBlock do
			local b = p.blocks[bi]
			table.insert(blocks, b)
			local body = nativeLoops[b]
			if body then
				bodies[b] = body
				bi = body.last + 1
			else
				bi += 1
			end
		end
		self:line(out, fctx, "while true do")
		fctx.indent += 1
		local first = true
		-- v16i: Luau's parser nests every elseif, so a chain over more than ~1000 blocks exceeds its recursion limit:
		-- large functions dispatch in two levels, groups of DISPATCH_GROUP blocks selected by a range test (regress R054d)
		local grouped = #blocks > DISPATCH_GROUP
		local function closeChain()
			self:line(out, fctx, "else")
			self:line(out, fctx, loop and "\tbreak" or "\treturn")
			self:line(out, fctx, "end")
		end
		for bi, b in blocks do
			if grouped and (bi - 1) % DISPATCH_GROUP == 0 then
				if bi > 1 then
					closeChain()
					fctx.indent -= 1
				end
				local nxt = blocks[bi + DISPATCH_GROUP]
				if nxt then
					self:line(out, fctx, (bi == 1 and "if " or "elseif ") .. pcVar .. " < " .. nxt.start .. " then")
				else
					self:line(out, fctx, "else")
				end
				fctx.indent += 1
				first = true
			end
			self:line(out, fctx, (first and "if " or "elseif ") .. pcVar .. " == " .. b.start .. " then")
			first = false
			fctx.indent += 1
			fctx:pushScope()
			local stmts = {}
			for sn, st in b.stmts do
				if st.t ~= "close" then
					table.insert(stmts, st)
				elseif b.stmts[sn + 1] and b.stmts[sn + 1].t == "return" then
					-- v10: a close right before a return only ends the function's captures. Values of the return
					-- (inlined calls / closures) were computed before the CLOSEUPVALS in the bytecode, so they must
					-- keep seeing the current box: no rebox (regress_r1 R001-R003)
				else
					-- end of a scope whose locals were captured: later captures must see a fresh variable
					local regs = {}
					for r in boxOf do
						if r >= st.r then
							table.insert(regs, r)
						end
					end
					table.sort(regs)
					for _, r in regs do
						table.insert(stmts, { t = "rebox", box = boxOf[r] })
					end
				end
			end
			local term = b.term
			local op = term and term.op
			-- v16k integ (#30 read2 f69ec510, port before fix_p's block statement loop):
			self:seedConstructors(stmts, p) -- v16k read2: dispatch predeclares registers, so it cannot use local prediction.
			for n, st in stmts do
				if st.t == "cglocal" then
					-- v16k fix_62127 (CG): the predicted local form needs one more local: only outside the spilled register
					-- file and with a free slot (Luau: 200 locals per function; fctx.dispatchLocals counts this function's,
					-- native loop locals included)
					if not spill and fctx.dispatchLocals + 1 <= 200 then
						self:line(out, fctx, "do")
						fctx.indent += 1
						fctx:pushScope()
						local nm = fctx:uniqueName("tbl")
						fctx:declare(-1000000, nm)
						self:line(out, fctx, "local " .. nm .. " = " .. self:expr(fixExpr(st.init), fctx, 0))
						for _, x in st.stores do
							local s2 = table.clone(x)
							s2.targets = { Index(Reg(-1000000), x.targets[1].key) }
							self:stmt(fixStmt(s2), fctx, out, false)
						end
						if #st.hints > 0 then
							-- v16k fix_62127 (CG hints): never runs; sizes `nm` like the source's later stores do
							self:line(out, fctx, "if false then -- table-size hint (Luau's shape prediction counts these stores)")
							fctx.indent += 1
							for _, key in st.hints do
								self:line(out, fctx, self:expr(Index(Reg(-1000000), key), fctx, 0) .. " = nil")
							end
							fctx.indent -= 1
							self:line(out, fctx, "end")
						end
						self:line(out, fctx, self:expr(Reg(st.r), fctx, 0) .. " = " .. nm)
						fctx:popScope()
						fctx.indent -= 1
						self:line(out, fctx, "end")
					else
						-- the register form keeps the input's size: input-anchored (BU2's G4 skipped these stores)
						if self.chunk then
							self.chunk.buAnchored = true
						end
						local seq = { st.assign }
						for _, x in st.stores do
							table.insert(seq, x)
						end
						self:seedConstructors(seq, p) -- the seed #30 gives these statements unconverted
						for k, x in seq do
							local fixed = fixStmt(x)
							if spill then budget(stmtNeed(fixed), fctx.dispatchLocals, x.pc) end
							self:stmt(fixed, fctx, out, n == #stmts and k == #seq)
						end
					end
				else
					local fixed = fixStmt(st) -- v16k fix_p: budget the lowered form inside WX's dispatcher.
					if spill then budget(stmtNeed(fixed), fctx.dispatchLocals, st.pc) end
					self:stmt(fixed, fctx, out, n == #stmts)
				end
			end
			if not term then
				go(b.endPc)
			elseif op == OP.RETURN then
				-- the return statement is part of the block
			elseif op == OP.JUMP or op == OP.JUMPX or op == OP.JUMPBACK or op == OP.LOADB then
				go(jumpTarget(term))
			elseif COND_JUMPS[op] then
				local cond = fixExpr(b.cond) -- v16k fix_p: preserve condition pressure checks.
				if spill then budget(exprNeed(cond), fctx.dispatchLocals, term.pc) end
				branch(self:expr(cond, fctx, 0), jumpTarget(term), term.pc + term.size)
			elseif op == OP.FORNPREP then
				local A = term.a
				local fv = b.forn
				-- v16k fix_p: header stores retain three targets while expressions run.
				if spill then budget(listNeed({fixExpr(fv.start), fixExpr(fv.limit), fixExpr(fv.step)}) + 6, fctx.dispatchLocals, term.pc) end
				-- v16j: start, limit, step in source order, as the bytecode evaluates them (regress RD006)
				self:line(out, fctx, ("%s, %s, %s = %s, %s, %s"):format(R(A + 2), R(A), R(A + 1),
					self:expr(fixExpr(fv.start), fctx, 0), self:expr(fixExpr(fv.limit), fctx, 0),
					self:expr(fixExpr(fv.step), fctx, 0)))
				-- v16j: FORNPREP converts numeric strings (initial value, limit, step) or raises "invalid 'for' ..."
				-- before the first comparison: a real numeric `for` does the same checks (regress RD005)
				-- v16k fix-r4a: without globals (type / tonumber are lookups in this function's environment; R4A_D1): the
				-- real `for` runs the checks every time (same order and messages; numbers pass), then `* 1` converts the
				-- numeric strings with the same conversion (luaV_tonumber, before any metamethod) and leaves numbers exactly
				-- as they are (-0, NaN, inf)
				local conv, tn = {}, {}
				for _, x in { { A + 2, fv.start }, { A, fv.limit }, { A + 1, fv.step } } do
					if not (x[2].t == "k" and x[2].kind == "number") then
						table.insert(conv, R(x[1]))
						table.insert(tn, R(x[1]) .. " * 1")
					end
				end
				if #conv > 0 then
					self:line(out, fctx, ("for _ = %s, %s, %s do break end"):format(R(A + 2), R(A), R(A + 1)))
					self:line(out, fctx, table.concat(conv, ", ") .. " = " .. table.concat(tn, ", "))
				end
				branch(("if %s > 0 then %s <= %s else %s <= %s"):format(R(A + 1), R(A + 2), R(A), R(A), R(A + 2)),
					term.pc + term.size, jumpTarget(term))
			elseif op == OP.FORNLOOP then
				local A = term.a
				self:line(out, fctx, R(A + 2) .. " += " .. R(A + 1))
				branch(("if %s > 0 then %s <= %s else %s <= %s"):format(R(A + 1), R(A + 2), R(A), R(A), R(A + 2)),
					jumpTarget(term), term.pc + term.size)
			elseif op == OP.FORGPREP or op == OP.FORGPREP_INEXT or op == OP.FORGPREP_NEXT then
				local A = term.a
				local exprs = {}
				for n, e in b.forg.exprs do
					exprs[n] = fixExpr(e)
				end
				if spill then budget(listNeed(exprs) + 6, fctx.dispatchLocals, term.pc) end -- v16k fix_p: iterator operands.
				local vals = #exprs > 0 and self:exprList(exprs, fctx) or "nil"
				self:line(out, fctx, ("%s, %s, %s = %s"):format(R(A), R(A + 1), R(A + 2), vals))
				-- v16k fix_wx: NEXT/INEXT require a function even though their single-entry loops are now native.
				-- v16k fix-r4a: its builtins through the runtime table, looked up by this function where they are used
				-- (Printer:rtRef; regress R4A_D1)
				if op ~= OP.FORGPREP then
					self:line(out, fctx, ("if %s(%s) ~= \"function\" then"):format(self:rtRef("type", fctx), R(A)))
					self:line(out, fctx, ("\t%s(\"attempt to iterate over a \" .. %s(%s) .. \" value\")"):format(
						self:rtRef("error", fctx), self:rtRef("typeof", fctx), R(A)))
					self:line(out, fctx, "end")
				end
				local body = bodies[b]
				if body then
					-- v16k fix_wx: the VM owns iterator setup/advance; the pc distinguishes continue from exit.
					local li = body.loop
					local vars, values = {}, {}
					for n = 1, bit32.band(li.aux, 0xff) do
						local name = fctx:uniqueName("iter" .. n)
						fctx:declare(-2 - n, name)
						table.insert(values, name)
						table.insert(vars, R(A + 2 + n))
					end
					-- v16k fix_p: native loop controls consume registers, not named locals.
					local oldLoopRegs = fctx.dispatchLoopRegs or 0
					fctx.dispatchLoopRegs = oldLoopRegs + 3
					fctx.dispatchLocals += #values + 3
					budget(0, fctx.dispatchLocals, term.pc)
					if fctx.dispatchLocals - fctx.dispatchLoopRegs > 200 then
						error("generic for would exceed the dispatch register limit", 0)
					end
					go(li.pc)
					self:line(out, fctx, ("for %s in %s, %s, %s do"):format(table.concat(values, ", "),
						R(A), R(A + 1), R(A + 2)))
					fctx.indent += 1
					if spill then -- v16k fix_p: private frame stores need no simultaneous RHS copies.
						for n, value in values do self:line(out, fctx, vars[n] .. " = " .. value) end
					else
						self:line(out, fctx, table.concat(vars, ", ") .. " = " .. table.concat(values, ", "))
					end
					self:line(out, fctx, R(A + 2) .. " = " .. values[1])
					go(jumpTarget(li))
					dispatch(body.first, body.last, li)
					self:line(out, fctx, ("if %s ~= %d then break end"):format(pcVar, li.pc))
					fctx.indent -= 1
					self:line(out, fctx, "end")
					self:line(out, fctx, ("if %s == %d then %s = %d end"):format(pcVar, li.pc, pcVar, li.pc + li.size))
					fctx.dispatchLocals -= #values + 3
					fctx.dispatchLoopRegs = oldLoopRegs -- v16k fix_p: nested scope exit.
				else
					-- v16k fix_wx: multi-entry bytecode keeps the legacy setup/step instead of losing entry edges.
					if op == OP.FORGPREP then
						self:line(out, fctx, ("if type(%s) ~= \"function\" then"):format(R(A)))
						self:line(out, fctx, ("\t%s, %s, %s = %s(%s, %s, %s)"):format(R(A), R(A + 1), R(A + 2), iterHelper,
							R(A), R(A + 1), R(A + 2)))
						self:line(out, fctx, "end")
					end
					go(jumpTarget(term))
				end
			elseif op == OP.FORGLOOP and term == loop then
				-- v16k fix_wx: leave the body dispatcher, then let its native for advance on this same thread.
				go(term.pc)
				self:line(out, fctx, "break")
			elseif op == OP.FORGLOOP then
				local A = term.a
				local vars, held = {}, 0 -- v16k fix_p: retain flat multi-entry result budgeting.
				for r = A + 3, A + 2 + bit32.band(term.aux, 0xff) do
					table.insert(vars, R(r))
					if boxOf[r] then held += 1 end
				end
				budget(#vars + held + 8, fctx.dispatchLocals, term.pc)
				self:line(out, fctx, ("%s = %s(%s, %s)"):format(table.concat(vars, ", "), R(A), R(A + 1), R(A + 2)))
				self:line(out, fctx, ("if %s ~= nil then"):format(vars[1]))
				fctx.indent += 1
				self:line(out, fctx, R(A + 2) .. " = " .. vars[1])
				go(jumpTarget(term))
				fctx.indent -= 1
				self:line(out, fctx, "else")
				fctx.indent += 1
				go(term.pc + term.size)
				fctx.indent -= 1
				self:line(out, fctx, "end")
			else
				error("unsupported terminator in dispatch: " .. tostring(OPNAMES[op]), 0)
			end
			fctx:popScope()
			fctx.indent -= 1
		end
		closeChain()
		if grouped then
			fctx.indent -= 1
			self:line(out, fctx, "end")
		end
		fctx.indent -= 1
		self:line(out, fctx, "end")
	end
	dispatch(1, #p.blocks)
	fctx:popScope()
	fctx.dispatch = nil
	fctx.dispatchLocals = nil
	fctx.dispatchSpill = nil -- v16k fix_p: reset storage mode.
	return table.concat(out, "\n") .. "\n"
end end --[[v16k integ (kH): close H9]]

end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end end)(...) end return Decompiler
