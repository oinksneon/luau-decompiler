----------------------------------------------------------------------------------------------------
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

