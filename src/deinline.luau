----------------------------------------------------------------------------------------------------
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


