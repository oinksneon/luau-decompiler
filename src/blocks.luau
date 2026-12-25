----------------------------------------------------------------------------------------------------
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

