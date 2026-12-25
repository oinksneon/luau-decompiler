----------------------------------------------------------------------------------------------------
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

