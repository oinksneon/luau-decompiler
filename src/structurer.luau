----------------------------------------------------------------------------------------------------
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


