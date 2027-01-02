----------------------------------------------------------------------------------------------------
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
	local split = pe.ctorRiskSplit
	if split then
		local items = pe.e.items
		for n = #items, split.itemCount + 1, -1 do
			items[n] = nil
		end
		pe.e.arrayCount = split.arrayCount
		pe.ctorRiskSplit = nil
	end
	self:pushStmt({ t = "assign", targets = { Reg(r) }, values = { pe.e }, pc = pe.pc, materialized = true })
	if split then
		-- The whole constructor's summary already ordered these stores above.
		-- Replay them once, before any statements waiting for the next field.
		for _, entry in split.tail do
			if entry.i then
				local i, vals = entry.i, entry.vals
				local grow = self:setlistMayResize(i, i.aux + #vals - 1)
				self:pushStmt(self:fixedSetlistStmt(i, Reg(r), vals, grow))
			else
				self:pushStmt({ t = "assign", targets = { Index(Reg(r), entry.k) }, values = { entry.v }, pc = entry.storePc })
			end
		end
	end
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
		if pe.ctorRiskSplit or (conditional and (pe.sum.side or pe.sum.mem)) then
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
	-- Astra B39: record whether the original opcode was DUPCLOSURE (`dup`) so B36 closure-sharing
	-- only applies at genuine DUPCLOSURE sites and never converts a fresh NEWCLOSURE into DUPCLOSURE.
	self:set(i, A, { t = "closure", proto = protoId, caps = caps, bindPc = bindPc, dest = A,
		dup = (op == OP.DUPCLOSURE) or nil, unusedHome = unusedHome, keepBinding = keepBinding })
end

function Lifter:fixedSetlistStmt(i, tbl, vals, grow)
	local items = {}
	for _, v in vals do
		table.insert(items, { v = v, positional = true })
	end
	-- v16k fix-r4a: `__rt.move` = table.move (see materialize; regress R4A_E1)
	self.p.rtHelpers = true
	local call = { t = "call", fn = { t = "helper", name = grow and "setlistgrow" or "move" },
		args = { { t = "table", items = items }, K(1, "number"), K(#vals, "number"), K(i.aux, "number"), tbl },
		setlistMulti = { index = i.aux, vals = vals, target = tbl } }
	return { t = "callstmt", call = call, pc = i.pc }
end

local function liftSetList(self, i, A, B, C)
	if not i.aux then
		error("missing SETLIST index at pc " .. i.pc, 0)
	end
	local pend = i.ctor and self.pending[A]
	if pend and pend.ctorBuf then
		self:materialize(A)
		pend = nil
	end
	local last = C == 0 and i.mr or (B + C - 2)
	local vals = self:args(B, last)
	if pend and self.pending[A] == pend and pend.e.t == "table" then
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
		-- Padding after this list could overwrite a key or regrow the array.
		-- Remember the first unsafe cut, but keep folding until materialization:
		-- a complete literal needs neither a temporary nor any replay.
		local beforeItems, beforeArray = #tbl.items, arrayCount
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
		if C == 0 or (tbl.ntAux and arrayCount >= tbl.ntAux) then
			pend.ctorRiskSplit = nil
		elseif #vals > 0 and (pend.ctorRiskSplit or (pend.ctorMaxIndex and arrayCount < pend.ctorMaxIndex)) then
			pend.ctorRiskSplit = pend.ctorRiskSplit or { itemCount = beforeItems, arrayCount = beforeArray, tail = {} }
			table.insert(pend.ctorRiskSplit.tail, { i = i, vals = vals })
		end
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
				self:emit(self:fixedSetlistStmt(i, tbl, vals, grow))
			end
		end
	end
end

local function liftCtorField(self, i, A, op, p, pend)
	local key = stmtKey(p, op, i, self)
	local child = self.pending[A]
	local v = self:get(A)
	if self.pending[i.b] ~= pend then
		-- Reading a split child can also materialize its older parent.
		self:emit({ t = "assign", targets = { Index(Reg(i.b), key) }, values = { v }, pc = i.pc, ctorStop = i.ctorStop })
		return
	end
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
	local item = { k = key, v = v, storeOp = op, storePc = i.pc }
	table.insert(pend.e.items, item)
	if pend.ctorRiskSplit then
		table.insert(pend.ctorRiskSplit.tail, item)
	end
	local aux = pend.e.ntAux
	if aux and aux > 0 and self.mode == "main" then
		if key.t ~= "k" then
			pend.ctorMaxIndex = math.huge
		elseif key.kind == "number" and key.v >= 1 and key.v <= aux + 1 and key.v == math.floor(key.v) then
			pend.ctorMaxIndex = math.max(pend.ctorMaxIndex or 0, key.v)
		end
	end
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
		if self.mode == "main" and pe and not pe.group and not pe.ctorRiskSplit
			and pe.e.t ~= "self" and pe.e.t ~= "method" and self:canInline(i, A, pe.e) then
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
			call = { t = "call", obj = fn.obj, method = fn.name, args = self:args(A + 2, last), callPc = i.pc }
		else
			call = { t = "call", fn = fn, args = self:args(A + 1, last), callPc = i.pc }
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

