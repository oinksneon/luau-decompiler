----------------------------------------------------------------------------------------------------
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
	local djSafeSelf = nil
	if djName then
		local roots = {}
		local nonSelfRoots = {}
		for n, c in e.caps do
			local name
			if c.kind ~= "reg" then
				name = fctx.upNames[c.i]
			elseif not seen[c.r] then
				local v = fctx:lookup(c.r)
				name = v and v.name
			end
			local root = name and string.match(name, "^[^.]+")
			roots[n] = root
			if not (c.kind == "reg" and not c.ref and (e.dest == nil or e.dest == c.r)) then
				nonSelfRoots[n] = root
			end
		end
		if djName == "_" or not FuncCtx.new(self, proto, fctx, roots):canShadow(djName, true) then
			-- Astra B45 (forced mode): even when the chunk references a global with the same name
			-- (e.g. outer `print(1)` while `proto` is a recursive `local function print`), `djName`
			-- is safe inside the dispatch wrapper if `proto` itself (and its descendants) does not
			-- read/write that global and no non-self capture uses `djName`.
			if isIdent(djName) and djName ~= "_" and not AVOID[djName]
				and not self:protoUsesGlobal(proto, djName) then
				local conflict = false
				for _, rn in nonSelfRoots do
					if rn == djName then conflict = true; break end
				end
				if not conflict then
					djSafeSelf = djName
				end
			end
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
	local selfPreferred = djName or djSafeSelf
	fctx:pushScope(true) -- v16k read2: these are wrapper parameters, not caller locals (R2).
	fctx.indent += 1
	if selfPreferred then
		-- Reserve the name before allocating capN, capboxN or the packed record.
		fctx.counts[selfPreferred] = (fctx.counts[selfPreferred] or 0) + 1
		table.insert(fctx.scopes[#fctx.scopes].names, selfPreferred)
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
			selfName = selfPreferred or fctx:uniqueName("self_fn")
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
	-- v17.1 PR F + Astra B36/B39/B45: emit `local function <selfName>` instead of split `local`/`=`
	-- whenever `djName` succeeded, at g0 (no debug names, genuine DUPCLOSURE), OR when a named
	-- self-recursive DUPCLOSURE captured itself by VAL (`e.dup` + `djSafeSelf` or `proto.debugname ~= nil`)
	-- so recompilation preserves BOTH `DUPCLOSURE + CAPTURE VAL` sharing AND `debug.info(fn, "n")`!
	-- Never convert a fresh `NEWCLOSURE` (`not e.dup`) into `DUPCLOSURE` (Astra B39).
	local namedSelf = djName
		or (selfName and e.dup and (not proto or not proto.lines or proto.debugname ~= nil) and selfName)
		or nil
	local splitNamedSelf = (not namedSelf) and selfName and proto and proto.lines and proto.debugname == selfName and selfName or nil
	local inner = baseClosure(self, e, fctx, namedSelf and ("local function " .. namedSelf)
		or (splitNamedSelf and ("function " .. splitNamedSelf) or nil), selfMethod)
	fctx.indent -= 1
	fctx:popScope()
	local ind = string.rep("\t", fctx.indent)
	local body
	if namedSelf then
		body = ind .. "\t" .. inner .. "\n" .. ind .. "\treturn " .. namedSelf
	elseif splitNamedSelf then
		body = ind .. "\tlocal " .. splitNamedSelf .. "\n" .. ind .. "\t" .. inner .. "\n" .. ind .. "\treturn " .. splitNamedSelf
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

