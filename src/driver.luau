----------------------------------------------------------------------------------------------------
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
	-- Opus N3 / Astra B31+S57: attribute each REF capture (`OP.CAPTURE REF` AND collapsed-region
	-- `j.capRefs`) strictly to the web of that captured read in O(1) per capture (never scanning
	-- `j.useDefs[r]` lists or marking unrelated VAL webs of the same register!).
	-- Opus C31 F1: also track `otherCapWebs` (webs captured by ANY closure other than the
	-- closure's own immediate self-capture, VAL or REF, including collapsed-region `capVals`/`capRefs`)
	-- so `declareClosure` never wraps a later-captured closure in a reassigned `local f; do ...; f = orig end`.
	local refCapWebs = nil
	local otherCapWebs = nil
	local curCloReg = nil
	-- pc range (defs and uses) of every web, and the loops (backward jumps) of the function
	local lo, hi = {}, {}
	local back = {}
	for _, j in p.insns do
		local jpc = j.pc
		local jop = j.op
		if jop == OP.NEWCLOSURE or jop == OP.DUPCLOSURE then
			curCloReg = j.a
		elseif jop ~= OP.CAPTURE then
			curCloReg = nil
		end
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
			if jop == OP.CAPTURE then
				if j.a == 1 then
					local w = duRun.readWeb(j, j.b, find)
					if w ~= nil then
						refCapWebs = refCapWebs or {}
						refCapWebs[w] = true
						if j.b ~= curCloReg then
							otherCapWebs = otherCapWebs or {}
							otherCapWebs[w] = true
						end
					end
				elseif j.a == 0 and j.b ~= curCloReg then
					local w = duRun.readWeb(j, j.b, find)
					if w ~= nil then
						otherCapWebs = otherCapWebs or {}
						otherCapWebs[w] = true
					end
				end
			else
				if j.capRefs then
					for cr in j.capRefs do
						local w = duRun.readWeb(j, cr, find)
						if w ~= nil then
							refCapWebs = refCapWebs or {}
							refCapWebs[w] = true
							otherCapWebs = otherCapWebs or {}
							otherCapWebs[w] = true
						end
					end
				end
				if j.capVals then
					for cv in j.capVals do
						local w = duRun.readWeb(j, cv, find)
						if w ~= nil then
							otherCapWebs = otherCapWebs or {}
							otherCapWebs[w] = true
						end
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
			if (jop == OP.CAPTURE and j.a == 1 and r == j.b) or (j.capRefs and j.capRefs[r]) then
				refCapWebs = refCapWebs or {}
				refCapWebs[w] = true
			end
			if (jop == OP.CAPTURE and (j.a == 0 or j.a == 1) and r == j.b and r ~= curCloReg)
				or (j.capRefs and j.capRefs[r]) or (j.capVals and j.capVals[r]) then
				otherCapWebs = otherCapWebs or {}
				otherCapWebs[w] = true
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
	p.refCapWebs = refCapWebs
	p.otherCapWebs = otherCapWebs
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
	p.nonConstDefs, p.refCapWebs, p.otherCapWebs = nil, nil, nil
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

