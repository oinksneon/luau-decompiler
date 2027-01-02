----------------------------------------------------------------------------------------------------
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
	return setmetatable({ chunk = chunk, options = options, globals = {}, errors = 0, nameIds = { 0 },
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

-- v17.1 PR F: guard a bytecode CALL to an immutable local function (or immutable local/upvalue alias)
-- whose recompile could inline it away when the original bytecode kept a real call frame:
-- 1) Any external CALL to a self-recursive local function (or immutable alias) is wrapped directly,
--    independent of the optimization heuristic or line ownership, so retiring DL R23 `protect`
--    (`local f; function f(...)`) never loses a frame at g0, on own-line calls (`(nil or f)(x)`
--    second round-trip), or on chunks without positive optimized-opcode evidence.
-- 2) At g1/g2 on optimized input, any CALL to a non-vararg local function whose line is owned by a
--    non-ancestor, non-vararg, non-callee proto (skipping closure literals passed as arguments to this
--    call) is wrapped when that owner has a CALL at that line, has an inlined body (line below its
--    definition or inside a child span), or when another proto inlines a line from that owner.
--    Owner spans are extended across an inlined-away owner's gap up to the next lexical sibling
--    definition so multiline and nested depth-limit residual calls are preserved.
-- Ownership queries use a direct point-line map (`lo == hi`) + a presorted centered interval tree
-- (`lo < hi`) built in O(P log P + code log C) with O(log P + K) stabbing (zero expired intervals
-- visited), Euler-tour tree ancestry (O(1) on trees; bounded DFS fallback on DAGs where O2 shares a
-- child proto across multiple callers), an AST Euler-interval closure index (O(log occ) per argument
-- membership query on tree ASTs — O(1) for single-occurrence protos — with memoized DAG fallback),
-- linear per-proto forward basic-block dataflow (`computeCallTargets`), and deferred
-- write-invalidation (`\18`) so late local/upvalue writes never leave stale guards.
-- `(nil or f)(args)` compiles to exact GETUPVAL/MOVE + CALL at O1/O2 with zero runtime cost and
-- preserves DUPCLOSURE closure identity (`rawequal`).
local optimizedInput

-- Index closure proto occurrences in argument ASTs via an iterative Euler tour (`tin[node]..tout[node]`
-- + monotonically sorted `pos[pid]`), giving O(log occ) positive and negative membership queries on
-- tree ASTs (O(1) when each proto occurs once; zero repeated traversals across deeply nested calls);
-- any DAG-shared subtree falls back to a per-(node, targetId) memoized check.
local function indexArgAst(root, argIdx)
	if argIdx.tin[root] ~= nil then
		return
	end
	local tin, tout, pos, dag = argIdx.tin, argIdx.tout, argIdx.pos, argIdx.dag
	local stack = { { node = root, kids = nil, idx = 0, hasDag = false } }
	argIdx.timer += 1
	tin[root] = argIdx.timer
	while #stack > 0 do
		local top = stack[#stack]
		local node = top.node
		if top.kids == nil then
			local kids = {}
			if node.t == "closure" and node.proto then
				argIdx.timer += 1
				local list = pos[node.proto]
				if not list then
					list = {}
					pos[node.proto] = list
				end
				table.insert(list, argIdx.timer)
			else
				for k, v in node do
					if type(v) == "table" and k ~= "caps" and k ~= "scope" and k ~= "var" and k ~= "fctx"
						and k ~= "p" and k ~= "orderParent" then
						table.insert(kids, v)
					end
				end
			end
			top.kids = kids
		end
		top.idx += 1
		local child = top.kids[top.idx]
		if child then
			if child.t == "closure" and child.proto then
				argIdx.timer += 1
				local list = pos[child.proto]
				if not list then
					list = {}
					pos[child.proto] = list
				end
				table.insert(list, argIdx.timer)
			elseif tin[child] ~= nil then
				top.hasDag = true
			else
				argIdx.timer += 1
				tin[child] = argIdx.timer
				table.insert(stack, { node = child, kids = nil, idx = 0, hasDag = false })
			end
		else
			tout[node] = argIdx.timer
			if top.hasDag then
				dag[node] = true
			end
			table.remove(stack)
			if top.hasDag and #stack > 0 then
				stack[#stack].hasDag = true
			end
		end
	end
end

local function listHasInRange(list, lo, hi)
	local a, b = 1, #list
	while a <= b do
		local mid = (a + b) // 2
		local v = list[mid]
		if v < lo then
			a = mid + 1
		elseif v > hi then
			b = mid - 1
		else
			return true
		end
	end
	return false
end

local function argHasClosureDag(e, targetId, visiting, hitMemo)
	if type(e) ~= "table" or visiting[e] then
		return false
	end
	if e.t == "closure" then
		return e.proto == targetId
	end
	local byId = hitMemo[e]
	if byId then
		local cached = byId[targetId]
		if cached ~= nil then
			return cached
		end
	end
	visiting[e] = true
	local found = false
	for k, v in e do
		if type(v) == "table" and k ~= "caps" and k ~= "scope" and k ~= "var" and k ~= "fctx"
			and k ~= "p" and k ~= "orderParent" then
			if argHasClosureDag(v, targetId, visiting, hitMemo) then
				found = true
				break
			end
		end
	end
	visiting[e] = nil
	if not byId then
		byId = {}
		hitMemo[e] = byId
	end
	byId[targetId] = found
	return found
end

local function argHasClosure(args, targetId, argIdx)
	if type(args) ~= "table" then
		return false
	end
	indexArgAst(args, argIdx)
	local list = argIdx.pos[targetId]
	if list and listHasInRange(list, argIdx.tin[args], argIdx.tout[args]) then
		return true
	end
	if not argIdx.dag[args] then
		return false
	end
	return argHasClosureDag(args, targetId, {}, argIdx.hit)
end

local function protoMaxLine(chunk, q, endLine)
	local last = endLine[q]
	if last ~= nil then
		return last
	end
	endLine[q] = false
	if not q.lines then
		return false
	end
	last = q.linedefined
	for _, ln in q.lines do
		if ln > last then
			last = ln
		end
	end
	for _, cid in q.p do
		local child = chunk.protos[cid]
		local b = child and protoMaxLine(chunk, child, endLine)
		if b and b > last then
			last = b
		end
	end
	endLine[q] = last
	return last
end

local function sortOwnerIntervals(a, b)
	return a.lo < b.lo or (a.lo == b.lo and a.hi < b.hi)
end

local function mergeSpans(raw)
	if #raw == 0 then return nil end
	table.sort(raw, sortOwnerIntervals)
	local out = { {
		lo = raw[1].lo, hi = raw[1].hi, cpc = raw[1].cpc, caps = raw[1].caps,
		mv = raw[1].mv, bodyOps = raw[1].bodyOps, po = raw[1].po, nbody = raw[1].nbody,
	} }
	for i = 2, #raw do
		local sp, last = raw[i], out[#out]
		if sp.lo <= last.hi then
			if sp.hi > last.hi then last.hi = sp.hi end
			if sp.cpc and (last.cpc == nil or sp.cpc < last.cpc) then last.cpc = sp.cpc end
			if sp.mv then last.mv = true end
			if not sp.po then last.po = nil end
			if sp.nbody and (last.nbody == nil or sp.nbody < last.nbody) then last.nbody = sp.nbody end
			if sp.caps then
				if last.caps then
					local c = table.clone(last.caps)
					for r in sp.caps do c[r] = true end
					last.caps = c
				else
					last.caps = sp.caps
				end
			end
			if sp.bodyOps then
				if last.bodyOps then
					local bo = table.clone(last.bodyOps)
					for op in sp.bodyOps do bo[op] = true end
					last.bodyOps = bo
				else
					last.bodyOps = sp.bodyOps
				end
			end
		else
			table.insert(out, {
				lo = sp.lo, hi = sp.hi, cpc = sp.cpc, caps = sp.caps,
				mv = sp.mv, bodyOps = sp.bodyOps, po = sp.po, nbody = sp.nbody,
			})
		end
	end
	return out
end

local function sortCpcEvents(a, b)
	return a.line < b.line
end

local function cpcHeapPush(hCpc, hId, cpc, id)
	local i = #hCpc + 1
	hCpc[i], hId[i] = cpc, id
	while i > 1 do
		local p = i // 2
		if hCpc[p] <= hCpc[i] then break end
		hCpc[p], hCpc[i] = hCpc[i], hCpc[p]
		hId[p], hId[i] = hId[i], hId[p]
		i = p
	end
end

local function cpcHeapPop(hCpc, hId)
	local n = #hCpc
	hCpc[1], hId[1] = hCpc[n], hId[n]
	hCpc[n], hId[n] = nil, nil
	n -= 1
	local i = 1
	while true do
		local l = i * 2
		if l > n then break end
		local r = l + 1
		local s = (r <= n and hCpc[r] < hCpc[l]) and r or l
		if hCpc[i] <= hCpc[s] then break end
		hCpc[i], hCpc[s] = hCpc[s], hCpc[i]
		hId[i], hId[s] = hId[s], hId[i]
		i = s
	end
end

-- Exact O(N log N) sweep-line elementary-interval compaction for `{lo, hi, cpc}` spans (Astra R5):
-- computes the exact minimum `cpc` of producers ACTUALLY covering every line via a lazy-deleted
-- binary min-heap over `2N` endpoint events, merging adjacent elementary intervals iff their exact
-- `min(cpc)` matches (prevents an earlier producer's `cpc` from leaking across overlapping lines!).
local function mergeCpcSpans(raw)
	local n = #raw
	if n == 0 then return nil end
	if n == 1 then
		local r = raw[1]
		return { { lo = r.lo, hi = r.hi, cpc = r.cpc } }
	end
	table.sort(raw, sortOwnerIntervals)
	local needSplit = false
	local prevLo, prevHi = raw[1].lo, raw[1].hi
	for i = 2, n do
		local sp = raw[i]
		if sp.lo <= prevHi then
			if sp.lo ~= prevLo or sp.hi ~= prevHi then
				needSplit = true
				break
			end
		else
			prevLo, prevHi = sp.lo, sp.hi
		end
	end
	if not needSplit then
		local out = { { lo = raw[1].lo, hi = raw[1].hi, cpc = raw[1].cpc } }
		for i = 2, n do
			local sp, last = raw[i], out[#out]
			if sp.lo <= last.hi then
				if sp.cpc and (last.cpc == nil or sp.cpc < last.cpc) then last.cpc = sp.cpc end
			else
				table.insert(out, { lo = sp.lo, hi = sp.hi, cpc = sp.cpc })
			end
		end
		return out
	end
	local evs = {}
	for i = 1, n do
		local sp = raw[i]
		local c = sp.cpc or -1
		evs[#evs + 1] = { line = sp.lo, add = true, cpc = c, id = i }
		evs[#evs + 1] = { line = sp.hi + 1, add = false, id = i }
	end
	table.sort(evs, sortCpcEvents)
	local active, hCpc, hId, out = {}, {}, {}, {}
	local ei, ne = 1, #evs
	while ei <= ne do
		local curLine = evs[ei].line
		while ei <= ne and evs[ei].line == curLine do
			local ev = evs[ei]
			if ev.add then
				active[ev.id] = true
				cpcHeapPush(hCpc, hId, ev.cpc, ev.id)
			else
				active[ev.id] = nil
			end
			ei += 1
		end
		while #hCpc > 0 and not active[hId[1]] do
			cpcHeapPop(hCpc, hId)
		end
		if #hCpc > 0 and ei <= ne then
			local segLo, segHi = curLine, evs[ei].line - 1
			if segLo <= segHi then
				local cpc = hCpc[1]
				local last = out[#out]
				if last and last.hi + 1 == segLo and last.cpc == cpc then
					last.hi = segHi
				else
					out[#out + 1] = { lo = segLo, hi = segHi, cpc = cpc }
				end
			end
		end
	end
	return #out > 0 and out or nil
end

-- Exact O(P log P) sweep-line elementary-interval compaction for param-only producers (R5 + S56c):
-- every entry has a unique `pid`, so at each elementary interval `[segLo, segHi]` the lazy-deleted
-- min-heap yields the exact smallest creation PC `cpc` (with owner `pid1`) AND the exact second-
-- smallest creation PC `cpc2` (or `nil` if `pid1` is the sole active producer on that interval).
-- Also records `pid1Range[pid] = { lo, hi }` (the tight bounding box of intervals where `pid` is
-- `pid1`), so excluding `calleeId` needs zero connected-component rebuilds (`mergedMinCpcAt` gone!).
local function mergeParamCpcSpans(spanned)
	local n = #spanned
	if n == 0 then return nil, nil end
	if n == 1 then
		local r = spanned[1]
		return { { lo = r.lo, hi = r.hi, cpc = r.cpc, pid1 = r.pid, cpc2 = nil } },
			{ [r.pid] = { lo = r.lo, hi = r.hi } }
	end
	local evs, pids = {}, {}
	for i = 1, n do
		local sp = spanned[i]
		pids[i] = sp.pid
		evs[#evs + 1] = { line = sp.lo, add = true, cpc = sp.cpc, id = i }
		evs[#evs + 1] = { line = sp.hi + 1, add = false, id = i }
	end
	table.sort(evs, sortCpcEvents)
	local active, hCpc, hId, out, p1r = {}, {}, {}, {}, {}
	local ei, ne = 1, #evs
	while ei <= ne do
		local curLine = evs[ei].line
		while ei <= ne and evs[ei].line == curLine do
			local ev = evs[ei]
			if ev.add then
				active[ev.id] = true
				cpcHeapPush(hCpc, hId, ev.cpc, ev.id)
			else
				active[ev.id] = nil
			end
			ei += 1
		end
		while #hCpc > 0 and not active[hId[1]] do
			cpcHeapPop(hCpc, hId)
		end
		if #hCpc > 0 and ei <= ne then
			local segLo, segHi = curLine, evs[ei].line - 1
			if segLo <= segHi then
				local cpc1, id1 = hCpc[1], hId[1]
				local pid1 = pids[id1]
				cpcHeapPop(hCpc, hId)
				while #hCpc > 0 and not active[hId[1]] do
					cpcHeapPop(hCpc, hId)
				end
				local cpc2 = #hCpc > 0 and hCpc[1] or nil
				cpcHeapPush(hCpc, hId, cpc1, id1)
				local rng = p1r[pid1]
				if rng then
					if segHi > rng.hi then rng.hi = segHi end
				else
					p1r[pid1] = { lo = segLo, hi = segHi }
				end
				local last = out[#out]
				if last and last.hi + 1 == segLo and last.cpc == cpc1
					and last.pid1 == pid1 and last.cpc2 == cpc2 then
					last.hi = segHi
				else
					out[#out + 1] = { lo = segLo, hi = segHi, cpc = cpc1, pid1 = pid1, cpc2 = cpc2 }
				end
			end
		end
	end
	return (#out > 0 and out or nil), p1r
end

local function lineInSpans(spans, ln)
	local lo, hi = 1, #spans
	while lo <= hi do
		local mid = (lo + hi) // 2
		local sp = spans[mid]
		if ln < sp.lo then
			hi = mid - 1
		elseif ln > sp.hi then
			lo = mid + 1
		else
			return true
		end
	end
	return false
end

local function spanAt(spans, ln)
	local lo, hi = 1, #spans
	while lo <= hi do
		local mid = (lo + hi) // 2
		local sp = spans[mid]
		if ln < sp.lo then
			hi = mid - 1
		elseif ln > sp.hi then
			lo = mid + 1
		else
			return sp
		end
	end
	return nil
end

local function spansIntersectRange(spans, lo, hi)
	local l, r, pos = 1, #spans, #spans + 1
	while l <= r do
		local m = (l + r) // 2
		if spans[m].hi >= lo then
			pos = m
			r = m - 1
		else
			l = m + 1
		end
	end
	return pos <= #spans and spans[pos].lo <= hi
end

local function sortProtoByLine(a, b)
	return a.linedefined < b.linedefined
end

local function sortActiveIntervals(a, b)
	if a.lo ~= b.lo then
		return a.lo < b.lo
	end
	if a.hi ~= b.hi then
		return a.hi < b.hi
	end
	return a.p.id < b.p.id
end

-- Centered interval tree over multi-line active intervals (`lo < hi`):
-- Presorts `byLo`, `byHi`, and tagged endpoints once before recursing, then partitions linearly at
-- each level: true O(P log P) build, O(log P + K) stabbing query visiting ONLY intervals that
-- actually contain `line` (zero expired intervals are ever visited).
local function sortByHiDesc(a, b)
	if a.hi ~= b.hi then
		return a.hi > b.hi
	end
	return a.p.id < b.p.id
end

local function sortTaggedPoint(a, b)
	return a.x < b.x
end

local function buildIntervalTreeRec(byLo, byHi, pts)
	if #byLo == 0 then
		return nil
	end
	local mid = pts[(#pts + 1) // 2].x
	local leftLo, rightLo, midLo = {}, {}, {}
	for _, iv in byLo do
		if iv.hi < mid then
			table.insert(leftLo, iv)
		elseif iv.lo > mid then
			table.insert(rightLo, iv)
		else
			table.insert(midLo, iv)
		end
	end
	local leftHi, rightHi, midHi = {}, {}, {}
	for _, iv in byHi do
		if iv.hi < mid then
			table.insert(leftHi, iv)
		elseif iv.lo > mid then
			table.insert(rightHi, iv)
		else
			table.insert(midHi, iv)
		end
	end
	local leftPts, rightPts = {}, {}
	for _, pt in pts do
		if pt.iv.hi < mid then
			table.insert(leftPts, pt)
		elseif pt.iv.lo > mid then
			table.insert(rightPts, pt)
		end
	end
	return {
		mid = mid,
		byLo = midLo,
		byHi = midHi,
		left = buildIntervalTreeRec(leftLo, leftHi, leftPts),
		right = buildIntervalTreeRec(rightLo, rightHi, rightPts),
	}
end

local function buildIntervalTree(list)
	if #list == 0 then
		return nil
	end
	local byLo = table.clone(list)
	local byHi = table.clone(list)
	table.sort(byLo, sortActiveIntervals)
	table.sort(byHi, sortByHiDesc)
	local pts = {}
	for _, iv in list do
		table.insert(pts, { x = iv.lo, iv = iv })
		table.insert(pts, { x = iv.hi, iv = iv })
	end
	table.sort(pts, sortTaggedPoint)
	return buildIntervalTreeRec(byLo, byHi, pts)
end

-- Lazily resolve upvalue `(q, u)` to exact local-function proto ID(s) even when the enclosing
-- register was shared with an earlier scratch value (Astra B13) or reassigned across multiple
-- closures (Astra B14/B15, Sonnet v7 Info). Uses `chunk.upFunc` first for the fast immutable path;
-- on miss, lazily indexes closure creators once per chunk, merges all feasible DAG creation sites
-- (B14) with depth/cycle non-poisoning (`upvalInProg`), and scopes REF captures strictly to the
-- cell's live lifetime (reaching def at `createPc` + open forward writes before `CLOSEUPVALS`).
-- Returns:
--   pid >= 0  : exact single local-function proto ID (no other live closure def on `r`)
--   table     : immutable 16-way persistent trie of proto IDs (and optional `-2` key)
--   -2        : unresolved (non-local value, depth limit, or cycle)
local function buildUpvalCreators(chunk)
	local creators = {}
	for id = 0, #chunk.protos do
		local X = chunk.protos[id]
		local code = X.origCode or X.code
		local pc = 0
		while pc < X.sizecode do
			local ins = code[pc]
			if ins then
				local op = ins.op
				if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
					local pid = op == OP.NEWCLOSURE and X.p[ins.d] or (X.k[ins.d] and X.k[ins.d].proto)
					if pid then
						local caps = {}
						local x = pc + ins.size
						while code[x] and code[x].op == OP.CAPTURE do
							table.insert(caps, code[x])
							x += 1
						end
						local list = creators[pid]
						if not list then
							list = {}
							creators[pid] = list
						end
						table.insert(list, { X = X, pc = pc, caps = caps })
					end
				end
				pc += ins.size
			else
				pc += 1
			end
		end
	end
	return creators
end

-- Build CFG basic blocks for `code` (returns `blockAt` map: startPc -> { insns, succs }).
local function buildBasicBlocks(q, code)
	local leaders = { [0] = true }
	local pc = 0
	while pc < q.sizecode do
		local ins = code[pc]
		if ins then
			local nxtPc = pc + ins.size
			local succ = successors(q, ins)
			if #succ ~= 1 or succ[1] ~= nxtPc then
				if nxtPc < q.sizecode and code[nxtPc] then
					leaders[nxtPc] = true
				end
				for _, t in succ do
					if code[t] then
						leaders[t] = true
					end
				end
			end
			pc = nxtPc
		else
			pc += 1
		end
	end
	local blockAt = {}
	pc = 0
	while pc < q.sizecode do
		local ins = code[pc]
		if ins then
			local startPc = pc
			local insns = {}
			local lastIns = ins
			while pc < q.sizecode do
				local cur = code[pc]
				if not cur then
					break
				end
				if pc ~= startPc and leaders[pc] then
					break
				end
				table.insert(insns, cur)
				lastIns = cur
				pc += cur.size
			end
			local succs = {}
			for _, t in successors(q, lastIns) do
				if code[t] then
					table.insert(succs, t)
				end
			end
			blockAt[startPc] = { insns = insns, succs = succs }
		else
			pc += 1
		end
	end
	return blockAt
end

-- Min-PC binary heap helpers so forward DAG CFG worklists process blocks in topological PC order
-- (evaluating high-fan-in `elseif` merge blocks ONCE after all branches merge, Astra S33).
local function pcHeapPush(h, v)
	local i = #h + 1
	h[i] = v
	while i > 1 do
		local p = i // 2
		if h[p] <= h[i] then
			break
		end
		h[p], h[i] = h[i], h[p]
		i = p
	end
end

local function pcHeapPop(h)
	local top = h[1]
	local n = #h
	local last = h[n]
	h[n] = nil
	if n > 1 then
		local i = 1
		local half = (n - 1) // 2
		while i <= half do
			local c = i * 2
			if c + 1 < n and h[c + 1] < h[c] then
				c += 1
			end
			if last <= h[c] then
				break
			end
			h[i] = h[c]
			i = c
		end
		h[i] = last
	end
	return top
end

-- Compact 4-level immutable 16-way persistent integer-set trie for keys `k >= -2` (`ek = k + 2`).
-- Gives O(1) membership and O(1) single-element insert (at most 4 tiny <=16-slot nodes cloned).
-- Pair-memoized `ptUnionLvl` (`unionMemo`) caches `(a, b) -> merged, grew` across independent equal
-- tries (Astra S45), `ptAddMemo` memoizes `(t, k) -> t'` (Astra S51), and `ptCanon` canonicalizes
-- trie roots by structural key so independent equal roots share pointer identity (Astra S49).
local function ptSingleton(k)
	local ek = k + 2
	local s3 = bit32.band(ek, 15)
	local s2 = bit32.band(bit32.rshift(ek, 4), 15)
	local s1 = bit32.band(bit32.rshift(ek, 8), 15)
	local s0 = ek // 4096
	return { [s0] = { [s1] = { [s2] = { [s3] = k } } } }
end

local function ptHas(t, k)
	if not t then
		return false
	end
	local ek = k + 2
	local n1 = t[ek // 4096]
	if not n1 then
		return false
	end
	local n2 = n1[bit32.band(bit32.rshift(ek, 8), 15)]
	if not n2 then
		return false
	end
	local n3 = n2[bit32.band(bit32.rshift(ek, 4), 15)]
	return n3 ~= nil and n3[bit32.band(ek, 15)] ~= nil
end

local function ptAdd(t, k)
	if not t then
		return ptSingleton(k), true
	end
	local ek = k + 2
	local s0 = ek // 4096
	local s1 = bit32.band(bit32.rshift(ek, 8), 15)
	local s2 = bit32.band(bit32.rshift(ek, 4), 15)
	local s3 = bit32.band(ek, 15)
	local n1 = t[s0]
	local n2 = n1 and n1[s1]
	local n3 = n2 and n2[s2]
	if n3 and n3[s3] ~= nil then
		return t, false
	end
	local c3 = n3 and table.clone(n3) or {}
	c3[s3] = k
	local c2 = n2 and table.clone(n2) or {}
	c2[s2] = c3
	local c1 = n1 and table.clone(n1) or {}
	c1[s1] = c2
	local c0 = table.clone(t)
	c0[s0] = c1
	return c0, true
end

-- Memoized `(t, k) -> t'` extension + singleton interning so repeated call-prep `MOVE` provenance
-- updates return identical trie pointers and hit `provMatchMemo` in O(1) (Astra S51).
local function ptAddMemo(t, k, addMemo)
	if not addMemo then
		local r = ptAdd(t, k)
		return r
	end
	local rowKey = t or false
	local row = addMemo[rowKey]
	if row then
		local hit = row[k]
		if hit ~= nil then return hit end
	end
	local res = ptAdd(t, k)
	if not row then row = {}; addMemo[rowKey] = row end
	row[k] = res
	return res
end

-- Structural canonicalization of trie nodes (used lazily for `buildPointLineIndex` `dynTries`,
-- Astra S49): hashes node content bottom-up once per node pointer so independently constructed
-- equal tries map to the exact same canonical pointer in O(|new nodes|).
local function ptNodeId(node, lvl, st)
	local id = st.idOf[node]
	if id then return id end
	local parts = {}
	if lvl == 3 then
		for s = 0, 15 do
			local v = node[s]
			if v ~= nil then table.insert(parts, s .. ":" .. v) end
		end
	else
		local keys = {}
		for s in node do table.insert(keys, s) end
		table.sort(keys)
		for _, s in keys do
			table.insert(parts, s .. ":" .. ptNodeId(node[s], lvl + 1, st))
		end
	end
	local key = lvl .. "|" .. table.concat(parts, ",")
	local cid = st.keyToId[key]
	if not cid then
		cid = st.nextId
		st.nextId = cid + 1
		st.keyToId[key] = cid
	end
	st.idOf[node] = cid
	return cid
end

local function ptCanonId(idx, root)
	local st = idx.ptCanon
	if not st then
		st = { idOf = {}, keyToId = {}, nextId = 1 }
		idx.ptCanon = st
	end
	return ptNodeId(root, 0, st)
end

local function ptUnionLvl(a, b, lvl, memo)
	if a == b or b == nil then
		return a, false
	elseif a == nil then
		return b, true
	end
	local mRow
	if memo then
		mRow = memo[a]
		if mRow then
			local hit = mRow[b]
			if hit ~= nil then
				return hit, hit ~= a
			end
		end
	end
	local res
	if lvl == 3 then
		local u = nil
		for s, k in b do
			if a[s] == nil then
				if not u then
					u = table.clone(a)
				end
				u[s] = k
			end
		end
		res = u or a
	else
		local u = nil
		for s, bc in b do
			local mc, grew = ptUnionLvl(a[s], bc, lvl + 1, memo)
			if grew then
				if not u then
					u = table.clone(a)
				end
				u[s] = mc
			end
		end
		res = u or a
	end
	if memo then
		if not mRow then
			mRow = {}
			memo[a] = mRow
		end
		mRow[b] = res
	end
	return res, res ~= a
end

local function ptSingleElem(t)
	local found = nil
	for _, n1 in t do
		for _, n2 in n1 do
			for _, n3 in n2 do
				for _, k in n3 do
					if found ~= nil then return nil end
					found = k
				end
			end
		end
	end
	return found
end

local function ptCollectToSet(node, lvl, dst)
	if lvl == 3 then
		for _, k in node do
			dst[k] = true
		end
		return
	end
	for _, ch in node do
		ptCollectToSet(ch, lvl + 1, dst)
	end
end

-- Radix-pruned minimum creation-PC intersection between a persistent integer-set trie (`ek = k + 2`)
-- and a sorted disjoint list of `{lo, hi, cpc}` line spans: prunes subtrees disjoint from `spans` in
-- O(log S) and memoizes `(node, spans) -> minCpc` (`math.huge` when disjoint) across shared subtrees,
-- preserving both S51 memoization and R1 multi-line per-callee creation-PC ordering!
local function ptMinCpcInSpans(node, lvl, base, spans, subMemo)
	local row
	if subMemo then
		row = subMemo[node]
		if row then
			local hit = row[spans]
			if hit ~= nil then return hit end
		end
	end
	local best = math.huge
	if lvl == 3 then
		for _, k in node do
			local sp = spanAt(spans, k)
			if sp then
				local c = sp.cpc or -1
				if c < best then best = c end
			end
		end
	else
		local stride = lvl == 0 and 4096 or (lvl == 1 and 256 or 16)
		for s, ch in node do
			local b = base + s * stride
			if spansIntersectRange(spans, b - 2, b + stride - 3) then
				local c = ptMinCpcInSpans(ch, lvl + 1, b, spans, subMemo)
				if c < best then best = c end
			end
		end
	end
	if subMemo then
		if not row then row = {}; subMemo[node] = row end
		row[spans] = best
	end
	return best
end

-- Radix-pruned minimum creation-PC intersection against `mergeParamCpcSpans` output `spans`
-- excluding `calleeId` (R5 + S61 + Sonnet v13): subtrees outside `calleeId`'s `pid1` range
-- `[ownLo, ownHi]` delegate directly to `ptMinCpcInSpans(..., subMemo)` in O(1) across callees,
-- while subtrees overlapping `[ownLo, ownHi]` memoize per `(pSpans, node, calleeId)` in `exMemo`.
local function ptMinCpcInParamSpans(node, lvl, base, spans, calleeId, ownLo, ownHi, subMemo, exMemo)
	local row
	if exMemo then
		row = exMemo[node]
		if row then
			local hit = row[calleeId]
			if hit ~= nil then return hit end
		end
	end
	local best = math.huge
	if lvl == 3 then
		for _, k in node do
			local sp = spanAt(spans, k)
			if sp then
				local c = (sp.pid1 == calleeId) and (sp.cpc2 or math.huge) or (sp.cpc or -1)
				if c < best then best = c end
			end
		end
	else
		local stride = lvl == 0 and 4096 or (lvl == 1 and 256 or 16)
		for s, ch in node do
			local b = base + s * stride
			local rLo, rHi = b - 2, b + stride - 3
			if spansIntersectRange(spans, rLo, rHi) then
				local c
				if rHi < ownLo or rLo > ownHi then
					c = ptMinCpcInSpans(ch, lvl + 1, b, spans, subMemo)
				else
					c = ptMinCpcInParamSpans(ch, lvl + 1, b, spans, calleeId, ownLo, ownHi, subMemo, exMemo)
				end
				if c < best then best = c end
			end
		end
	end
	if exMemo then
		if not row then row = {}; exMemo[node] = row end
		row[calleeId] = best
	end
	return best
end

-- Lattice helpers for `computeCallTargets` and `resolveUpvalTarget` (module scope, 0 NEWCLOSURE delta).
-- Monotone finite-height lattice per register (bounded by `#chunk.protos` — no wildcard overflow!):
--   nil < {-1, pid >= 0, -2} < DYN_TRIE(subset of {-2, pids}) < -3
-- where:
--   nil   : uninitialized
--   -1    : explicit non-local-function (GETIMPORT, GETGLOBAL, NAMECALL, GETTABLE*, literals,
--           or CALL of a `-1` builtin like `coroutine.wrap` / `select`)
--   >= 0  : exact single-def immutable local-function proto ID (incomparable with `-1`;
--           `join(-1, pid)` produces the dynamic singleton `ptSingleton(pid)`, Astra S31)
--   -2    : unresolved GETUPVAL (multi-line only; suppressed on sameLine)
--   table : immutable 16-way persistent trie of concrete proto IDs (and optional `-2`) flowing via
--           reassigned local MOVE, CFG join, AND/OR, local-fn CALL return, or mutated upvalue
--           (licenses ONLY callees in the set on sameLine — Opus v7/v8, Astra S19/S31/S33, Sonnet SF1)
--   -3    : parameter (0..numparams-1), live ref-captured reg (Astra S12/S40), or CALL of `-3` param
local function joinCallValGrew(a, b, memo)
	if a == b or b == nil then
		return a, false
	elseif a == nil then
		return b, true
	elseif a == -3 then
		return -3, false
	elseif b == -3 then
		return -3, true
	elseif (a == -1 and b == -2) or (a == -2 and b == -1) then
		return -2, a ~= -2
	end
	if type(a) == "table" then
		if type(b) == "table" then
			return ptUnionLvl(a, b, 0, memo)
		elseif b == -1 then
			return a, false
		else
			return ptAdd(a, b)
		end
	end
	if type(b) == "table" then
		if a == -1 then
			return b, true
		end
		local u = ptAdd(b, a)
		return u, true
	end
	-- Both `a` and `b` are distinct scalars in `{-1, -2, pid >= 0}` (not `-1/-2` pair).
	local u = nil
	if a ~= -1 then
		u = ptSingleton(a)
	end
	if b ~= -1 then
		u = ptAdd(u, b)
	end
	return u or -1, true
end

local function joinCallVal(a, b, memo)
	local v = joinCallValGrew(a, b, memo)
	return v
end

local resolveUpvalTarget

-- Lazily compute per-proto register write / reaching-definition info for `resolveUpvalTarget`.
-- Straight-line protos record direct closure, GETUPVAL, MOVE, and CLOSEUPVALS positions in one
-- O(|code|) pass; CFG-branching protos lazily run a monotone reaching-definitions worklist over
-- persistent `{pids, ups}` tries (Sonnet v8 S2b, Astra B15/S32/S34/S41/S43/S44, Sonnet v10 V10-2).
local function getProtoRegWrites(idx, X)
	local cache = idx.protoRegWrites
	local info = cache[X]
	if info ~= nil then
		return info
	end
	local code = X.origCode or X.code
	local hasJump = false
	local allPcs, cloWrites, closePcs, refCapRegs = {}, {}, nil, nil
	local regSrc = {}
	local pc = 0
	while pc < X.sizecode do
		local ins = code[pc]
		if ins then
			if not hasJump and jumpTarget(ins) ~= nil then
				hasJump = true
			end
			local op = ins.op
			if op == OP.CAPTURE then
				if ins.a == 1 then
					refCapRegs = refCapRegs or {}
					refCapRegs[ins.b] = true
				end
			elseif op == OP.CLOSEUPVALS then
				closePcs = closePcs or {}
				table.insert(closePcs, { pc = pc, a = ins.a })
			elseif op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
				local r = ins.a
				local pid = op == OP.NEWCLOSURE and X.p[ins.d] or (X.k[ins.d] and X.k[ins.d].proto)
				local src = pid and { pid = pid } or nil
				regSrc[r] = src
				local ap = allPcs[r]
				if not ap then
					ap = {}
					allPcs[r] = ap
				end
				table.insert(ap, pc)
				if pid then
					local cw = cloWrites[r]
					if not cw then
						cw = {}
						cloWrites[r] = cw
					end
					table.insert(cw, { pc = pc, pid = pid, isMove = false })
				end
			elseif op == OP.GETUPVAL then
				local r = ins.a
				local src = { up = ins.b }
				regSrc[r] = src
				local ap = allPcs[r]
				if not ap then
					ap = {}
					allPcs[r] = ap
				end
				table.insert(ap, pc)
				local cw = cloWrites[r]
				if not cw then
					cw = {}
					cloWrites[r] = cw
				end
				table.insert(cw, { pc = pc, up = ins.b, isMove = false })
			elseif op == OP.MOVE then
				local r = ins.a
				local src = regSrc[ins.b]
				regSrc[r] = src
				local ap = allPcs[r]
				if not ap then
					ap = {}
					allPcs[r] = ap
				end
				table.insert(ap, pc)
				if src then
					local cw = cloWrites[r]
					if not cw then
						cw = {}
						cloWrites[r] = cw
					end
					table.insert(cw, { pc = pc, pid = src.pid, up = src.up, isMove = true })
				end
			else
				for _, w in writesOf(ins) do
					regSrc[w] = nil
					local ap = allPcs[w]
					if not ap then
						ap = {}
						allPcs[w] = ap
					end
					table.insert(ap, pc)
				end
			end
			pc += ins.size
		else
			pc += 1
		end
	end
	info = {
		hasJump = hasJump,
		allPcs = allPcs,
		cloWrites = cloWrites,
		closePcs = closePcs,
		closeByReg = nil,
		refCapRegs = refCapRegs,
		refCellCache = nil,
		cwSuffixCache = nil,
		rd = nil,
	}
	cache[X] = info
	return info
end

-- Reaching-definition abstract domain for `X` when `X` has branches (Sonnet v8 S2b, Astra B15/S32):
--   nil : uninitialized
--   -1  : non-closure write (kills earlier closure defs!)
--   table { pids = ptTrie?, ups = ptTrie?, nonClo = bool, moved = bool }
local function joinRdValGrew(a, b, memo)
	if a == b or b == nil then
		return a, false
	elseif a == nil then
		return b, true
	end
	if a == -1 then
		if b == -1 then
			return -1, false
		end
		if b.nonClo then
			return b, true
		end
		return { pids = b.pids, ups = b.ups, nonClo = true, moved = b.moved }, true
	elseif b == -1 then
		if a.nonClo then
			return a, false
		end
		return { pids = a.pids, ups = a.ups, nonClo = true, moved = a.moved }, true
	end
	local mp, gp = ptUnionLvl(a.pids, b.pids, 0, memo)
	local mu, gu = ptUnionLvl(a.ups, b.ups, 0, memo)
	local nc = a.nonClo or b.nonClo
	local mv = a.moved or b.moved
	if not gp and not gu and nc == a.nonClo and mv == a.moved then
		return a, false
	end
	return { pids = mp, ups = mu, nonClo = nc, moved = mv }, true
end

local function stepRd(X, cur, ins, memo)
	local op = ins.op
	if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
		local pid = op == OP.NEWCLOSURE and X.p[ins.d] or (X.k[ins.d] and X.k[ins.d].proto)
		if pid then
			cur[ins.a] = { pids = ptSingleton(pid), ups = nil, nonClo = false, moved = false }
		else
			cur[ins.a] = -1
		end
	elseif op == OP.GETUPVAL then
		cur[ins.a] = { pids = nil, ups = ptSingleton(ins.b), nonClo = false, moved = false }
	elseif op == OP.MOVE then
		local bv = cur[ins.b]
		if type(bv) == "table" then
			cur[ins.a] = { pids = bv.pids, ups = bv.ups, nonClo = bv.nonClo, moved = true }
		else
			cur[ins.a] = bv
		end
	elseif op == OP.AND or op == OP.OR then
		local j = joinRdValGrew(cur[ins.b] or -1, cur[ins.c] or -1, memo)
		cur[ins.a] = j
	elseif op == OP.ANDK or op == OP.ORK then
		local bv = cur[ins.b]
		if type(bv) == "table" then
			local j = joinRdValGrew(bv, -1, memo)
			cur[ins.a] = j
		else
			cur[ins.a] = -1
		end
	else
		for _, w in writesOf(ins) do
			cur[w] = -1
		end
	end
end

-- Lazily run reaching-definitions dataflow on branching creator `X`, recording exact reaching
-- definitions ONLY for captured registers at NEWCLOSURE/DUPCLOSURE (`atCreate[pc]`, both VAL
-- and REF) and per-block write/close lists ONLY for registers actually captured by reference,
-- doing zero REF union work when `X` has no REF captures (Astra S32/S34/S41/S44, Sonnet V10-2).
local function getProtoReachingDefs(idx, X, rw)
	if rw.rd ~= nil then
		return rw.rd
	end
	local memo = idx.ptUnionMemo
	local code = X.origCode or X.code
	local blockAt = buildBasicBlocks(X, code)
	local entry = {}
	for r = 0, X.numparams - 1 do
		entry[r] = -1
	end
	local inSet = { [0] = entry }
	local inQueue = { [0] = true }
	local heap = { 0 }
	while #heap > 0 do
		local bPc = pcHeapPop(heap)
		inQueue[bPc] = nil
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(inSet[bPc])
			for _, ins in blk.insns do
				stepRd(X, cur, ins, memo)
			end
			for _, sPc in blk.succs do
				local sin = inSet[sPc]
				if not sin then
					inSet[sPc] = table.clone(cur)
					inQueue[sPc] = true
					pcHeapPush(heap, sPc)
				else
					local changed = false
					for r, cv in cur do
						local nv, grew = joinRdValGrew(sin[r], cv, memo)
						if grew then
							sin[r] = nv
							changed = true
						end
					end
					if changed and not inQueue[sPc] then
						inQueue[sPc] = true
						pcHeapPush(heap, sPc)
					end
				end
			end
		end
	end
	local refRegs = rw.refCapRegs
	local atCreate, pcToBlock, refBlockInfo, rdMaxWritePc = {}, nil, nil, nil
	if refRegs then
		pcToBlock = {}
		refBlockInfo = {}
		rdMaxWritePc = {}
	end
	for bPc, sin in inSet do
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(sin)
			local rbWrites, rbCloses
			for _, ins in blk.insns do
				local op = ins.op
				if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
					if pcToBlock then
						pcToBlock[ins.pc] = bPc
					end
					local x = ins.pc + ins.size
					local snap
					while code[x] and code[x].op == OP.CAPTURE do
						if code[x].a == 0 or code[x].a == 1 then
							local cr = code[x].b
							local cv = cur[cr]
							if cv ~= nil then
								snap = snap or {}
								snap[cr] = cv
							end
						end
						x += 1
					end
					if snap then
						atCreate[ins.pc] = snap
					end
				elseif refRegs and op == OP.CLOSEUPVALS then
					rbCloses = rbCloses or {}
					table.insert(rbCloses, { pc = ins.pc, a = ins.a })
				end
				stepRd(X, cur, ins, memo)
				if refRegs then
					for _, w in writesOf(ins) do
						if refRegs[w] then
							local v = cur[w]
							if type(v) == "table" then
								rbWrites = rbWrites or {}
								local lst = rbWrites[w]
								if not lst then
									lst = {}
									rbWrites[w] = lst
								end
								table.insert(lst, { pc = ins.pc, v = v })
								-- Track max reachable CFG closure/upval write PC per REF reg (Astra S41).
								if not rdMaxWritePc[w] or ins.pc > rdMaxWritePc[w] then
									rdMaxWritePc[w] = ins.pc
								end
							end
						end
					end
				end
			end
			if refBlockInfo and (rbWrites or rbCloses) then
				refBlockInfo[bPc] = { writes = rbWrites, closes = rbCloses }
			end
		end
	end
	local rd = {
		atCreate = atCreate,
		blockAt = refRegs and blockAt or nil,
		pcToBlock = pcToBlock,
		refBlockInfo = refBlockInfo,
		rdMaxWritePc = rdMaxWritePc,
		refValCache = nil,
		refOutCache = nil,
	}
	rw.rd = rd
	return rd
end

local function lastIdxLtPc(arr, limitPc)
	local lo, hi = 1, #arr
	local ans = 0
	while lo <= hi do
		local mid = (lo + hi) // 2
		if arr[mid] < limitPc then
			ans = mid
			lo = mid + 1
		else
			hi = mid - 1
		end
	end
	return ans
end

local function lastEntryLtPc(arr, limitPc)
	local lo, hi = 1, #arr
	local ans = 0
	while lo <= hi do
		local mid = (lo + hi) // 2
		if arr[mid].pc < limitPc then
			ans = mid
			lo = mid + 1
		else
			hi = mid - 1
		end
	end
	return ans
end

local function firstIdxGtPc(arr, afterPc)
	local lo, hi = 1, #arr
	local ans = #arr + 1
	while lo <= hi do
		local mid = (lo + hi) // 2
		if arr[mid] > afterPc then
			ans = mid
			hi = mid - 1
		else
			lo = mid + 1
		end
	end
	return ans
end

local function mergeRdValIntoCallVal(idx, X, v, depth, curOut)
	if type(v) ~= "table" then
		return curOut, false
	end
	local memo = idx.ptUnionMemo
	local out = curOut
	local hitLimit = false
	if v.pids then
		local single = ptSingleElem(v.pids)
		if single ~= nil then
			out = joinCallVal(out, single, memo)
		else
			out = joinCallVal(out, v.pids, memo)
		end
	end
	if v.ups then
		local uFlat = {}
		ptCollectToSet(v.ups, 0, uFlat)
		for u in uFlat do
			local ur, uLim = resolveUpvalTarget(idx, X, u, depth + 1)
			if uLim then
				hitLimit = true
			end
			if ur ~= -2 and ur ~= -1 then
				out = joinCallVal(out, ur, memo)
			end
		end
	end
	return out, hitLimit
end

local function resolveRdVal(idx, X, v, depth, forceDyn)
	if type(v) ~= "table" then
		return -2, false
	end
	local out, hitLimit = mergeRdValIntoCallVal(idx, X, v, depth, nil)
	if out == nil then
		return -2, hitLimit
	end
	if (forceDyn or v.nonClo or v.moved) and type(out) == "number" and out >= 0 then
		out = ptSingleton(out)
	end
	return out, hitLimit
end

-- Lazily index `OP.CLOSEUPVALS` PCs closing `r` (`ins.a <= r`) for O(log C) lookup (Astra S43).
local function nextClosePcForReg(rw, r, afterPc, limitPc)
	local closePcs = rw.closePcs
	if not closePcs then return limitPc end
	local byReg = rw.closeByReg
	if not byReg then byReg = {}; rw.closeByReg = byReg end
	local arr = byReg[r]
	if arr == nil then
		arr = {}
		for _, e in closePcs do if e.a <= r then table.insert(arr, e.pc) end end
		arr = #arr > 0 and arr or false
		byReg[r] = arr
	end
	if not arr then return limitPc end
	local pos = firstIdxGtPc(arr, afterPc)
	return pos <= #arr and arr[pos] or limitPc
end

-- Depth-independent symbolic reverse-pass suffix tries for straight-line `cw` segments between
-- `CLOSEUPVALS` boundaries: separates direct `pid` tries from upvalue-index tries (`ups`), cached
-- unconditionally ONCE per `(X, r)` even when callers hit `depth > 8` (Astra S43/S48, Sonnet V10-2).
local function getCwSuffixForRange(idx, X, rw, r, cw)
	local sc = rw.cwSuffixCache
	if sc and sc[r] ~= nil then return sc[r] end
	local memo, n = idx.ptUnionMemo, #cw
	local closeAt, pSuff, uSuff = table.create(n), table.create(n), table.create(n)
	for i = 1, n do closeAt[i] = nextClosePcForReg(rw, r, cw[i].pc, X.sizecode) end
	for i = n, 1, -1 do
		local sameSeg = i < n and closeAt[i] == closeAt[i + 1]
		local pv, uv = sameSeg and pSuff[i + 1] or nil, sameSeg and uSuff[i + 1] or nil
		local w = cw[i]
		if w.pid then
			pv = joinCallVal(pv, w.pid, memo)
		elseif w.up ~= nil then
			uv = uv and ptAdd(uv, w.up) or ptSingleton(w.up)
		end
		pSuff[i], uSuff[i] = pv, uv
	end
	local res = { pSuff = pSuff, uSuff = uSuff }
	if not sc then sc = {}; rw.cwSuffixCache = sc end
	sc[r] = res
	return res
end

local function evalSymUpTrie(idx, X, upTrie, depth, curOut)
	if not upTrie then return curOut, false end
	local memo, out, hitLimit = idx.ptUnionMemo, curOut, false
	local uFlat = {}
	ptCollectToSet(upTrie, 0, uFlat)
	for u in uFlat do
		local ur, uLim = resolveUpvalTarget(idx, X, u, depth + 1)
		if uLim then hitLimit = true end
		if ur ~= -2 and ur ~= -1 then out = joinCallVal(out, ur, memo) end
	end
	return out, hitLimit
end

-- Depth-independent symbolic backward CFG summary for branching `CAPTURE REF r`: condenses open-cell
-- CFG cycles into Tarjan SCCs so ANY nested `while` loop DAG propagates each SCC EXACTLY ONCE in
-- reverse topological order (`O(V + E)`!), and caches symbolic `(pids, ups)` unions unconditionally
-- ONCE per `(X, r)` regardless of upvalue depth limits (Astra S41/S44/S47/S48, Sonnet V10-2).
local function getBranchRefSummary(idx, X, rd, r)
	local cache = rd.refOutCache
	if cache and cache[r] ~= nil then return cache[r] end
	local memo, blockAt, refBlockInfo = idx.ptUnionMemo, rd.blockAt, rd.refBlockInfo
	local blkLocalP, blkLocalU, blkCloses, blkData = {}, {}, {}, {}
	local nodes = {}
	for bPc, blk in blockAt do
		table.insert(nodes, bPc)
		local rbi = refBlockInfo and refBlockInfo[bPc]
		local rCloses = nil
		if rbi and rbi.closes then
			for _, ce in rbi.closes do
				if ce.a <= r then rCloses = rCloses or {}; table.insert(rCloses, ce.pc) end
			end
		end
		if rCloses then blkCloses[bPc] = true end
		local wList = rbi and rbi.writes and rbi.writes[r]
		if wList then
			local nw = #wList
			local wClose, pSuff, uSuff = table.create(nw), table.create(nw), table.create(nw)
			for i = 1, nw do
				local pos = rCloses and firstIdxGtPc(rCloses, wList[i].pc) or nil
				wClose[i] = (pos and pos <= #rCloses) and rCloses[pos] or X.sizecode
			end
			for i = nw, 1, -1 do
				local sameSeg = i < nw and wClose[i] == wClose[i + 1]
				local pv, uv = sameSeg and pSuff[i + 1] or nil, sameSeg and uSuff[i + 1] or nil
				local wv = wList[i].v
				if type(wv) == "table" then
					if wv.pids then
						local single = ptSingleElem(wv.pids)
						pv = joinCallVal(pv, single ~= nil and single or wv.pids, memo)
					end
					if wv.ups then uv = ptUnionLvl(uv, wv.ups, 0, memo) end
				end
				pSuff[i], uSuff[i] = pv, uv
			end
			blkData[bPc] = { wList = wList, pSuff = pSuff, uSuff = uSuff, rCloses = rCloses }
			if wList[1].pc < (rCloses and rCloses[1] or X.sizecode) then
				blkLocalP[bPc], blkLocalU[bPc] = pSuff[1], uSuff[1]
			end
		elseif rCloses then
			blkData[bPc] = { rCloses = rCloses }
		end
	end
	-- Iterative Tarjan SCC over open-cell CFG edges (`bPc -> sPc` when `not blkCloses[bPc]`):
	-- yields `sccs` directly in reverse topological order (sinks first -> sources last)!
	local disc, low, onStk, stk, sccOf, sccs, timer = {}, {}, {}, {}, {}, {}, 0
	for _, start in nodes do
		if disc[start] then continue end
		local callStk = { { u = start, idx = 0 } }
		while #callStk > 0 do
			local fr = callStk[#callStk]
			local u = fr.u
			if fr.idx == 0 then
				timer += 1
				disc[u], low[u], onStk[u] = timer, timer, true
				table.insert(stk, u)
			end
			local succs = not blkCloses[u] and blockAt[u].succs or nil
			local nxt = fr.idx + 1
			if succs and nxt <= #succs then
				fr.idx = nxt
				local v = succs[nxt]
				if not disc[v] then
					table.insert(callStk, { u = v, idx = 0 })
				elseif onStk[v] and disc[v] < low[u] then
					low[u] = disc[v]
				end
			else
				table.remove(callStk)
				if #callStk > 0 then
					local par = callStk[#callStk].u
					if low[u] < low[par] then low[par] = low[u] end
				end
				if low[u] == disc[u] then
					local sid = #sccs + 1
					local comp = {}
					while true do
						local w = table.remove(stk)
						onStk[w] = nil
						sccOf[w] = sid
						table.insert(comp, w)
						if w == u then break end
					end
					sccs[sid] = comp
				end
			end
		end
	end
	-- Single O(V + E) reverse-topological pass over SCCs!
	local sccInP, sccInU = {}, {}
	for sid = 1, #sccs do
		local comp = sccs[sid]
		local cp, cu = nil, nil
		for _, u in comp do
			if blkLocalP[u] ~= nil then cp = joinCallVal(cp, blkLocalP[u], memo) end
			if blkLocalU[u] ~= nil then cu = ptUnionLvl(cu, blkLocalU[u], 0, memo) end
			if not blkCloses[u] then
				for _, v in blockAt[u].succs do
					local vsid = sccOf[v]
					if vsid and vsid ~= sid then
						if sccInP[vsid] ~= nil then cp = joinCallVal(cp, sccInP[vsid], memo) end
						if sccInU[vsid] ~= nil then cu = ptUnionLvl(cu, sccInU[vsid], 0, memo) end
					end
				end
			end
		end
		sccInP[sid], sccInU[sid] = cp, cu
	end
	local outP, outU = {}, {}
	for _, bPc in nodes do
		local op, ou = nil, nil
		for _, v in blockAt[bPc].succs do
			local vsid = sccOf[v]
			if vsid then
				if sccInP[vsid] ~= nil then op = joinCallVal(op, sccInP[vsid], memo) end
				if sccInU[vsid] ~= nil then ou = ptUnionLvl(ou, sccInU[vsid], 0, memo) end
			end
		end
		outP[bPc], outU[bPc] = op, ou
	end
	local summary = { outP = outP, outU = outU, blkData = blkData }
	if not cache then cache = {}; rd.refOutCache = cache end
	cache[r] = summary
	return summary
end

local function resolveOneCreatorUpval(idx, q, site, u, depth)
	local X, cap = site.X, site.caps[u + 1]
	if not cap then return -2, false end
	if cap.a == 2 then return resolveUpvalTarget(idx, X, cap.b, depth + 1) end
	local r, createPc, xCode = cap.b, site.pc, X.origCode or X.code
	-- Self-capture (`DUPCLOSURE/NEWCLOSURE R; CAPTURE VAL R`, Sonnet v8 S2a).
	if cap.a == 0 and xCode[createPc] and r == xCode[createPc].a then return q.id, false end
	local rw, memo = getProtoRegWrites(idx, X), idx.ptUnionMemo
	if not rw.hasJump then
		local cw, ap = rw.cloWrites[r], rw.allPcs[r]
		if not cw or not ap then return -2, false end
		local hiAll, hiClo = lastIdxLtPc(ap, createPc), lastEntryLtPc(cw, createPc)
		if cap.a == 0 then
			if hiClo == 0 then return -2, false end
			local w = cw[hiClo]
			if hiAll == 0 or w.pc ~= ap[hiAll] then return -2, false end
			if w.pid then return (w.isMove and hiAll > 1) and ptSingleton(w.pid) or w.pid, false end
			if w.up ~= nil then
				local ur, uLim = resolveUpvalTarget(idx, X, w.up, depth + 1)
				return (w.isMove and hiAll > 1 and type(ur) == "number" and ur >= 0) and ptSingleton(ur) or ur, uLim
			end
			return -2, false
		end
		-- Straight-line `CAPTURE REF`: reaching def at `createPc` + O(1) symbolic suffix trie of `(createPc, closePc)`.
		local reachPc = hiAll > 0 and ap[hiAll] or -1
		local closePc = nextClosePcForReg(rw, r, createPc, X.sizecode)
		local cellKey = r .. ":" .. reachPc .. ":" .. closePc
		local rc = rw.refCellCache
		if rc and rc[cellKey] ~= nil then return rc[cellKey], false end
		local out, upTrie, hitLimit = nil, nil, false
		if hiClo > 0 and cw[hiClo].pc == reachPc then
			local w = cw[hiClo]
			if w.pid then
				out = joinCallVal(out, w.pid, memo)
			elseif w.up ~= nil then
				upTrie = ptSingleton(w.up)
			end
		end
		if hiClo < #cw and cw[hiClo + 1].pc < closePc then
			local sf = getCwSuffixForRange(idx, X, rw, r, cw)
			out = joinCallVal(out, sf.pSuff[hiClo + 1], memo)
			if sf.uSuff[hiClo + 1] then upTrie = ptUnionLvl(upTrie, sf.uSuff[hiClo + 1], 0, memo) end
		end
		if upTrie then
			out, hitLimit = evalSymUpTrie(idx, X, upTrie, depth, out)
		end
		out = out == nil and -2 or ((type(out) == "number" and out >= 0) and ptSingleton(out) or out)
		if not hitLimit then
			if not rc then rc = {}; rw.refCellCache = rc end
			rc[cellKey] = out
		end
		return out, hitLimit
	end
	local rd = getProtoReachingDefs(idx, X, rw)
	local state = rd.atCreate[createPc]
	local rv = state and state[r]
	if cap.a == 0 then
		if type(rv) ~= "table" then return -2, false end
		return resolveRdVal(idx, X, rv, depth, false)
	end
	local maxW = rd.rdMaxWritePc and rd.rdMaxWritePc[r]
	if not maxW or maxW <= createPc then
		if type(rv) ~= "table" then return -2, false end
		local rvc = rd.refValCache
		if rvc and rvc[rv] ~= nil then return rvc[rv], false end
		local out, hitLimit = resolveRdVal(idx, X, rv, depth, true)
		if not hitLimit then
			if not rvc then rvc = {}; rd.refValCache = rvc end
			rvc[rv] = out
		end
		return out, hitLimit
	end
	local summary = getBranchRefSummary(idx, X, rd, r)
	local out, upTrie = nil, nil
	if type(rv) == "table" then
		if rv.pids then
			local single = ptSingleElem(rv.pids)
			out = joinCallVal(out, single ~= nil and single or rv.pids, memo)
		end
		if rv.ups then upTrie = rv.ups end
	end
	local startBlk = rd.pcToBlock and rd.pcToBlock[createPc]
	if startBlk ~= nil then
		local bd = summary.blkData[startBlk]
		local posC = bd and bd.rCloses and firstIdxGtPc(bd.rCloses, createPc) or nil
		local closeInStart = (posC and posC <= #bd.rCloses) and bd.rCloses[posC] or X.sizecode
		if bd and bd.wList then
			local firstW = lastEntryLtPc(bd.wList, createPc + 1) + 1
			if firstW <= #bd.wList and bd.wList[firstW].pc < closeInStart then
				out = joinCallVal(out, bd.pSuff[firstW], memo)
				if bd.uSuff[firstW] then upTrie = ptUnionLvl(upTrie, bd.uSuff[firstW], 0, memo) end
			end
		end
		if closeInStart == X.sizecode then
			out = joinCallVal(out, summary.outP[startBlk], memo)
			if summary.outU[startBlk] then upTrie = ptUnionLvl(upTrie, summary.outU[startBlk], 0, memo) end
		end
	end
	local hitLimit = false
	if upTrie then
		out, hitLimit = evalSymUpTrie(idx, X, upTrie, depth, out)
	end
	if out == nil then return -2, hitLimit end
	return (type(out) == "number" and out >= 0) and ptSingleton(out) or out, hitLimit
end

-- Resolve upvalue `u` of proto `q` to an exact proto ID, dynamic proto trie, or `-2` (unresolved).
-- Merges captures across ALL feasible creation sites when O2 copied an enclosing parent into a DAG
-- (Astra B14) and avoids caching depth-limit or active-cycle `-2` at intermediate levels (Sonnet v8 N-d).
-- Cost: straight-line creators use cached O(|code|) write indices + O(log W) binary search +
-- reverse suffix tries; branching creators run one cached persistent-trie RD pass + backward CFG summary.
resolveUpvalTarget = function(idx, q, u, depth)
	if depth > 8 then
		return -2, true
	end
	local cache = idx.upvalTargetCache
	local qRow = cache[q]
	if qRow then
		local hit = qRow[u]
		if hit ~= nil then
			return hit, false
		end
	else
		qRow = {}
		cache[q] = qRow
	end
	local inProg = idx.upvalInProg
	if not inProg then
		inProg = {}
		idx.upvalInProg = inProg
	end
	local pRow = inProg[q]
	if pRow and pRow[u] then
		return -2, true
	end
	if not pRow then
		pRow = {}
		inProg[q] = pRow
	end
	pRow[u] = true
	local upFunc = idx.chunk.upFunc
	local up = upFunc and upFunc(q, u)
	if up then
		pRow[u] = nil
		qRow[u] = up.id
		return up.id, false
	end
	local creators = idx.upvalCreators
	if not creators then
		creators = buildUpvalCreators(idx.chunk)
		idx.upvalCreators = creators
	end
	local cr = creators[q.id]
	if not cr or #cr == 0 then
		pRow[u] = nil
		qRow[u] = -2
		return -2, false
	end
	local memo = idx.ptUnionMemo
	local res, unstable = nil, false
	for _, site in cr do
		local sv, sUnst = resolveOneCreatorUpval(idx, q, site, u, depth)
		if sUnst then
			unstable = true
		end
		res = joinCallVal(res, sv, memo)
	end
	pRow[u] = nil
	res = res == nil and -2 or res
	if not unstable then
		qRow[u] = res
	end
	return res, unstable
end

-- Helper for `getProtoRetSummary`: abstract value per register tracking exact concrete lattice
-- value (`val`), parameter indices (`params`), and lazily-resolved upvalue indices (`ups`, resolved
-- ONLY in `recordReturnSlots` so dead `GETUPVAL` reads of tables/globals like `nested_captures` `G.n`
-- never trigger parent `computeRegWrites`!).
local function joinRetSlotGrew(a, b, memo)
	if a == b or b == nil then
		return a, false
	elseif a == nil then
		return b, true
	end
	local val, vGrew = joinCallValGrew(a.val, b.val, memo)
	local params = a.params
	local pGrew = false
	if b.params then
		if not params then
			params = table.clone(b.params)
			pGrew = true
		else
			for k in b.params do
				if not params[k] then
					if not pGrew then
						params = table.clone(params)
						pGrew = true
					end
					params[k] = true
				end
			end
		end
	end
	local ups = a.ups
	local uGrew = false
	if b.ups then
		if not ups then
			ups = table.clone(b.ups)
			uGrew = true
		else
			for k in b.ups do
				if not ups[k] then
					if not uGrew then
						ups = table.clone(ups)
						uGrew = true
					end
					ups[k] = true
				end
			end
		end
	end
	local andOr = (a.andOr or b.andOr) or nil
	if not vGrew and not pGrew and not uGrew and andOr == a.andOr then
		return a, false
	end
	return { val = val, params = params, ups = ups, andOr = andOr }, true
end

local function stepRetSummary(P, cur, ins, memo)
	local op = ins.op
	if op == OP.DUPCLOSURE then
		local k = P.k[ins.d]
		cur[ins.a] = { val = k and k.proto or -2, params = nil }
	elseif op == OP.NEWCLOSURE then
		cur[ins.a] = { val = P.p[ins.d] or -2, params = nil }
	elseif op == OP.GETUPVAL then
		cur[ins.a] = { val = nil, params = nil, ups = { [ins.b] = true } }
	elseif op == OP.MOVE then
		cur[ins.a] = cur[ins.b]
	elseif op == OP.AND or op == OP.OR then
		local bv, cv = cur[ins.b], cur[ins.c]
		local j = joinRetSlotGrew(bv or { val = -1 }, cv or { val = -1 }, memo)
		if j then
			local jv = (type(j.val) == "number" and j.val >= 0) and ptSingleton(j.val) or j.val
			j = { val = jv, params = j.params, ups = j.ups, andOr = true }
		end
		cur[ins.a] = j
	elseif op == OP.ANDK or op == OP.ORK then
		local bv = cur[ins.b]
		if bv and (bv.params or bv.ups or (bv.val ~= nil and bv.val ~= -1)) then
			local jv = (type(bv.val) == "number" and bv.val >= 0) and ptSingleton(bv.val) or bv.val
			cur[ins.a] = { val = jv, params = bv.params, ups = bv.ups, andOr = true }
		else
			cur[ins.a] = { val = -1, params = nil }
		end
	else
		for _, w in writesOf(ins) do
			cur[w] = { val = -1, params = nil }
		end
	end
end

local function recordReturnSlots(idx, P, cur, ins, slots, retMrBase, memo)
	if ins.b == 1 then
		return
	end
	local nret
	if ins.b > 1 then
		nret = ins.b - 1
	else
		-- Open RETURN (`B == 0`, e.g. `return f0, f1, math.random()` or `return f0, f1, ...`):
		-- preserve ALL known fixed result slots before the tail CALL/GETVARARGS base (Astra S38).
		local tailR = retMrBase and retMrBase[ins.pc]
		if tailR and tailR > ins.a then
			nret = tailR - ins.a + 1
		else
			nret = 1
		end
	end
	for k = 0, nret - 1 do
		local rv = cur[ins.a + k]
		if rv ~= nil then
			if rv.ups then
				local val = rv.val
				for u in rv.ups do
					local uv = resolveUpvalTarget(idx, P, u, 0)
					val = joinCallVal(val, uv, memo)
				end
				if rv.andOr and type(val) == "number" and val >= 0 then
					val = ptSingleton(val)
				end
				rv = { val = val, params = rv.params }
			end
			local idx1 = k + 1
			slots[idx1] = joinRetSlotGrew(slots[idx1], rv, memo)
		end
	end
end

-- 1-hop per-result-slot & per-parameter CFG return summary for a direct local-function CALL
-- `h = pick(...)` (Astra S25/S38, Sonnet v8 N-b): returns `{ slots = { [1..k] = { val, params } } }`
-- cached per proto in `idx.protoRetSummary`.
local function getProtoRetSummary(idx, pid)
	local cache = idx.protoRetSummary
	local s = cache[pid]
	if s ~= nil then
		return s
	end
	local slots = {}
	s = { slots = slots }
	cache[pid] = s
	local P = idx.chunk.protos[pid]
	if not P or P.sizecode == 0 then
		return s
	end
	local memo = idx.ptUnionMemo
	local code = P.origCode or P.code
	local hasJump, retMrBase, lastMrA = false, nil, nil
	local pc = 0
	while pc < P.sizecode do
		local ins = code[pc]
		if ins then
			local op = ins.op
			if not hasJump and jumpTarget(ins) ~= nil then
				hasJump = true
			end
			if op == OP.RETURN and ins.b == 0 and lastMrA then
				retMrBase = retMrBase or {}
				retMrBase[pc] = lastMrA
			end
			if (op == OP.CALL and ins.c == 0) or (op == OP.GETVARARGS and ins.b == 0) then
				lastMrA = ins.a
			elseif op == OP.CALL or op == OP.RETURN or op == OP.SETLIST or jumpTarget(ins) ~= nil then
				lastMrA = nil
			end
			pc += ins.size
		else
			pc += 1
		end
	end
	local entry = {}
	for r = 0, P.numparams - 1 do
		entry[r] = { val = nil, params = { [r] = true } }
	end
	if not hasJump then
		local cur = entry
		pc = 0
		while pc < P.sizecode do
			local ins = code[pc]
			if ins then
				if ins.op == OP.RETURN then
					recordReturnSlots(idx, P, cur, ins, slots, retMrBase, memo)
				else
					stepRetSummary(P, cur, ins, memo)
				end
				pc += ins.size
			else
				pc += 1
			end
		end
		return s
	end
	local blockAt = buildBasicBlocks(P, code)
	local inSet = { [0] = entry }
	local inQueue = { [0] = true }
	local heap = { 0 }
	while #heap > 0 do
		local bPc = pcHeapPop(heap)
		inQueue[bPc] = nil
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(inSet[bPc])
			for _, ins in blk.insns do
				if ins.op ~= OP.RETURN then
					stepRetSummary(P, cur, ins, memo)
				end
			end
			for _, sPc in blk.succs do
				local sin = inSet[sPc]
				if not sin then
					inSet[sPc] = table.clone(cur)
					inQueue[sPc] = true
					pcHeapPush(heap, sPc)
				else
					local changed = false
					for r, cv in cur do
						local nv, grew = joinRetSlotGrew(sin[r], cv, memo)
						if grew then
							sin[r] = nv
							changed = true
						end
					end
					if changed and not inQueue[sPc] then
						inQueue[sPc] = true
						pcHeapPush(heap, sPc)
					end
				end
			end
		end
	end
	for bPc, sin in inSet do
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(sin)
			for _, ins in blk.insns do
				if ins.op == OP.RETURN then
					recordReturnSlots(idx, P, cur, ins, slots, retMrBase, memo)
				else
					stepRetSummary(P, cur, ins, memo)
				end
			end
		end
	end
	return s
end

-- Evaluate a return slot `{ val, params }` against actual call arguments (Astra S25/S54).
local function evalRetSlotSummary(sl, cur, callA, nFixedArgs, hasVarTail, memo)
	if not sl then
		return -1
	end
	local rv = sl.val
	if sl.params then
		for pIdx in sl.params do
			if pIdx < nFixedArgs then
				local av = cur[callA + 1 + pIdx]
				if av ~= nil and av ~= -1 then
					rv = joinCallVal(rv, av, memo)
				end
			elseif hasVarTail and pIdx == nFixedArgs then
				local av = cur[callA + 1 + nFixedArgs]
				if av ~= nil and av ~= -1 then
					rv = joinCallVal(rv, av, memo)
				end
			end
		end
	end
	return rv == nil and -1 or rv
end

-- Per-trie-node memoized merged return summary for immutable dynamic callee tries (Sonnet v9 SF1 R7,
-- Astra S45): pair-memoized `ptUnionLvl` keeps independent equal return tries O(1) on repeat joins.
local function getDynNodeRetSlot(idx, node, lvl, slotIdx, nodeCache)
	local row = nodeCache[node]
	if row then
		local hit = row[slotIdx]
		if hit ~= nil then
			return hit ~= false and hit or nil
		end
	else
		row = {}
		nodeCache[node] = row
	end
	local memo = idx.ptUnionMemo
	local val, params = nil, nil
	if lvl == 3 then
		for _, pid in node do
			if pid == -2 then
				val = joinCallVal(val, -2, memo)
			else
				local psl = getProtoRetSummary(idx, pid).slots[slotIdx]
				if psl then
					if psl.val ~= nil then
						val = joinCallVal(val, psl.val, memo)
					end
					if psl.params then
						params = params or {}
						for pIdx in psl.params do
							params[pIdx] = true
						end
					end
				end
			end
		end
	else
		for _, ch in node do
			local csl = getDynNodeRetSlot(idx, ch, lvl + 1, slotIdx, nodeCache)
			if csl then
				if csl.val ~= nil then
					val = joinCallVal(val, csl.val, memo)
				end
				if csl.params then
					params = params or {}
					for pIdx in csl.params do
						params[pIdx] = true
					end
				end
			end
		end
	end
	if val == nil and not params then
		row[slotIdx] = false
		return nil
	end
	local sl = { val = val, params = params }
	row[slotIdx] = sl
	return sl
end

local function getDynSetRetSlot(idx, fnv, slotIdx)
	local cache = idx.dynRetCache
	if not cache then
		cache = {}
		idx.dynRetCache = cache
	end
	return getDynNodeRetSlot(idx, fnv, 0, slotIdx, cache)
end

-- Reaching-alias source tag per register (`srcKind[r]`):
--   "decl"      : direct NEWCLOSURE/DUPCLOSURE definition slot (`local function note()`)
--   "upval"     : loaded by GETUPVAL (`note`)
--   "from_decl" : 1st MOVE out of a "decl" slot (direct call prep `MOVE R_call, R_decl`)
--   "alias"     : 2nd-hop indirect local alias (`GETUPVAL R_h; MOVE R_call, R_h` or
--                 `MOVE R_h, R_decl; MOVE R_call, R_h`) — survives intervening arg prep (Astra B21)
--                 and distinguishes collapsed aliases from direct dead-reg reuse (Sonnet V10-1).
local function joinSrcKind(a, b)
	if a == b then
		return a
	elseif a == nil then
		return b
	elseif b == nil then
		return a
	elseif a == "alias" or b == "alias" then
		return "alias"
	end
	return "other"
end

-- Reaching-definitions analysis over producer `pr` finding which upvalue indices can flow into any
-- `OP.RETURN` register with overwrite kills (Astra S53) and CFG joins (`GETUPVAL`, `MOVE`, right
-- operand of `AND`/`OR`). Single-pass O(|code|) on straight-line protos; persistent-trie min-PC
-- worklist on branching protos.
local function stepRetUp(cur, i, memo)
	local op = i.op
	if op == OP.GETUPVAL then
		cur[i.a] = ptSingleton(i.b)
	elseif op == OP.MOVE or op == OP.AND or op == OP.OR then
		cur[i.a] = cur[op == OP.MOVE and i.b or i.c]
	else
		for _, w in writesOf(i) do cur[w] = nil end
	end
end

local function recRetUp(cur, i, retTrie, memo)
	if i.op == OP.RETURN and i.b ~= 1 then
		local hiR = i.b == 0 and 255 or (i.a + i.b - 2)
		for r, s in cur do
			if r >= i.a and r <= hiR then retTrie = ptUnionLvl(retTrie, s, 0, memo) end
		end
	end
	return retTrie
end

local function protoRetUpvals(idx, pid, pr)
	local cache = idx.protoRetUps
	if not cache then cache = {}; idx.protoRetUps = cache end
	local hit = cache[pid]
	if hit ~= nil then return hit end
	if pr.nups == 0 then cache[pid] = false; return false end
	local code, memo = pr.origCode or pr.code, idx.ptUnionMemo
	local hasJump, hasGetUp = false, false
	local pc = 0
	while pc < pr.sizecode do
		local i = code[pc]
		if i then
			if i.op == OP.GETUPVAL then hasGetUp = true end
			if not hasJump and jumpTarget(i) ~= nil then hasJump = true end
			pc += i.size
		else
			pc += 1
		end
	end
	if not hasGetUp then cache[pid] = false; return false end
	local retTrie = nil
	if not hasJump then
		local cur = {}
		pc = 0
		while pc < pr.sizecode do
			local i = code[pc]
			if i then
				if i.op == OP.RETURN then retTrie = recRetUp(cur, i, retTrie, memo) else stepRetUp(cur, i, memo) end
				pc += i.size
			else
				pc += 1
			end
		end
	else
		local blockAt = buildBasicBlocks(pr, code)
		local inSet, inQ, heap = { [0] = {} }, { [0] = true }, { 0 }
		while #heap > 0 do
			local bPc = pcHeapPop(heap)
			inQ[bPc] = nil
			local blk = blockAt[bPc]
			if blk then
				local cur = table.clone(inSet[bPc])
				for _, i in blk.insns do
					if i.op ~= OP.RETURN then stepRetUp(cur, i, memo) end
				end
				for _, sPc in blk.succs do
					local sin = inSet[sPc]
					if not sin then
						inSet[sPc] = table.clone(cur)
						inQ[sPc] = true
						pcHeapPush(heap, sPc)
					else
						local changed = false
						for r, s in cur do
							local nu, grew = ptUnionLvl(sin[r], s, 0, memo)
							if grew then sin[r] = nu; changed = true end
						end
						if changed and not inQ[sPc] then inQ[sPc] = true; pcHeapPush(heap, sPc) end
					end
				end
			end
		end
		for bPc, sin in inSet do
			local blk = blockAt[bPc]
			if blk then
				local cur = table.clone(sin)
				for _, i in blk.insns do
					if i.op == OP.RETURN then retTrie = recRetUp(cur, i, retTrie, memo) else stepRetUp(cur, i, memo) end
				end
			end
		end
	end
	local ret = false
	if retTrie then
		ret = {}
		ptCollectToSet(retTrie, 0, ret)
	end
	cache[pid] = ret
	return ret
end

-- Fast O(|pr.code|) pre-filter (Opus dn #41 fix + B27 param-only producer support):
-- returns `"clo"` if `pr` may return a closure/upval/call-result, `"param"` if `pr` may return a
-- parameter directly (without any arithmetic/table overwrite — skips numeric helpers like `dn`), or
-- `false` otherwise! Zero-table single pass for straight-line protos without jumps (`dn O1g2`!).
local function protoMayRetClosureOrParam(idx, pid, pr)
	local cache = idx.protoMayRetClo
	if not cache then cache = {}; idx.protoMayRetClo = cache end
	local hit = cache[pid]
	if hit ~= nil then return hit end
	local code = pr.origCode or pr.code
	local hasCloSrc, hasJump = false, false
	local pc = 0
	while pc < pr.sizecode do
		local i = code[pc]
		if i then
			local op = i.op
			if op == OP.NEWCLOSURE or op == OP.DUPCLOSURE or op == OP.GETUPVAL or op == OP.CALL then
				hasCloSrc = true
			end
			if not hasJump and jumpTarget(i) ~= nil then hasJump = true end
			pc += i.size
		else
			pc += 1
		end
	end
	if not hasCloSrc and pr.numparams == 0 then
		cache[pid] = false
		return false
	end
	if not hasJump then
		local srcC, srcP = nil, nil
		if pr.numparams > 0 then
			srcP = {}
			for r = 0, pr.numparams - 1 do srcP[r] = true end
		end
		local res = false
		pc = 0
		while pc < pr.sizecode do
			local i = code[pc]
			if i then
				local op = i.op
				if op == OP.RETURN and i.b ~= 1 then
					local hiR = i.b == 0 and 255 or (i.a + i.b - 2)
					if srcC then
						for r in srcC do if r >= i.a and r <= hiR then res = "clo"; break end end
						if res == "clo" then break end
					end
					if srcP then
						for r in srcP do if r >= i.a and r <= hiR then res = "param"; break end end
					end
				elseif op == OP.NEWCLOSURE or op == OP.DUPCLOSURE or op == OP.GETUPVAL then
					srcC = srcC or {}; srcC[i.a] = true
					if srcP then srcP[i.a] = nil end
				elseif op == OP.CALL then
					-- A CALL inside `pr` (`step2(value + 1) * 1` in `dn`) can only return a closure if
					-- the callee is NOT an obvious numeric tail — keep `srcC` on CALL writes (overwritten
					-- immediately by `MULK` in `dn`!).
					local c = i.c
					if c ~= 1 then
						srcC = srcC or {}
						local hiW = c == 0 and i.a or (i.a + c - 2)
						for w = i.a, hiW do
							srcC[w] = true
							if srcP then srcP[w] = nil end
						end
					end
				elseif op == OP.MOVE or op == OP.ANDK or op == OP.ORK then
					if srcC then srcC[i.a] = srcC[i.b] end
					if srcP then srcP[i.a] = srcP[i.b] end
				elseif op == OP.AND or op == OP.OR then
					if srcC then srcC[i.a] = (srcC[i.b] or srcC[i.c]) or nil end
					if srcP then srcP[i.a] = (srcP[i.b] or srcP[i.c]) or nil end
				elseif srcC or srcP then
					-- Fast single-reg overwrite kill without calling `writesOf(i)` on common arithmetic/load ops!
					if op ~= OP.SETTABLE and op ~= OP.SETTABLEKS and op ~= OP.SETTABLEN
						and op ~= OP.SETGLOBAL and op ~= OP.SETUPVAL and op ~= OP.SETLIST
						and op ~= OP.CAPTURE and op ~= OP.CLOSEUPVALS and op ~= OP.NOP
						and op ~= OP.PREPVARARGS and op ~= OP.FASTCALL and op ~= OP.FASTCALL1
						and op ~= OP.FASTCALL2 and op ~= OP.FASTCALL2K and op ~= OP.FASTCALL3 then
						local a = i.a
						if srcC then srcC[a] = nil end
						if srcP then srcP[a] = nil end
						if op == OP.NAMECALL or op == OP.GETVARARGS or op == OP.LOADNIL then
							for _, w in writesOf(i) do
								if srcC then srcC[w] = nil end
								if srcP then srcP[w] = nil end
							end
						end
					end
				end
				pc += i.size
			else
				pc += 1
			end
		end
		cache[pid] = res
		return res
	end
	local srcC, srcP = {}, {}
	for r = 0, pr.numparams - 1 do srcP[r] = true end
	local changed = true
	while changed do
		changed = false
		pc = 0
		while pc < pr.sizecode do
			local i = code[pc]
			if i then
				local op = i.op
				if (op == OP.NEWCLOSURE or op == OP.DUPCLOSURE or op == OP.GETUPVAL) and not srcC[i.a] then
					srcC[i.a] = true; changed = true
				elseif op == OP.CALL then
					for _, w in writesOf(i) do
						if not srcC[w] then srcC[w] = true; changed = true end
					end
				elseif op == OP.MOVE or op == OP.ANDK or op == OP.ORK then
					if srcC[i.b] and not srcC[i.a] then srcC[i.a] = true; changed = true end
					if srcP[i.b] and not srcP[i.a] then srcP[i.a] = true; changed = true end
				elseif op == OP.AND or op == OP.OR then
					if (srcC[i.b] or srcC[i.c]) and not srcC[i.a] then srcC[i.a] = true; changed = true end
					if (srcP[i.b] or srcP[i.c]) and not srcP[i.a] then srcP[i.a] = true; changed = true end
				end
				pc += i.size
			else
				pc += 1
			end
		end
	end
	local res = false
	pc = 0
	while pc < pr.sizecode do
		local i = code[pc]
		if i then
			if i.op == OP.RETURN and i.b ~= 1 then
				local hiR = i.b == 0 and 255 or (i.a + i.b - 2)
				for r in srcC do if r >= i.a and r <= hiR then res = "clo"; break end end
				if res == "clo" then break end
				for r in srcP do if r >= i.a and r <= hiR then res = "param"; break end end
			end
			pc += i.size
		else
			pc += 1
		end
	end
	cache[pid] = res
	return res
end

-- Caller-side exact opcode-ordinal index for `bigBodyRunLen` (N1/SF1/S64/S70):
-- built ONCE per `code` table (`bigIdxCache`, weak-keyed), assigning dense ordinals `1..M` to real
-- instructions, recording `barOrds` (barriers: jumpTarget / CAPTURE / NEWCLOSURE / DUPCLOSURE),
-- `presentOps` (the <= ~25 distinct opcodes appearing in `code`), and per-opcode sorted ordinal
-- lists `opOrds[op]`. For ANY `(ppc, sp.bodyOps)`, the exact backward compatible run length is
-- `ord - max(lastLe(barOrds, ord), max_{op not in bodyOps} lastLe(opOrds[op], ord))` in
-- `O(#presentOps * log M)` — mathematically 100% identical to exact SF1 `bigBodyRunLen` AND immune
-- to distinct `bodyOps` footprints (Astra S70)!
local bigIdxCache = setmetatable({}, { __mode = "k" })

local function lastLe(list, x)
	local hi = list and #list or 0
	if hi == 0 or list[1] > x then return 0 end
	local lo = 1
	while lo < hi do
		local mid = (lo + hi + 1) // 2
		if list[mid] <= x then lo = mid else hi = mid - 1 end
	end
	return list[lo]
end

local function getBigIdx(code, sizecode)
	local ix = bigIdxCache[code]
	if ix then return ix end
	local pcToOrd, barOrds, opOrds, presentOps = {}, {}, {}, {}
	local ord = 0
	if sizecode then
		local pc = 0
		while pc < sizecode do
			local j = code[pc]
			if j then
				ord += 1
				pcToOrd[pc] = ord
				local jop = j.op
				if jumpTarget(j) ~= nil or jop == OP.CAPTURE or jop == OP.NEWCLOSURE or jop == OP.DUPCLOSURE then
					barOrds[#barOrds + 1] = ord
				end
				local lst = opOrds[jop]
				if not lst then
					lst = {}
					opOrds[jop] = lst
					presentOps[#presentOps + 1] = jop
				end
				lst[#lst + 1] = ord
				pc += j.size or 1
			else
				pc += 1
			end
		end
	else
		local pcs = {}
		for pc in code do
			if type(pc) == "number" and pc >= 0 then
				pcs[#pcs + 1] = pc
			end
		end
		table.sort(pcs)
		for _, pc in pcs do
			local j = code[pc]
			if j then
				ord += 1
				pcToOrd[pc] = ord
				local jop = j.op
				if jumpTarget(j) ~= nil or jop == OP.CAPTURE or jop == OP.NEWCLOSURE or jop == OP.DUPCLOSURE then
					barOrds[#barOrds + 1] = ord
				end
				local lst = opOrds[jop]
				if not lst then
					lst = {}
					opOrds[jop] = lst
					presentOps[#presentOps + 1] = jop
				end
				lst[#lst + 1] = ord
			end
		end
	end
	ix = { pcToOrd = pcToOrd, barOrds = barOrds, opOrds = opOrds, presentOps = presentOps }
	bigIdxCache[code] = ix
	return ix
end

local function bigBodyRunLen(code, ppc, sp, bigRunMemo, sizecode)
	local ix = getBigIdx(code, sizecode)
	local ord = ix.pcToOrd[ppc]
	if not ord then return 0 end
	local bodyOps = sp.bodyOps
	local bad = lastLe(ix.barOrds, ord)
	local opOrds = ix.opOrds
	for _, op in ix.presentOps do
		if not bodyOps[op] then
			local b = lastLe(opOrds[op], ord)
			if b > bad then bad = b end
		end
	end
	return ord - bad
end

-- Shared non-body opcode filter for `isElevatedRetWrite` and `poRetMove` (avoids duplicating the
-- blacklist across both helpers, Astra NIT; allows observable `GETTABLE*`/`GETIMPORT` reads ONLY when
-- explicitly corroborated by elevated frame + producer bodyOps + span line in B33).
local function isNonBodyOp(op, allowRead)
	if op == OP.FASTCALL or op == OP.FASTCALL1 or op == OP.FASTCALL2 or op == OP.FASTCALL2K
		or op == OP.FASTCALL3 or op == OP.CAPTURE or op == OP.RETURN or op == OP.CLOSEUPVALS
		or op == OP.LOADN or op == OP.LOADK or op == OP.LOADB or op == OP.LOADNIL
		or op == OP.MOVE or op == OP.GETUPVAL or op == OP.GETGLOBAL
		or op == OP.DUPCLOSURE or op == OP.NEWCLOSURE then
		return true
	end
	if not allowRead and (op == OP.GETIMPORT or op == OP.GETTABLE or op == OP.GETTABLEKS or op == OP.GETTABLEN) then
		return true
	end
	return false
end

-- Check whether `prev` is a genuine inlined producer body op preceding `MOVE/GETUPVAL dest`:
-- - `CALL` and observable `GETTABLE*`/`GETIMPORT` reads MUST operate in an elevated frame (`prev.a > dest`, R2/B33).
-- - `SETTABLEKS`/`SETTABLE`/`SETTABLEN`/`SETGLOBAL` allow elevated values (`prev.a > dest`), stores of
--   the substituted caller argument (`prev.a == retSrc`, B35), OR stores of outer non-closure locals
--   (`srcKind[prev.a] ~= "decl"`), while rejecting freshly declared closure stores (`t.p = p`, `S_store_t_p`).
-- - Other non-load/non-jump producer body ops (`ADDK`, `CONCAT`, arithmetic/unary, `SETUPVAL`, etc.
--   mutating an outer local `< dest`, Sonnet v13) are allowed whenever `prev` does not write `dest`.
local function isPrevElevated(prev, pop, dest, retSrc, srcKind)
	if pop == OP.CALL or pop == OP.GETIMPORT or pop == OP.GETTABLE
		or pop == OP.GETTABLEKS or pop == OP.GETTABLEN then
		return prev.a > dest
	elseif pop == OP.SETTABLEKS or pop == OP.SETTABLE or pop == OP.SETTABLEN then
		if prev.b == dest or (pop == OP.SETTABLE and prev.c == dest) then
			return false
		end
		if pop == OP.SETTABLE and prev.b == dest - 1 then
			return false
		end
		if prev.a > dest then
			return true
		end
		if prev.a ~= dest then
			if retSrc ~= nil and prev.a == retSrc then return true end
			return true
		end
		return false
	elseif pop == OP.SETGLOBAL then
		if prev.a > dest then return true end
		if prev.a ~= dest then
			if retSrc ~= nil and prev.a == retSrc then return true end
			return true
		end
		return false
	elseif pop == OP.SETUPVAL then
		return prev.a ~= dest
	end
	for _, w in writesOf(prev) do
		if w == dest then return false end
	end
	return true
end

local function isStoreBodyOp(op)
	return op == OP.SETTABLEKS or op == OP.SETTABLE or op == OP.SETTABLEN
		or op == OP.SETGLOBAL or op == OP.SETUPVAL
end

-- Pure return-slot load opcodes that Luau emits after a producer's final body effect to populate
-- extra return values (`return y, 1`, `return y, nil`, `return y, G`, `return y, "s"`, `return y, y`,
-- Opus C31 F2). Walking backward past all such instructions writing within the `RETURN` slot range
-- recovers the true final body effect (`bodyEnd`).
local function isPureRetLoadOp(op)
	return op == OP.LOADN or op == OP.LOADNIL or op == OP.LOADK or op == OP.LOADB
		or op == OP.GETIMPORT or op == OP.GETGLOBAL or op == OP.MOVE or op == OP.GETUPVAL
end

-- Check whether `op` is a pure literal constant load (used for `regSingleConst` & `capConstAt`).
local function isLiteralConstLoadOp(op)
	return op == OP.LOADN or op == OP.LOADB or op == OP.LOADNIL or op == OP.LOADK
end

-- True when `j` is a non-trivial extra-return core op preserved by Luau when inlining a multi-return
-- producer into a 1-result context (Opus C32 G2): skips pure loads/moves/upval reads/FASTCALL hints.
local function isExtraCoreOp(j)
	local op = j.op
	if op == OP.GETUPVAL or op == OP.MOVE or op == OP.LOADN or op == OP.LOADK or op == OP.LOADNIL
		or op == OP.GETIMPORT or op == OP.GETGLOBAL
		or op == OP.FASTCALL or op == OP.FASTCALL1 or op == OP.FASTCALL2
		or op == OP.FASTCALL2K or op == OP.FASTCALL3 or op == OP.NOP then
		return false
	end
	if op == OP.LOADB and (j.c or 0) == 0 then
		return false
	end
	return true
end

local function loadConstTag(j, ks)
	local op = j.op
	if op == OP.LOADN then
		return "kn:" .. j.d
	elseif op == OP.LOADB then
		if (j.c or 0) == 0 then
			return "kb:" .. j.b
		end
	elseif op == OP.LOADNIL then
		return "kz"
	elseif op == OP.LOADK then
		local k = ks and ks[j.d]
		if k and (k.type == "string" or k.type == "number" or k.type == "boolean") then
			return "k" .. string.sub(k.type, 1, 1) .. ":" .. tostring(k.value)
		end
	elseif op == OP.GETGLOBAL then
		local k = ks and ks[j.aux]
		if k and k.value ~= nil then
			return "g:" .. tostring(k.value)
		end
	elseif op == OP.GETIMPORT then
		local k = ks and ks[j.d]
		if k and k.type == "import" and k.id then
			local id = k.id
			local cnt = bit32.rshift(id, 30)
			if cnt >= 1 and cnt <= 3 then
				local k1 = ks[bit32.band(bit32.rshift(id, 20), 1023)]
				local p1 = k1 and k1.value
				if p1 == nil then return nil end
				if cnt == 1 then
					return "g:" .. tostring(p1)
				end
				local k2 = ks[bit32.band(bit32.rshift(id, 10), 1023)]
				local p2 = k2 and k2.value
				if p2 == nil then return nil end
				if cnt == 2 then
					return "g:" .. tostring(p1) .. "." .. tostring(p2)
				end
				local k3 = ks[bit32.band(id, 1023)]
				local p3 = k3 and k3.value
				if p3 == nil then return nil end
				return "g:" .. tostring(p1) .. "." .. tostring(p2) .. "." .. tostring(p3)
			end
		end
	end
	return nil
end

-- S66 (Opus C28): exact O(log N) replacement for the B38b / B32 forward register scans. Per code table (weak cache), sorted
-- pc lists: `w[r]` = writes r or CALL at r, `rw[r]` = reads or writes r, `bar` = RETURN or branch.
local scanIdxCache = setmetatable({}, { __mode = "k" })
local function scanIdxPush(t, r, pc)
	local l = t[r]
	if not l then
		l = {}
		t[r] = l
	end
	if l[#l] ~= pc then l[#l + 1] = pc end
end
local function getScanIdx(code, sizecode)
	local sx = scanIdxCache[code]
	if sx then return sx end
	local bar, w, rw = {}, {}, {}
	local pc = 0
	while pc < sizecode do
		local j = code[pc]
		if j then
			if j.op == OP.RETURN or jumpTarget(j) ~= nil then bar[#bar + 1] = pc end
			local rs, ws = readsWrites(j)
			for _, r in rs do scanIdxPush(rw, r, pc) end
			for _, r in ws do
				scanIdxPush(w, r, pc)
				scanIdxPush(rw, r, pc)
			end
			if j.op == OP.CALL then scanIdxPush(w, j.a, pc) end
			pc += j.size
		else
			pc += 1
		end
	end
	sx = { bar = bar, w = w, rw = rw }
	scanIdxCache[code] = sx
	return sx
end
local function firstGe(list, x)
	if not list then return nil end
	local hi = #list
	if hi == 0 or list[hi] < x then return nil end
	local lo = 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if list[mid] < x then lo = mid + 1 else hi = mid end
	end
	return list[lo]
end

local function addWitnessMinCpc(tbl, key, pr)
	local cur = tbl[key]
	if not cur or (pr.cpc or -1) < (cur.cpc or -1) then
		tbl[key] = pr
	end
end

-- Helper table for compact Option (b1) v15i verifiers (stays well below printer's 200-local cap).
local V15I = {}

-- Classify the source of register `r` right before `pcEnd` inside producer `pr` (`pcode`), mapping
-- producer upvalues through `capMap` and distinguishing returned param (`"p0"`) from non-returned
-- params (`"p1"`). When `minJumpSrc` is provided (from `buildBigWin`), safely steps across closed
-- forward expression diamonds (compare-`LOADB`, `and`/`or`) that never write `r` (so `tbl` in
-- `t.c = m < r` resolves to `"r:1"` instead of `"*"`), while still returning `"*"` for any def
-- inside a branch arm!
function V15I.prodRegSrc(pcode, prK, pcEnd, r, numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
	if r < numparams then
		return (retParamIdx ~= nil and r == retParamIdx) and "p0" or "p1"
	end
	if not minJumpSrc then
		if jumpTgts and jumpTgts[pcEnd] then
			return "*"
		end
		local cur, steps = pcEnd - 1, 0
		while cur >= 0 and steps < 10 do
			local j = pcode[cur]
			if j then
				if jumpTarget(j) ~= nil then return "*" end
				steps += 1
				local op = j.op
				if op == OP.GETUPVAL and j.a == r then
					return (capMap and capMap[j.b]) or "*"
				elseif op == OP.MOVE and j.a == r then
					r = j.b
					if r < numparams then
						return (retParamIdx ~= nil and r == retParamIdx) and "p0" or "p1"
					end
				elseif j.a == r then
					local ct = loadConstTag(j, prK)
					if ct then return ct end
					return "*"
				else
					for _, w in writesOf(j) do
						if w == r then return "*" end
					end
				end
				if jumpTgts and jumpTgts[cur] then return "*" end
			end
			cur -= 1
		end
		return "*"
	end
	local needBefore = minJumpSrc[pcEnd] or pcEnd
	if needBefore < 0 then return "*" end
	local cur, steps = pcEnd - 1, 0
	while cur >= 0 and steps < 16 do
		local j = pcode[cur]
		if j then
			local jt = jumpTarget(j)
			if jt ~= nil and (jt <= cur or jt > pcEnd) then return "*" end
			steps += 1
			local op = j.op
			local writesR = (j.a == r)
			if not writesR then
				for _, w in writesOf(j) do
					if w == r then writesR = true; break end
				end
			end
			if writesR then
				if cur >= needBefore then return "*" end
				if op == OP.GETUPVAL and j.a == r then
					return (capMap and capMap[j.b]) or "*"
				elseif op == OP.MOVE and j.a == r then
					r = j.b
					if r < numparams then
						return (retParamIdx ~= nil and r == retParamIdx) and "p0" or "p1"
					end
				elseif j.a == r then
					local ct = loadConstTag(j, prK)
					if ct then return ct end
					return "*"
				else
					return "*"
				end
			end
			local mjs = minJumpSrc[cur]
			if mjs ~= nil then
				if mjs < 0 then return "*" end
				if mjs < needBefore then needBefore = mjs end
			end
		end
		cur -= 1
	end
	return "*"
end

-- Classify the caller-side source of register `r` right before `ppc` (`prev` in caller `code`):
-- registers strictly `< dest` are caller locals (`"r:" .. r`), never walking into earlier decls;
-- registers `> dest` walk back through `OP.MOVE` chains and literal/upval/global loads.
function V15I.callerRegSrc(code, qK, ppc, r, dest)
	if r < dest then
		return "r:" .. r, nil, false
	end
	local origR, curR = r, r
	local cur, steps = ppc - 1, 0
	while cur >= 0 and steps < 10 do
		local j = code[cur]
		if j then
			if jumpTarget(j) ~= nil then break end
			steps += 1
			local op = j.op
			if op == OP.GETUPVAL and j.a == curR then
				return "u:" .. j.b, "r:" .. origR, curR > dest
			elseif op == OP.MOVE and j.a == curR and curR > dest then
				curR = j.b
				if curR < dest then
					return "r:" .. curR, "r:" .. origR, true
				end
			elseif j.a == curR then
				local ct = loadConstTag(j, qK)
				if ct then return ct, "r:" .. origR, curR > dest end
				for _, w in writesOf(j) do
					if w == curR then
						return "r:" .. curR, (curR ~= origR) and ("r:" .. origR) or nil, curR > dest
					end
				end
			else
				for _, w in writesOf(j) do
					if w == curR then
						return "r:" .. curR, (curR ~= origR) and ("r:" .. origR) or nil, curR > dest
					end
				end
			end
		end
		cur -= 1
	end
	return "r:" .. curR, (curR ~= origR) and ("r:" .. origR) or nil, curR > dest
end

-- True when caller operand register `r` before `cur` is a genuine computed temp (`> dest`), NOT a
-- caller local (`<= dest`), upvalue (`GETUPVAL`), or bare constant load (`LOADN`/`LOADK`/`LOADKX`/
-- `LOADNIL`/`GETIMPORT`/non-compare `LOADB`). Closes Opus C39 F8 (wildcard computed-operand binding).
function V15I.callerIsComputedTemp(code, qK, cur, r, dest)
	if r <= dest then return false end
	local p, steps = cur - 1, 0
	while p >= 0 and steps < 8 do
		local j = code[p]
		if j then
			if jumpTarget(j) ~= nil then return true end
			steps += 1
			if j.a == r then
				local op = j.op
				if op == OP.GETUPVAL or op == OP.LOADNIL or op == OP.LOADN or op == OP.LOADK
					or op == OP.LOADKX or op == OP.GETIMPORT then
					return false
				elseif op == OP.LOADB then
					local p2 = p - 1
					while p2 >= 0 and not code[p2] do p2 -= 1 end
					local lb1 = p2 >= 0 and code[p2] or nil
					if not (lb1 and lb1.op == OP.LOADB and lb1.a == r and (lb1.c or 0) == 1) then
						return false
					end
				end
				return true
			else
				for _, w in writesOf(j) do
					if w == r then return true end
				end
			end
		end
		p -= 1
	end
	return true
end

function V15I.storeOperandMatches(want, altRegs, reg, retSrc, dest, code, qK, ppc, regSingleConst)
	if want == nil or want == "*" then
		return true
	end
	if want == "p0" then
		return retSrc ~= nil and reg == retSrc
	end
	local c1, c2, gtDest = V15I.callerRegSrc(code, qK, ppc, reg, dest)
	if want == "p1" then
		if reg > dest then
			return gtDest
		end
		if reg == dest then
			return false
		end
		if regSingleConst and regSingleConst[reg] ~= nil then
			return false
		end
		return string.sub(c1, 1, 2) == "r:"
	end
	local pfx = string.sub(want, 1, 2)
	if pfx == "u:" then
		return reg > dest and gtDest and c1 == want
	elseif pfx == "r:" then
		return c1 == want or c2 == want
	else
		if c1 == want and reg > dest and gtDest then
			return true
		end
		if altRegs and (altRegs[c1] or (c2 and altRegs[c2])) then
			return true
		end
		return false
	end
end

-- Exact extra-return op verifier (Opus C32 G2 + C33 LB_MLT per-op line check):
-- verifies every non-trivial extra-return op emitted after `retLo` (`return y, expr`) matches the
-- caller's post-`MOVE` ops on the expected line (when `sd.extra` is non-nil).
function V15I.extraOpsMatch(extra, code, sizecode, qK, pc, insSize, dest, retSrc, iln, qLines, forDirectCall, sx)
	if not extra then return true end
	local nExtra = #extra
	local ei = 1
	local cur, steps = pc + insSize, 0
	local lastMatchedPc, lastExReg = nil, nil
	while cur < sizecode and steps < 20 and ei <= nExtra do
		local j = code[cur]
		if j then
			local jop = j.op
			if jop == OP.RETURN then break end
			if jop == OP.CALL and j.a == dest then break end
			steps += 1
			for _, w in writesOf(j) do
				if w <= dest then return false end
			end
			if isExtraCoreOp(j) then
				local want = extra[ei]
				local cln = qLines and qLines[cur] or nil
				if cln ~= nil and want.ln ~= nil and cln ~= want.ln then
					if iln == nil or cln ~= iln or want.ln ~= iln then break end
				elseif cln ~= nil and iln ~= nil and cln ~= iln and want.ln == nil then
					break
				end
				local opOk = (jop == want.op)
					or (want.op == OP.JUMPIFNOT and (jop == OP.AND or jop == OP.ANDK))
					or (want.op == OP.JUMPIF and (jop == OP.OR or jop == OP.ORK))
				if not opOk then
					return false
				end
				if want.key ~= nil and (jop == OP.GETTABLEKS or jop == OP.GETGLOBAL) then
					local ck = qK and qK[j.aux]
					if not (ck and ck.value == want.key) then return false end
				elseif want.src ~= nil then
					local sreg = j.b
					if want.src == "p0" then
						if retSrc == nil or sreg ~= retSrc then return false end
					elseif string.sub(want.src, 1, 2) == "r:" then
						if ("r:" .. sreg) ~= want.src then return false end
					end
				end
				lastMatchedPc = cur + j.size
				local isFusedLogic = (jop == OP.AND or jop == OP.ANDK or jop == OP.OR or jop == OP.ORK)
				lastExReg = (want.isCmp and not isFusedLogic) and (dest + 1) or j.a
				ei += 1
			end
			cur += j.size
		else
			cur += 1
		end
	end
	if ei <= nExtra then
		return false
	end
	if forDirectCall then
		local afterPc = lastMatchedPc
		if extra[nExtra].isCmp then
			local c2, s2 = afterPc, 0
			while c2 < sizecode and s2 < 3 do
				local j2 = code[c2]
				if j2 and j2.op == OP.LOADB and j2.a == dest + 1 then
					afterPc = c2 + j2.size
					c2 = afterPc
					s2 += 1
				else
					break
				end
			end
		end
		local callPc = firstGe(sx.w[dest], pc + insSize)
		local callInsn = callPc and code[callPc]
		if callInsn and callInsn.op == OP.CALL and callInsn.a == dest then
			local checkReg = lastExReg or (dest + 1)
			local acc = firstGe(sx.rw[checkReg], afterPc)
			local isCallArg = callInsn.b ~= 1 and (callInsn.b == 0 or checkReg < dest + callInsn.b)
			if isCallArg then
				if not (acc ~= nil and acc < callPc) then
					return false
				end
				local rds, wrs = readsWrites(code[acc])
				for _, r in rds do if r == checkReg then return false end end
				local wrote = false
				for _, w in wrs do if w == checkReg then wrote = true; break end end
				if not wrote then return false end
			elseif acc ~= nil and acc < callPc then
				local rds = readsWrites(code[acc])
				for _, r in rds do if r == checkReg then return false end end
			end
		end
	end
	return true
end

-- Collect ALL caller extra-return core ops in `(pc + insSize .. <=12 steps)` (typically 0..3 ops)
-- so `byEx`/`wEx` indexed by min-bucket key matches `extra_qd2` (`return y, t.x, t.f{i}`) in strict O(1)!
function V15I.callerExtraOps(code, sizecode, qK, pc, insSize, dest, retSrc)
	local out = nil
	local cur, steps = pc + insSize, 0
	while cur < sizecode and steps < 12 do
		local j = code[cur]
		if j then
			local jop = j.op
			if jop == OP.RETURN or (jop == OP.CALL and j.a == dest) then break end
			steps += 1
			local clob = false
			for _, w in writesOf(j) do
				if w <= dest then clob = true; break end
			end
			if clob then break end
			if isExtraCoreOp(j) then
				local ek1, ek2 = nil, nil
				if jop == OP.GETTABLEKS or jop == OP.GETGLOBAL then
					local ck = qK and qK[j.aux]
					ek1 = ck and ck.value
				elseif jop == OP.NOT or jop == OP.MINUS or jop == OP.LENGTH
					or jop == OP.ADDK or jop == OP.SUBK or jop == OP.MULK or jop == OP.DIVK then
					ek1 = "r:" .. j.b
					if retSrc ~= nil and j.b == retSrc then ek2 = "p0" end
				end
				out = out or {}
				out[#out + 1] = { op = jop, k1 = ek1, k2 = ek2 }
			end
			cur += j.size
		else
			cur += 1
		end
	end
	return out
end

-- Insert `sd` (`sd.extra ~= nil`) into `exIx` under the rarest `(op, key)` among `sd.extra[1..#sd.extra]`
-- (min-bucket insertion guarantees O(1) lookup on `extra_qd2` where `extra[1]` is shared and `extra[2]` is distinct!).
function V15I.addExtraIx(exIx, sd, po, pr)
	local ex = sd.extra
	local bestOp, bestKey, bestCnt = nil, nil, math.huge
	local cnts = exIx._c
	if not cnts then cnts = {}; exIx._c = cnts end
	for i = 1, #ex do
		local e = ex[i]
		local eop = e.op
		local ek = e.key ~= nil and e.key or (e.src ~= nil and e.src or "*")
		local cRow = cnts[eop]
		local c = (cRow and cRow[ek]) or 0
		if c < bestCnt then
			bestCnt, bestOp, bestKey = c, eop, ek
			if c == 0 then break end
		end
	end
	local byK = exIx[bestOp]
	if not byK then byK = {}; exIx[bestOp] = byK end
	local row = byK[bestKey]
	if not row then row = {}; byK[bestKey] = row end
	local sig = sd.sig or ""
	local cell = row[sig]
	if not cell then
		cell = { sd = sd }
		row[sig] = cell
		local cRow = cnts[bestOp]
		if not cRow then cRow = {}; cnts[bestOp] = cRow end
		cRow[bestKey] = (cRow[bestKey] or 0) + 1
	end
	addWitnessMinCpc(cell, po and 2 or 1, pr)
end

-- Query `exIx` against `cExOps` (collected ONCE by `V15I.callerExtraOps`).
function V15I.matchExtraIx(exIx, cExOps, allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, forDirectCall, sx)
	if not exIx or not cExOps then return nil end
	for i = 1, #cExOps do
		local ce = cExOps[i]
		local altOp = (ce.op == OP.AND or ce.op == OP.ANDK) and OP.JUMPIFNOT
			or ((ce.op == OP.OR or ce.op == OP.ORK) and OP.JUMPIF or nil)
		for oi = 1, (altOp and 2 or 1) do
			local byK = exIx[oi == 1 and ce.op or altOp]
			if byK then
				local hit = (ce.k1 ~= nil and V15I.matchCellRow(byK[ce.k1], allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, forDirectCall, sx))
					or (ce.k2 ~= nil and ce.k2 ~= ce.k1 and V15I.matchCellRow(byK[ce.k2], allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, forDirectCall, sx))
					or V15I.matchCellRow(byK["*"], allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, forDirectCall, sx)
				if hit then return hit end
			end
		end
	end
	return nil
end

-- Map `*K` arithmetic opcode to its register-operand counterpart (handles K-overflow `ADDK -> LOADN + ADD`!).
V15I.ARITH_K_TO_R = {
	[OP.ADDK] = OP.ADD, [OP.SUBK] = OP.SUB, [OP.MULK] = OP.MUL,
	[OP.DIVK] = OP.DIV, [OP.MODK] = OP.MOD, [OP.IDIVK] = OP.IDIV,
	[OP.POWK] = OP.POW, [OP.ANDK] = OP.AND, [OP.ORK] = OP.OR,
}
V15I.UNARY_OM_OP = { [OP.NOT] = true, [OP.MINUS] = true, [OP.LENGTH] = true }
V15I.BIN_OM_OP = {
	[OP.ADD] = true, [OP.SUB] = true, [OP.MUL] = true, [OP.DIV] = true, [OP.MOD] = true,
	[OP.POW] = true, [OP.IDIV] = true, [OP.AND] = true, [OP.OR] = true, [OP.GETTABLE] = true,
}

-- Helper: extract constant tag from a producer constant `pk`.
function V15I.kTag(pk)
	if not pk then return nil end
	if pk.type == "number" then return "kn:" .. tostring(pk.value)
	elseif pk.type == "string" then return "ks:" .. tostring(pk.value)
	elseif pk.type == "boolean" then return "kb:" .. (pk.value and "1" or "0")
	elseif pk.type == "nil" then return "kz" end
	return nil
end

-- Extract value/operator/operand descriptor for a single-arm outer-local write `reg` right before `stPc`
-- in `bigWin` (Opus C39 F4/F4b: closed-world verifier — `nil` means REJECT, never wildcard!).
function V15I.prodSimpleOmDesc(pcode, pr, stPc, reg, retParamIdx, capMap, capConstByTag, jumpTgts)
	local val = V15I.prodRegSrc(pcode, pr.k, stPc, reg, pr.numparams, retParamIdx, capMap, jumpTgts)
	if val ~= "*" then
		local altVal = (capConstByTag and type(val) == "string") and capConstByTag[val] or nil
		return { kind = "val", val = val, altVal = altVal }
	end
	if jumpTgts and jumpTgts[stPc] then return nil end
	local cur, steps = stPc - 1, 0
	local setlistI, setlistPc = nil, nil
	while cur >= 0 and steps < 8 do
		local j = pcode[cur]
		if j then
			if jumpTarget(j) ~= nil then return nil end
			steps += 1
			local op = j.op
			if op == OP.SETLIST and j.a == reg then
				setlistI, setlistPc = j, cur
			elseif j.a == reg then
				if V15I.UNARY_OM_OP[op] then
					local b = V15I.prodRegSrc(pcode, pr.k, cur, j.b, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altB = (capConstByTag and type(b) == "string") and capConstByTag[b] or nil
					local cmp = nil
					if op == OP.NOT and b == "*" then
						-- Check for `not (m == r)` where `j.b` came from a compare-`LOADB` diamond right before `cur`.
						local p1 = cur - 1
						while p1 >= 0 and not pcode[p1] do p1 -= 1 end
						local lb2 = p1 >= 0 and pcode[p1] or nil
						if lb2 and lb2.op == OP.LOADB and lb2.a == j.b and (lb2.c or 0) == 0 then
							local p2 = p1 - 1
							while p2 >= 0 and not pcode[p2] do p2 -= 1 end
							local lb1 = p2 >= 0 and pcode[p2] or nil
							if lb1 and lb1.op == OP.LOADB and lb1.a == j.b and (lb1.c or 0) == 1 then
								local p3 = p2 - 1
								while p3 >= 0 and not pcode[p3] do p3 -= 1 end
								local cj = p3 >= 0 and pcode[p3] or nil
								if cj and jumpTarget(cj) ~= nil then
									local cop, ca, cb, cak = V15I.prodJumpDesc(pcode, pr, p3, cj, retParamIdx, capMap, jumpTgts)
									cmp = { op = cop, a = ca, b = cb, auxK = cak }
								end
							end
						end
					end
					return { kind = "un", op = op, b = b, altB = altB, cmp = cmp }
				elseif V15I.ARITH_K_TO_R[op] then
					local b = V15I.prodRegSrc(pcode, pr.k, cur, j.b, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altB = (capConstByTag and type(b) == "string") and capConstByTag[b] or nil
					return { kind = "bink", op = op, b = b, altB = altB, k = V15I.kTag(pr.k and pr.k[j.c]) }
				elseif V15I.BIN_OM_OP[op] then
					local b = V15I.prodRegSrc(pcode, pr.k, cur, j.b, pr.numparams, retParamIdx, capMap, jumpTgts)
					local c = V15I.prodRegSrc(pcode, pr.k, cur, j.c, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altB = (capConstByTag and type(b) == "string") and capConstByTag[b] or nil
					local altC = (capConstByTag and type(c) == "string") and capConstByTag[c] or nil
					return { kind = "bin", op = op, b = b, altB = altB, c = c, altC = altC }
				elseif op == OP.GETTABLEKS then
					local pk = pr.k and pr.k[j.aux]
					local b = V15I.prodRegSrc(pcode, pr.k, cur, j.b, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altB = (capConstByTag and type(b) == "string") and capConstByTag[b] or nil
					local bDesc = nil
					if b == "*" then
						-- Support chained table read (`n = tt.a.b` -> nested `GETTABLEKS`).
						local p2 = cur - 1
						while p2 >= 0 and not pcode[p2] do p2 -= 1 end
						local j2 = p2 >= 0 and pcode[p2] or nil
						if j2 and j2.op == OP.GETTABLEKS and j2.a == j.b then
							local pk2 = pr.k and pr.k[j2.aux]
							local bb = V15I.prodRegSrc(pcode, pr.k, p2, j2.b, pr.numparams, retParamIdx, capMap, jumpTgts)
							local altBB = (capConstByTag and type(bb) == "string") and capConstByTag[bb] or nil
							bDesc = { key = pk2 and pk2.value or nil, b = bb, altB = altBB }
						end
					end
					return { kind = "gtks", op = op, b = b, altB = altB, bDesc = bDesc, key = pk and pk.value or nil }
				elseif op == OP.GETTABLEN then
					local b = V15I.prodRegSrc(pcode, pr.k, cur, j.b, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altB = (capConstByTag and type(b) == "string") and capConstByTag[b] or nil
					return { kind = "gtn", op = op, b = b, altB = altB, key = j.c }
				elseif op == OP.SUBRK or op == OP.DIVRK then
					local ktag = V15I.kTag(pr.k and pr.k[j.b])
					local c = V15I.prodRegSrc(pcode, pr.k, cur, j.c, pr.numparams, retParamIdx, capMap, jumpTgts)
					local altC = (capConstByTag and type(c) == "string") and capConstByTag[c] or nil
					return { kind = "rk", op = op, k = ktag, c = c, altC = altC }
				elseif op == OP.CONCAT then
					local args = {}
					for r = j.b, j.c do
						local at = V15I.prodRegSrc(pcode, pr.k, cur, r, pr.numparams, retParamIdx, capMap, jumpTgts)
						args[#args + 1] = at
					end
					return { kind = "cat", op = op, args = args }
				elseif op == OP.NEWTABLE or op == OP.DUPTABLE then
					local nItems, items = 0, nil
					if setlistI and (setlistI.c or 0) > 1 then
						nItems = setlistI.c - 1
						items = {}
						for ii = 1, math.min(nItems, 4) do
							items[ii] = V15I.prodRegSrc(pcode, pr.k, setlistPc, setlistI.b + ii - 1, pr.numparams, retParamIdx, capMap, jumpTgts)
						end
					end
					return { kind = "tbl", op = op, n = nItems, items = items }
				end
				return nil
			else
				for _, w in writesOf(j) do
					if w == reg then return nil end
				end
			end
		end
		cur -= 1
	end
	return nil
end

-- Extract full closed-world descriptor for a `SETUPVAL` at `stPc` in `bigWin`, including jump-target
-- value diamonds: compare-`LOADB` (`m < r`), `and`/`or` (`q or r`, `q and t.x`), and `q and r or m`
-- (2-arm `if/then/else` diamonds are expanded directly into exact events in `buildBigWin`!).
function V15I.prodOmDesc(pcode, pr, stPc, reg, retParamIdx, capMap, capConstByTag, jumpTgts)
	if not (jumpTgts and jumpTgts[stPc]) then
		return V15I.prodSimpleOmDesc(pcode, pr, stPc, reg, retParamIdx, capMap, capConstByTag, jumpTgts)
	end
	-- (1) Compare-`LOADB` diamond: `cmpJ -> lb2; LOADB reg, 0, 1; LOADB reg, 1, 0; SETUPVAL reg`.
	local p1 = stPc - 1
	while p1 >= 0 and not pcode[p1] do p1 -= 1 end
	local lb2 = p1 >= 0 and pcode[p1] or nil
	if lb2 and lb2.op == OP.LOADB and lb2.a == reg and (lb2.c or 0) == 0 then
		local p2 = p1 - 1
		while p2 >= 0 and not pcode[p2] do p2 -= 1 end
		local lb1 = p2 >= 0 and pcode[p2] or nil
		if lb1 and lb1.op == OP.LOADB and lb1.a == reg and (lb1.c or 0) == 1 then
			local p3 = p2 - 1
			while p3 >= 0 and not pcode[p3] do p3 -= 1 end
			local cj = p3 >= 0 and pcode[p3] or nil
			if cj and jumpTarget(cj) ~= nil then
				local cop, ca, cb, cak = V15I.prodJumpDesc(pcode, pr, p3, cj, retParamIdx, capMap, jumpTgts)
				return { kind = "cmp", op = cop, a = ca, b = cb, auxK = cak }
			end
		end
	end
	-- (2) Short-circuit `and`/`or` or `q and r or m` landing on `stPc`: find `JUMPIF`/`JUMPIFNOT reg -> stPc`.
	local jbrPc, jbr = nil, nil
	local q, steps = stPc - 1, 0
	while q >= 0 and steps < 6 do
		local j = pcode[q]
		if j then
			steps += 1
			if (j.op == OP.JUMPIF or j.op == OP.JUMPIFNOT) and j.a == reg and jumpTarget(j) == stPc then
				jbrPc, jbr = q, j
				break
			end
			if isStoreBodyOp(j.op) or j.op == OP.CALL then break end
		end
		q -= 1
	end
	if jbr then
		-- Check if `jbr` is the second jump of `q and r or m`:
		-- `j1: JUMPIFNOT cond -> elsePc; <tVal into reg>; jbr: JUMPIF reg -> stPc; elsePc: <eVal into reg>; stPc: SETUPVAL`.
		local elsePc = jbrPc + jbr.size
		if jbr.op == OP.JUMPIF then
			local q1, s1 = jbrPc - 1, 0
			while q1 >= 0 and s1 < 5 do
				local j1 = pcode[q1]
				if j1 then
					s1 += 1
					if j1.op == OP.JUMPIFNOT and jumpTarget(j1) == elsePc then
						local cond = V15I.prodRegSrc(pcode, pr.k, q1, j1.a, pr.numparams, retParamIdx, capMap, jumpTgts)
						local tVal = V15I.prodRegSrc(pcode, pr.k, jbrPc, reg, pr.numparams, retParamIdx, capMap, nil)
						local eVal = V15I.prodRegSrc(pcode, pr.k, stPc, reg, pr.numparams, retParamIdx, capMap, nil)
						return { kind = "andor", cond = cond, tVal = tVal, eVal = eVal }
					end
					if isStoreBodyOp(j1.op) or j1.op == OP.CALL then break end
				end
				q1 -= 1
			end
		end
		-- Plain 1-jump `q or r` / `q and r` / `q and t.x`:
		local lop = (jbr.op == OP.JUMPIF) and OP.OR or OP.AND
		local lhs = V15I.prodRegSrc(pcode, pr.k, jbrPc, jbr.a, pr.numparams, retParamIdx, capMap, jumpTgts)
		local altLhs = (capConstByTag and type(lhs) == "string") and capConstByTag[lhs] or nil
		local rhs = V15I.prodRegSrc(pcode, pr.k, stPc, reg, pr.numparams, retParamIdx, capMap, nil)
		local altRhs = (capConstByTag and type(rhs) == "string") and capConstByTag[rhs] or nil
		local rhsDesc = nil
		if rhs == "*" then
			rhsDesc = V15I.prodSimpleOmDesc(pcode, pr, stPc, reg, retParamIdx, capMap, capConstByTag, nil)
		end
		return { kind = "logic", op = lop, lhs = lhs, altLhs = altLhs, rhs = rhs, altRhs = altRhs, rhsDesc = rhsDesc }
	end
	return nil
end

-- Check whether caller outer-local write `j` at `cur` matches closed-world `desc` (Opus C39 F4/F4b).
function V15I.bwOmMatches(desc, j, cur, code, qK, dest, retSrc, regSingleConst)
	if not desc then return false end
	local op = j.op
	local dk = desc.kind
	-- Handle jump-target diamond descriptors BEFORE unwrapping `MOVE`:
	if dk == "cmp" then
		local lb2J, lb2Pc = j, cur
		if op == OP.SETUPVAL or op == OP.MOVE then
			local srcReg = (op == OP.MOVE) and j.b or j.a
			local p1 = cur - 1
			while p1 >= 0 and not code[p1] do p1 -= 1 end
			local j1 = p1 >= 0 and code[p1] or nil
			if not (j1 and j1.op == OP.LOADB and j1.a == srcReg and (j1.c or 0) == 0) then return false end
			lb2J, lb2Pc = j1, p1
		elseif op ~= OP.LOADB or (j.c or 0) ~= 0 then
			return false
		end
		local p2 = lb2Pc - 1
		while p2 >= 0 and not code[p2] do p2 -= 1 end
		local lb1 = p2 >= 0 and code[p2] or nil
		if not (lb1 and lb1.op == OP.LOADB and lb1.a == lb2J.a and (lb1.c or 0) == 1) then return false end
		local p3 = p2 - 1
		while p3 >= 0 and not code[p3] do p3 -= 1 end
		local cj = p3 >= 0 and code[p3] or nil
		if not (cj and jumpTarget(cj) ~= nil) then return false end
		return V15I.callerJumpMatches(desc.op, desc.a, desc.b, desc.auxK, cj, p3, code, qK, dest, retSrc, regSingleConst)
	elseif dk == "logic" then
		-- Case A: O2-fused `OR`/`AND` or `ORK`/`ANDK` directly into outer local (or via temp + `MOVE`).
		local srcJ, srcPc = j, cur
		if (op == OP.MOVE or op == OP.SETUPVAL) then
			local srcReg = (op == OP.MOVE) and j.b or j.a
			if srcReg <= dest then return false end
			-- Check unfused short-circuit diamond: `JUMPIF/JUMPIFNOT srcReg -> cur; <rhs into srcReg>; MOVE outer, srcReg`.
			local jbrPc, jbr = nil, nil
			local q, steps = cur - 1, 0
			while q >= 0 and steps < 6 do
				local jq = code[q]
				if jq then
					steps += 1
					if (jq.op == OP.JUMPIF or jq.op == OP.JUMPIFNOT) and jq.a == srcReg and jumpTarget(jq) == cur then
						jbrPc, jbr = q, jq; break
					end
					if isStoreBodyOp(jq.op) or jq.op == OP.CALL then break end
				end
				q -= 1
			end
			if jbr then
				local gotOp = (jbr.op == OP.JUMPIF) and OP.OR or OP.AND
				if gotOp ~= desc.op then return false end
				if desc.lhs ~= "*" then
					if not V15I.storeOperandMatches(desc.lhs, desc.altLhs, jbr.a, retSrc, dest, code, qK, jbrPc, regSingleConst) then
						return false
					end
				elseif not V15I.callerIsComputedTemp(code, qK, jbrPc, jbr.a, dest) then
					return false
				end
				if desc.rhs ~= "*" then
					return V15I.storeOperandMatches(desc.rhs, desc.altRhs, srcReg, retSrc, dest, code, qK, cur, regSingleConst)
				elseif desc.rhsDesc then
					local p2 = cur - 1
					while p2 > jbrPc and not code[p2] do p2 -= 1 end
					return p2 > jbrPc and code[p2] ~= nil and code[p2].a == srcReg
						and V15I.bwOmMatches(desc.rhsDesc, code[p2], p2, code, qK, dest, retSrc, regSingleConst)
				end
				return false
			end
			-- Otherwise unwrap single-insn temp (`OR`/`AND`/`ORK`/`ANDK` -> `MOVE`/`SETUPVAL`).
			local p2, s2 = cur - 1, 0
			while p2 >= 0 and s2 < 4 do
				local j2 = code[p2]
				if j2 then
					if jumpTarget(j2) ~= nil then return false end
					s2 += 1
					if j2.a == srcReg then srcJ, srcPc, op = j2, p2, j2.op; break end
					for _, w in writesOf(j2) do if w == srcReg then return false end end
				end
				p2 -= 1
			end
		end
		if op == desc.op then
			if desc.rhsDesc ~= nil then return false end
			if desc.lhs ~= "*" then
				if not V15I.storeOperandMatches(desc.lhs, desc.altLhs, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest) then
				return false
			end
			if desc.rhs ~= "*" then
				if not V15I.storeOperandMatches(desc.rhs, desc.altRhs, srcJ.c, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.c, dest) then
				return false
			end
			return true
		elseif (desc.op == OP.OR and op == OP.ORK) or (desc.op == OP.AND and op == OP.ANDK) then
			if desc.rhsDesc ~= nil then return false end
			if desc.lhs ~= "*" then
				if not V15I.storeOperandMatches(desc.lhs, desc.altLhs, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest) then
				return false
			end
			local gotK = V15I.kTag(qK and qK[srcJ.c])
			return gotK ~= nil and (desc.rhs == gotK or (desc.altRhs and desc.altRhs[gotK]))
		end
		return false
	elseif dk == "andor" then
		-- `JUMPIFNOT cond -> elsePc; MOVE tmp, tVal; JUMPIF tmp -> cur; elsePc: MOVE tmp, eVal; cur: MOVE outer, tmp`.
		if op ~= OP.MOVE and op ~= OP.SETUPVAL then return false end
		local tmp = (op == OP.MOVE) and j.b or j.a
		if tmp <= dest then return false end
		local pE = cur - 1
		while pE >= 0 and not code[pE] do pE -= 1 end
		local jE = pE >= 0 and code[pE] or nil
		if not (jE and jE.a == tmp) then return false end
		if desc.eVal ~= "*" and not V15I.storeOperandMatches(desc.eVal, nil, tmp, retSrc, dest, code, qK, cur, regSingleConst) then
			return false
		end
		local pJ2 = pE - 1
		while pJ2 >= 0 and not code[pJ2] do pJ2 -= 1 end
		local j2 = pJ2 >= 0 and code[pJ2] or nil
		if not (j2 and j2.op == OP.JUMPIF and j2.a == tmp and jumpTarget(j2) == cur) then return false end
		if desc.tVal ~= "*" and not V15I.storeOperandMatches(desc.tVal, nil, tmp, retSrc, dest, code, qK, pJ2, regSingleConst) then
			return false
		end
		return true
	end
	-- Unwrap `MOVE r, tmp` / `SETUPVAL tmp, u` for non-diamond descriptors:
	local srcJ, srcPc = j, cur
	local setlistI, setlistPc = nil, nil
	if (op == OP.MOVE or op == OP.SETUPVAL) then
		local srcReg = (op == OP.MOVE) and j.b or j.a
		if dk == "val" then
			return V15I.storeOperandMatches(desc.val, desc.altVal, srcReg, retSrc, dest, code, qK, cur, regSingleConst)
		end
		if srcReg > dest then
			local p2, s2 = cur - 1, 0
			while p2 >= 0 and s2 < 8 do
				local j2 = code[p2]
				if j2 then
					if jumpTarget(j2) ~= nil then return false end
					s2 += 1
					if j2.op == OP.SETLIST and j2.a == srcReg then
						setlistI, setlistPc = j2, p2
					elseif j2.a == srcReg then
						srcJ, srcPc, op = j2, p2, j2.op
						break
					else
						for _, w in writesOf(j2) do
							if w == srcReg then return false end
						end
					end
				end
				p2 -= 1
			end
		else
			return false
		end
	end
	if dk == "val" then
		-- Reject compare-`LOADB` pair (`LOADB r, 0, 1; LOADB r, 1, 0`) so `n = true` never matches `n = m < r`!
		if op == OP.LOADB then
			local p2 = srcPc - 1
			while p2 >= 0 and not code[p2] do p2 -= 1 end
			local lb1 = p2 >= 0 and code[p2] or nil
			if lb1 and lb1.op == OP.LOADB and lb1.a == srcJ.a and (lb1.c or 0) == 1 then return false end
		end
		local got = (op == OP.GETUPVAL) and ("u:" .. srcJ.b) or loadConstTag(srcJ, qK)
		if got ~= nil then
			if desc.val == got or (desc.altVal and desc.altVal[got]) then return true end
		end
		if op == OP.LOADNIL and desc.val == "kz" then return true end
		return false
	elseif dk == "un" then
		if op ~= desc.op then return false end
		if desc.cmp then
			local p1 = srcPc - 1
			while p1 >= 0 and not code[p1] do p1 -= 1 end
			local lb2 = p1 >= 0 and code[p1] or nil
			if not (lb2 and lb2.op == OP.LOADB and lb2.a == srcJ.b and (lb2.c or 0) == 0) then return false end
			local p2 = p1 - 1
			while p2 >= 0 and not code[p2] do p2 -= 1 end
			local lb1 = p2 >= 0 and code[p2] or nil
			if not (lb1 and lb1.op == OP.LOADB and lb1.a == srcJ.b and (lb1.c or 0) == 1) then return false end
			local p3 = p2 - 1
			while p3 >= 0 and not code[p3] do p3 -= 1 end
			local cj = p3 >= 0 and code[p3] or nil
			return cj ~= nil and jumpTarget(cj) ~= nil
				and V15I.callerJumpMatches(desc.cmp.op, desc.cmp.a, desc.cmp.b, desc.cmp.auxK, cj, p3, code, qK, dest, retSrc, regSingleConst)
		end
		return (desc.b == "*" and V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest))
			or (desc.b ~= "*" and V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst))
	elseif dk == "bink" then
		local altOp = V15I.ARITH_K_TO_R[desc.op]
		if op == desc.op then
			if desc.b ~= "*" then
				if not V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest) then
				return false
			end
			if desc.k ~= nil and V15I.kTag(qK and qK[srcJ.c]) ~= desc.k then return false end
			return true
		elseif altOp and op == altOp then
			if desc.b ~= "*" then
				if not V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest) then
				return false
			end
			if desc.k ~= nil and V15I.callerRegSrc(code, qK, srcPc, srcJ.c, dest) ~= desc.k then return false end
			return true
		end
		return false
	elseif dk == "bin" then
		if op ~= desc.op then return false end
		if desc.b ~= "*" then
			if not V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst) then
				return false
			end
		elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest) then
			return false
		end
		if desc.c ~= "*" then
			if not V15I.storeOperandMatches(desc.c, desc.altC, srcJ.c, retSrc, dest, code, qK, srcPc, regSingleConst) then
				return false
			end
		elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.c, dest) then
			return false
		end
		return true
	elseif dk == "gtks" then
		if op ~= OP.GETTABLEKS then return false end
		if desc.key ~= nil then
			local ck = qK and qK[srcJ.aux]
			if not (ck and ck.value == desc.key) then return false end
		end
		if desc.b ~= "*" then
			return V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst)
		elseif desc.bDesc then
			local p2 = srcPc - 1
			while p2 >= 0 and not code[p2] do p2 -= 1 end
			local j2 = p2 >= 0 and code[p2] or nil
			if not (j2 and j2.op == OP.GETTABLEKS and j2.a == srcJ.b) then return false end
			local ck2 = qK and qK[j2.aux]
			if desc.bDesc.key ~= nil and not (ck2 and ck2.value == desc.bDesc.key) then return false end
			return (desc.bDesc.b == "*" and V15I.callerIsComputedTemp(code, qK, p2, j2.b, dest))
				or (desc.bDesc.b ~= "*" and V15I.storeOperandMatches(desc.bDesc.b, desc.bDesc.altB, j2.b, retSrc, dest, code, qK, p2, regSingleConst))
		end
		return V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest)
	elseif dk == "gtn" then
		if op ~= OP.GETTABLEN or srcJ.c ~= desc.key then return false end
		return (desc.b == "*" and V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b, dest))
			or (desc.b ~= "*" and V15I.storeOperandMatches(desc.b, desc.altB, srcJ.b, retSrc, dest, code, qK, srcPc, regSingleConst))
	elseif dk == "rk" then
		if op ~= desc.op then return false end
		if desc.k ~= nil and V15I.kTag(qK and qK[srcJ.b]) ~= desc.k then return false end
		return (desc.c == "*" and V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.c, dest))
			or (desc.c ~= "*" and V15I.storeOperandMatches(desc.c, desc.altC, srcJ.c, retSrc, dest, code, qK, srcPc, regSingleConst))
	elseif dk == "cat" then
		if op ~= OP.CONCAT then return false end
		local nA = srcJ.c - srcJ.b + 1
		if nA ~= #desc.args then return false end
		for i = 1, nA do
			local wa = desc.args[i]
			if wa ~= "*" then
				if not V15I.storeOperandMatches(wa, nil, srcJ.b + i - 1, retSrc, dest, code, qK, srcPc, regSingleConst) then
					return false
				end
			elseif not V15I.callerIsComputedTemp(code, qK, srcPc, srcJ.b + i - 1, dest) then
				return false
			end
		end
		return true
	elseif dk == "tbl" then
		if op ~= OP.NEWTABLE and op ~= OP.DUPTABLE then return false end
		local gotN = (setlistI and (setlistI.c or 0) > 1) and (setlistI.c - 1) or 0
		if gotN ~= desc.n then return false end
		if desc.items then
			for ii = 1, #desc.items do
				local wi = desc.items[ii]
				if wi ~= "*" then
					if not V15I.storeOperandMatches(wi, nil, setlistI.b + ii - 1, retSrc, dest, code, qK, setlistPc, regSingleConst) then
						return false
					end
				elseif not V15I.callerIsComputedTemp(code, qK, setlistPc, setlistI.b + ii - 1, dest) then
					return false
				end
			end
		end
		return true
	end
	return false
end

-- True when jump `j` at `pc` in `code` is a compare-LOADB expression diamond (`LOADB a, 0, 1; LOADB a, 1, 0`).
function V15I.isCmpLoadbJump(code, pc, j)
	local n1 = code[pc + j.size]
	if n1 and n1.op == OP.LOADB and (n1.c or 0) == 1 then
		local n2 = code[pc + j.size + n1.size]
		if n2 and n2.op == OP.LOADB and n2.a == n1.a and (n2.c or 0) == 0 then
			return true
		end
	end
	return false
end

-- Extract `(op, aTag, bTag, auxK)` for a compare/branch jump inside producer `pr` (`pcode`).
function V15I.prodJumpDesc(pcode, pr, jpc, ji, retParamIdx, capMap, jumpTgts)
	local op = ji.op
	local aTag = "*"
	local bTag, auxK = nil, nil
	if op ~= OP.JUMP and op ~= OP.JUMPBACK and op ~= OP.JUMPX then
		aTag = V15I.prodRegSrc(pcode, pr.k, jpc, ji.a, pr.numparams, retParamIdx, capMap, jumpTgts)
	end
	if op == OP.JUMPIFEQ or op == OP.JUMPIFNOTEQ or op == OP.JUMPIFLT
		or op == OP.JUMPIFNOTLT or op == OP.JUMPIFLE or op == OP.JUMPIFNOTLE then
		bTag = ji.aux ~= nil and V15I.prodRegSrc(pcode, pr.k, jpc, ji.aux, pr.numparams, retParamIdx, capMap, jumpTgts) or "*"
	elseif op == OP.JUMPXEQKN or op == OP.JUMPXEQKS then
		local idxK = bit32.band(ji.aux or 0, 0xFFFFFF)
		local pk = pr.k and pr.k[idxK]
		local neg = bit32.band(ji.aux or 0, 0x80000000) ~= 0
		auxK = (neg and "!" or "") .. tostring(pk and pk.value)
	elseif op == OP.JUMPXEQKB then
		local bv = bit32.band(ji.aux or 0, 1)
		local neg = bit32.band(ji.aux or 0, 0x80000000) ~= 0
		auxK = (neg and "!" or "") .. tostring(bv)
	elseif op == OP.JUMPXEQKNIL then
		local neg = bit32.band(ji.aux or 0, 0x80000000) ~= 0
		auxK = neg and "!nil" or "nil"
	end
	return op, aTag, bTag, auxK
end

-- Check whether caller jump `cj` at `cur` matches producer jump descriptor `(op, aTag, bTag, auxK)`.
function V15I.callerJumpMatches(evOp, evA, evB, evAuxK, cj, cur, code, qK, dest, retSrc, regSingleConst)
	local cop = cj.op
	if cop ~= evOp then
		-- When `ev` compares a param (`p0`/`p1`) via `JUMPIFEQ`/`JUMPIFNOTEQ`, O2 constant-folds
		-- `p(note, 5)` / `p(note, true)` / `p(note, nil)` into `JUMPXEQK*` with matching negation bit!
		if (evOp == OP.JUMPIFEQ or evOp == OP.JUMPIFNOTEQ)
			and (cop == OP.JUMPXEQKN or cop == OP.JUMPXEQKS or cop == OP.JUMPXEQKB or cop == OP.JUMPXEQKNIL) then
			local aIsP = (evA == "p0" or evA == "p1")
			local bIsP = (evB == "p0" or evB == "p1")
			if aIsP ~= bIsP then
				local neg = bit32.band(cj.aux or 0, 0x80000000) ~= 0
				if neg ~= (evOp == OP.JUMPIFNOTEQ) then return false end
				local other = aIsP and evB or evA
				if other ~= nil and other ~= "*" then
					return V15I.storeOperandMatches(other, nil, cj.a, retSrc, dest, code, qK, cur, regSingleConst)
				elseif other == "*" then
					return V15I.callerIsComputedTemp(code, qK, cur, cj.a, dest)
				end
				return true
			end
		end
		return false
	end
	if evOp == OP.JUMP or evOp == OP.JUMPBACK or evOp == OP.JUMPX then return true end
	if evA ~= nil and evA ~= "*" then
		if not V15I.storeOperandMatches(evA, nil, cj.a, retSrc, dest, code, qK, cur, regSingleConst) then
			return false
		end
	elseif evA == "*" then
		if not V15I.callerIsComputedTemp(code, qK, cur, cj.a, dest) then return false end
	end
	if evB ~= nil and evB ~= "*" then
		if cj.aux == nil or not V15I.storeOperandMatches(evB, nil, cj.aux, retSrc, dest, code, qK, cur, regSingleConst) then
			return false
		end
	elseif evB == "*" then
		if cj.aux == nil or not V15I.callerIsComputedTemp(code, qK, cur, cj.aux, dest) then return false end
	end
	if evAuxK ~= nil then
		local cop = cj.op
		local got = nil
		if cop == OP.JUMPXEQKN or cop == OP.JUMPXEQKS then
			local idxK = bit32.band(cj.aux or 0, 0xFFFFFF)
			local ck = qK and qK[idxK]
			local neg = bit32.band(cj.aux or 0, 0x80000000) ~= 0
			got = (neg and "!" or "") .. tostring(ck and ck.value)
		elseif cop == OP.JUMPXEQKB then
			local bv = bit32.band(cj.aux or 0, 1)
			local neg = bit32.band(cj.aux or 0, 0x80000000) ~= 0
			got = (neg and "!" or "") .. tostring(bv)
		elseif cop == OP.JUMPXEQKNIL then
			local neg = bit32.band(cj.aux or 0, 0x80000000) ~= 0
			got = neg and "!nil" or "nil"
		end
		if got ~= evAuxK then return false end
	end
	return true
end

-- Follow up to 4 forward unconditional `JUMP`s (handles Luau `foldJumps`, Opus C38 D3).
function V15I.foldedJumpPc(code, tgt)
	local cur = tgt
	for _ = 1, 4 do
		local j = code[cur]
		if j and j.op == OP.JUMP then
			local nxt = jumpTarget(j)
			if nxt and nxt > cur then cur = nxt else break end
		else
			break
		end
	end
	return cur
end

-- Extract `(valOp, valK)` for a 1-op computed store value (`t.a = m + 1` -> `ADDK, "kn:1"`) in producer `pr`.
function V15I.prodValOpDesc(pcode, prK, stPc, r)
	local cur, steps = stPc - 1, 0
	while cur >= 0 and steps < 6 do
		local j = pcode[cur]
		if j then
			if jumpTarget(j) ~= nil then return nil, nil end
			steps += 1
			if j.a == r then
				local op = j.op
				if V15I.ARITH_K_TO_R[op] then
					local pk = prK and prK[j.c]
					if pk and pk.type == "number" then
						return op, "kn:" .. tostring(pk.value)
					end
					return op, nil
				end
				return nil, nil
			else
				for _, w in writesOf(j) do
					if w == r then return nil, nil end
				end
			end
		end
		cur -= 1
	end
	return nil, nil
end

-- Check whether caller's value register `r` before `stPc` matches `(valOp, valK)` (accepts both `*K`
-- and K-overflow `LOADN/LOADK + ADD/SUB/MUL/DIV/MOD/IDIV`!).
function V15I.callerValOpMatches(code, qK, stPc, r, dest, wantOp, wantK)
	if not wantOp then return true end
	if r <= dest then return false end
	local cur, steps = stPc - 1, 0
	local altOp = V15I.ARITH_K_TO_R[wantOp]
	while cur >= 0 and steps < 8 do
		local j = code[cur]
		if j then
			if jumpTarget(j) ~= nil then return false end
			steps += 1
			if j.a == r then
				if j.op == wantOp then
					if not wantK then return true end
					local ck = qK and qK[j.c]
					return ck ~= nil and ("kn:" .. tostring(ck.value)) == wantK
				elseif altOp and j.op == altOp then
					if not wantK then return true end
					local c1 = V15I.callerRegSrc(code, qK, cur, j.c, dest)
					return c1 == wantK
				end
				return false
			else
				for _, w in writesOf(j) do
					if w == r then return false end
				end
			end
		end
		cur -= 1
	end
	return false
end

-- Build exact ordered contiguous event-sequence descriptor `bigWin` for a promoted `33..80`-word
-- branchy non-CALL producer (Opus C39 F1: verifies exact ordered stores, outer-local muts, and
-- control-flow jumps + targets instead of an unordered key set!).
function V15I.buildBigWin(pcode, pr, retParamIdx, capMap, capConstByTag, jumpTgts, lineSet)
	local bodyEndPc = pr.sizecode - 1
	for p = pr.sizecode - 1, 0, -1 do
		local ji = pcode[p]
		if ji and ji.op == OP.RETURN and ji.b ~= 1 then
			local prev = nil
			local q = p - 1
			while q >= 0 and not pcode[q] do q -= 1 end
			if q >= 0 then prev = pcode[q] end
			local retLo = ji.a
			local retHi = ji.b == 0 and 255 or (ji.a + ji.b - 2)
			while prev and isPureRetLoadOp(prev.op) do
				local bwr = writesOf(prev)
				local allRet = #bwr > 0
				for _, w in bwr do
					if w < retLo or w > retHi then allRet = false; break end
				end
				if not allRet then break end
				local q2 = prev.pc - 1
				while q2 >= 0 and not pcode[q2] do q2 -= 1 end
				if q2 < 0 or jumpTarget(pcode[q2]) ~= nil then break end
				prev = pcode[q2]
			end
			if prev then bodyEndPc = prev.pc end
			break
		end
	end
	-- Reject `bigWin` when any `JUMPBACK` loop spans > 4 store/mut events (Luau's 8x loop inline cost
	-- never inlines 6..16-store while/repeat loops -> keeps BWT_*_wh_1l_exact_x20 & BW_*_wh/rp at 0!).
	local pc = 0
	while pc <= bodyEndPc do
		local ji = pcode[pc]
		if ji then
			if ji.op == OP.JUMPBACK then
				local lo = jumpTarget(ji) or 0
				local stCnt, c2 = 0, lo
				while c2 < pc do
					local j2 = pcode[c2]
					if j2 then
						if isStoreBodyOp(j2.op) then stCnt += 1 end
						c2 += j2.size
					else
						c2 += 1
					end
				end
				if stCnt > 4 then return nil end
			end
			pc += ji.size
		else
			pc += 1
		end
	end
	-- Pre-detect 2-arm `if`-expression value diamonds feeding a `SETUPVAL` (`n = if q then r else m`
	-- and self-assigning `r = if q then r else m`) so `buildBigWin` expands them into the exact
	-- branch + arm-write events emitted in the inlined caller (Opus C39 F4b: zero wildcard `flex`!).
	local valDiamJumps, ifeAt = nil, nil
	pc = 0
	while pc <= bodyEndPc do
		local ji = pcode[pc]
		if ji and ji.op == OP.SETUPVAL and jumpTgts and jumpTgts[pc] then
			-- Scan back for `j2: JUMP -> pc` (no side effects in `[elseStart .. pc-1]`), then
			-- `j1: condJump -> elseStart` (no side effects in `[j1Pc+size .. j2Pc-1]`).
			local j2Pc, q, s = nil, pc - 1, 0
			while q >= 0 and s < 6 do
				local jq = pcode[q]
				if jq then
					s += 1
					if jq.op == OP.JUMP and jumpTarget(jq) == pc then j2Pc = q; break end
					if isStoreBodyOp(jq.op) or jq.op == OP.CALL or jumpTarget(jq) ~= nil then break end
				end
				q -= 1
			end
			if j2Pc then
				local elseStart = j2Pc + pcode[j2Pc].size
				local j1Pc, q1, s1 = nil, j2Pc - 1, 0
				while q1 >= 0 and s1 < 6 do
					local jq = pcode[q1]
					if jq then
						s1 += 1
						local jt = jumpTarget(jq)
						if jt ~= nil then
							if jt == elseStart and jq.op ~= OP.JUMP and jq.op ~= OP.JUMPBACK and jq.op ~= OP.LOADB then
								j1Pc = q1
							end
							break
						end
						if isStoreBodyOp(jq.op) or jq.op == OP.CALL then break end
					end
					q1 -= 1
				end
				if j1Pc then
					ifeAt = ifeAt or {}
					ifeAt[pc] = { j1Pc = j1Pc, j2Pc = j2Pc, elseStart = elseStart }
					valDiamJumps = valDiamJumps or {}
					valDiamJumps[j1Pc] = true
					valDiamJumps[j2Pc] = true
				end
			end
		end
		pc += ji and ji.size or 1
	end
	-- Build `minJumpSrc[tgt]` for `prodRegSrc` so `tbl` in `t.c = m < r` / `t.c = not (m == r)` /
	-- `t.c = q or r` steps cleanly over the value expression's closed forward diamond to find `t`!
	local minJumpSrc = {}
	pc = 0
	while pc <= bodyEndPc do
		local ji = pcode[pc]
		if ji then
			local jt = jumpTarget(ji)
			if jt ~= nil then
				if jt <= pc then
					minJumpSrc[jt] = -1
				else
					local curM = minJumpSrc[jt]
					if curM == nil or (curM >= 0 and pc < curM) then
						minJumpSrc[jt] = pc
					end
				end
			end
			pc += ji.size
		else
			pc += 1
		end
	end
	local evs = {}
	local reqKeys, nKeys = nil, 0
	local hasParamBr = false
	pc = 0
	while pc <= bodyEndPc do
		local ji = pcode[pc]
		if ji then
			local op = ji.op
			if op == OP.SETTABLEKS or op == OP.SETGLOBAL or op == OP.SETTABLEN or op == OP.SETTABLE then
				local keyV, tblS, valS = nil, nil, nil
				local altKey, altTbl, altVal = nil, nil, nil
				if op == OP.SETTABLEKS then
					local pk = pr.k and pr.k[ji.aux]
					keyV = pk and pk.value or nil
					tblS = V15I.prodRegSrc(pcode, pr.k, pc, ji.b, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
					valS = V15I.prodRegSrc(pcode, pr.k, pc, ji.a, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
				elseif op == OP.SETGLOBAL then
					local pk = pr.k and pr.k[ji.aux]
					keyV = pk and pk.value or nil
					valS = V15I.prodRegSrc(pcode, pr.k, pc, ji.a, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
				elseif op == OP.SETTABLEN then
					keyV = ji.c
					tblS = V15I.prodRegSrc(pcode, pr.k, pc, ji.b, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
					valS = V15I.prodRegSrc(pcode, pr.k, pc, ji.a, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
				elseif op == OP.SETTABLE then
					keyV = V15I.prodRegSrc(pcode, pr.k, pc, ji.c, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
					tblS = V15I.prodRegSrc(pcode, pr.k, pc, ji.b, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
					valS = V15I.prodRegSrc(pcode, pr.k, pc, ji.a, pr.numparams, retParamIdx, capMap, jumpTgts, minJumpSrc)
				end
				if capConstByTag then
					if type(keyV) == "string" then altKey = capConstByTag[keyV] end
					if type(tblS) == "string" then altTbl = capConstByTag[tblS] end
					if type(valS) == "string" then altVal = capConstByTag[valS] end
				end
				local valOp, valK = nil, nil
				if valS == "*" then
					valOp, valK = V15I.prodValOpDesc(pcode, pr.k, pc, ji.a)
				end
				if (op == OP.SETTABLEKS or op == OP.SETGLOBAL) and keyV ~= nil then
					reqKeys = reqKeys or {}
					if not reqKeys[keyV] then reqKeys[keyV] = true; nKeys += 1 end
				end
				evs[#evs + 1] = {
					kind = "st", pc = pc, op = op, key = keyV, tbl = tblS, val = valS,
					altKey = altKey, altTbl = altTbl, altVal = altVal, valOp = valOp, valK = valK,
				}
			elseif op == OP.SETUPVAL then
				local tgt = (capMap and capMap[ji.b]) or "*"
				local ife = ifeAt and ifeAt[pc] or nil
				if ife then
					-- Expand `n = if c then t else e` into exact caller-order events!
					local j1 = pcode[ife.j1Pc]
					local jop, aTag, bTag, auxK = V15I.prodJumpDesc(pcode, pr, ife.j1Pc, j1, retParamIdx, capMap, jumpTgts)
					local isParam = (aTag == "p0" or aTag == "p1" or bTag == "p0" or bTag == "p1")
					if isParam then hasParamBr = true end
					local tDesc = V15I.prodSimpleOmDesc(pcode, pr, ife.j2Pc, ji.a, retParamIdx, capMap, capConstByTag, nil)
					local eDesc = V15I.prodSimpleOmDesc(pcode, pr, pc, ji.a, retParamIdx, capMap, capConstByTag, nil)
					if not tDesc or not eDesc then return nil end
					local tSelf = (tDesc.kind == "val" and tDesc.val == tgt)
					local eSelf = (eDesc.kind == "val" and eDesc.val == tgt)
					if tSelf and not eSelf then
						-- `r = if q then r else m`: caller emits `JUMPIFNOT q -> e; [JUMP -> end]; MOVE r, m`.
						evs[#evs + 1] = {
							kind = "br", pc = ife.j1Pc, op = jop, a = aTag, b = bTag, auxK = auxK,
							tgtPc = ife.elseStart, isBack = false, isParam = isParam or nil,
						}
						evs[#evs + 1] = {
							kind = "br", pc = ife.j2Pc, op = OP.JUMP, a = "*", b = nil, auxK = nil,
							tgtPc = pc + ji.size, isBack = false, opt = true,
						}
						evs[#evs + 1] = { kind = "om", pc = pc, tgt = tgt, omDesc = eDesc }
					elseif eSelf and not tSelf then
						-- `m = if q then r else m`: caller emits `JUMPIFNOT q -> end; MOVE m, r; [JUMP -> end]`.
						evs[#evs + 1] = {
							kind = "br", pc = ife.j1Pc, op = jop, a = aTag, b = bTag, auxK = auxK,
							tgtPc = pc + ji.size, isBack = false, isParam = isParam or nil,
						}
						evs[#evs + 1] = { kind = "om", pc = ife.j2Pc - 1, tgt = tgt, omDesc = tDesc }
						evs[#evs + 1] = {
							kind = "br", pc = ife.j2Pc, op = OP.JUMP, a = "*", b = nil, auxK = nil,
							tgtPc = pc + ji.size, isBack = false, opt = true,
						}
					else
						-- Full 2-arm `n = if q then r else m`: exact 4 events (`br`, `om(t)`, `JUMP`, `om(e)`)!
						evs[#evs + 1] = {
							kind = "br", pc = ife.j1Pc, op = jop, a = aTag, b = bTag, auxK = auxK,
							tgtPc = ife.elseStart, isBack = false, isParam = isParam or nil,
						}
						evs[#evs + 1] = { kind = "om", pc = ife.j2Pc - 1, tgt = tgt, omDesc = tDesc }
						evs[#evs + 1] = {
							kind = "br", pc = ife.j2Pc, op = OP.JUMP, a = "*", b = nil, auxK = nil,
							tgtPc = pc + ji.size, isBack = false,
						}
						evs[#evs + 1] = { kind = "om", pc = pc, tgt = tgt, omDesc = eDesc }
					end
				else
					-- Detect no-op self-assignment `r = r` (`GETUPVAL a, u; SETUPVAL a, u`), which O2 elides when inlining.
					local isNoopSelf = false
					local prevP = pc - 1
					while prevP >= 0 and not pcode[prevP] do prevP -= 1 end
					if prevP >= 0 then
						local pj = pcode[prevP]
						if pj and pj.op == OP.GETUPVAL and pj.a == ji.a and pj.b == ji.b and not (jumpTgts and jumpTgts[pc]) then
							isNoopSelf = true
						end
					end
					local omDesc = nil
					if not isNoopSelf then
						omDesc = V15I.prodOmDesc(pcode, pr, pc, ji.a, retParamIdx, capMap, capConstByTag, jumpTgts)
						if not omDesc then return nil end
					end
					evs[#evs + 1] = {
						kind = "om", pc = pc, tgt = tgt, omDesc = omDesc,
						opt = isNoopSelf or nil,
					}
				end
			elseif op == OP.RETURN and pc < bodyEndPc then
				-- Early `return` inside a branch compiles to `JUMP -> end` when Luau O2 inlines `pr`
				-- (NOT optional — omitting it matches a no-return `if` twin; closes Opus C39 F6a!).
				evs[#evs + 1] = {
					kind = "br", pc = pc, op = OP.JUMP, a = "*", b = nil, auxK = nil,
					tgtPc = bodyEndPc + 1, isBack = false,
				}
			elseif not (op == OP.LOADB and (ji.c or 0) == 1) and not (op == OP.JUMP and ji.d == 0) then
				local tgt = jumpTarget(ji)
				if tgt ~= nil then
					local nxtI = pcode[pc + ji.size]
					local isShortLogic = (op == OP.JUMPIF or op == OP.JUMPIFNOT) and ji.d == 1
						and nxtI ~= nil and jumpTarget(nxtI) == nil and not isStoreBodyOp(nxtI.op)
						and nxtI.a == ji.a
					local isCmpLd = V15I.isCmpLoadbJump(pcode, pc, ji)
					local skipExprBr = isShortLogic or isCmpLd
					-- Also skip `foldJumps`-redirected short-circuit `and`/`or` inside a side-effect-free
					-- branch (`if m == nil then k(q and r) else ... end`): `JUMPIF/JUMPIFNOT -> tgt` where
					-- only pure loads precede a `JUMP -> tgt`!
					if not skipExprBr and (op == OP.JUMPIF or op == OP.JUMPIFNOT) and tgt > pc then
						local c2, pure = pc + ji.size, true
						while c2 < tgt do
							local j2 = pcode[c2]
							if j2 then
								if j2.op == OP.JUMP and jumpTarget(j2) == tgt then
									skipExprBr = true; break
								end
								if isStoreBodyOp(j2.op) or j2.op == OP.CALL or jumpTarget(j2) ~= nil then
									pure = false; break
								end
								c2 += j2.size
							else
								c2 += 1
							end
						end
					end
					if not skipExprBr and tgt > pc then
						local hasSide = false
						local c2 = pc + ji.size
						while c2 < tgt do
							local j2 = pcode[c2]
							if j2 then
								if isStoreBodyOp(j2.op) or jumpTarget(j2) ~= nil then hasSide = true; break end
								c2 += j2.size
							else
								c2 += 1
							end
						end
						if not hasSide then
							skipExprBr = true
							-- If this is a value-diamond (`if q then r else m`) whose then-arm ends in JUMP,
							-- check if the else-arm ALSO has no store/mut; if so, skip the inner JUMP too.
							local prevEnd = tgt - 1
							while prevEnd > pc and not pcode[prevEnd] do prevEnd -= 1 end
							if prevEnd > pc and pcode[prevEnd].op == OP.JUMP then
								local j2tgt = jumpTarget(pcode[prevEnd])
								if j2tgt and j2tgt > prevEnd then
									local eSide = false
									local c3 = tgt
									while c3 < j2tgt do
										local j3 = pcode[c3]
										if j3 then
											if isStoreBodyOp(j3.op) or jumpTarget(j3) ~= nil then eSide = true; break end
											c3 += j3.size
										else
											c3 += 1
										end
									end
									if not eSide then
										valDiamJumps = valDiamJumps or {}
										valDiamJumps[prevEnd] = true
									end
								end
							end
						end
					end
					if not skipExprBr and not (valDiamJumps and valDiamJumps[pc]) then
						local jop, aTag, bTag, auxK = V15I.prodJumpDesc(pcode, pr, pc, ji, retParamIdx, capMap, jumpTgts)
						local isParam = (aTag == "p0" or aTag == "p1" or bTag == "p0" or bTag == "p1")
						if isParam then hasParamBr = true end
						evs[#evs + 1] = {
							kind = "br", pc = pc, op = jop, a = aTag, b = bTag, auxK = auxK,
							tgtPc = tgt, isBack = (tgt <= pc), isParam = isParam or nil,
						}
					end
				end
			end
			pc += ji.size
		else
			pc += 1
		end
	end
	if #evs == 0 then return nil end
	-- Resolve each jump event's target event index `tgtIdx` (`1 .. #evs + 1`) and detect `p1`-optional ranges.
	local nEv = #evs
	for i = 1, nEv do
		local ev = evs[i]
		if ev.kind == "br" then
			local ti = nEv + 1
			for j = 1, nEv do
				if evs[j].pc >= ev.tgtPc then ti = j; break end
			end
			ev.tgtIdx = ti
		end
	end
	-- Mark dead/empty forward jumps as `opt` (fixed point over `evs`):
	-- (1) `JUMP` right after `JUMPBACK` (`foldJumps`),
	-- (2) ANY forward `br` whose spanned events `[i+1 .. ev.tgtIdx-1]` are ALL `opt` (empty branch /
	--     no-op `r = r` / empty `k(expr)` callee, which Luau O2 eliminates when inlining!).
	for _ = 1, 3 do
		local changed = false
		for i = 1, nEv do
			local ev = evs[i]
			if ev.kind == "br" and not ev.isBack and not ev.opt then
				if ev.op == OP.JUMP and i > 1 and evs[i - 1].kind == "br" and evs[i - 1].op == OP.JUMPBACK then
					ev.opt = true; changed = true
				elseif ev.tgtIdx >= i + 1 and ev.tgtIdx <= nEv + 1 then
					local allOpt = true
					for j = i + 1, ev.tgtIdx - 1 do
						if not evs[j].opt then allOpt = false; break end
					end
					if allOpt then ev.opt = true; changed = true end
				end
			end
		end
		if not changed then break end
	end
	-- Record atomic param-tested branch blocks (`if z then A [else B] end`) instead of per-event `opt`
	-- so constant-folding of `p(note, true/false)` is strictly all-or-nothing (and if/else requires
	-- exactly one arm; closes Opus C39 F6b!).
	local pBlocks = nil
	if hasParamBr then
		for i = 1, nEv do
			local ev = evs[i]
			if ev.kind == "br" and ev.isParam and not ev.isBack then
				local ti = ev.tgtIdx
				local hasElse = (ti > i + 1 and ti <= nEv and evs[ti - 1].kind == "br" and evs[ti - 1].op == OP.JUMP and not evs[ti - 1].isBack)
				local endJ = hasElse and evs[ti - 1].tgtIdx or ti
				local endIdx = math.min(endJ - 1, nEv)
				if endIdx >= i then
					pBlocks = pBlocks or {}
					pBlocks[endIdx] = {
						brIdx = i,
						thenLo = i + 1,
						thenHi = hasElse and (ti - 2) or endIdx,
						elseLo = hasElse and ti or nil,
						elseHi = hasElse and endIdx or nil,
						hasElse = hasElse,
					}
				end
			end
		end
	end
	-- Build exact `reqKeys` over GUARANTEED (non-`opt`, non-`pBlock`) events so `addBwIx` hashes
	-- into the rarest guaranteed token (store key, outer-local target, or arithmetic K constant)
	-- -> strict O(1) lookup even when N distinct `bigWin` producers share every store key!
	local inPbEv = nil
	if pBlocks then
		inPbEv = {}
		for endIdx, pb in pBlocks do
			for j = pb.brIdx, endIdx do inPbEv[j] = true end
		end
	end
	reqKeys, nKeys = nil, 0
	for i = 1, nEv do
		local ev = evs[i]
		if not ev.opt and not (inPbEv and inPbEv[i]) then
			local t1, t2 = nil, nil
			if ev.kind == "st" then
				if (ev.op == OP.SETTABLEKS or ev.op == OP.SETGLOBAL) and ev.key ~= nil then
					t1 = "K:" .. tostring(ev.key)
				end
				if ev.valOp ~= nil and ev.valK ~= nil then
					t2 = "C:" .. ev.valK
				end
			elseif ev.kind == "om" then
				if ev.tgt ~= nil and ev.tgt ~= "*" then
					t1 = "M:" .. ev.tgt
				end
				local od = ev.omDesc
				if od and (od.kind == "bink" or od.kind == "rk") and od.k ~= nil then
					t2 = "C:" .. od.k
				end
			end
			if t1 then
				reqKeys = reqKeys or {}
				if not reqKeys[t1] then reqKeys[t1] = true; nKeys += 1 end
			end
			if t2 then
				reqKeys = reqKeys or {}
				if not reqKeys[t2] then reqKeys[t2] = true; nKeys += 1 end
			end
		end
	end
	-- Build unique signature over `evs` so identical producers collapse to 1 `min(cpc)` witness in `bwIx`.
	local sparts = {}
	for i = 1, nEv do
		local ev = evs[i]
		if ev.kind == "st" then
			sparts[#sparts + 1] = "S" .. ev.op .. ":" .. tostring(ev.key) .. "/" .. tostring(ev.tbl) .. "/" .. tostring(ev.val) .. "/" .. tostring(ev.valK)
		elseif ev.kind == "om" then
			local od = ev.omDesc
			local os = od and (od.kind .. ":" .. tostring(od.op) .. "/" .. tostring(od.val or od.b) .. "/" .. tostring(od.c or od.k or od.key)) or ""
			sparts[#sparts + 1] = "M:" .. tostring(ev.tgt) .. "(" .. os .. ")"
		else
			sparts[#sparts + 1] = "B" .. ev.op .. ":" .. tostring(ev.a) .. "/" .. tostring(ev.b) .. "/" .. tostring(ev.auxK) .. "->" .. tostring(ev.tgtIdx)
		end
	end
	return {
		evs = evs, reqKeys = reqKeys, nKeys = nKeys,
		pBlocks = pBlocks, lineSet = lineSet,
		sig = table.concat(sparts, ";"),
	}
end

function V15I.addBwIx(bwIx, pr)
	local bw = pr.bigWin
	local bestK, bestCnt = "*", math.huge
	local cnts = bwIx._c
	if not cnts then cnts = {}; bwIx._c = cnts end
	if bw.reqKeys and (bw.nKeys or 0) > 0 then
		for k in bw.reqKeys do
			local c = cnts[k] or 0
			if c < bestCnt then
				bestCnt, bestK = c, k
				if c == 0 then break end
			end
		end
	end
	local row = bwIx[bestK]
	if not row then row = {}; bwIx[bestK] = row end
	local sig = bw.sig or ""
	local cell = row[sig]
	if not cell then
		cell = { bw = bw }
		row[sig] = cell
		cnts[bestK] = (cnts[bestK] or 0) + 1
	end
	addWitnessMinCpc(cell, pr.po and 2 or 1, pr)
end

-- Fast O(1) token-set collector for `bwIx` prefilter (`<= 96` insns backward, ONCE per call site):
-- collects `"K:<key>"` (store keys), `"M:<tgt>"` (outer-local writes), and `"C:<ktag>"` (K/literal consts).
function V15I.scanCallerBwKeys(code, qK, ppc, dest)
	local seenK = nil
	local cur, steps = ppc, 0
	while cur >= 0 and steps < 96 do
		local j = code[cur]
		if j then
			local op = j.op
			if op == OP.RETURN or op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then break end
			if op == OP.CALL and j.a <= dest then break end
			steps += 1
			if op == OP.SETTABLEKS or op == OP.SETGLOBAL then
				local ck = qK and qK[j.aux]
				local kv = ck and ck.value
				if kv ~= nil then
					seenK = seenK or {}
					seenK["K:" .. tostring(kv)] = true
				end
			elseif op == OP.SETUPVAL then
				seenK = seenK or {}
				seenK["M:u:" .. j.b] = true
			else
				if V15I.ARITH_K_TO_R[op] then
					local kt = V15I.kTag(qK and qK[j.c])
					if kt then seenK = seenK or {}; seenK["C:" .. kt] = true end
				elseif op == OP.SUBRK or op == OP.DIVRK then
					local kt = V15I.kTag(qK and qK[j.b])
					if kt then seenK = seenK or {}; seenK["C:" .. kt] = true end
				elseif op == OP.LOADN or op == OP.LOADK or op == OP.LOADKX then
					local ct = loadConstTag(j, qK)
					if ct then seenK = seenK or {}; seenK["C:" .. ct] = true end
				end
				if jumpTarget(j) == nil then
					for _, w in writesOf(j) do
						if w < dest then
							seenK = seenK or {}
							seenK["M:r:" .. w] = true
							break
						end
					end
				end
			end
		end
		cur -= 1
	end
	return seenK
end

-- Check whether caller store `j` at `cur` matches `"st"` event `ev`.
function V15I.bwStoreMatches(ev, j, cur, code, qK, dest, retSrc, regSingleConst)
	if j.op ~= ev.op then return false end
	local pop = j.op
	if ev.key ~= nil and ev.key ~= "*" then
		if pop == OP.SETTABLEKS or pop == OP.SETGLOBAL then
			local ck = qK and qK[j.aux]
			if not (ck and ck.value == ev.key) then return false end
		elseif pop == OP.SETTABLEN then
			if j.c ~= ev.key then return false end
		elseif pop == OP.SETTABLE then
			if not V15I.storeOperandMatches(ev.key, ev.altKey, j.c, retSrc, dest, code, qK, cur, regSingleConst) then
				return false
			end
		end
	elseif ev.key == "*" and pop == OP.SETTABLE then
		if not V15I.callerIsComputedTemp(code, qK, cur, j.c, dest) then return false end
	end
	if ev.tbl ~= nil and ev.tbl ~= "*" then
		if not V15I.storeOperandMatches(ev.tbl, ev.altTbl, j.b, retSrc, dest, code, qK, cur, regSingleConst) then
			return false
		end
	elseif ev.tbl == "*" and pop ~= OP.SETGLOBAL then
		if not V15I.callerIsComputedTemp(code, qK, cur, j.b, dest) then return false end
	end
	if ev.val ~= nil and ev.val ~= "*" then
		if not V15I.storeOperandMatches(ev.val, ev.altVal, j.a, retSrc, dest, code, qK, cur, regSingleConst) then
			return false
		end
	elseif ev.valOp ~= nil then
		if not V15I.callerValOpMatches(code, qK, cur, j.a, dest, ev.valOp, ev.valK) then
			return false
		end
	elseif ev.val == "*" then
		if not V15I.callerIsComputedTemp(code, qK, cur, j.a, dest) then return false end
	end
	return true
end

-- True when caller jump `j` at `cur` is a non-control-flow expression jump (no-op `JUMP +0`,
-- 1-word `and`/`or` writing ONLY to the condition temp `j.a > dest`, compare-`LOADB` diamond,
-- `foldJumps`-redirected pure short-circuit `and`/`or`, or temp-only `if`-expression).
function V15I.isCallerExprJump(code, cur, j, dest)
	local op = j.op
	if op == OP.LOADB then return false end
	if op == OP.JUMP and j.d == 0 then return true end
	local nxtI = code[cur + j.size]
	if (op == OP.JUMPIF or op == OP.JUMPIFNOT) and j.d == 1
		and nxtI ~= nil and jumpTarget(nxtI) == nil and not isStoreBodyOp(nxtI.op) and nxtI.op ~= OP.CALL
		and j.a > dest and nxtI.a == j.a then
		return true
	end
	if V15I.isCmpLoadbJump(code, cur, j) then return true end
	local tgt = jumpTarget(j)
	if not tgt or tgt <= cur then return false end
	local c2 = cur + j.size
	local steps = 0
	while c2 < tgt and steps < 8 do
		local j2 = code[c2]
		if j2 then
			steps += 1
			if steps > 1 and (op == OP.JUMPIF or op == OP.JUMPIFNOT) and j2.op == OP.JUMP and jumpTarget(j2) == tgt then
				return true
			end
			if isStoreBodyOp(j2.op) or j2.op == OP.CALL or jumpTarget(j2) ~= nil then return false end
			for _, w in writesOf(j2) do
				if w <= dest then return false end
			end
			c2 += j2.size
		else
			c2 += 1
		end
	end
	return c2 >= tgt
end

-- Helper: true when caller event `ce` matches any store/om event in `evs[lo..hi]` (used by F6b
-- atomic param-block folding so a partial/flattened skipped-arm prefix like `t.a t.c B5` or
-- `A4 E3 B3` is rejected when folding `if z` to `false`!).
function V15I.bwEvInRange(st, ce, lo, hi)
	local evs = st.evs
	for k = lo, hi do
		local ev = evs[k]
		if ev.kind == "st" and ce.kind == "st" then
			if V15I.bwStoreMatches(ev, ce.ins, ce.pc, st.code, st.qK, st.dest, st.retSrc, st.regSingleConst) then
				return true
			end
		elseif ev.kind == "om" and ce.kind == "om" then
			if (ev.tgt == "*" or ev.tgt == ce.tgt)
				and V15I.bwOmMatches(ev.omDesc, ce.ins, ce.pc, st.code, st.qK, st.dest, st.retSrc, st.regSingleConst) then
				return true
			end
		end
	end
	return false
end

-- Module-level backtracking step for `V15I.bigWinMatches` (zero nested-closure allocation!).
function V15I.bwRecMatch(st, ei, ci, budget)
	local evs, nEv = st.evs, st.nEv
	local revEvs, nC = st.revEvs, st.nC
	local matchedPc = st.matchedPc
	local code, qK, ppc, dest, retSrc, regSingleConst = st.code, st.qK, st.ppc, st.dest, st.retSrc, st.regSingleConst
	if ei == 0 then
		local lastPc = matchedPc[nEv] or ppc
		for k = 1, nEv do
			local ev = evs[k]
			local mpc = matchedPc[k]
			if ev.kind == "br" and mpc ~= nil and not ev.isBack then
				local rawTgt = jumpTarget(code[mpc])
				if not rawTgt then return false end
				local fTgt = V15I.foldedJumpPc(code, rawTgt)
				local ti = ev.tgtIdx
				local nextPc = nil
				for t = ti, nEv do
					if matchedPc[t] ~= nil then nextPc = matchedPc[t]; break end
				end
				if nextPc == nil then
					if rawTgt <= lastPc and fTgt <= lastPc then return false end
				else
					local prevPc = nil
					for t = ti - 1, 1, -1 do
						if matchedPc[t] ~= nil then prevPc = matchedPc[t]; break end
					end
					local fNext = V15I.foldedJumpPc(code, nextPc)
					local okRaw = (rawTgt <= nextPc or rawTgt == fNext) and (prevPc == nil or rawTgt > prevPc)
					local okFold = (fTgt <= nextPc or fTgt == fNext) and (prevPc == nil or fTgt > prevPc)
					if not okRaw and not okFold then return false end
				end
			end
		end
		return true
	end
	-- Atomic param-branch jump-over rule (set when matching a constant-folded arm of `if z then A [else B] end`).
	local pbAct = st.pbAct and st.pbAct[ei] or nil
	if pbAct then
		if pbAct.forbidLo and ci <= nC and V15I.bwEvInRange(st, revEvs[ci], pbAct.forbidLo, pbAct.forbidHi) then
			return false
		end
		return V15I.bwRecMatch(st, pbAct.nextEi, ci, budget)
	end
	-- Atomic param-tested branch block ending at `ei` (Opus C39 F6b):
	-- (1) runtime branch kept (fall through), (2) folded truthy -> ALL of then-arm only,
	-- (3) folded falsy -> ALL of else-arm (for if/else) or NONE (for if-only), rejecting
	--     a caller prefix immediately preceding the folded block that belongs to the skipped arm!
	local pb = st.pBlocks and st.pBlocks[ei] or nil
	if pb and not st.inPb[ei] and budget > 0 then
		st.inPb[ei] = true
		-- Mode 1: runtime branch kept (full unelided block).
		if V15I.bwRecMatch(st, ei, ci, budget) then st.inPb[ei] = nil; return true end
		-- Mode 2: folded truthy -> then-arm only (`[pb.thenLo .. pb.thenHi]`, skip `pb.brIdx`).
		local savedBr = st.pbAct[pb.brIdx]
		st.pbAct[pb.brIdx] = { nextEi = pb.brIdx - 1 }
		local okT = (pb.thenHi >= pb.thenLo)
			and V15I.bwRecMatch(st, pb.thenHi, ci, budget - 1)
			or (pb.thenHi < pb.thenLo and V15I.bwRecMatch(st, pb.brIdx - 1, ci, budget - 1))
		st.pbAct[pb.brIdx] = savedBr
		if okT then st.inPb[ei] = nil; return true end
		-- Mode 3: folded falsy -> else-arm only (if `hasElse`) or empty (if no `else`),
		-- rejecting an immediately preceding caller event matching the skipped `then`-arm!
		if pb.hasElse then
			local jmpIdx = pb.elseLo - 1
			local savedJ = st.pbAct[jmpIdx]
			st.pbAct[jmpIdx] = { nextEi = pb.brIdx - 1, forbidLo = pb.thenLo, forbidHi = pb.thenHi }
			local okE = V15I.bwRecMatch(st, pb.elseHi, ci, budget - 1)
			st.pbAct[jmpIdx] = savedJ
			if okE then st.inPb[ei] = nil; return true end
		else
			if not (ci <= nC and pb.thenHi >= pb.thenLo and V15I.bwEvInRange(st, revEvs[ci], pb.thenLo, pb.thenHi)) then
				if V15I.bwRecMatch(st, pb.brIdx - 1, ci, budget - 1) then st.inPb[ei] = nil; return true end
			end
		end
		st.inPb[ei] = nil
		return false
	end
	local ev = evs[ei]
	if ci <= nC then
		local ce = revEvs[ci]
		if ev.kind == "st" and ce.kind == "st" then
			if V15I.bwStoreMatches(ev, ce.ins, ce.pc, code, qK, dest, retSrc, regSingleConst) then
				matchedPc[ei] = ce.pc
				if V15I.bwRecMatch(st, ei - 1, ci + 1, budget) then return true end
				matchedPc[ei] = nil
			end
		elseif ev.kind == "om" and ce.kind == "om" then
			if (ev.tgt == "*" or ev.tgt == ce.tgt)
				and V15I.bwOmMatches(ev.omDesc, ce.ins, ce.pc, code, qK, dest, retSrc, regSingleConst) then
				matchedPc[ei] = ce.pc
				if V15I.bwRecMatch(st, ei - 1, ci + 1, budget) then return true end
				matchedPc[ei] = nil
			end
		elseif ev.kind == "br" and ce.kind == "br" then
			if V15I.callerJumpMatches(ev.op, ev.a, ev.b, ev.auxK, ce.ins, ce.pc, code, qK, dest, retSrc, regSingleConst) then
				matchedPc[ei] = ce.pc
				if V15I.bwRecMatch(st, ei - 1, ci + 1, budget) then return true end
				matchedPc[ei] = nil
			end
		end
	end
	if ev.opt and budget > 0 then
		matchedPc[ei] = nil
		if V15I.bwRecMatch(st, ei - 1, ci, budget - 1) then return true end
	end
	return false
end

-- Exact contiguous reverse event-sequence matcher for `bigWin` (`33..80`-word branchy non-CALL producers,
-- Opus C39 F1): verifies every store `(op, key, tbl, val, valOp/valK)`, every outer-local mutation `tgt`,
-- every control-flow jump `(op, a, b, auxK, tgtIdx)`, and rejects ANY extraneous store, outer-local write,
-- or control-flow jump inside the producer body window!
function V15I.bigWinMatches(bw, code, qK, ppc, dest, retSrc, qLines, regSingleConst)
	if not bw then return true end
	local evs = bw.evs
	if not evs then return true end
	local nEv = #evs
	local lineSet = bw.lineSet
	local revEvs = {}
	local cur, steps = ppc, 0
	local maxEvs = nEv + 8
	while cur >= 0 and steps < 96 and #revEvs < maxEvs do
		local j = code[cur]
		if j then
			if qLines and lineSet then
				local cln = qLines[cur]
				if cln ~= nil and not lineSet[cln] then break end
			end
			local op = j.op
			if op == OP.RETURN or op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then break end
			if op == OP.CALL and j.a <= dest then break end
			steps += 1
			if op == OP.SETTABLEKS or op == OP.SETGLOBAL or op == OP.SETTABLEN or op == OP.SETTABLE then
				revEvs[#revEvs + 1] = { kind = "st", pc = cur, ins = j }
			elseif op == OP.SETUPVAL then
				revEvs[#revEvs + 1] = { kind = "om", pc = cur, ins = j, tgt = "u:" .. j.b }
			elseif op == OP.LOADB and (j.c or 0) == 1 then
				-- Compare-`LOADB a, 0, 1` skips 1 insn (`jumpTarget ~= nil`), NOT a control-flow jump
				-- and NOT a second outer-local mutation (the paired `LOADB a, 1, 0` records the single `om`).
			elseif jumpTarget(j) ~= nil then
				if not V15I.isCallerExprJump(code, cur, j, dest) then
					revEvs[#revEvs + 1] = { kind = "br", pc = cur, ins = j, tgt = jumpTarget(j) }
				end
			else
				local wOut = nil
				for _, w in writesOf(j) do
					if w == dest then wOut = -1; break end
					if w < dest then wOut = w; break end
				end
				if wOut == -1 then break end
				if wOut ~= nil then
					revEvs[#revEvs + 1] = { kind = "om", pc = cur, ins = j, tgt = "r:" .. wOut }
				end
			end
		end
		cur -= 1
	end
	local nC = #revEvs
	if nC == 0 then return false end
	return V15I.bwRecMatch({
		evs = evs, nEv = nEv, revEvs = revEvs, nC = nC, matchedPc = {},
		pBlocks = bw.pBlocks, inPb = {}, pbAct = {},
		code = code, qK = qK, ppc = ppc, dest = dest, retSrc = retSrc, regSingleConst = regSingleConst,
	}, nEv, 1, 16)
end

function V15I.matchBwIx(bwIx, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo, bwState)
	if not bwIx then return nil end
	if not bwState.done then
		bwState.done = true
		bwState.k = V15I.scanCallerBwKeys(code, qK, ppc, dest)
	end
	local seenK = bwState.k
	if seenK then
		for k in seenK do
			local row = bwIx[k]
			if row then
				for _, cell in row do
					local c1 = cell[1]
					if c1 and ppc > (c1.cpc or -1)
						and V15I.bigWinMatches(cell.bw, code, qK, ppc, dest, retSrc, qLines, regSingleConst) then
						return c1
					end
					if allowPo then
						local c2 = cell[2]
						if c2 and ppc > (c2.cpc or -1)
							and V15I.bigWinMatches(cell.bw, code, qK, ppc, dest, retSrc, qLines, regSingleConst) then
							return c2
						end
					end
				end
			end
		end
	end
	local starRow = bwIx["*"]
	if starRow then
		for _, cell in starRow do
			local c1 = cell[1]
			if c1 and ppc > (c1.cpc or -1)
				and V15I.bigWinMatches(cell.bw, code, qK, ppc, dest, retSrc, qLines, regSingleConst) then
				return c1
			end
			if allowPo then
				local c2 = cell[2]
				if c2 and ppc > (c2.cpc or -1)
					and V15I.bigWinMatches(cell.bw, code, qK, ppc, dest, retSrc, qLines, regSingleConst) then
					return c2
				end
			end
		end
	end
	return nil
end

-- Verify a `CALL`-result outer-local mutation (`n = G2(m)` / `n = h(m)` / `n = s:upper()` / `n = tostring(1)`):
-- checks exact target `r:<prev.a>`, callee tag/method name, `call.b`, and ALL args `1..min(b-1, 4)`!
function V15I.callMutMatches(pr, code, qK, ppc, prev, dest, retSrc, regSingleConst)
	local cms = pr.callMuts
	if not cms then return false end
	local rtag = "r:" .. prev.a
	local cpc = ppc - 1
	while cpc >= 0 and not code[cpc] do cpc -= 1 end
	if cpc < 0 then return false end
	local callI = code[cpc]
	if callI.op ~= OP.CALL or callI.a ~= prev.b then return false end
	local cbase, cb = callI.a, callI.b
	local calleeTag, methName, recvReg = nil, nil, nil
	local p2 = cpc - 1
	local steps = 0
	while p2 >= 0 and steps < 8 do
		local j = code[p2]
		if j then
			if jumpTarget(j) ~= nil then break end
			steps += 1
			if j.op == OP.NAMECALL and j.a == cbase then
				local ck = qK and qK[j.aux]
				methName = ck and ck.value or "*"
				recvReg = j.b
				break
			elseif j.a == cbase then
				if j.op == OP.MOVE then
					calleeTag = "r:" .. j.b
				elseif j.op == OP.GETUPVAL then
					calleeTag = "u:" .. j.b
				else
					calleeTag = loadConstTag(j, qK) or "*"
				end
				break
			end
		end
		p2 -= 1
	end
	for i = 1, #cms do
		local cm = cms[i]
		if cm.tgt == rtag and cm.b == cb then
			if cm.meth ~= nil then
				if methName == cm.meth then
					local recvOk = (cm.recv == nil or cm.recv == "*" or recvReg == nil
						or V15I.storeOperandMatches(cm.recv, nil, recvReg, retSrc, dest, code, qK, p2, regSingleConst))
					if recvOk then
						local argsOk = true
						if cm.args then
							for ai = 1, #cm.args do
								local wantA = cm.args[ai]
								if wantA ~= nil and wantA ~= "*"
									and not V15I.storeOperandMatches(wantA, nil, cbase + 1 + ai, retSrc, dest, code, qK, cpc, regSingleConst) then
									argsOk = false; break
								end
							end
						end
						if argsOk then return true end
					end
				end
			else
				local calOk = (cm.callee == nil or cm.callee == "*" or calleeTag == cm.callee)
				if calOk then
					local argsOk = true
					if cm.arg1 ~= nil and cm.arg1 ~= "*" and cb > 1 then
						if not V15I.storeOperandMatches(cm.arg1, cm.altArg1, cbase + 1, retSrc, dest, code, qK, cpc, regSingleConst) then
							argsOk = false
						end
					end
					if argsOk and cm.args then
						for ai = 1, #cm.args do
							local wantA = cm.args[ai]
							if wantA ~= nil and wantA ~= "*"
								and not V15I.storeOperandMatches(wantA, nil, cbase + 1 + ai, retSrc, dest, code, qK, cpc, regSingleConst) then
								argsOk = false; break
							end
						end
					end
					if argsOk then return true end
				end
			end
		end
	end
	return false
end

-- Find an unconditional preceding store (`SETTABLEKS`/`SETGLOBAL`/`SETTABLEN`/`SETTABLE`) before
-- `stopPc` in producer `pr` (stops on any branch/jump-target so branched stores aren't falsely required;
-- closes Opus C39b `OC39b_B5_orr_1l_exactNP_x20` where `t.b=k` precedes `n = q or r`!).
function V15I.prodPrevStoreBefore(pcode, pr, stopPc, jumpTgts)
	local cur = stopPc - 1
	while cur >= 0 do
		if jumpTgts and jumpTgts[cur] then return nil end
		local j = pcode[cur]
		if j then
			local jop = j.op
			if jumpTarget(j) ~= nil then return nil end
			if jop == OP.SETTABLEKS or jop == OP.SETGLOBAL then
				local pk = pr.k and pr.k[j.aux]
				return { op = jop, key = pk and pk.value or nil }
			elseif jop == OP.SETTABLEN then
				return { op = jop, key = j.c }
			elseif jop == OP.SETTABLE then
				return { op = jop, key = nil }
			end
		end
		cur -= 1
	end
	return nil
end

function V15I.callerHasPrevStore(prevSt, code, qK, startPc, dest)
	if not prevSt then return true end
	local cur, steps = startPc - 1, 0
	while cur >= 0 and steps < 14 do
		local j = code[cur]
		if j then
			local jop = j.op
			if jop == OP.RETURN or jop == OP.NEWCLOSURE or jop == OP.DUPCLOSURE then return false end
			if jop == OP.CALL and j.a <= dest then return false end
			if jop == prevSt.op then
				if prevSt.key == nil then return true end
				if jop == OP.SETTABLEKS or jop == OP.SETGLOBAL then
					local ck = qK and qK[j.aux]
					if ck and ck.value == prevSt.key then return true end
				elseif jop == OP.SETTABLEN then
					if j.c == prevSt.key then return true end
				end
			end
			steps += 1
		end
		cur -= 1
	end
	return false
end

-- Check whether caller has a guarding jump matching `gBr` immediately before an `outerLogicMuts` /
-- `outerMoveMuts` / `msEnds` block (walking back past <= 3 pure setup MOVEs/GETUPVALs; closes Opus C39 F2!).
function V15I.callerHasGuardBr(gBr, code, qK, startPc, dest, retSrc, regSingleConst)
	if not gBr then return true end
	local cur, steps = startPc - 1, 0
	while cur >= 0 and steps < 5 do
		local j = code[cur]
		if j then
			local jop = j.op
			if jumpTarget(j) ~= nil then
				return V15I.callerJumpMatches(gBr.op, gBr.a, gBr.b, gBr.auxK, j, cur, code, qK, dest, retSrc, regSingleConst)
			end
			if jop ~= OP.MOVE and jop ~= OP.GETUPVAL and jop ~= OP.LOADN and jop ~= OP.LOADK and jop ~= OP.LOADB and jop ~= OP.LOADNIL then
				return false
			end
			steps += 1
		end
		cur -= 1
	end
	return false
end

-- Check whether `prev` (writing an outer local `prev.a < dest`) matches a recorded `SETUPVAL`-lowered
-- outer-local mutation on producer `pr` (`n = f(m)`, `n = r or f(m)`, `n = G2(m)`, `c = n + 1`, etc.).
function V15I.outerMutMatches(pr, pop, prev, code, qK, ppc, dest, retSrc, regSingleConst)
	local muts = pr.outerMuts
	if not muts then return false end
	local rtag = "r:" .. prev.a
	if not muts[rtag] then return false end
	if pop == OP.MOVE then
		local p2 = ppc - 1
		while p2 >= 0 and not code[p2] do p2 -= 1 end
		if p2 >= 0 and code[p2].op == OP.CALL and code[p2].a == prev.b then
			return V15I.callMutMatches(pr, code, qK, ppc, prev, dest, retSrc, regSingleConst)
		end
		local msrcs = pr.outerMoveMuts and pr.outerMoveMuts[rtag]
		if not msrcs then return false end
		for i = 1, #msrcs do
			local ms = msrcs[i]
			local srcOk = (ms.src == "*" or V15I.storeOperandMatches(ms.src, nil, prev.b, retSrc, dest, code, qK, ppc, regSingleConst))
			if srcOk
				and V15I.callerHasGuardBr(ms.gBr, code, qK, ppc, dest, retSrc, regSingleConst)
				and V15I.callerHasPrevStore(ms.prevSt, code, qK, ppc, dest) then
				return true
			end
		end
		return false
	end
	if pr.bodyOps and pr.bodyOps[pop] then return true end
	if (pop == OP.OR or pop == OP.AND) and pr.outerLogicMuts then
		local lms = pr.outerLogicMuts[rtag]
		if lms then
			for i = 1, #lms do
				local lm = lms[i]
				if lm.op == pop then
					local bOk = (lm.b == nil or lm.b == "*")
						or V15I.storeOperandMatches(lm.b, nil, prev.b, retSrc, dest, code, qK, ppc, regSingleConst)
					if bOk then
						local cOk = (lm.c == nil or lm.c == "*")
							or V15I.storeOperandMatches(lm.c, nil, prev.c, retSrc, dest, code, qK, ppc, regSingleConst)
						if cOk
							and V15I.callerHasGuardBr(lm.gBr, code, qK, ppc, dest, retSrc, regSingleConst)
							and V15I.callerHasPrevStore(lm.prevSt, code, qK, ppc, dest) then
							return true
						end
					end
				end
			end
		end
	end
	return false
end

-- Surgical handler for `OC38b_MS` empty-callee `CONTRACT` shapes (`k(m == r)`, `k(k())`,
-- `if m == r then k(r) end`): verifies exact preceding compare jump (and outer guard jump!) on
-- `LOADB`/`LOADNIL` as well as exact compare-jump operands when the jump lands directly on `pc`!
function V15I.msEndMatches(pr, pop, prev, code, qK, pc, ppc, dest, retSrc, regSingleConst)
	local ms = pr.msEnds
	if not ms then return false end
	for i = 1, #ms do
		local m = ms[i]
		if m.op == pop then
			if pop == OP.LOADB then
				if prev.a > dest and prev.b == m.b and (prev.c or 0) == m.c then
					local p2 = ppc - 1
					while p2 >= 0 and not code[p2] do p2 -= 1 end
					if p2 >= 0 and code[p2].op == OP.LOADB and code[p2].a == prev.a and (code[p2].c or 0) == 1 then
						if m.cmpOp == nil then return true end
						local p3 = p2 - 1
						while p3 >= 0 and not code[p3] do p3 -= 1 end
						if p3 >= 0 and V15I.callerJumpMatches(m.cmpOp, m.cmpA, m.cmpB, m.cmpAuxK, code[p3], p3, code, qK, dest, retSrc, regSingleConst)
							and V15I.callerHasGuardBr(m.gBr, code, qK, p3, dest, retSrc, regSingleConst) then
							return true
						end
					end
				end
			elseif pop == OP.LOADNIL then
				if prev.a > dest then
					if m.cmpOp == nil then return true end
					local p2 = ppc - 1
					while p2 >= 0 and not code[p2] do p2 -= 1 end
					if p2 >= 0 and V15I.callerJumpMatches(m.cmpOp, m.cmpA, m.cmpB, m.cmpAuxK, code[p2], p2, code, qK, dest, retSrc, regSingleConst) then
						return true
					end
				end
			elseif m.isCmpJump then
				if jumpTarget(prev) == pc
					and V15I.callerJumpMatches(m.op, m.a, m.b, m.auxK, prev, ppc, code, qK, dest, retSrc, regSingleConst) then
					return true
				end
			end
		end
	end
	return false
end

local function storeDescMatches(sd, pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx)
	if not forDirectCall then
		return V15I.extraOpsMatch(sd.extra, code, sizecode, qK, pc, insSize, dest, retSrc, iln, qLines, false, sx)
	end
	if sd.key ~= nil and sd.key ~= "*" then
		if pop == OP.SETTABLEKS or pop == OP.SETGLOBAL then
			local ck = qK and qK[prev.aux]
			local cv = ck and ck.value
			if cv ~= sd.key then return false end
		elseif pop == OP.SETTABLEN then
			if prev.c ~= sd.key then return false end
		elseif pop == OP.SETUPVAL then
			if ("u:" .. prev.b) ~= sd.key then return false end
		elseif pop == OP.SETTABLE then
			if not V15I.storeOperandMatches(sd.key, sd.altKey, prev.c, retSrc, dest, code, qK, ppc, regSingleConst) then
				return false
			end
		end
	end
	if sd.tbl ~= nil and sd.tbl ~= "*" then
		if not V15I.storeOperandMatches(sd.tbl, sd.altTbl, prev.b, retSrc, dest, code, qK, ppc, regSingleConst) then
			return false
		end
	end
	if sd.val ~= nil and sd.val ~= "*" then
		if not V15I.storeOperandMatches(sd.val, sd.altVal, prev.a, retSrc, dest, code, qK, ppc, regSingleConst) then
			return false
		end
	end
	if not V15I.extraOpsMatch(sd.extra, code, sizecode, qK, pc, insSize, dest, retSrc, iln, qLines, true, sx) then
		return false
	end
	return true
end

local function prodAllowsStore(pr, pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx)
	if pr.lastOps and not pr.lastOps[pop] then
		return false
	end
	local sds = pr.lastStores and pr.lastStores[pop]
	if sds then
		for i = 1, #sds do
			if storeDescMatches(sds[i], pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx) then
				return true
			end
		end
		return false
	end
	if forDirectCall and pr.lastStoreParam and pr.lastStoreParam[pop]
		and not (pr.lastStoreNonParam and pr.lastStoreNonParam[pop]) then
		return retSrc ~= nil and prev.a == retSrc
	end
	return true
end

-- Shared destination-lifetime validation for `isElevatedRetWrite` (Astra R4/B42 + Bucket 7 VW3 fix):
-- stops at a prior `CALL` with `c == 1` (`OV12_N2_twin_pure_*`), skips `MOVE retSrc, dest`
-- (`retSrc > dest`, `h = pb(h)` self-reassignment), AND stops on line change (`qLines[cur] ~= pln`
-- and `~= iln`, Astra B42) EXCEPT when `j` is a temp-only foreign-line `MOVE`/`GETUPVAL` into `> dest`
-- (e.g. an inlined `f(q and r)`'s `L2: MOVE A=15, B=16` inside `L3`, which must not hide `L3: MOVE A=14, B=11`
-- clobbering `dest = 14` in `OC38_VW3_*_wcall_x20`!).
local function destLifetimeClean(code, ppc, dest, retSrc, qLines, pln, iln)
	local cur, steps = ppc, 0
	while cur >= 0 and steps < 8 do
		local j = code[cur]
		if j then
			if cur < ppc and qLines then
				local cln = qLines[cur]
				if cln ~= nil and cln ~= pln and cln ~= iln then
					if not ((j.op == OP.MOVE or j.op == OP.GETUPVAL) and j.a > dest) then
						break
					end
				end
			end
			steps += 1
			if cur < ppc and j.op == OP.CALL and j.c == 1 then
				break
			end
			if not (retSrc ~= nil and retSrc > dest and j.op == OP.MOVE and j.a == retSrc and j.b == dest) then
				local rds, wrs = readsWrites(j)
				for _, r in rds do if r == dest then return false end end
				local wroteLe = false
				for _, w in wrs do
					if w == dest then return false end
					if w < dest then wroteLe = true end
				end
				if wroteLe or j.op == OP.DUPCLOSURE or j.op == OP.NEWCLOSURE or j.op == OP.CAPTURE
					or jumpTarget(j) ~= nil then
					break
				end
			end
		end
		cur -= 1
	end
	return true
end

-- Check whether an observable `GETTABLE*`/`GETIMPORT` body read `prev` at `ppc` is corroborated as
-- the final op of an inlined producer body (B33/B37/B43 + Opus C30 narrowed diff): uses individual
-- producer `sp.isSingleLine` (never a merged span's `lo == hi`, Astra B43!) and accepts both MOVE
-- and GETUPVAL returns (Sonnet v14b issue 1).
local function isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, sp, qLines, dest, srcKind)
	if (ins.op ~= OP.MOVE and ins.op ~= OP.GETUPVAL) or code[ppc].a <= dest then
		return false
	end
	local isSgl = sp.isSingleLine or (sp.lo == sp.hi)
	local nxt = code[pc + ins.size]
	local nln = nxt and qLines[pc + ins.size] or nil
	if (nln ~= nil and nln ~= iln) or (isSgl and iln ~= nil and (nxt == nil or nln ~= iln)) then
		return true
	end
	local p2 = ppc - 1
	while p2 >= 0 and not code[p2] do p2 -= 1 end
	local j2 = p2 >= 0 and code[p2] or nil
	if j2 and qLines[p2] == pln and not isNonBodyOp(j2.op, false) and jumpTarget(j2) == nil
		and (not sp.bodyOps or sp.bodyOps[j2.op])
		and isPrevElevated(j2, j2.op, dest, ins.op == OP.MOVE and ins.b or nil, srcKind) then
		return true
	end
	if isSgl and iln ~= nil and iln == pln then
		return true
	end
	return false
end

-- Bounded forward CFG verification for branching argument expressions (Astra B41 `b38_branch_arg`,
-- e.g. `p(note)(1, if x.a then 1 else 3)`): starting at `startPc` (when `b` is a conditional jump
-- before `CALL dest`), verifies every forward path (bounded to <= 32 steps / acyclic forward jumps)
-- reaches `CALL dest` without clobbering `dest` or hitting `RETURN`.
local function b38BranchReachesCall(code, sizecode, sx, startPc, dest)
	local visited = {}
	local stack = { startPc }
	local seenCall, steps = false, 0
	while #stack > 0 do
		local cur = table.remove(stack)
		if visited[cur] then continue end
		visited[cur] = true
		steps += 1
		if steps > 32 then return false end
		local e = firstGe(sx.w[dest], cur)
		local b = firstGe(sx.bar, cur)
		if e ~= nil and (b == nil or e < b) then
			local sj = code[e]
			if sj.op == OP.CALL and sj.a == dest then
				seenCall = true
				continue
			end
			return false
		end
		if not b then return false end
		local bj = code[b]
		if bj.op == OP.RETURN then return false end
		local tgt = jumpTarget(bj)
		if not tgt or tgt <= b or tgt >= sizecode then return false end
		local op = bj.op
		if op == OP.JUMP or op == OP.JUMPBACK or op == OP.JUMPX then
			stack[#stack + 1] = tgt
		else
			local fall = b + bj.size
			if fall >= sizecode then return false end
			stack[#stack + 1] = tgt
			stack[#stack + 1] = fall
		end
	end
	return seenCall
end

local function addStoreWitness(stIdx, key, tblTag, valTag, sd, po, pr)
	local kslot = stIdx[key]
	if not kslot then kslot = {}; stIdx[key] = kslot end
	local tslot = kslot[tblTag]
	if not tslot then tslot = {}; kslot[tblTag] = tslot end
	local vslot = tslot[valTag]
	if not vslot then vslot = {}; tslot[valTag] = vslot end
	if sd and sd.extra ~= nil then
		local byEx = vslot.byEx
		if not byEx then byEx = {}; vslot.byEx = byEx end
		V15I.addExtraIx(byEx, sd, po, pr)
	elseif pr.bigWin then
		local bwIx = vslot.bwIx
		if not bwIx then bwIx = {}; vslot.bwIx = bwIx end
		V15I.addBwIx(bwIx, pr)
	else
		addWitnessMinCpc(vslot, po and 2 or 1, pr)
	end
end

function V15I.addStoreWitnessWithAlts(stIdx, sd, po, pr)
	local k1 = sd.key ~= nil and sd.key or "*"
	local t1 = sd.tbl or "*"
	local v1 = sd.val or "*"
	addStoreWitness(stIdx, k1, t1, v1, sd, po, pr)
	if sd.altKey then
		for ak in sd.altKey do
			addStoreWitness(stIdx, ak, t1, v1, sd, po, pr)
		end
	end
	if sd.altTbl then
		for at in sd.altTbl do
			addStoreWitness(stIdx, k1, at, v1, sd, po, pr)
		end
	end
	if sd.altVal then
		for av in sd.altVal do
			addStoreWitness(stIdx, k1, t1, av, sd, po, pr)
			if sd.altKey then
				for ak in sd.altKey do
					addStoreWitness(stIdx, ak, t1, av, sd, po, pr)
				end
			end
		end
	end
end

function V15I.matchCellRow(row, allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, forDirectCall, sx)
	if not row then return nil end
	for _, cell in row do
		local cand = cell[1]
		if cand and ppc > (cand.cpc or -1)
			and (not cand.bigWin or V15I.bigWinMatches(cand.bigWin, code, qK, ppc, dest, retSrc, qLines, regSingleConst))
			and (forDirectCall and storeDescMatches(cell.sd, pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, true, regSingleConst, sx)
				or (not forDirectCall and V15I.extraOpsMatch(cell.sd.extra, code, sizecode, qK, pc, insSize, dest, retSrc, iln, qLines, false, sx))) then
			return cand
		end
		if allowPo then
			local cand2 = cell[2]
			if cand2 and ppc > (cand2.cpc or -1)
				and (not cand2.bigWin or V15I.bigWinMatches(cand2.bigWin, code, qK, ppc, dest, retSrc, qLines, regSingleConst))
				and (forDirectCall and storeDescMatches(cell.sd, pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, true, regSingleConst, sx)
					or (not forDirectCall and V15I.extraOpsMatch(cell.sd.extra, code, sizecode, qK, pc, insSize, dest, retSrc, iln, qLines, false, sx))) then
				return cand2
			end
		end
	end
	return nil
end

function V15I.matchStoreSlot(vslot, allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, cExOps, bwState, sx)
	local c1 = vslot[1]
	if c1 and ppc > (c1.cpc or -1) then return c1 end
	if allowPo then
		local c2 = vslot[2]
		if c2 and ppc > (c2.cpc or -1) then return c2 end
	end
	if vslot.bwIx then
		local hit = V15I.matchBwIx(vslot.bwIx, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo, bwState)
		if hit then return hit end
	end
	if vslot.byEx and cExOps then
		local hit = V15I.matchExtraIx(vslot.byEx, cExOps, allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, true, sx)
		if hit then return hit end
	end
	return nil
end

local function matchStoreWitness(stIdx, pop, prev, code, sizecode, pc, insSize, ppc, qK, dest, retSrc, iln, qLines, regSingleConst, allowPo, sx)
	if not stIdx then return nil end
	local ck1, ck2, kP0, kP1, kGt = nil, nil, false, false, false
	if pop == OP.SETTABLEKS or pop == OP.SETGLOBAL then
		local ck = qK and qK[prev.aux]
		ck1 = ck and ck.value
	elseif pop == OP.SETTABLEN then
		ck1 = prev.c
	elseif pop == OP.SETUPVAL then
		ck1 = "u:" .. prev.b
	elseif pop == OP.SETTABLE then
		ck1, ck2, kGt = V15I.callerRegSrc(code, qK, ppc, prev.c, dest)
		if prev.c <= dest then
			if string.sub(ck1, 1, 2) ~= "r:" then ck1 = nil end
			if ck2 and string.sub(ck2, 1, 2) ~= "r:" then ck2 = nil end
		end
		kP0 = retSrc ~= nil and prev.c == retSrc
		kP1 = (prev.c > dest and kGt) or (prev.c < dest and (not regSingleConst or regSingleConst[prev.c] == nil) and ck1 ~= nil and string.sub(ck1, 1, 2) == "r:")
	end
	local ct1, ct2, tP0, tP1, tGt = nil, nil, false, false, false
	if pop == OP.SETTABLEKS or pop == OP.SETTABLE or pop == OP.SETTABLEN then
		ct1, ct2, tGt = V15I.callerRegSrc(code, qK, ppc, prev.b, dest)
		if prev.b <= dest then
			if string.sub(ct1, 1, 2) ~= "r:" then ct1 = nil end
			if ct2 and string.sub(ct2, 1, 2) ~= "r:" then ct2 = nil end
		end
		tP0 = retSrc ~= nil and prev.b == retSrc
		tP1 = (prev.b > dest and tGt) or (prev.b < dest and (not regSingleConst or regSingleConst[prev.b] == nil) and ct1 ~= nil and string.sub(ct1, 1, 2) == "r:")
	end
	local cv1, cv2, vGt = V15I.callerRegSrc(code, qK, ppc, prev.a, dest)
	if prev.a <= dest then
		if string.sub(cv1, 1, 2) ~= "r:" then cv1 = nil end
		if cv2 and string.sub(cv2, 1, 2) ~= "r:" then cv2 = nil end
	end
	local vP0 = retSrc ~= nil and prev.a == retSrc
	local vP1 = (prev.a > dest and vGt) or (prev.a < dest and (not regSingleConst or regSingleConst[prev.a] == nil) and cv1 ~= nil and string.sub(cv1, 1, 2) == "r:")
	local cExOps = V15I.callerExtraOps(code, sizecode, qK, pc, insSize, dest, retSrc)
	local bwState = {}
	local isSettable = (pop == OP.SETTABLE)
	local k1 = ck1 ~= nil and stIdx[ck1] or nil
	local k2 = (ck2 ~= nil and ck2 ~= ck1) and stIdx[ck2] or nil
	local k3 = (isSettable and kP0) and stIdx["p0"] or nil
	local k4 = (isSettable and kP1) and stIdx["p1"] or nil
	local k5 = stIdx["*"]
	for ki = 1, 5 do
		local kslot = ki == 1 and k1 or (ki == 2 and k2 or (ki == 3 and k3 or (ki == 4 and k4 or k5)))
		if kslot then
			local t1 = ct1 and kslot[ct1] or nil
			local t2 = (ct2 and ct2 ~= ct1) and kslot[ct2] or nil
			local t3 = tP0 and kslot["p0"] or nil
			local t4 = tP1 and kslot["p1"] or nil
			local t5 = kslot["*"]
			for ti = 1, 5 do
				local tslot = ti == 1 and t1 or (ti == 2 and t2 or (ti == 3 and t3 or (ti == 4 and t4 or t5)))
				if tslot then
					local v1 = cv1 and tslot[cv1] or nil
					local v2 = (cv2 and cv2 ~= cv1) and tslot[cv2] or nil
					local v3 = vP0 and tslot["p0"] or nil
					local v4 = vP1 and tslot["p1"] or nil
					local v5 = tslot["*"]
					for vi = 1, 5 do
						local vslot = vi == 1 and v1 or (vi == 2 and v2 or (vi == 3 and v3 or (vi == 4 and v4 or v5)))
						if vslot then
							local hit = V15I.matchStoreSlot(vslot, allowPo, ppc, pop, prev, code, sizecode, pc, insSize, qK, dest, retSrc, iln, qLines, regSingleConst, cExOps, bwState, sx)
							if hit then return hit end
						end
					end
				end
			end
		end
	end
	return nil
end

local function addSmallOpWitness(b, pr, isStore, isRead)
	local po = pr.po and true or false
	if isStore then
		local stIdx = b.st
		if not stIdx then stIdx = {}; b.st = stIdx end
		local sds = pr.lastStores and pr.lastStores[b.op]
		if sds then
			local hasPlainAlias = false
			for i = 1, #sds do
				local sd = sds[i]
				V15I.addStoreWitnessWithAlts(stIdx, sd, po, pr)
				if sd.extra then
					local we = b.wEx
					if not we then we = {}; b.wEx = we end
					V15I.addExtraIx(we, sd, po, pr)
				else
					hasPlainAlias = true
				end
			end
			if hasPlainAlias then
				if pr.bigWin then
					local bwIx = b.wBwIx
					if not bwIx then bwIx = {}; b.wBwIx = bwIx end
					V15I.addBwIx(bwIx, pr)
				else
					addWitnessMinCpc(b.w, po and 2 or 1, pr)
				end
			end
		else
			if pr.bigWin then
				local bwIx = b.wBwIx
				if not bwIx then bwIx = {}; b.wBwIx = bwIx end
				V15I.addBwIx(bwIx, pr)
			else
				addWitnessMinCpc(b.w, po and 2 or 1, pr)
			end
			local paramOnly = pr.lastStoreParam and pr.lastStoreParam[b.op]
				and not (pr.lastStoreNonParam and pr.lastStoreNonParam[b.op])
			addStoreWitness(stIdx, "*", "*", paramOnly and "p0" or "*", nil, po, pr)
		end
	elseif isRead then
		if pr.isSingleLine then
			addWitnessMinCpc(b.w, po and 2 or 1, pr)
		else
			addWitnessMinCpc(b.w, po and 4 or 3, pr)
			if pr.bodyOps then
				local bj2 = b.byJ2
				if not bj2 then bj2 = {}; b.byJ2 = bj2 end
				for j2op in pr.bodyOps do
					local row = bj2[j2op]
					if not row then row = {}; bj2[j2op] = row end
					addWitnessMinCpc(row, po and 2 or 1, pr)
				end
			else
				addWitnessMinCpc(b.w, po and 6 or 5, pr)
			end
		end
	else
		if pr.bigWin then
			local bwIx = b.wBwIx
			if not bwIx then bwIx = {}; b.wBwIx = bwIx end
			V15I.addBwIx(bwIx, pr)
		else
			addWitnessMinCpc(b.w, po and 2 or 1, pr)
		end
	end
end

-- O(1) keyed outer-mutation index per `(rtag)` inside `smallLineIx` (prevents O(N^2) on `adv_callMut`
-- and `vdm_qd` when N distinct same-line producers mutate the same outer local `n`!).
function V15I.addOuterMutIx(omByReg, pr)
	local poKey = pr.po and 2 or 1
	for rtag in pr.outerMuts do
		local ent = omByReg[rtag]
		if not ent then ent = {}; omByReg[rtag] = ent end
		if pr.bigWin then
			local bwIx = ent.bwIx
			if not bwIx then bwIx = {}; ent.bwIx = bwIx end
			V15I.addBwIx(bwIx, pr)
		else
			if pr.outerMoveMuts and pr.outerMoveMuts[rtag] then
				ent.moveByS = ent.moveByS or {}
				local msrcs = pr.outerMoveMuts[rtag]
				for i = 1, #msrcs do
					local ms = msrcs[i]
					local sk = ms.src or "*"
					local row = ent.moveByS[sk]
					if not row then row = {}; ent.moveByS[sk] = row end
					local gsig = (ms.gBr and (tostring(ms.gBr.op) .. ":" .. tostring(ms.gBr.a) .. "/" .. tostring(ms.gBr.b) .. "/" .. tostring(ms.gBr.auxK)) or "")
						.. "|" .. (ms.prevSt and (tostring(ms.prevSt.op) .. ":" .. tostring(ms.prevSt.key)) or "")
					local cell = row[gsig]
					if not cell then cell = { ms = ms }; row[gsig] = cell end
					addWitnessMinCpc(cell, poKey, pr)
				end
			end
			if pr.bodyOps then
				ent.opW = ent.opW or {}
				for bop in pr.bodyOps do
					local row = ent.opW[bop]
					if not row then row = {}; ent.opW[bop] = row end
					addWitnessMinCpc(row, poKey, pr)
				end
			end
			if pr.outerLogicMuts and pr.outerLogicMuts[rtag] then
				ent.lg = ent.lg or {}
				local lms = pr.outerLogicMuts[rtag]
				for i = 1, #lms do
					local lm = lms[i]
					local byOp = ent.lg[lm.op]
					if not byOp then byOp = {}; ent.lg[lm.op] = byOp end
					local bk = lm.b or "*"
					local byB = byOp[bk]
					if not byB then byB = {}; byOp[bk] = byB end
					local ck = lm.c or "*"
					local row = byB[ck]
					if not row then row = {}; byB[ck] = row end
					local gsig = (lm.gBr and (tostring(lm.gBr.op) .. ":" .. tostring(lm.gBr.a) .. "/" .. tostring(lm.gBr.b) .. "/" .. tostring(lm.gBr.auxK)) or "")
						.. "|" .. (lm.prevSt and (tostring(lm.prevSt.op) .. ":" .. tostring(lm.prevSt.key)) or "")
					local slot = row[gsig]
					if not slot then slot = { lm = lm }; row[gsig] = slot end
					addWitnessMinCpc(slot, poKey, pr)
				end
			end
			if pr.callMuts then
				ent.cm = ent.cm or {}
				for i = 1, #pr.callMuts do
					local cm = pr.callMuts[i]
					if cm.tgt == rtag then
						local ckey = cm.meth ~= nil and ("M:" .. cm.meth) or ("C:" .. (cm.callee or "*"))
						local byC = ent.cm[ckey]
						if not byC then byC = {}; ent.cm[ckey] = byC end
						local byB = byC[cm.b]
						if not byB then byB = {}; byC[cm.b] = byB end
						local ak = cm.meth ~= nil and (cm.recv or "*") or (cm.arg1 or "*")
						local row = byB[ak]
						if not row then row = {}; byB[ak] = row end
						local asig = cm.args and table.concat(cm.args, ",") or ""
						local cell = row[asig]
						if not cell then cell = { cm = cm }; row[asig] = cell end
						addWitnessMinCpc(cell, poKey, pr)
						if cm.altArg1 then
							for aak in cm.altArg1 do
								local arow = byB[aak]
								if not arow then arow = {}; byB[aak] = arow end
								local ac = arow[asig]
								if not ac then ac = { cm = cm }; arow[asig] = ac end
								addWitnessMinCpc(ac, poKey, pr)
							end
						end
					end
				end
			end
		end
	end
end

function V15I.matchOuterMutIx(ent, pop, prev, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo)
	if pop == OP.MOVE then
		local p2 = ppc - 1
		while p2 >= 0 and not code[p2] do p2 -= 1 end
		if p2 >= 0 and code[p2].op == OP.CALL and code[p2].a == prev.b then
			local cmIx = ent.cm
			if cmIx then
				local callI = code[p2]
				local cbase, cb = callI.a, callI.b
				local calleeTag, methName, recvReg = nil, nil, nil
				local q2, steps = p2 - 1, 0
				while q2 >= 0 and steps < 8 do
					local j = code[q2]
					if j then
						if jumpTarget(j) ~= nil then break end
						steps += 1
						if j.op == OP.NAMECALL and j.a == cbase then
							local ck = qK and qK[j.aux]
							methName = ck and ck.value or "*"
							recvReg = j.b
							break
						elseif j.a == cbase then
							if j.op == OP.MOVE then calleeTag = "r:" .. j.b
							elseif j.op == OP.GETUPVAL then calleeTag = "u:" .. j.b
							else calleeTag = loadConstTag(j, qK) or "*" end
							break
						end
					end
					q2 -= 1
				end
				local k1 = methName ~= nil and ("M:" .. methName) or ("C:" .. (calleeTag or "*"))
				local k2 = methName == nil and "C:*" or nil
				for ki = 1, 2 do
					local ck = ki == 1 and k1 or k2
					local byB = ck and cmIx[ck] and cmIx[ck][cb] or nil
					if byB then
						local a1, a2, aP0, aP1 = nil, nil, false, false
						if methName ~= nil and recvReg ~= nil then
							local gt
							a1, a2, gt = V15I.callerRegSrc(code, qK, q2, recvReg, dest)
							aP0 = (retSrc ~= nil and recvReg == retSrc)
							aP1 = (recvReg > dest and gt) or (recvReg < dest and (not regSingleConst or regSingleConst[recvReg] == nil))
						elseif methName == nil and cb > 1 then
							local gt
							a1, a2, gt = V15I.callerRegSrc(code, qK, p2, cbase + 1, dest)
							aP0 = (retSrc ~= nil and (cbase + 1) == retSrc)
							aP1 = gt
						end
						for ai = 1, 5 do
							local ak = ai == 1 and a1 or (ai == 2 and a2 or (ai == 3 and (aP0 and "p0" or nil) or (ai == 4 and (aP1 and "p1" or nil) or "*")))
							local row = ak and byB[ak] or nil
							if row then
								for _, cell in row do
									local cm = cell.cm
									local extraArgsOk = true
									if cm.args then
										for ej = 1, #cm.args do
											local wa = cm.args[ej]
											if wa ~= nil and wa ~= "*"
												and not V15I.storeOperandMatches(wa, nil, cbase + 1 + ej, retSrc, dest, code, qK, p2, regSingleConst) then
												extraArgsOk = false; break
											end
										end
									end
									if extraArgsOk then
										local c1 = cell[1]
										if c1 and ppc > (c1.cpc or -1) then return c1 end
										if allowPo then
											local c2 = cell[2]
											if c2 and ppc > (c2.cpc or -1) then return c2 end
										end
									end
								end
							end
						end
					end
				end
			end
		elseif ent.moveByS then
			local m1, m2, mGt = V15I.callerRegSrc(code, qK, ppc, prev.b, dest)
			local mP0 = retSrc ~= nil and prev.b == retSrc
			local mP1 = (prev.b > dest and mGt) or (prev.b < dest and (not regSingleConst or regSingleConst[prev.b] == nil))
			for mi = 1, 5 do
				local sk = mi == 1 and m1 or (mi == 2 and m2 or (mi == 3 and (mP0 and "p0" or nil) or (mi == 4 and (mP1 and "p1" or nil) or "*")))
				local row = sk and ent.moveByS[sk] or nil
				if row then
					for _, cell in row do
						if V15I.callerHasGuardBr(cell.ms.gBr, code, qK, ppc, dest, retSrc, regSingleConst)
							and V15I.callerHasPrevStore(cell.ms.prevSt, code, qK, ppc, dest) then
							local c1 = cell[1]
							if c1 and ppc > (c1.cpc or -1) then return c1 end
							if allowPo then
								local c2 = cell[2]
								if c2 and ppc > (c2.cpc or -1) then return c2 end
							end
						end
					end
				end
			end
		end
	else
		local row = ent.opW and ent.opW[pop]
		if row then
			local c1 = row[1]
			if c1 and ppc > (c1.cpc or -1) then return c1 end
			if allowPo then
				local c2 = row[2]
				if c2 and ppc > (c2.cpc or -1) then return c2 end
			end
		end
		if (pop == OP.OR or pop == OP.AND) and ent.lg and ent.lg[pop] then
			local byOp = ent.lg[pop]
			local b1, b2, bGt = V15I.callerRegSrc(code, qK, ppc, prev.b, dest)
			local bP0 = retSrc ~= nil and prev.b == retSrc
			local bP1 = (prev.b > dest and bGt) or (prev.b < dest and (not regSingleConst or regSingleConst[prev.b] == nil))
			local c1v, c2v, cGt = V15I.callerRegSrc(code, qK, ppc, prev.c, dest)
			local cP0 = retSrc ~= nil and prev.c == retSrc
			local cP1 = (prev.c > dest and cGt) or (prev.c < dest and (not regSingleConst or regSingleConst[prev.c] == nil))
			for bi = 1, 5 do
				local bk = bi == 1 and b1 or (bi == 2 and b2 or (bi == 3 and (bP0 and "p0" or nil) or (bi == 4 and (bP1 and "p1" or nil) or "*")))
				local byB = bk and byOp[bk] or nil
				if byB then
					for ci = 1, 5 do
						local ck = ci == 1 and c1v or (ci == 2 and c2v or (ci == 3 and (cP0 and "p0" or nil) or (ci == 4 and (cP1 and "p1" or nil) or "*")))
						local slotRow = ck and byB[ck] or nil
						if slotRow then
							for _, slot in slotRow do
								if V15I.callerHasGuardBr(slot.lm.gBr, code, qK, ppc, dest, retSrc, regSingleConst)
									and V15I.callerHasPrevStore(slot.lm.prevSt, code, qK, ppc, dest) then
									local w1 = slot[1]
									if w1 and ppc > (w1.cpc or -1) then return w1 end
									if allowPo then
										local w2 = slot[2]
										if w2 and ppc > (w2.cpc or -1) then return w2 end
									end
								end
							end
						end
					end
				end
			end
		end
	end
	if ent.bwIx then
		local hit = V15I.matchBwIx(ent.bwIx, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo, {})
		if hit and V15I.outerMutMatches(hit, pop, prev, code, qK, ppc, dest, retSrc, regSingleConst) then
			return hit
		end
	end
	return nil
end

-- Lazily build O(1) opcode-keyed witness index for a `smallByLine[pln]` list with `#list > 4`
-- (closes `mlp_quad`, `extra_qd2`, `adv_bigWin`, `adv_callMut`, and `vdm_qd` in strict O(1)!).
local function getSmallLineIdx(lprod, pln, list)
	local cache = lprod.smallLineIx
	if not cache then cache = {}; lprod.smallLineIx = cache end
	local ix = cache[pln]
	if ix then return ix end
	local byOp, wild, omByReg, msByOp = {}, nil, nil, nil
	for _, pr in list do
		if pr.outerMuts then
			omByReg = omByReg or {}
			V15I.addOuterMutIx(omByReg, pr)
		end
		if pr.msEnds then
			msByOp = msByOp or {}
			local poKey = pr.po and 2 or 1
			for i = 1, #pr.msEnds do
				local m = pr.msEnds[i]
				local row = msByOp[m.op]
				if not row then row = {}; msByOp[m.op] = row end
				local sig = (m.isCmpJump and (tostring(m.a) .. "/" .. tostring(m.b) .. "/" .. tostring(m.auxK))
					or (tostring(m.b) .. "/" .. tostring(m.c) .. "|" .. tostring(m.cmpOp) .. ":" .. tostring(m.cmpA) .. "/" .. tostring(m.cmpB) .. "/" .. tostring(m.cmpAuxK)))
					.. (m.gBr and ("@" .. tostring(m.gBr.op) .. ":" .. tostring(m.gBr.a) .. "/" .. tostring(m.gBr.b)) or "")
				local cell = row[sig]
				if not cell then cell = { m = m }; row[sig] = cell end
				addWitnessMinCpc(cell, poKey, pr)
			end
		end
		local bo = pr.bodyOps
		if not bo then
			wild = wild or {}
			wild[#wild + 1] = pr
		else
			for op in bo do
				local isStore = isStoreBodyOp(op)
				if isStore and pr.lastOps and not pr.lastOps[op] then
					continue
				end
				local b = byOp[op]
				if not b then
					b = { op = op, w = {} }
					byOp[op] = b
				end
				local isRead = op == OP.GETIMPORT or op == OP.GETTABLE or op == OP.GETTABLEKS or op == OP.GETTABLEN
				addSmallOpWitness(b, pr, isStore, isRead)
			end
		end
	end
	ix = { byOp = byOp, wild = wild, omByReg = omByReg, msByOp = msByOp }
	cache[pln] = ix
	return ix
end

local function sortBigByNeedCpc(a, b)
	local na, nb = (a.nbody or 0) // 2, (b.nbody or 0) // 2
	if na ~= nb then return na < nb end
	return (a.cpc or -1) < (b.cpc or -1)
end

-- Lazily build opcode-keyed buckets for a `bigByLine[pln]` list with `#list > 4` (for store ops,
-- bucket ONLY producers where `op` is in `pr.lastOps`; sort each bucket by ascending `(nbody//2, cpc)`).
local function getBigLineIdx(lprod, pln, list)
	local cache = lprod.bigLineIx
	if not cache then cache = {}; lprod.bigLineIx = cache end
	local ix = cache[pln]
	if ix then return ix end
	local byOp, wild = {}, nil
	for _, pr in list do
		local bo = pr.bodyOps
		if not bo then
			wild = wild or {}
			wild[#wild + 1] = pr
		else
			for op in bo do
				if isStoreBodyOp(op) and pr.lastOps and not pr.lastOps[op] then
					continue
				end
				local lst = byOp[op]
				if not lst then lst = {}; byOp[op] = lst end
				lst[#lst + 1] = pr
			end
		end
	end
	for _, lst in byOp do
		if #lst > 1 then table.sort(lst, sortBigByNeedCpc) end
	end
	ix = { byOp = byOp, wild = wild }
	cache[pln] = ix
	return ix
end

-- O(1) exact witness lookup on `smallLineIdx` for `(pop, ins, prev, ppc, forDirectCall)`.
local function matchSmallLineIdx(ix, code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, retSrc, srcKind, forDirectCall, regSingleConst, sx)
	local b = ix.byOp[pop]
	local allowPo = (ins.op ~= OP.GETUPVAL)
	if b then
		local w = b.w
		if isStoreOp then
			if not forDirectCall then
				local c1 = w[1]
				if c1 and ppc > (c1.cpc or -1) then return c1 end
				if allowPo then
					local c2 = w[2]
					if c2 and ppc > (c2.cpc or -1) then return c2 end
				end
				if b.wBwIx then
					local hit = V15I.matchBwIx(b.wBwIx, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo, {})
					if hit then return hit end
				end
				if b.wEx then
					local cExOps = V15I.callerExtraOps(code, sizecode, qK, pc, ins.size, dest, retSrc)
					if cExOps then
						local hit = V15I.matchExtraIx(b.wEx, cExOps, allowPo, ppc, pop, prev, code, sizecode, pc, ins.size, qK, dest, retSrc, iln, qLines, regSingleConst, false, sx)
						if hit then return hit end
					end
				end
			else
				local hit = matchStoreWitness(b.st, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, retSrc, iln, qLines, regSingleConst, allowPo, sx)
				if hit then return hit end
			end
		elseif isReadOp then
			local c1 = w[1]
			if c1 and ppc > (c1.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c1, qLines, dest, srcKind) then return c1 end
			if allowPo then
				local c2 = w[2]
				if c2 and ppc > (c2.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c2, qLines, dest, srcKind) then return c2 end
			end
			local c3 = w[3]
			if c3 and ppc > (c3.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c3, qLines, dest, srcKind) then return c3 end
			if allowPo then
				local c4 = w[4]
				if c4 and ppc > (c4.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c4, qLines, dest, srcKind) then return c4 end
			end
			if b.byJ2 then
				local p2 = ppc - 1
				while p2 >= 0 and not code[p2] do p2 -= 1 end
				local j2 = p2 >= 0 and code[p2] or nil
				if j2 and qLines[p2] == pln then
					local row = b.byJ2[j2.op]
					if row then
						local r1 = row[1]
						if r1 and ppc > (r1.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, r1, qLines, dest, srcKind) then return r1 end
						if allowPo then
							local r2 = row[2]
							if r2 and ppc > (r2.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, r2, qLines, dest, srcKind) then return r2 end
						end
					end
				end
			end
			local c5 = w[5]
			if c5 and ppc > (c5.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c5, qLines, dest, srcKind) then return c5 end
			if allowPo then
				local c6 = w[6]
				if c6 and ppc > (c6.cpc or -1) and isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, c6, qLines, dest, srcKind) then return c6 end
			end
		else
			local c1 = w[1]
			if c1 and ppc > (c1.cpc or -1) then return c1 end
			if allowPo then
				local c2 = w[2]
				if c2 and ppc > (c2.cpc or -1) then return c2 end
			end
			if b.wBwIx then
				local hit = V15I.matchBwIx(b.wBwIx, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo, {})
				if hit then return hit end
			end
		end
	end
	if ix.wild then
		for _, pr in ix.wild do
			if ppc > (pr.cpc or -1)
				and not (pr.po and not allowPo)
				and (not pr.bigWin or V15I.bigWinMatches(pr.bigWin, code, qK, ppc, dest, retSrc, qLines, regSingleConst))
				and (not isStoreOp or prodAllowsStore(pr, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx))
				and (not isReadOp or isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, pr, qLines, dest, srcKind)) then
				return pr
			end
		end
	end
	return nil
end

-- Find an individual caller-local producer active at `pln` with `ppc > pr.cpc` matching `pop`,
-- `prev`, `ins`, `isReadOp`, `forDirectCall`, and (for big producers) exact `bigBodyRunLen`
-- (Astra B34/B43/R6/R6ARG + Opus C30 §4.3 + C31 F3 + C39 Option b1 v15i).
local function matchLocalProdAt(lprod, list, isBig, code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, retSrc, srcKind, bigRunMemo, forDirectCall, sx)
	if not list then return nil end
	local regSingleConst = lprod and lprod.regSingleConst or nil
	if #list > 4 then
		if not isBig then
			local ix = getSmallLineIdx(lprod, pln, list)
			return matchSmallLineIdx(ix, code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, retSrc, srcKind, forDirectCall, regSingleConst, sx)
		else
			local ix = getBigLineIdx(lprod, pln, list)
			local bl = ix.byOp[pop]
			if bl then
				for _, pr in bl do
					if ppc > (pr.cpc or -1)
						and not (pr.po and ins.op == OP.GETUPVAL)
						and (not isStoreOp or prodAllowsStore(pr, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx))
						and (not isReadOp or isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, pr, qLines, dest, srcKind))
						and (not (pr.bodyOps and pr.nbody)
							or bigBodyRunLen(code, ppc, pr, bigRunMemo, sizecode) >= (pr.nbody // 2)) then
						return pr
					end
				end
			end
			if ix.wild then
				for _, pr in ix.wild do
					if ppc > (pr.cpc or -1)
						and not (pr.po and ins.op == OP.GETUPVAL)
						and (not isStoreOp or prodAllowsStore(pr, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx))
						and (not isReadOp or isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, pr, qLines, dest, srcKind)) then
						return pr
					end
				end
			end
			return nil
		end
	end
	for _, pr in list do
		if ppc > (pr.cpc or -1)
			and not (pr.po and ins.op == OP.GETUPVAL)
			and (not pr.bodyOps or pr.bodyOps[pop])
			and (not pr.bigWin or V15I.bigWinMatches(pr.bigWin, code, qK, ppc, dest, retSrc, qLines, regSingleConst))
			and (not isStoreOp or prodAllowsStore(pr, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, retSrc, iln, qLines, forDirectCall, regSingleConst, sx))
			and (not isReadOp or isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, pr, qLines, dest, srcKind))
			and (not isBig or not (pr.bodyOps and pr.nbody)
				or bigBodyRunLen(code, ppc, pr, bigRunMemo, sizecode) >= (pr.nbody // 2)) then
			return pr
		end
	end
	return nil
end

-- Check whether any producer in `list` matches an outer-local mutation (`prev.a < dest`) or
-- an empty-callee `OC38b_MS` ending (`LOADB`, `LOADNIL`, or compare jump landing on `pc`).
function V15I.matchSpecialAt(lprod, list, pln, code, qK, pc, ppc, ins, prev, pop, dest, retSrc, qLines, isOuterMut)
	if not list then return nil end
	local regSingleConst = lprod and lprod.regSingleConst or nil
	local allowPo = (ins.op ~= OP.GETUPVAL)
	if #list > 4 then
		local ix = getSmallLineIdx(lprod, pln, list)
		if isOuterMut then
			local ent = ix.omByReg and ix.omByReg["r:" .. prev.a]
			if not ent then return nil end
			return V15I.matchOuterMutIx(ent, pop, prev, code, qK, ppc, dest, retSrc, qLines, regSingleConst, allowPo)
		else
			local row = ix.msByOp and ix.msByOp[pop]
			if not row then return nil end
			for _, cell in row do
				local c1 = cell[1]
				if c1 and ppc > (c1.cpc or -1) and V15I.msEndMatches(c1, pop, prev, code, qK, pc, ppc, dest, retSrc, regSingleConst) then
					return c1
				end
				if allowPo then
					local c2 = cell[2]
					if c2 and ppc > (c2.cpc or -1) and V15I.msEndMatches(c2, pop, prev, code, qK, pc, ppc, dest, retSrc, regSingleConst) then
						return c2
					end
				end
			end
			return nil
		end
	end
	for i = 1, #list do
		local pr = list[i]
		if ppc > (pr.cpc or -1) and not (pr.po and not allowPo) then
			if isOuterMut then
				if pr.outerMuts
					and (not pr.bigWin or V15I.bigWinMatches(pr.bigWin, code, qK, ppc, dest, retSrc, qLines, regSingleConst))
					and V15I.outerMutMatches(pr, pop, prev, code, qK, ppc, dest, retSrc, regSingleConst) then
					return pr
				end
			elseif pr.msEnds and V15I.msEndMatches(pr, pop, prev, code, qK, pc, ppc, dest, retSrc, regSingleConst) then
				return pr
			end
		end
	end
	return nil
end

-- Check whether `ins = code[pc]` (`MOVE` or `GETUPVAL` writing `dest = ins.a`) is the return-slot
-- write of an inlined non-bare producer body (B32-B38, B40-B44, R6/R6ARG, Sonnet v14b 1-3, C31 F2/F3,
-- C39 Option b1 v15i). Uses per-producer line lists (`smallByLine`/`bigByLine`) when available so
-- merged spans NEVER contaminate store `lastOps`/`lastStores` or single-line read evidence (R6/B43).
-- Returns `(pop, hitSp, isSiblingElev, elevLine, sibIsGu)`.
local function isElevatedRetWrite(code, qK, sizecode, pc, qLines, lprod, bigRunMemo, srcKind)
	local ins = code[pc]
	if not ins or (ins.op ~= OP.MOVE and ins.op ~= OP.GETUPVAL) then return false, nil, false, nil, false end
	local dest = ins.a
	local retSrc = ins.op == OP.MOVE and ins.b or nil
	local ppc = pc - 1
	while ppc >= 0 and not code[ppc] do ppc -= 1 end
	if ppc < 0 then return false, nil, false, nil, false end
	local prev = code[ppc]
	local pop = prev.op
	-- Allow `prev == OP.GETUPVAL` ONLY when `ins` is `MOVE a, prev.a` AND the instruction before
	-- `prev` is an elevated non-MOVE/non-GETUPVAL body op (covers `PM_child_local_big`: `SETTABLEKS
	-- R3, R2; GETUPVAL R2, up1; MOVE R1, R2`, while rejecting bare `S25_retparam_merge`!).
	if pop == OP.GETUPVAL then
		if ins.op ~= OP.MOVE or ins.b ~= prev.a or prev.a <= dest then return false, nil, false, nil, false end
		local p2 = ppc - 1
		while p2 >= 0 and not code[p2] do p2 -= 1 end
		if p2 < 0 then return false, nil, false, nil, false end
		prev, ppc = code[p2], p2
		pop = prev.op
	end
	local pln = qLines and qLines[ppc] or nil
	local iln = qLines and qLines[pc] or nil
	local hasLocal = lprod and (lprod.smallByLine ~= nil or lprod.bigByLine ~= nil)
	local isOuterMove = (pop == OP.MOVE and prev.a < dest and prev.b > dest)
	local isMsCand = (pop == OP.LOADB or pop == OP.LOADNIL or jumpTarget(prev) == pc)
	local isNonBody = (jumpTarget(prev) ~= nil or isNonBodyOp(pop, true))
	if isNonBody then
		if not (qLines and hasLocal and pln and (isOuterMove or isMsCand)) then
			return false, nil, false, nil, false
		end
		local list = lprod.smallByLine and lprod.smallByLine[pln]
		local hitSp = list and V15I.matchSpecialAt(lprod, list, pln, code, qK, pc, ppc, ins, prev, pop, dest, retSrc, qLines, isOuterMove) or nil
		if not hitSp then
			return false, nil, false, nil, false
		end
		local nxt = code[pc + ins.size]
		local writesArg1 = false
		if nxt and nxt.op ~= OP.CALL then
			for _, w in writesOf(nxt) do
				if w == dest + 1 then writesArg1 = true; break end
			end
		end
		if writesArg1 then
			local nln = qLines and qLines[pc + ins.size] or nil
			local b32Ok = false
			if nln ~= nil and iln ~= nil and nln ~= iln then
				b32Ok = true
			else
				local sx = getScanIdx(code, sizecode)
				local e = firstGe(sx.rw[dest], pc + ins.size)
				local b = firstGe(sx.bar, pc + ins.size)
				if e ~= nil and (b == nil or e < b) then
					local sj = code[e]
					if sj.op == OP.CALL and sj.a == dest then
						b32Ok = true
					else
						local sr = readsWrites(sj)
						for _, r in sr do if r == dest then b32Ok = true; break end end
					end
				elseif b ~= nil and b38BranchReachesCall(code, sizecode, sx, pc + ins.size, dest) then
					b32Ok = true
				end
			end
			if not b32Ok then return false, nil, false, nil, false end
		end
		if not destLifetimeClean(code, ppc, dest, retSrc, qLines, pln, iln) then
			return false, nil, false, nil, false
		end
		return pop, hitSp, false, pln, false
	end
	local isReadOp = pop == OP.GETIMPORT or pop == OP.GETTABLE or pop == OP.GETTABLEKS or pop == OP.GETTABLEN
	local isStoreOp = isStoreBodyOp(pop)
	if not isPrevElevated(prev, pop, dest, retSrc, srcKind) then
		return false, nil, false, nil, false
	end
	local nxt = code[pc + ins.size]
	local writesArg1 = false
	if nxt and nxt.op ~= OP.CALL then
		for _, w in writesOf(nxt) do
			if w == dest + 1 then writesArg1 = true; break end
		end
	end
	local sx = nil
	local forDirectCall = (nxt ~= nil and nxt.op == OP.CALL and nxt.a == dest)
	if not forDirectCall and isStoreOp and nxt and nxt.op ~= OP.CALL then
		local nln = qLines and qLines[pc + ins.size] or nil
		if nln == nil or iln == nil or nln == iln then
			sx = getScanIdx(code, sizecode)
			local e = firstGe(sx.rw[dest], pc + ins.size)
			local b = firstGe(sx.bar, pc + ins.size)
			if e ~= nil and (b == nil or e < b) then
				local sj = code[e]
				if sj.op == OP.CALL and sj.a == dest then forDirectCall = true end
			elseif b ~= nil and b38BranchReachesCall(code, sizecode, sx, pc + ins.size, dest) then
				forDirectCall = true
			end
		end
	end
	local hitSp, sibOk, sibIsGu = nil, false, false
	if qLines and hasLocal then
		if pln then
			if isStoreOp and sx == nil then sx = getScanIdx(code, sizecode) end
			local sList = lprod.smallByLine and lprod.smallByLine[pln]
			hitSp = matchLocalProdAt(lprod, sList, false,
				code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, retSrc, srcKind, bigRunMemo, forDirectCall, sx)
			-- Fused outer-local mutation (`OR`/`AND` writing `prev.a < dest` when `p` had `JUMPIF`/`SETUPVAL`
			-- on `n = f(m) or r`, Bucket 4): check `outerMuts` if `bodyOps[pop]` missed!
			if not hitSp and sList and not isStoreOp and not isReadOp and prev.a < dest then
				hitSp = V15I.matchSpecialAt(lprod, sList, pln, code, qK, pc, ppc, ins, prev, pop, dest, retSrc, qLines, true)
			end
			if not hitSp and lprod.bigByLine then
				hitSp = matchLocalProdAt(lprod, lprod.bigByLine[pln], true,
					code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, retSrc, srcKind, bigRunMemo, forDirectCall, sx)
			end
		end
		if not hitSp and not isReadOp and pln ~= nil and pln == iln then
			sibOk = true
			sibIsGu = (ins.op == OP.GETUPVAL)
		end
		if not hitSp and not sibOk then
			return false, nil, false, nil, false
		end
	elseif qLines then
		if isReadOp or pln == nil or pln ~= iln then
			return false, nil, false, nil, false
		end
		sibOk = true
		sibIsGu = (ins.op == OP.GETUPVAL)
	elseif isReadOp then
		return false, nil, false, nil, false
	end
	if writesArg1 then
		local nln = qLines and qLines[pc + ins.size] or nil
		local b32Ok = false
		if hitSp and (ins.op == OP.MOVE or ins.op == OP.GETUPVAL) then
			if nln ~= nil and iln ~= nil and nln ~= iln then
				b32Ok = true
			elseif pop ~= OP.CALL then
				if sx == nil then sx = getScanIdx(code, sizecode) end
				local e = firstGe(sx.rw[dest], pc + ins.size)
				local b = firstGe(sx.bar, pc + ins.size)
				local isOuterMutPrev = (prev.a < dest and hitSp.outerMuts ~= nil and hitSp.outerMuts["r:" .. prev.a] == true)
				if e ~= nil and (b == nil or e < b) then
					local sj = code[e]
					if sj.op == OP.CALL and sj.a == dest then
						b32Ok = (pop ~= OP.MOVE and pop ~= OP.GETUPVAL)
							and (prev.a > dest or isStoreOp or isOuterMutPrev)
					else
						local sr = readsWrites(sj)
						for _, r in sr do if r == dest then b32Ok = true; break end end
					end
				elseif b ~= nil and (prev.a > dest or isStoreOp or isOuterMutPrev)
					and b38BranchReachesCall(code, sizecode, sx, pc + ins.size, dest) then
					b32Ok = true
				end
			elseif pop == OP.CALL and prev.a >= dest + 1 then
				if sx == nil then sx = getScanIdx(code, sizecode) end
				local e = firstGe(sx.w[dest], pc + ins.size)
				local b = firstGe(sx.bar, pc + ins.size)
				if e ~= nil and (b == nil or e < b) then
					local sj = code[e]
					if sj.op == OP.CALL and sj.a == dest then b32Ok = true end
				elseif b ~= nil and b38BranchReachesCall(code, sizecode, sx, pc + ins.size, dest) then
					b32Ok = true
				end
			end
		end
		if not b32Ok then
			return false, nil, false, nil, false
		end
	end
	if not destLifetimeClean(code, ppc, dest, retSrc, qLines, pln, iln) then
		return false, nil, false, nil, false
	end
	return pop, hitSp, sibOk, pln, sibIsGu
end

-- Find an enclosing conditional guard jump (`if cond then <stmt> end`) jumping past `endPc`
-- immediately preceding `startPc` (walking past <= 3 pure `GETUPVAL`/`MOVE`/`LOAD*` setup insns; F2/B6).
function V15I.prodGuardBrBefore(pcode, pr, startPc, endPc, retParamIdx, capMap, jumpTgts)
	local cur, steps = startPc - 1, 0
	while cur >= 0 and steps < 5 do
		local j = pcode[cur]
		if j then
			local tgt = jumpTarget(j)
			if tgt ~= nil then
				if tgt > endPc and j.op ~= OP.JUMP and j.op ~= OP.JUMPBACK and j.op ~= OP.JUMPX then
					local jop, ja, jb, jak = V15I.prodJumpDesc(pcode, pr, cur, j, retParamIdx, capMap, jumpTgts)
					return { op = jop, a = ja, b = jb, auxK = jak }
				end
				return nil
			end
			local jop = j.op
			if jop ~= OP.GETUPVAL and jop ~= OP.MOVE and jop ~= OP.LOADN and jop ~= OP.LOADK and jop ~= OP.LOADB and jop ~= OP.LOADNIL then
				return nil
			end
			steps += 1
		end
		cur -= 1
	end
	return nil
end

-- Helper for `getLocalInlinedProducers`: record a store descriptor at `stInsn` (`bop`) into `lastStores`,
-- `lastOps`, `lastStoreParam`/`NonParam`, `outerMuts`/`callMuts` (keeps `getLocalInlinedProducers` compact).
function V15I.recordProdStore(pcode, pr, stInsn, retParamIdx, capMap, capConstByTag, jumpTgts, extra, sig, state)
	local bop = stInsn.op
	state.lastOps = state.lastOps or {}
	state.lastOps[bop] = true
	if isStoreBodyOp(bop) then
		if retParamIdx ~= nil and stInsn.a == retParamIdx then
			state.lastStoreParam = state.lastStoreParam or {}
			state.lastStoreParam[bop] = true
		else
			state.lastStoreNonParam = state.lastStoreNonParam or {}
			state.lastStoreNonParam[bop] = true
		end
		local keyV, tblS, valS = nil, nil, nil
		local altKey, altTbl, altVal = nil, nil, nil
		if bop == OP.SETTABLEKS then
			local pk = pr.k and pr.k[stInsn.aux]
			keyV = pk and pk.value or nil
			tblS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.b, pr.numparams, retParamIdx, capMap, jumpTgts)
			valS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, jumpTgts)
		elseif bop == OP.SETGLOBAL then
			local pk = pr.k and pr.k[stInsn.aux]
			keyV = pk and pk.value or nil
			valS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, jumpTgts)
		elseif bop == OP.SETTABLEN then
			keyV = stInsn.c
			tblS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.b, pr.numparams, retParamIdx, capMap, jumpTgts)
			valS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, jumpTgts)
		elseif bop == OP.SETTABLE then
			keyV = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.c, pr.numparams, retParamIdx, capMap, jumpTgts)
			tblS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.b, pr.numparams, retParamIdx, capMap, jumpTgts)
			valS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, jumpTgts)
		elseif bop == OP.SETUPVAL then
			keyV = (capMap and capMap[stInsn.b]) or "*"
			valS = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, jumpTgts)
			if type(keyV) == "string" and string.sub(keyV, 1, 2) == "r:" then
				state.outerMuts = state.outerMuts or {}
				state.outerMuts[keyV] = true
				local p3 = stInsn.pc - 1
				while p3 >= 0 and not pcode[p3] do p3 -= 1 end
				local feed = p3 >= 0 and pcode[p3] or nil
				if feed and feed.op == OP.CALL and feed.a == stInsn.a then
					local cbase, cb = feed.a, feed.b
					local calleeTag, methName, recvTag, arg1Tag, altArg1, extraArgs = "*", nil, nil, "*", nil, nil
					local q2, steps = p3 - 1, 0
					while q2 >= 0 and steps < 8 do
						local ji = pcode[q2]
						if ji then
							if jumpTarget(ji) ~= nil then break end
							steps += 1
							if ji.op == OP.NAMECALL and ji.a == cbase then
								local pk = pr.k and pr.k[ji.aux]
								methName = pk and pk.value or "*"
								recvTag = V15I.prodRegSrc(pcode, pr.k, q2, ji.b, pr.numparams, retParamIdx, capMap, jumpTgts)
								break
							elseif ji.a == cbase then
								if ji.op == OP.GETUPVAL then
									calleeTag = (capMap and capMap[ji.b]) or "*"
								else
									calleeTag = loadConstTag(ji, pr.k) or "*"
								end
								break
							end
						end
						q2 -= 1
					end
					if methName == nil and cb > 1 then
						arg1Tag = V15I.prodRegSrc(pcode, pr.k, p3, cbase + 1, pr.numparams, retParamIdx, capMap, jumpTgts)
						if capConstByTag and type(arg1Tag) == "string" then altArg1 = capConstByTag[arg1Tag] end
					end
					if cb > 2 then
						extraArgs = {}
						local lim = math.min(cb - 2, 4)
						for ai = 1, lim do
							extraArgs[ai] = V15I.prodRegSrc(pcode, pr.k, p3, cbase + 1 + ai, pr.numparams, retParamIdx, capMap, jumpTgts)
						end
					end
					state.callMuts = state.callMuts or {}
					state.callMuts[#state.callMuts + 1] = {
						tgt = keyV, b = cb, callee = calleeTag, meth = methName, recv = recvTag,
						arg1 = arg1Tag, altArg1 = altArg1, args = extraArgs,
					}
				elseif feed and (feed.op == OP.MOVE or feed.op == OP.GETUPVAL) and feed.a == stInsn.a then
					local srcTag = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, nil)
					local gBr = V15I.prodGuardBrBefore(pcode, pr, p3, stInsn.pc, retParamIdx, capMap, jumpTgts)
					state.outerMoveMuts = state.outerMoveMuts or {}
					local msL = state.outerMoveMuts[keyV]
					if not msL then msL = {}; state.outerMoveMuts[keyV] = msL end
					msL[#msL + 1] = { src = srcTag, gBr = gBr }
				end
				if jumpTgts and jumpTgts[stInsn.pc] then
					-- Walk back up to 4 insns to locate the exact `JUMPIF`/`JUMPIFNOT` jumping to `stInsn.pc`
					-- (`n = f(m) or r`, `n = r or f(m)`, `n = q and r`, etc.) and any outer guard `gBr` (F2)!
					local jbrPc, jbr = nil, nil
					local q3, s3 = p3, 0
					while q3 >= 0 and s3 < 5 do
						local j3 = pcode[q3]
						if j3 then
							s3 += 1
							if (j3.op == OP.JUMPIF or j3.op == OP.JUMPIFNOT) and jumpTarget(j3) == stInsn.pc then
								jbrPc, jbr = q3, j3
								break
							end
							if isStoreBodyOp(j3.op) or j3.op == OP.CALL then break end
						end
						q3 -= 1
					end
					if jbr then
						-- Never record `outerLogicMuts` when `jbr.a` was produced by an uninlined `OP.CALL`
						-- (`n = f(m) or r` at O1, where O1 never fuses `CALL` into `OP.OR` -> B4_orf_1l_flat_x20 = 0!).
						local pPrev = jbrPc - 1
						while pPrev >= 0 and not pcode[pPrev] do pPrev -= 1 end
						local fromCall = (pPrev >= 0 and pcode[pPrev].op == OP.CALL and pcode[pPrev].a == jbr.a)
						local prevSt = V15I.prodPrevStoreBefore(pcode, pr, jbrPc, jumpTgts)
						if not fromCall then
							local lop = (jbr.op == OP.JUMPIF) and OP.OR or OP.AND
							local lb = V15I.prodRegSrc(pcode, pr.k, jbrPc, jbr.a, pr.numparams, retParamIdx, capMap, jumpTgts)
							local lc = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, nil)
							local gBr = V15I.prodGuardBrBefore(pcode, pr, jbrPc, stInsn.pc, retParamIdx, capMap, jumpTgts)
							state.outerLogicMuts = state.outerLogicMuts or {}
							local lms = state.outerLogicMuts[keyV]
							if not lms then lms = {}; state.outerLogicMuts[keyV] = lms end
							lms[#lms + 1] = { op = lop, b = lb, c = lc, gBr = gBr, prevSt = prevSt }
						end
						local lc2 = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, nil)
						state.outerMoveMuts = state.outerMoveMuts or {}
						local msL = state.outerMoveMuts[keyV]
						if not msL then msL = {}; state.outerMoveMuts[keyV] = msL end
						msL[#msL + 1] = { src = lc2, gBr = nil, prevSt = prevSt }
					else
						local lc = V15I.prodRegSrc(pcode, pr.k, stInsn.pc, stInsn.a, pr.numparams, retParamIdx, capMap, nil)
						local prevSt = V15I.prodPrevStoreBefore(pcode, pr, stInsn.pc, jumpTgts)
						state.outerMoveMuts = state.outerMoveMuts or {}
						local msL = state.outerMoveMuts[keyV]
						if not msL then msL = {}; state.outerMoveMuts[keyV] = msL end
						msL[#msL + 1] = { src = lc, gBr = nil, prevSt = prevSt }
					end
				end
			end
		end
		if capConstByTag then
			if type(keyV) == "string" then altKey = capConstByTag[keyV] end
			if type(tblS) == "string" then altTbl = capConstByTag[tblS] end
			if type(valS) == "string" then altVal = capConstByTag[valS] end
		end
		state.lastStores = state.lastStores or {}
		local lst = state.lastStores[bop]
		if not lst then lst = {}; state.lastStores[bop] = lst end
		local dup = false
		for j = 1, #lst do
			local e = lst[j]
			if e.key == keyV and e.tbl == tblS and e.val == valS and e.sig == sig then
				dup = true; break
			end
		end
		if not dup then
			lst[#lst + 1] = {
				key = keyV, tbl = tblS, val = valS,
				altKey = altKey, altTbl = altTbl, altVal = altVal,
				extra = extra, sig = sig,
			}
		end
	end
end

-- Caller-local child producer index (`local function pick() ... return note end`, Astra B18/B23/B25/
-- B27/B29/S50 & Sonnet LIP + C39 Option b1 v15i): lifts the 32-word cap via `bigWin` (33..80-word
-- branchy non-CALL producers) and `big` elevated-write gating (`OV12_bigprod = 0`), supports
-- param-only producers (`paramSpans`, B27), and NEVER flattens shared dynamic return tries.
local function getLocalInlinedProducers(idx, p)
	local cache = idx.localInlinedProd
	if not cache then cache = {}; idx.localInlinedProd = cache end
	local hit = cache[p]
	if hit ~= nil then return hit end
	if p.p[0] == nil then cache[p] = false; return false end
	local code, pc, seen = p.origCode or p.code, 0, nil
	local seenPc, seenCapPcs = {}, {}
	local regConstCur, regHadNonConst, regRefCap, capConstAt = {}, {}, {}, nil
	for r = 0, p.numparams - 1 do
		regHadNonConst[r] = true
	end
	while pc < p.sizecode do
		local ins = code[pc]
		if ins then
			local op = ins.op
			if op == OP.CAPTURE and ins.a == 1 then
				regRefCap[ins.b] = true
				regConstCur[ins.b] = nil
				regHadNonConst[ins.b] = true
			elseif op == OP.NEWCLOSURE or op == OP.DUPCLOSURE then
				local capEnd = pc + ins.size
				while code[capEnd] and code[capEnd].op == OP.CAPTURE do
					capEnd += code[capEnd].size
				end
				local st = code[capEnd]
				local skipTemp = false
				if st and st.a == ins.a and (st.op == OP.SETTABLEKS or st.op == OP.SETTABLE
					or st.op == OP.SETTABLEN or st.op == OP.SETGLOBAL) then
					local after = code[capEnd + st.size]
					if after then
						for _, w in writesOf(after) do
							if w == ins.a then skipTemp = true; break end
						end
					end
				end
				local pid = not skipTemp and (op == OP.NEWCLOSURE and p.p[ins.d] or (p.k[ins.d] and p.k[ins.d].proto)) or nil
				local pr = pid and idx.chunk.protos[pid]
				if pr and not pr.isvararg and pr.sizecode > 0 and protoMayRetClosureOrParam(idx, pid, pr) then
					seen = seen or {}
					seen[pid] = pr
					if seenPc[pid] == nil then seenPc[pid] = pc end
					if pr.nups > 0 then
						local lst = seenCapPcs[pid]
						if not lst then lst = {}; seenCapPcs[pid] = lst end
						table.insert(lst, pc + ins.size)
						local cpcS = pc + ins.size
						while code[cpcS] and code[cpcS].op == OP.CAPTURE do
							local cis = code[cpcS]
							if cis.a == 0 then
								local ct = regConstCur[cis.b]
								if ct then
									capConstAt = capConstAt or {}
									local pm = capConstAt[pid]
									if not pm then pm = {}; capConstAt[pid] = pm end
									local rtag = "r:" .. cis.b
									local cm = pm[ct]
									if not cm then cm = {}; pm[ct] = cm end
									cm[rtag] = true
								end
							end
							cpcS += cis.size
						end
					end
				end
				regConstCur[ins.a] = nil
				regHadNonConst[ins.a] = true
			else
				local ct0 = isLiteralConstLoadOp(op) and loadConstTag(ins, p.k) or nil
				for _, w in writesOf(ins) do
					regConstCur[w] = ct0
					if not ct0 then
						regHadNonConst[w] = true
					end
				end
			end
			pc += ins.size
		else
			pc += 1
		end
	end
	if not seen then cache[p] = false; return false end
	local regSingleConst = {}
	for r, ct in regConstCur do
		if not regHadNonConst[r] and not regRefCap[r] then
			regSingleConst[r] = ct
		end
	end
	local singleBy, trieSpans, trieList, paramRaw, cloRaw, rawAll, bigAll = nil, nil, nil, nil, nil, nil, nil
	for pid, pr in seen do
		local summ = getProtoRetSummary(idx, pid)
		local retParam = false
		local gotSingle, gotTries = nil, nil
		for _, sl in summ.slots do
			if sl then
				if sl.params and next(sl.params) ~= nil then retParam = true end
				local v = sl.val
				if type(v) == "number" and v >= 0 then
					gotSingle = gotSingle or {}
					gotSingle[v] = true
				elseif type(v) == "table" then
					gotTries = gotTries or {}
					gotTries[v] = true
				end
			end
		end
		if not gotSingle and not gotTries and not retParam then continue end
		if retParam and not gotSingle and not gotTries and pr.sizecode <= 1 then continue end
		local caps, capMap, capConstByTag = nil, nil, nil
		if seenCapPcs[pid] then
			local ru = protoRetUpvals(idx, pid, pr)
			capMap = {}
			for _, cStart in seenCapPcs[pid] do
				local cpc2, k = cStart, 0
				while code[cpc2] and code[cpc2].op == OP.CAPTURE do
					local ci = code[cpc2]
					if (ci.a == 0 or ci.a == 1) and ru and ru[k] then
						caps = caps or {}
						caps[ci.b] = true
					end
					local tag = (ci.a == 0 or ci.a == 1) and ("r:" .. ci.b)
						or (ci.a == 2 and ("u:" .. ci.b) or "*")
					if capMap[k] == nil then
						capMap[k] = tag
					elseif capMap[k] ~= tag then
						capMap[k] = "*"
					end
					k += 1
					cpc2 += ci.size
				end
			end
			capConstByTag = capConstAt and capConstAt[pid] or nil
		end
		local lo, hi = math.huge, -1
		local bodyOps, lineSet = nil, nil
		local pcode = pr.origCode or pr.code
		if pr.lines then
			for pc2, l in pr.lines do
				local i2 = pcode[pc2]
				if not (i2 and i2.op == OP.RETURN and i2.b == 1 and pc2 + i2.size >= pr.sizecode) then
					if l < lo then lo = l end
					if l > hi then hi = l end
					lineSet = lineSet or {}
					lineSet[l] = true
				end
			end
		end
		-- Pre-scan producer jump targets, branchiness, and CALL presence.
		local jumpTgts, hasBranch, hasCall = nil, false, false
		local wantBigWin = (pr.sizecode > 32 and pr.sizecode <= 80)
		local pcScan = 0
		while pcScan < pr.sizecode do
			local ji = pcode[pcScan]
			if ji then
				local opS = ji.op
				if opS == OP.CALL then hasCall = true end
				local tgt = jumpTarget(ji)
				if tgt ~= nil then
					hasBranch = true
					jumpTgts = jumpTgts or {}
					jumpTgts[tgt] = true
				end
				pcScan += ji.size
			else
				pcScan += 1
			end
		end
		local bigWin = nil
		local isBig = pr.sizecode > 32
		if wantBigWin and hasBranch and not hasCall then
			bigWin = V15I.buildBigWin(pcode, pr, nil, capMap, capConstByTag, jumpTgts, lineSet)
			if bigWin then isBig = false end
		end
		local stState = {}
		local pc2, nbody, prevInsn = 0, 0, nil
		while pc2 < pr.sizecode do
			local i2 = pcode[pc2]
			if i2 then
				local op2 = i2.op
				bodyOps = bodyOps or {}
				bodyOps[op2] = true
				if op2 == OP.RETURN then
					if i2.b ~= 1 and prevInsn then
						local retLo = i2.a
						local retHi = i2.b == 0 and 255 or (i2.a + i2.b - 2)
						local bodyEnd = prevInsn
						local passedRetLo = false
						local retLoPc, retParamIdx = nil, (retLo < pr.numparams and retLo or nil)
						while bodyEnd and isPureRetLoadOp(bodyEnd.op) do
							local bwr = writesOf(bodyEnd)
							local allRet = #bwr > 0
							local hitsLo = false
							for _, w in bwr do
								if w < retLo or w > retHi then allRet = false; break end
								if w == retLo then hitsLo = true end
							end
							if not allRet then break end
							if hitsLo then
								passedRetLo = true
								retLoPc = bodyEnd.pc
								if bodyEnd.op == OP.MOVE and bodyEnd.b < pr.numparams then
									retParamIdx = bodyEnd.b
								elseif bodyEnd.op == OP.GETUPVAL then
									retParamIdx = nil
								end
							end
							local p3 = bodyEnd.pc - 1
							while p3 >= 0 and not pcode[p3] do p3 -= 1 end
							if p3 < 0 then bodyEnd = nil; break end
							local cand = pcode[p3]
							if jumpTarget(cand) ~= nil then break end
							bodyEnd = cand
						end
						if i2.b >= 3 and not passedRetLo and bodyEnd then
							local p3, steps = bodyEnd.pc - 1, 0
							while p3 >= 0 and steps < 24 do
								local j3 = pcode[p3]
								if j3 then
									steps += 1
									local op3 = j3.op
									if op3 == OP.RETURN or isStoreBodyOp(op3) then
										break
									end
									if (op3 == OP.MOVE or op3 == OP.GETUPVAL) and j3.a == retLo then
										retLoPc = p3
										if op3 == OP.MOVE and j3.b < pr.numparams then
											retParamIdx = j3.b
										elseif op3 == OP.GETUPVAL then
											retParamIdx = nil
										end
										local p4 = p3 - 1
										while p4 >= 0 and not pcode[p4] do p4 -= 1 end
										if p4 >= 0 and jumpTarget(pcode[p4]) == nil then
											bodyEnd = pcode[p4]
										end
										break
									end
									local wroteLo = false
									for _, w in writesOf(j3) do
										if w == retLo then wroteLo = true; break end
									end
									if wroteLo then break end
								end
								p3 -= 1
							end
						end
						if bodyEnd then
							-- Collect non-trivial extra-return core ops in `(retLoPc, pc2)` (G2 + LB_MLT per-op line).
							local extra, sig = nil, nil
							if (i2.b >= 3 or i2.b == 0) and retLoPc ~= nil then
								local epc = retLoPc + pcode[retLoPc].size
								while epc < pc2 do
									local ei = pcode[epc]
									if ei then
										if isExtraCoreOp(ei) then
											local eop = ei.op
											local ekey, esrc, isCmp = nil, nil, nil
											if eop == OP.GETTABLEKS or eop == OP.GETGLOBAL then
												local pk = pr.k and pr.k[ei.aux]
												ekey = pk and pk.value or nil
											elseif eop == OP.NOT or eop == OP.MINUS or eop == OP.LENGTH
												or eop == OP.ADDK or eop == OP.SUBK or eop == OP.MULK or eop == OP.DIVK then
												local rs = V15I.prodRegSrc(pcode, pr.k, epc, ei.b, pr.numparams, retParamIdx, capMap, jumpTgts)
												if rs == "p0" or string.sub(rs, 1, 2) == "r:" then esrc = rs end
											elseif jumpTarget(ei) ~= nil then
												isCmp = true
											end
											local eln = pr.lines and pr.lines[epc] or nil
											extra = extra or {}
											extra[#extra + 1] = { op = eop, key = ekey, src = esrc, isCmp = isCmp, ln = eln }
										end
										epc += ei.size
									else
										epc += 1
									end
								end
								if extra then
									local parts = { "E:" }
									for j = 1, #extra do
										parts[#parts + 1] = tostring(extra[j].op) .. "=" .. tostring(extra[j].key) .. "/" .. tostring(extra[j].src) .. "@" .. tostring(extra[j].ln) .. ","
									end
									sig = table.concat(parts)
								end
							end
							local bop = bodyEnd.op
							-- Bucket 6 (`OC38b_MS` empty-callee CONTRACT): record `LOADB` compare pair (+ exact
							-- compare jump & outer guard!), `LOADNIL` dead-temp (+ optional guard compare),
							-- or compare-jump directly before `RETURN`.
							if bop == OP.LOADB and (bodyEnd.c or 0) == 0 then
								local p3 = bodyEnd.pc - 1
								while p3 >= 0 and not pcode[p3] do p3 -= 1 end
								if p3 >= 0 and pcode[p3].op == OP.LOADB and pcode[p3].a == bodyEnd.a and (pcode[p3].c or 0) == 1 then
									local p4 = p3 - 1
									while p4 >= 0 and not pcode[p4] do p4 -= 1 end
									local cmpOp, cmpA, cmpB, cmpAuxK, gBr = nil, nil, nil, nil, nil
									if p4 >= 0 and jumpTarget(pcode[p4]) ~= nil then
										cmpOp, cmpA, cmpB, cmpAuxK = V15I.prodJumpDesc(pcode, pr, p4, pcode[p4], retParamIdx, capMap, jumpTgts)
										gBr = V15I.prodGuardBrBefore(pcode, pr, p4, bodyEnd.pc, retParamIdx, capMap, jumpTgts)
									end
									stState.msEnds = stState.msEnds or {}
									stState.msEnds[#stState.msEnds + 1] = {
										op = OP.LOADB, b = bodyEnd.b, c = 0,
										cmpOp = cmpOp, cmpA = cmpA, cmpB = cmpB, cmpAuxK = cmpAuxK, gBr = gBr,
									}
								end
							elseif bop == OP.LOADNIL and bodyEnd.a >= pr.numparams then
								local p3 = bodyEnd.pc - 1
								while p3 >= 0 and not pcode[p3] do p3 -= 1 end
								local cmpOp, cmpA, cmpB, cmpAuxK = nil, nil, nil, nil
								if p3 >= 0 and jumpTarget(pcode[p3]) ~= nil and jumpTarget(pcode[p3]) > bodyEnd.pc then
									cmpOp, cmpA, cmpB, cmpAuxK = V15I.prodJumpDesc(pcode, pr, p3, pcode[p3], retParamIdx, capMap, jumpTgts)
								end
								stState.msEnds = stState.msEnds or {}
								stState.msEnds[#stState.msEnds + 1] = {
									op = OP.LOADNIL, cmpOp = cmpOp, cmpA = cmpA, cmpB = cmpB, cmpAuxK = cmpAuxK,
								}
							elseif jumpTarget(bodyEnd) == pc2 then
								local jop = bop
								if jop == OP.JUMPIFEQ or jop == OP.JUMPIFNOTEQ or jop == OP.JUMPIFLT
									or jop == OP.JUMPIFNOTLT or jop == OP.JUMPIFLE or jop == OP.JUMPIFNOTLE
									or jop == OP.JUMPXEQKNIL or jop == OP.JUMPXEQKB or jop == OP.JUMPXEQKN or jop == OP.JUMPXEQKS then
									local _, ma, mb, maux = V15I.prodJumpDesc(pcode, pr, bodyEnd.pc, bodyEnd, retParamIdx, capMap, jumpTgts)
									stState.msEnds = stState.msEnds or {}
									stState.msEnds[#stState.msEnds + 1] = { op = jop, isCmpJump = true, a = ma, b = mb, auxK = maux }
								end
							end
							V15I.recordProdStore(pcode, pr, bodyEnd, retParamIdx, capMap, capConstByTag, jumpTgts, extra, sig, stState)
							-- Bucket 2b (`GX249_0053`/`0103`): ONLY when `pr.numparams > 1` (a non-returned
							-- param `a` can be constant-folded by O2, eliminating dead `k(a + 1)` or
							-- `if a == nil then r += m2 end`), also record the prior store(s)!
							-- Never fire on `numparams == 1` (`k(k())`, `k(m + 1)` — closes Opus C39 F3!).
							local needPrevStore = false
							if pr.numparams > 1 then
								if not isStoreBodyOp(bop) and bop ~= OP.CALL and bodyEnd.a >= pr.numparams
									and (retLoPc == nil or bodyEnd.a ~= retLo) then
									needPrevStore = true
								elseif jumpTgts and jumpTgts[pc2] and hasBranch then
									needPrevStore = true
								end
							end
							if needPrevStore then
								local p3 = bodyEnd.pc - 1
								local seenTgt = (jumpTgts ~= nil and jumpTgts[pc2] == true)
								while p3 >= 0 do
									local j3 = pcode[p3]
									if j3 then
										if j3.op == OP.RETURN then break end
										if isStoreBodyOp(j3.op) then
											V15I.recordProdStore(pcode, pr, j3, retParamIdx, capMap, capConstByTag, jumpTgts, extra, sig, stState)
											if not seenTgt then break end
										end
										if not seenTgt and jumpTarget(j3) ~= nil then break end
									end
									p3 -= 1
								end
							end
						end
					end
				else
					nbody += 1
				end
				prevInsn = i2
				pc2 += i2.size
			else
				pc2 += 1
			end
		end
		-- Compact `lineSet` into sorted contiguous runs `{lo, hi}`.
		local lineRuns = nil
		if lineSet then
			if lo == hi then
				lineRuns = { { lo = lo, hi = hi } }
			else
				local lns = {}
				for l in lineSet do lns[#lns + 1] = l end
				table.sort(lns)
				lineRuns = {}
				local rLo, rHi = lns[1], lns[1]
				for i = 2, #lns do
					local l = lns[i]
					if l == rHi + 1 then
						rHi = l
					else
						lineRuns[#lineRuns + 1] = { lo = rLo, hi = rHi }
						rLo, rHi = l, l
					end
				end
				lineRuns[#lineRuns + 1] = { lo = rLo, hi = rHi }
			end
		end
		local isParamOnly = (retParam and not gotSingle and not gotTries) or nil
		local span = lo <= hi and {
			lo = lo, hi = hi, cpc = seenPc[pid], caps = caps, mv = retParam or nil,
			big = isBig or nil, bigWin = bigWin, bodyOps = bodyOps, po = isParamOnly, nbody = nbody,
			lastOps = stState.lastOps, lastStores = stState.lastStores,
			lastStoreParam = stState.lastStoreParam, lastStoreNonParam = stState.lastStoreNonParam,
			outerMuts = stState.outerMuts, outerMoveMuts = stState.outerMoveMuts,
			outerLogicMuts = stState.outerLogicMuts, callMuts = stState.callMuts,
			msEnds = stState.msEnds,
			isSingleLine = (lo == hi) or nil, lineSet = lineSet, lineRuns = lineRuns,
		} or nil
		if gotSingle then
			singleBy = singleBy or {}
			for v in gotSingle do
				local lst = singleBy[v]
				if not lst then lst = {}; singleBy[v] = lst end
				if span then table.insert(lst, span) end
			end
		end
		if gotTries then
			trieSpans = trieSpans or {}
			trieList = trieList or {}
			for tr in gotTries do
				local lst = trieSpans[tr]
				if not lst then
					lst = {}
					trieSpans[tr] = lst
					table.insert(trieList, tr)
				end
				if span then table.insert(lst, span) end
			end
		end
		if retParam and not gotSingle and not gotTries then
			paramRaw = paramRaw or {}
			table.insert(paramRaw, { pid = pid, span = span })
		end
		if gotSingle or gotTries then
			cloRaw = cloRaw or {}
			table.insert(cloRaw, { pid = pid, span = span, gotSingle = gotSingle, gotTries = gotTries })
		end
		if span then
			if isBig then
				bigAll = bigAll or {}; table.insert(bigAll, span)
			else
				rawAll = rawAll or {}; table.insert(rawAll, span)
			end
		end
	end
	if not singleBy and not trieSpans and not paramRaw then cache[p] = false; return false end
	if trieSpans then
		for tr, lst in trieSpans do
			trieSpans[tr] = mergeCpcSpans(lst) or true
		end
	end
	local paramMerged, paramPid1Range, paramNoSpan, paramByPid, paramCount, paramNoSpanCount = nil, nil, nil, nil, 0, 0
	if paramRaw then
		paramByPid = {}
		paramCount = #paramRaw
		local spanned = {}
		for _, e in paramRaw do
			paramByPid[e.pid] = e
			if e.span then
				table.insert(spanned, { lo = e.span.lo, hi = e.span.hi, cpc = e.span.cpc or -1, pid = e.pid })
			else
				paramNoSpanCount += 1
			end
		end
		paramNoSpan = (paramNoSpanCount > 0) or nil
		if #spanned > 0 then
			paramMerged, paramPid1Range = mergeParamCpcSpans(spanned)
		else
			paramMerged = true
		end
	end
	local smallByLine, bigByLine = nil, nil
	if rawAll then
		smallByLine = {}
		for _, sp in rawAll do
			for l in sp.lineSet do
				local lst = smallByLine[l]
				if not lst then lst = {}; smallByLine[l] = lst end
				lst[#lst + 1] = sp
			end
		end
	end
	if bigAll then
		bigByLine = {}
		for _, sp in bigAll do
			for l in sp.lineSet do
				local lst = bigByLine[l]
				if not lst then lst = {}; bigByLine[l] = lst end
				lst[#lst + 1] = sp
			end
		end
	end
	local res = {
		singleBy = singleBy,
		trieSpans = trieSpans,
		trieList = trieList,
		paramEntries = paramRaw,
		cloEntries = cloRaw,
		paramSpans = paramMerged,
		paramPid1Range = paramPid1Range,
		paramNoSpan = paramNoSpan,
		paramByPid = paramByPid,
		paramCount = paramCount,
		paramNoSpanCount = paramNoSpanCount,
		allSpans = rawAll and mergeSpans(rawAll) or nil,
		bigSpans = bigAll and mergeSpans(bigAll) or nil,
		smallByLine = smallByLine,
		bigByLine = bigByLine,
		regSingleConst = regSingleConst,
	}
	cache[p] = res
	return res
end

-- Module-level helper for `buildTrieIndex` (avoids per-call nested closure allocation -> 0 closure-sharing delta).
local function visitTrieIndex(node, lvl, par, keyLeaves, byLvl)
	if lvl == 3 then
		for _, k in node do
			local l = keyLeaves[k]
			if not l then
				l = {}
				keyLeaves[k] = l
			end
			table.insert(l, node)
		end
		return
	end
	local nxt = byLvl[lvl + 1]
	for _, ch in node do
		local pl = par[ch]
		if pl then
			table.insert(pl, node)
		else
			par[ch] = { node }
			table.insert(nxt, ch)
			visitTrieIndex(ch, lvl + 1, par, keyLeaves, byLvl)
		end
	end
end

-- Reverse DAG index over the shared 4-level persistent tries in `tl` (Opus S55): visits each distinct
-- shared trie node once (`O(distinct nodes)`, never flattening). Because every node sits at one fixed
-- slot path and each root has one child per slot, every root reaches a node along at most one path, so
-- top-down `rc[node] = sum(rc[parent])` is the exact count of tries in `tl` containing `node`, and
-- `m = sum(rc[leaf])` over `keyLeaves[k]` is the exact count of tries in `tl` containing `k`.
local function buildTrieIndex(tl)
	local par, keyLeaves, rootPos, rc = {}, {}, {}, {}
	local byLvl = { {}, {}, {} }
	for i, tr in tl do
		rootPos[tr] = i
		rc[tr] = 1
		par[tr] = EMPTY_LIST
		visitTrieIndex(tr, 0, par, keyLeaves, byLvl)
	end
	for lvl = 1, 3 do
		for _, n in byLvl[lvl] do
			local c = 0
			for _, pn in par[n] do
				c += rc[pn]
			end
			rc[n] = c
		end
	end
	return { par = par, keyLeaves = keyLeaves, rootPos = rootPos, rc = rc }
end

-- Cached exact count of tries in `tl` containing key `k` (Astra S62: never re-walks `keyLeaves[k]`
-- on repeated queries for the same `calleeId`).
local function trieKeyCount(ix, k)
	local km = ix.keyCountMemo
	if km then
		local hit = km[k]
		if hit ~= nil then return hit end
	else
		km = {}
		ix.keyCountMemo = km
	end
	local leaves = ix.keyLeaves[k]
	if not leaves then
		km[k] = 0
		return 0
	end
	local rc, m = ix.rc, 0
	for _, lf in leaves do
		m += rc[lf]
	end
	km[k] = m
	return m
end

-- Tries of `tl` containing `k`, in exact `tl` order; caches matching candidate positions for BOTH
-- sparse AND dense keys (`hitsMemo[k]`) so repeated dense queries skip negative prefixes in O(1)
-- (Astra S62 + S65).
local function trieHitsFor(ix, tl, k)
	local leaves = ix.keyLeaves[k]
	if not leaves then
		return EMPTY_LIST
	end
	local hm = ix.hitsMemo
	if not hm then
		hm = {}
		ix.hitsMemo = hm
	end
	local cached = hm[k]
	if cached ~= nil then
		return cached
	end
	local m = trieKeyCount(ix, k)
	local pos = {}
	if m * 4 >= #tl then
		-- Dense key: collect matching tries once in O(#tl) and cache `pos` so subsequent queries
		-- skip all non-matching prefixes (Astra S65)!
		for _, tr in tl do
			if ptHas(tr, k) then
				pos[#pos + 1] = tr
			end
		end
	else
		local par, rootPos = ix.par, ix.rootPos
		local seen, stack = {}, {}
		for _, lf in leaves do
			seen[lf] = true
			table.insert(stack, lf)
		end
		while #stack > 0 do
			local n = table.remove(stack)
			local i = rootPos[n]
			if i then
				table.insert(pos, i)
			end
			for _, pn in par[n] do
				if not seen[pn] then
					seen[pn] = true
					table.insert(stack, pn)
				end
			end
		end
		table.sort(pos)
		for j, i in pos do
			pos[j] = tl[i]
		end
	end
	hm[k] = pos
	return pos
end

-- Lazily resolve merged `{lo, hi, cpc}` spans from `singleBy[calleeId]` ONLY (cached per callee in
-- `lprod.singleCache`, zero trie span copying — Astra S58!).
local function getSingleProdSpans(lprod, calleeId)
	local sb = lprod.singleBy
	if not sb then return false end
	local sc = lprod.singleCache
	if not sc then sc = {}; lprod.singleCache = sc end
	local hit = sc[calleeId]
	if hit ~= nil then return hit end
	local sl = sb[calleeId]
	if not sl then sc[calleeId] = false; return false end
	local res = #sl == 0 and true or (mergeCpcSpans(table.clone(sl)) or true)
	sc[calleeId] = res
	return res
end

-- Sort trie-span entries by ascending creation PC `cpc` for persistent prefix-union queries.
local function sortTrieCpc(a, b)
	return a.cpc < b.cpc
end

local function segInsertTrie(tree, nodeIdx, l, r, ql, qr, it)
	if ql <= l and r <= qr then
		local nd = tree[nodeIdx]
		if not nd then nd = { items = {} }; tree[nodeIdx] = nd end
		local items = nd.items
		items[#items + 1] = it
		return
	end
	local mid = (l + r) // 2
	if ql <= mid then
		segInsertTrie(tree, nodeIdx * 2, l, mid, ql, qr, it)
	end
	if qr > mid then
		segInsertTrie(tree, nodeIdx * 2 + 1, mid + 1, r, ql, qr, it)
	end
end

-- Exact O(log K) min-CPC lookup on one segment-tree / exact-line node (Astra S67/S68/S69):
-- lazily sorts `nd.items` by ascending `cpc` and builds persistent prefix union tries
-- `pref[i] = ptUnion(pref[i-1], items[i].tr)` (sharing `idx.ptUnionMemo`), then rejects misses in
-- O(1) via `ptHas(pref[#pref], calleeId)` and binary-searches the first `i` containing `calleeId`!
local function trieNodeMinCpc(nd, calleeId, memo)
	if not nd then return math.huge end
	local items = nd.items
	local n = #items
	if n == 0 then return math.huge end
	if n <= 4 then
		local best = math.huge
		for i = 1, n do
			local it = items[i]
			if it.cpc < best and ptHas(it.tr, calleeId) then
				best = it.cpc
			end
		end
		return best
	end
	local pref = nd.pref
	if not pref then
		table.sort(items, sortTrieCpc)
		pref = {}
		local cur = nil
		for i = 1, n do
			cur = ptUnionLvl(cur, items[i].tr, 0, memo)
			pref[i] = cur
		end
		nd.pref = pref
	end
	if not ptHas(pref[n], calleeId) then
		return math.huge
	end
	local lo, hi = 1, n
	while lo < hi do
		local mid = (lo + hi) // 2
		if ptHas(pref[mid], calleeId) then
			hi = mid
		else
			lo = mid + 1
		end
	end
	return items[lo].cpc
end

-- Lazily build coordinate-compressed segment-tree index over `lprod.trieList` spans (Astra S67/S68/S69):
-- replaces BOTH the O(N) backward `tli.multi` scan (S68) AND `trieHitsFor` / unmemoized `#cand > 4`
-- scanning (S67 & S69 retained hits -> 0!). Answers any `(calleeId, line)` min-CPC query in
-- O(log^2 T) worst-case with O(1) miss rejection per node, and memoizes `(calleeId, pvNode)` over
-- incrementally extended provenance tries in `lprod.triePvMemo`!
local function getTrieSegIndex(lprod)
	local tsi = lprod.trieSegIx
	if tsi then return tsi end
	local exactByLine, multi, noSpan = {}, nil, nil
	local minLo, maxHi = math.huge, -1
	for _, tr in lprod.trieList do
		local tsp = lprod.trieSpans[tr]
		if tsp == true then
			noSpan = noSpan or {}
			noSpan[#noSpan + 1] = tr
		else
			for _, sp in tsp do
				if sp.lo < minLo then minLo = sp.lo end
				if sp.hi > maxHi then maxHi = sp.hi end
				local it = { tr = tr, cpc = sp.cpc or -1 }
				if sp.lo == sp.hi then
					local nd = exactByLine[sp.lo]
					if not nd then nd = { items = {} }; exactByLine[sp.lo] = nd end
					nd.items[#nd.items + 1] = it
				else
					multi = multi or {}
					multi[#multi + 1] = { lo = sp.lo, hi = sp.hi, it = it }
				end
			end
		end
	end
	local coords, tree = nil, nil
	if multi then
		local seenC = {}
		coords = {}
		for _, m in multi do
			local a, b = m.lo, m.hi + 1
			if not seenC[a] then seenC[a] = true; coords[#coords + 1] = a end
			if not seenC[b] then seenC[b] = true; coords[#coords + 1] = b end
		end
		table.sort(coords)
		local nSeg = #coords - 1
		if nSeg > 0 then
			local posOf = {}
			for i = 1, #coords do posOf[coords[i]] = i end
			tree = {}
			for _, m in multi do
				local ql = posOf[m.lo]
				local qr = posOf[m.hi + 1] - 1
				if ql <= qr then
					segInsertTrie(tree, 1, 1, nSeg, ql, qr, m.it)
				end
			end
		end
	end
	tsi = {
		exactByLine = exactByLine, coords = coords, tree = tree,
		noSpan = noSpan, minLo = minLo, maxHi = maxHi,
	}
	lprod.trieSegIx = tsi
	return tsi
end

local function trieSegHasNoSpan(tsi, calleeId, memo)
	local ns = tsi.noSpan
	if not ns then return false end
	if #ns <= 4 then
		for i = 1, #ns do
			if ptHas(ns[i], calleeId) then return true end
		end
		return false
	end
	local u = tsi.noSpanUnion
	if not u then
		for i = 1, #ns do
			u = ptUnionLvl(u, ns[i], 0, memo)
		end
		tsi.noSpanUnion = u
	end
	return ptHas(u, calleeId)
end

local function trieSegMinCpcAtLine(tsi, calleeId, ln, memo)
	if ln < tsi.minLo or ln > tsi.maxHi then
		return math.huge
	end
	local best = trieNodeMinCpc(tsi.exactByLine[ln], calleeId, memo)
	local tree = tsi.tree
	if tree then
		local coords = tsi.coords
		local nSeg = #coords - 1
		if ln >= coords[1] and ln < coords[nSeg + 1] then
			local lo, hiB, seg = 1, nSeg, 1
			while lo <= hiB do
				local mid = (lo + hiB) // 2
				if coords[mid] <= ln then seg = mid; lo = mid + 1 else hiB = mid - 1 end
			end
			local nodeIdx, l, r = 1, 1, nSeg
			while true do
				local c = trieNodeMinCpc(tree[nodeIdx], calleeId, memo)
				if c < best then best = c end
				if l == r then break end
				local mid = (l + r) // 2
				if seg <= mid then
					nodeIdx = nodeIdx * 2
					r = mid
				else
					nodeIdx = nodeIdx * 2 + 1
					l = mid + 1
				end
			end
		end
	end
	return best
end

-- Radix-pruned persistent provenance-trie min-CPC intersection against `tsi` (Astra S67):
-- memoized per `(pvMemo, pvNode)` for a single `calleeId`, so incrementally extended provenance
-- tries reuse every unchanged subtree in O(1) and only query the 1 newly added line in O(log^2 T)!
local function ptMinTrieCpc(node, lvl, base, tsi, calleeId, pvMemo, unionMemo)
	local hit = pvMemo[node]
	if hit ~= nil then return hit end
	local best = math.huge
	if lvl == 3 then
		for _, k in node do
			local c = trieSegMinCpcAtLine(tsi, calleeId, k, unionMemo)
			if c < best then best = c end
		end
	else
		local stride = lvl == 0 and 4096 or (lvl == 1 and 256 or 16)
		local minLo, maxHi = tsi.minLo, tsi.maxHi
		for s, ch in node do
			local b = base + s * stride
			if b - 2 <= maxHi and b + stride - 3 >= minLo then
				local c = ptMinTrieCpc(ch, lvl + 1, b, tsi, calleeId, pvMemo, unionMemo)
				if c < best then best = c end
			end
		end
	end
	pvMemo[node] = best
	return best
end

-- Match a callee against `lprod.trieList` WITHOUT copying shared `tsp` lists or retaining dense
-- `hitsMemo` arrays (Astra S55/S58/S58b/S62/S67/S68/S69): uses `trieKeyCount` to reject misses in
-- O(1), then queries `getTrieSegIndex` (`O(log^2 T)` per line) with per-`(calleeId, pvNode)`
-- provenance-subtree memoization (`lprod.triePvMemo`)!
local function trieProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)
	local tl = lprod.trieList
	if not tl then return false end
	local ix = nil
	if #tl > 8 then
		ix = lprod.trieIx
		if not ix then
			ix = buildTrieIndex(tl)
			lprod.trieIx = ix
		end
		if trieKeyCount(ix, calleeId) == 0 then return false end
	end
	if not hasLines or pv == -1 then
		if ix then return true end
		for _, tr in tl do
			if ptHas(tr, calleeId) then return true end
		end
		return false
	end
	local tsi = getTrieSegIndex(lprod)
	local unionMemo = idx.ptUnionMemo
	if trieSegHasNoSpan(tsi, calleeId, unionMemo) then
		return true
	end
	if type(pv) ~= "table" then
		return false
	end
	local dpcLim = dpc or math.huge
	local single = ptSingleElem(pv)
	if single ~= nil then
		local scAll = lprod.trieSingleCache
		local scRow = scAll and scAll[calleeId] or nil
		local cached = scRow and scRow[single] or nil
		if cached ~= nil then
			return cached < dpcLim
		end
		local bestCpc = trieSegMinCpcAtLine(tsi, calleeId, single, unionMemo)
		if not scAll then scAll = {}; lprod.trieSingleCache = scAll end
		if not scRow then scRow = {}; scAll[calleeId] = scRow end
		scRow[single] = bestCpc
		return bestCpc < dpcLim
	end
	local pmAll = lprod.triePvMemo
	if not pmAll then pmAll = {}; lprod.triePvMemo = pmAll end
	local pvMemo = pmAll[calleeId]
	if not pvMemo then pvMemo = {}; pmAll[calleeId] = pvMemo end
	return ptMinTrieCpc(pv, 0, 0, tsi, calleeId, pvMemo, unionMemo) < dpcLim
end

-- Exact O(1)/O(log K) per-callee local-producer match (R5 + S56c + S58/S58b/S61/S62):
-- because every span list (`singleSp`, each `tsp`, and `paramSpans`) stores exact per-line
-- `min(cpc)` of producers ACTUALLY covering each line, the minimum over `single ∪ tries ∪ params`
-- is simply the minimum of each list independently (`mergedMinCpcAt` and `paramComps` are gone!).
local function localProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)
	local own = lprod.paramByPid and lprod.paramByPid[calleeId]
	local otherParams = lprod.paramCount - (own and 1 or 0)
	local otherNoSpan = lprod.paramNoSpanCount - ((own and not own.span) and 1 or 0)
	if otherNoSpan > 0 then
		return true
	end
	local singleSp = getSingleProdSpans(lprod, calleeId)
	if singleSp == true then
		return true
	end
	if not hasLines or pv == -1 then
		if otherParams > 0 or singleSp ~= false then return true end
		return trieProdMatches(idx, lprod, calleeId, false, pv, dpc)
	end
	if type(pv) ~= "table" then
		return trieProdMatches(idx, lprod, calleeId, true, nil, dpc)
	end
	local single = ptSingleElem(pv)
	local dpcLim = dpc or math.huge
	if singleSp then
		if single ~= nil then
			local esp = spanAt(singleSp, single)
			if esp and (esp.cpc or -1) < dpcLim then return true end
		else
			local subMemo = idx.provSubMemo
			if not subMemo then subMemo = {}; idx.provSubMemo = subMemo end
			if ptMinCpcInSpans(pv, 0, 0, singleSp, subMemo) < dpcLim then return true end
		end
	end
	if lprod.trieList then
		if trieProdMatches(idx, lprod, calleeId, true, pv, dpc) then return true end
	end
	if otherParams == 0 then
		return false
	end
	local pSpans = lprod.paramSpans
	if single ~= nil then
		local psp = spanAt(pSpans, single)
		if psp then
			local c = (psp.pid1 == calleeId) and (psp.cpc2 or math.huge) or (psp.cpc or -1)
			if c < dpcLim then return true end
		end
		return false
	end
	local subMemo = idx.provSubMemo
	if not subMemo then subMemo = {}; idx.provSubMemo = subMemo end
	local p1r = (own and own.span) and lprod.paramPid1Range and lprod.paramPid1Range[calleeId] or nil
	if not p1r then
		return ptMinCpcInSpans(pv, 0, 0, pSpans, subMemo) < dpcLim
	end
	if ptMinCpcInSpans(pv, 0, 0, pSpans, subMemo) >= dpcLim then
		return false
	end
	local exAll = idx.provExMemo
	if not exAll then exAll = {}; idx.provExMemo = exAll end
	local exMemo = exAll[pSpans]
	if not exMemo then exMemo = {}; exAll[pSpans] = exMemo end
	return ptMinCpcInParamSpans(pv, 0, 0, pSpans, calleeId, p1r.lo, p1r.hi, subMemo, exMemo) < dpcLim
end

local function joinProvGrew(a, b, memo)
	if a == b or b == nil then return a, false
	elseif a == nil then return b, true
	elseif a == -1 then return -1, false
	elseif b == -1 then return -1, true end
	return ptUnionLvl(a, b, 0, memo)
end

-- Check whether an `OP.MOVE` on a param-only (`po`) producer span immediately follows a genuine
-- producer body op on a line of an individual producer in `lprod.smallByLine[pln]`
-- (Opus N2 + Astra R2/B33/B35/B43/R6 + Sonnet v13/v14b + Opus C31 F3): validates per-producer
-- `lastOps`/`lastStores` for stores (using `forDirectCall` when `ins` feeds an immediate `CALL`
-- or arg1 write so `OC31_R6KEY_par_x20` never slips through `poRetMove`!) and individual
-- `isSingleLine` for reads (never merged-span bounds!).
local function poRetMove(code, qK, sizecode, pc, qLines, lprod, spn, srcKind)
	local ins = code[pc]
	local dest = ins.a
	local ppc = pc - 1
	while ppc >= 0 and not code[ppc] do ppc -= 1 end
	if ppc < 0 then return false end
	local prev = code[ppc]
	local pop = prev.op
	if jumpTarget(prev) ~= nil or isNonBodyOp(pop, true) then
		return false
	end
	local pln = qLines[ppc]
	if pln == nil then return false end
	local isReadOp = pop == OP.GETIMPORT or pop == OP.GETTABLE or pop == OP.GETTABLEKS or pop == OP.GETTABLEN
	local isStoreOp = isStoreBodyOp(pop)
	if (pop == OP.CALL or isReadOp) and not isPrevElevated(prev, pop, dest, ins.b, srcKind) then return false end
	local sx = nil
	local forDirectCall = false
	if isStoreOp then
		local nxt = code[pc + ins.size]
		if nxt then
			if nxt.op == OP.CALL and nxt.a == dest then
				forDirectCall = true
			elseif nxt.op ~= OP.CALL then
				local iln = qLines[pc]
				local nln = qLines[pc + ins.size]
				if nln == nil or iln == nil or nln == iln then
					sx = getScanIdx(code, sizecode)
					local e = firstGe(sx.rw[dest], pc + ins.size)
					local b = firstGe(sx.bar, pc + ins.size)
					if e ~= nil and (b == nil or e < b) then
						local sj = code[e]
						if sj.op == OP.CALL and sj.a == dest then forDirectCall = true end
					elseif b ~= nil and b38BranchReachesCall(code, sizecode, sx, pc + ins.size, dest) then
						forDirectCall = true
					end
				end
			end
		end
	end
	local list = lprod and lprod.smallByLine and lprod.smallByLine[pln]
	if list then
		local iln = qLines[pc]
		local regSingleConst = lprod.regSingleConst
		if isStoreOp and sx == nil then sx = getScanIdx(code, sizecode) end
		if #list > 4 then
			local ix = getSmallLineIdx(lprod, pln, list)
			return matchSmallLineIdx(ix, code, qK, sizecode, pc, ppc, ins, prev, pop, isReadOp, isStoreOp, pln, iln, qLines, dest, ins.b, srcKind, forDirectCall, regSingleConst, sx) ~= nil
		end
		for _, pr in list do
			if ppc > (pr.cpc or -1)
				and (not pr.bodyOps or pr.bodyOps[pop])
				and (not pr.bigWin or V15I.bigWinMatches(pr.bigWin, code, qK, ppc, dest, ins.b, qLines, regSingleConst))
				and (not isStoreOp or prodAllowsStore(pr, pop, prev, code, sizecode, pc, ins.size, ppc, qK, dest, ins.b, iln, qLines, forDirectCall, regSingleConst, sx))
				and (not isReadOp or isCorroboratedBodyRead(code, pc, ppc, ins, pln, iln, pr, qLines, dest, srcKind)) then
				return true
			end
		end
		return false
	end
	if spn.bodyOps and not spn.bodyOps[pop] then return false end
	if pln < spn.lo or pln > spn.hi then return false end
	if isReadOp and not isCorroboratedBodyRead(code, pc, ppc, ins, pln, qLines[pc], spn, qLines, dest, srcKind) then
		return false
	end
	return true
end

-- Live-cell `refCap` transfer (Astra S40) + O(1) forward line provenance (`prov`, Opus v11/v12):
-- a register `r` is only `-3` while an open `CAPTURE REF` cell lives in `r`, and when `prov` is
-- active (caller has local child producers + line info), `prov[r]` carries the persistent trie of
-- producer-span line numbers (or `-1` for entry params) along MOVE chains, plus `provPc[r]` (latest
-- stamping PC for per-callee S52 PC-order validation) and `elev[r]` (elevated inlined-frame return
-- record `{ op = elevOp, ln = elevLn, gu = sibIsGu, loc = isLocalElev }` for B27-B29/B40/B44 & C31 F3).
local function stepCallTarget(idx, q, code, multiWrite, cur, srcKind, liveRef, prov, provPc, elev, lprod, bigRunMemo, qLines, ins, mrBase)
	local op = ins.op
	if op == OP.CAPTURE then
		if ins.a == 1 then
			local r = ins.b
			cur[r] = -3
			if srcKind then srcKind[r] = nil end
			if liveRef then liveRef[r] = true end
		end
		return
	elseif op == OP.CLOSEUPVALS then
		if liveRef then
			for r in liveRef do
				if r >= ins.a then liveRef[r] = nil end
			end
		end
		return
	end
	local memo = idx.ptUnionMemo
	local addMemo = idx.ptAddMemo
	local elevOp, elevSp, sibElev, elevLn, sibIsGu = false, nil, false, nil, false
	if (op == OP.MOVE or op == OP.GETUPVAL) and elev ~= nil then
		elevOp, elevSp, sibElev, elevLn, sibIsGu = isElevatedRetWrite(code, q.k, q.sizecode, ins.pc, qLines, lprod, bigRunMemo, srcKind)
	end
	local isLocalElev = elevSp ~= nil
	local recElev = (isLocalElev or sibElev) and { op = elevOp, ln = elevLn, gu = sibIsGu, loc = isLocalElev } or nil
	if elev then
		if op == OP.MOVE then
			elev[ins.a] = elev[ins.b] or recElev
		elseif op == OP.GETUPVAL then
			elev[ins.a] = recElev
		else
			for _, w in writesOf(ins) do elev[w] = nil end
		end
	end
	if prov then
		local allSpans = lprod and lprod.allSpans or nil
		local ln = qLines[ins.pc]
		-- B34: carry `elevSp` directly when `isElevatedRetWrite` matched a big or small producer
		-- span so a small span on the same line never shadows a matched big span!
		local spn, inSp = nil, false
		if isLocalElev and ln ~= nil then
			spn, inSp = elevSp, true
		elseif ln ~= nil and allSpans then
			local asp = spanAt(allSpans, ln)
			if asp ~= nil and ins.pc > (asp.cpc or -1) then
				spn, inSp = asp, true
			end
		end
		if op == OP.MOVE then
			local bp = prov[ins.b]
			if bp == -1 then
				prov[ins.a] = -1
				if provPc then provPc[ins.a] = nil end
			elseif inSp and (isLocalElev or (spn.mv and (not spn.po or poRetMove(code, q.k, q.sizecode, ins.pc, qLines, lprod, spn, srcKind)))
				or (spn.caps and spn.caps[ins.b])) then
				prov[ins.a] = ptAddMemo(bp, ln, addMemo)
				if provPc then provPc[ins.a] = ins.pc end
			else
				prov[ins.a] = bp
				if provPc then provPc[ins.a] = provPc[ins.b] end
			end
		else
			-- An O2-inlined `return y` of a param-only (`po`) producer always reaches the caller as
			-- an `OP.MOVE`, never a bare non-MOVE write (Opus N2).
			local stampNM = inSp and not spn.po
			local pv = stampNM and ptAddMemo(nil, ln, addMemo) or nil
			local ppc = stampNM and ins.pc or nil
			for _, w in writesOf(ins) do
				prov[w] = pv
				if provPc then provPc[w] = ppc end
			end
		end
	end
	if op == OP.GETIMPORT or op == OP.GETGLOBAL or op == OP.NAMECALL
		or op == OP.GETTABLE or op == OP.GETTABLEKS or op == OP.GETTABLEN then
		cur[ins.a] = (liveRef and liveRef[ins.a]) and -3 or -1
		if srcKind then
			srcKind[ins.a] = nil
		end
		if op == OP.NAMECALL then
			cur[ins.a + 1] = (liveRef and liveRef[ins.a + 1]) and -3 or -1
			if srcKind then
				srcKind[ins.a + 1] = nil
			end
		end
	elseif op == OP.DUPCLOSURE then
		local k = q.k[ins.d]
		cur[ins.a] = (liveRef and liveRef[ins.a]) and -3 or (k and k.proto or -2)
		if srcKind then
			srcKind[ins.a] = "decl"
		end
	elseif op == OP.NEWCLOSURE then
		cur[ins.a] = (liveRef and liveRef[ins.a]) and -3 or (q.p[ins.d] or -2)
		if srcKind then
			srcKind[ins.a] = "decl"
		end
	elseif op == OP.GETUPVAL then
		if liveRef and liveRef[ins.a] then
			cur[ins.a] = -3
		else
			local uv = resolveUpvalTarget(idx, q, ins.b, 0)
			cur[ins.a] = uv
		end
		if srcKind then
			srcKind[ins.a] = "upval"
		end
	elseif op == OP.MOVE then
		local bv = cur[ins.b]
		if (liveRef and liveRef[ins.a]) or bv == -3 then
			cur[ins.a] = -3
		elseif type(bv) == "number" and bv >= 0 and multiWrite and multiWrite[ins.b] then
			-- Reassigned local (`local h = other; h = note; h()`, Astra B12/B13/S19, Sonnet B1a/S1/S2):
			-- promote ONLY the exact proto ID `bv` to a dynamic singleton trie, never a wildcard.
			cur[ins.a] = ptSingleton(bv)
		else
			cur[ins.a] = bv
		end
		if srcKind then
			local sk = srcKind[ins.b]
			if sk == "decl" then
				srcKind[ins.a] = "from_decl"
			elseif sk == "upval" or sk == "from_decl" or sk == "alias" then
				srcKind[ins.a] = "alias"
			else
				srcKind[ins.a] = nil
			end
		end
	elseif op == OP.AND or op == OP.OR then
		if liveRef and liveRef[ins.a] then
			cur[ins.a] = -3
		else
			local bv, cv = cur[ins.b], cur[ins.c]
			if bv == -3 or cv == -3 then
				cur[ins.a] = -3
			elseif (bv ~= nil and bv ~= -1) or (cv ~= nil and cv ~= -1) then
				-- Force dynamic trie (not raw single pid) when selecting via AND/OR (`cb or noop`).
				local j = joinCallVal(bv or -1, cv or -1, memo)
				cur[ins.a] = (type(j) == "number" and j >= 0) and ptSingleton(j) or j
			else
				cur[ins.a] = -1
			end
		end
		if srcKind then
			srcKind[ins.a] = nil
		end
	elseif op == OP.ANDK or op == OP.ORK then
		if liveRef and liveRef[ins.a] then
			cur[ins.a] = -3
		else
			local bv = cur[ins.b]
			if bv == -3 then
				cur[ins.a] = -3
			elseif bv ~= nil and bv ~= -1 then
				cur[ins.a] = (type(bv) == "number" and bv >= 0) and ptSingleton(bv) or bv
			else
				cur[ins.a] = -1
			end
		end
		if srcKind then
			srcKind[ins.a] = nil
		end
	elseif op == OP.CALL then
		local fnv = cur[ins.a]
		local writes = writesOf(ins)
		if #writes > 0 then
			local nFixed, hasVarTail
			if ins.b > 0 then
				nFixed, hasVarTail = ins.b - 1, false
			else
				-- Multret call (`B == 0`): preserve fixed actual arguments before the tail CALL/GETVARARGS
				-- base (`mrBase`), e.g. `pick(f0, math.random())` (Astra S25).
				local tailR = mrBase and mrBase[ins.pc]
				if tailR and tailR > ins.a then
					nFixed, hasVarTail = tailR - ins.a - 1, true
				else
					nFixed, hasVarTail = 0, false
				end
			end
			local resVals = {}
			if fnv == -3 or fnv == -2 then
				for k = 1, #writes do
					resVals[k] = fnv
				end
			elseif type(fnv) == "number" and fnv >= 0 then
				local pSlots = getProtoRetSummary(idx, fnv).slots
				for k = 1, #writes do
					local rv = evalRetSlotSummary(pSlots[k], cur, ins.a, nFixed, hasVarTail, memo)
					resVals[k] = (type(rv) == "number" and rv >= 0) and ptSingleton(rv) or rv
				end
			elseif type(fnv) == "table" then
				for k = 1, #writes do
					local dsl = getDynSetRetSlot(idx, fnv, k)
					local rv = evalRetSlotSummary(dsl, cur, ins.a, nFixed, hasVarTail, memo)
					resVals[k] = (type(rv) == "number" and rv >= 0) and ptSingleton(rv) or rv
				end
			else
				for k = 1, #writes do
					resVals[k] = -1
				end
			end
			for k, w in writes do
				cur[w] = (liveRef and liveRef[w]) and -3 or resVals[k]
				if srcKind then
					srcKind[w] = nil
				end
			end
		end
	else
		for _, w in writesOf(ins) do
			cur[w] = (liveRef and liveRef[w]) and -3 or -1
			if srcKind then
				srcKind[w] = nil
			end
		end
	end
end

local function recordCallTarget(idx, qLines, lo, cur, srcKind, prov, provPc, elev, ins, out)
	local ln = qLines[ins.pc]
	if not (ln and ln >= lo) then
		return
	end
	local v = cur[ins.a]
	if v == -3 then
		local p = out.param
		if not p then
			p = {}
			out.param = p
		end
		p[ln] = true
		-- Record exact call arity (`ins.b`: 0 = multret, >= 1 => `b - 1` args) for `owner == callee`
		-- self-forwarding matching (Sonnet v7/v8 N7: `f(print)` / `apply(tostring, 1)`).
		local pa = out.paramArity
		if not pa then
			pa = {}
			out.paramArity = pa
		end
		local row = pa[ln]
		if not row then
			row = {}
			pa[ln] = row
		end
		row[ins.b] = true
	elseif type(v) == "table" then
		-- Keep immutable trie root directly per line (O(1) join, zero per-capturer leaf flattening,
		-- Astra S46 & Sonnet v10 V10-2); check `-2` presence in O(1) via `ptHas(v, -2)`.
		local dt = out.dynTrie
		if not dt then
			dt = {}
			out.dynTrie = dt
		end
		local prev = dt[ln]
		dt[ln] = prev and joinCallVal(prev, v, idx.ptUnionMemo) or v
		if ptHas(v, -2) then
			local u = out.upval
			if not u then
				u = {}
				out.upval = u
			end
			u[ln] = true
		end
		local sk = srcKind and srcKind[ins.a]
		local isEl = elev and elev[ins.a]
		-- Sonnet v10 V10-1 Variant C + Opus C31 F3: record `aliasDynPcs` when `sk == "alias"`, OR
		-- on a LOCALLY matched elevated producer return (`isEl and isEl.loc`, never a `sibOk` fallback
		-- that failed local-producer store matching!).
		if sk == "alias" or (isEl and isEl.loc and (sk == "from_decl" or sk == "upval")) then
			local adp = out.aliasDynPcs
			if not adp then adp = {}; out.aliasDynPcs = adp end
			adp[ins.pc] = v
			if prov and prov[ins.a] ~= nil then
				local app = out.aliasProvPcs
				if not app then app = {}; out.aliasProvPcs = app end
				app[ins.pc] = prov[ins.a]
				if provPc and provPc[ins.a] ~= nil then
					local apd = out.aliasProvDefPcs
					if not apd then apd = {}; out.aliasProvDefPcs = apd end
					apd[ins.pc] = provPc[ins.a]
				end
			end
		end
		if isEl then
			local ep = out.elevPcs
			if not ep then ep = {}; out.elevPcs = ep end
			ep[ins.pc] = v
			local eop = out.elevOps
			if not eop then eop = {}; out.elevOps = eop end
			eop[ins.pc] = isEl
		end
	elseif v == -2 then
		local u = out.upval
		if not u then
			u = {}
			out.upval = u
		end
		u[ln] = true
	elseif v ~= nil and v >= 0 then
		local bp = out.byProto
		if not bp then
			bp = {}
			out.byProto = bp
		end
		local row = bp[ln]
		if not row then
			row = {}
			bp[ln] = row
		end
		row[v] = true
		local sk = srcKind and srcKind[ins.a]
		local isEl = elev and elev[ins.a]
		if sk == "alias" or (isEl and isEl.loc and (sk == "from_decl" or sk == "upval")) then
			local apc = out.aliasPcs
			if not apc then apc = {}; out.aliasPcs = apc end
			apc[ins.pc] = v
			if prov and prov[ins.a] ~= nil then
				local app = out.aliasProvPcs
				if not app then app = {}; out.aliasProvPcs = app end
				app[ins.pc] = prov[ins.a]
				if provPc and provPc[ins.a] ~= nil then
					local apd = out.aliasProvDefPcs
					if not apd then apd = {}; out.aliasProvDefPcs = apd end
					apd[ins.pc] = provPc[ins.a]
				end
			end
		end
		if isEl then
			local ep = out.elevPcs
			if not ep then ep = {}; out.elevPcs = ep end
			ep[ins.pc] = v
			local eop = out.elevOps
			if not eop then eop = {}; out.elevOps = eop end
			eop[ins.pc] = isEl
		end
	end
end

-- Helper for S59/S63: add up to 3 distinct pids to a small list (3 distinct IDs guarantee a match
-- even when excluding both `calleeId` and `q.id`).
local function addPid3(lst, pid)
	for i = 1, #lst do
		if lst[i] == pid then return end
	end
	if #lst < 3 then
		lst[#lst + 1] = pid
	end
end

local function hasPidOtherThan2(lst, ex1, ex2)
	if not lst then return false end
	for i = 1, #lst do
		local pid = lst[i]
		if pid ~= ex1 and pid ~= ex2 then return true end
	end
	return false
end

local function addHeEntryToNode(node, e)
	local pid = e.pid
	local any = node.any
	if not any then any = {}; node.any = any end
	addPid3(any, pid)
	local bo = e.span and e.span.bodyOps or nil
	if not bo then
		local wo = node.wildOp
		if not wo then wo = {}; node.wildOp = wo end
		addPid3(wo, pid)
	else
		local byOp = node.byOp
		if not byOp then byOp = {}; node.byOp = byOp end
		for op in bo do
			local ol = byOp[op]
			if not ol then ol = {}; byOp[op] = ol end
			addPid3(ol, pid)
		end
	end
end

local function segInsertHe(tree, nodeIdx, l, r, ql, qr, e)
	if ql <= l and r <= qr then
		local nd = tree[nodeIdx]
		if not nd then nd = {}; tree[nodeIdx] = nd end
		addHeEntryToNode(nd, e)
		return
	end
	local mid = (l + r) // 2
	if ql <= mid then
		segInsertHe(tree, nodeIdx * 2, l, mid, ql, qr, e)
	end
	if qr > mid then
		segInsertHe(tree, nodeIdx * 2 + 1, mid + 1, r, ql, qr, e)
	end
end

-- Lazily build coordinate-compressed segment-tree index over `lprod.paramEntries` (Astra S59/S63/R6B):
-- indexes each producer's actual contiguous `lineRuns` (never a bounding box `[lo, hi]` spanning
-- unrelated functions when an earlier helper `pre()` is inlined into a later `q()`, Astra R6B!),
-- storing bounded 3-pid `(any, wildOp, byOp)` summaries in O(P log P) build and O(log P) query!
local function getParamHeIndex(lprod)
	local hi = lprod.heIx
	if hi then return hi end
	local exactByLine, multi, noSpanNode = {}, nil, nil
	for _, e in lprod.paramEntries do
		local sp = e.span
		if not sp then
			if not noSpanNode then noSpanNode = {} end
			addHeEntryToNode(noSpanNode, e)
		else
			for _, run in sp.lineRuns do
				if run.lo == run.hi then
					local nd = exactByLine[run.lo]
					if not nd then nd = {}; exactByLine[run.lo] = nd end
					addHeEntryToNode(nd, e)
				else
					multi = multi or {}
					multi[#multi + 1] = { lo = run.lo, hi = run.hi, e = e }
				end
			end
		end
	end
	local coords, tree = nil, nil
	if multi then
		local seenC = {}
		coords = {}
		for _, m in multi do
			local a, b = m.lo, m.hi + 1
			if not seenC[a] then seenC[a] = true; coords[#coords + 1] = a end
			if not seenC[b] then seenC[b] = true; coords[#coords + 1] = b end
		end
		table.sort(coords)
		local nSeg = #coords - 1
		if nSeg > 0 then
			local posOf = {}
			for i = 1, #coords do posOf[coords[i]] = i end
			tree = {}
			for _, m in multi do
				local ql = posOf[m.lo]
				local qr = posOf[m.hi + 1] - 1
				if ql <= qr then
					segInsertHe(tree, 1, 1, nSeg, ql, qr, m.e)
				end
			end
		end
	end
	hi = { exactByLine = exactByLine, coords = coords, tree = tree, noSpanNode = noSpanNode }
	lprod.heIx = hi
	return hi
end

local function heNodeMatches(nd, calleeId, qId, elevOp)
	if not nd then return false end
	if not elevOp then
		return hasPidOtherThan2(nd.any, calleeId, qId)
	end
	return hasPidOtherThan2(nd.wildOp, calleeId, qId)
		or (nd.byOp ~= nil and hasPidOtherThan2(nd.byOp[elevOp], calleeId, qId))
end

-- Check whether an enclosing parent of `q` has a non-vararg param-only producer `pid ~= calleeId`
-- actually covering `ln` (`lineSet[ln]`, Astra R6B) whose body contains `elevOp` (S56b/S59/S63/B44).
local function hasEnclosingParamProducerAtLine(idx, q, calleeId, ln, elevOp)
	local qId = q.id
	for _, par in idx.parents[qId] or EMPTY_LIST do
		local lprod = getLocalInlinedProducers(idx, par)
		if lprod and lprod.paramEntries and (lprod.paramNoSpan or lprod.paramSpans == true
			or lineInSpans(lprod.paramSpans, ln)) then
			if #lprod.paramEntries <= 4 then
				for _, e in lprod.paramEntries do
					if e.pid ~= calleeId and e.pid ~= qId
						and (not e.span or (e.span.lineSet and e.span.lineSet[ln]))
						and (not elevOp or not e.span or not e.span.bodyOps or e.span.bodyOps[elevOp]) then
						return true
					end
				end
			else
				local hi = getParamHeIndex(lprod)
				if heNodeMatches(hi.noSpanNode, calleeId, qId, elevOp)
					or heNodeMatches(hi.exactByLine[ln], calleeId, qId, elevOp) then
					return true
				end
				local tree = hi.tree
				if tree then
					local coords = hi.coords
					local nSeg = #coords - 1
					if ln >= coords[1] and ln < coords[nSeg + 1] then
						-- Find elementary segment `seg` with `coords[seg] <= ln < coords[seg + 1]`.
						local lo, hiB, seg = 1, nSeg, 1
						while lo <= hiB do
							local mid = (lo + hiB) // 2
							if coords[mid] <= ln then seg = mid; lo = mid + 1 else hiB = mid - 1 end
						end
						local nodeIdx, l, r = 1, 1, nSeg
						while true do
							if heNodeMatches(tree[nodeIdx], calleeId, qId, elevOp) then
								return true
							end
							if l == r then break end
							local mid = (l + r) // 2
							if seg <= mid then
								nodeIdx = nodeIdx * 2
								r = mid
							else
								nodeIdx = nodeIdx * 2 + 1
								l = mid + 1
							end
						end
					end
				end
			end
		end
	end
	return false
end

-- Targeted O(1) sibling closure-producer check for `GETUPVAL` returns (Astra B40 + `OC30_B40CTL_* = 0`):
-- lazily builds a per-`(calleeId, line)` 3-pid `(any, wildOp, byOp)` summary table over `cloEntries`
-- (`exactByLine[ln]` + `noSpanNode`, using `addHeEntryToNode`/`heNodeMatches`) so checking whether an
-- enclosing parent has a `singleBy[calleeId]` producer covering `ln` with `elevOp` is strictly O(1)!
local function getCloCalleeIndex(lprod, calleeId)
	local cache = lprod.cloByCalleeIx
	if not cache then cache = {}; lprod.cloByCalleeIx = cache end
	local hit = cache[calleeId]
	if hit ~= nil then return hit end
	local byCallee = lprod.cloByCallee
	if not byCallee then
		byCallee = {}
		lprod.cloByCallee = byCallee
		for _, e in lprod.cloEntries do
			if e.gotSingle then
				for cid in e.gotSingle do
					local lst = byCallee[cid]
					if not lst then lst = {}; byCallee[cid] = lst end
					lst[#lst + 1] = e
				end
			end
		end
	end
	local lst = byCallee[calleeId]
	if not lst then
		cache[calleeId] = false
		return false
	end
	local exactByLine, noSpanNode = {}, nil
	for _, e in lst do
		local sp = e.span
		if not sp then
			if not noSpanNode then noSpanNode = {} end
			addHeEntryToNode(noSpanNode, e)
		elseif sp.lineSet then
			for l in sp.lineSet do
				local nd = exactByLine[l]
				if not nd then nd = {}; exactByLine[l] = nd end
				addHeEntryToNode(nd, e)
			end
		end
	end
	hit = { exactByLine = exactByLine, noSpanNode = noSpanNode }
	cache[calleeId] = hit
	return hit
end

local function hasEnclosingClosureProducerAtLine(idx, q, calleeId, ln, elevOp)
	local qId = q.id
	for _, par in idx.parents[qId] or EMPTY_LIST do
		local lprod = getLocalInlinedProducers(idx, par)
		if lprod and lprod.cloEntries then
			local cix = getCloCalleeIndex(lprod, calleeId)
			if cix and (heNodeMatches(cix.noSpanNode, calleeId, qId, elevOp)
				or heNodeMatches(cix.exactByLine[ln], calleeId, qId, elevOp)) then
				return true
			end
		end
	end
	return false
end

-- Fast pre-check for path 0b so functions without any enclosing sibling producer (`dn #41`) skip
-- `getCallTargets` completely!
local function hasAnyEnclosingSiblingProducer(idx, q, calleeId)
	local qId = q.id
	for _, par in idx.parents[qId] or EMPTY_LIST do
		local lprod = getLocalInlinedProducers(idx, par)
		if lprod then
			if lprod.paramEntries then
				local own = lprod.paramByPid and lprod.paramByPid[calleeId]
				local qOwn = lprod.paramByPid and lprod.paramByPid[qId]
				local ex = (own and 1 or 0) + ((qOwn and qId ~= calleeId) and 1 or 0)
				if lprod.paramCount > ex then return true end
			end
			if lprod.singleBy and lprod.singleBy[calleeId] then
				return true
			end
		end
	end
	return false
end

-- Shared forward basic-block dataflow over reachable `q.origCode` (monotone finite-height lattice:
-- nil < {-1, pid, -2} < DYN_TRIE(subset of {-2, pids}) < -3, no wildcard overflow). Runs lazily
-- per candidate proto with a single-pass loop on straight-line code and a min-PC worklist over
-- pair-memoized 16-way persistent tries + live `CAPTURE REF` cell tracking (Astra S40/S45/S46,
-- Sonnet V10-1/V10-2).
local function computeCallTargets(idx, q, code, qLines, lo)
	if q.sizecode == 0 or not code[0] then
		return false
	end
	local hasJump, hasRefCap, mrBase = false, false, nil
	-- Seed `seenWrite` with entry parameter registers so overwriting a parameter once (`c = note`,
	-- Astra B12 / Sonnet v7 S2) marks it reassigned; reset scratch registers consumed by a 0-result
	-- CALL (`print("x")`, Astra S19 / Sonnet v8 N-a).
	local seenWrite, multiWrite = {}, nil
	for r = 0, q.numparams - 1 do
		seenWrite[r] = true
	end
	local lastMrA = nil
	local pc = 0
	while pc < q.sizecode do
		local ins = code[pc]
		if ins then
			local op = ins.op
			if op == OP.CAPTURE and ins.a == 1 then
				hasRefCap = true
			elseif not hasJump and jumpTarget(ins) ~= nil then
				hasJump = true
			end
			if op == OP.CALL and ins.b == 0 and lastMrA then
				mrBase = mrBase or {}
				mrBase[pc] = lastMrA
			end
			if (op == OP.CALL and ins.c == 0) or (op == OP.GETVARARGS and ins.b == 0) then
				lastMrA = ins.a
			elseif op == OP.CALL or op == OP.RETURN or op == OP.SETLIST or jumpTarget(ins) ~= nil then
				lastMrA = nil
			end
			if op == OP.CALL and ins.c == 1 then
				local lastArg = ins.b > 0 and (ins.a + ins.b - 1) or ins.a
				for r = ins.a, lastArg do
					if r >= q.numparams and not (multiWrite and multiWrite[r]) then
						seenWrite[r] = nil
					end
				end
			else
				for _, w in writesOf(ins) do
					if seenWrite[w] then
						if not multiWrite then
							multiWrite = {}
						end
						multiWrite[w] = true
					else
						seenWrite[w] = true
					end
				end
			end
			pc += ins.size
		else
			pc += 1
		end
	end
	local lprod = qLines and q.p[0] ~= nil and getLocalInlinedProducers(idx, q) or false
	local bigRunMemo = lprod and lprod.bigSpans and {} or nil
	local hasProv = lprod and (lprod.allSpans ~= nil or lprod.bigSpans ~= nil) or false
	local entry = {}
	local entryProv = hasProv and {} or nil
	for r = 0, q.numparams - 1 do
		entry[r] = -3
		if entryProv then entryProv[r] = -1 end
	end
	local out = {}
	if not hasJump then
		local cur = entry
		local srcKind = {}
		local liveRef = hasRefCap and {} or nil
		local prov = entryProv
		local provPc = hasProv and {} or nil
		local elev = {}
		pc = 0
		while pc < q.sizecode do
			local ins = code[pc]
			if ins then
				if ins.op == OP.CALL then
					recordCallTarget(idx, qLines, lo, cur, srcKind, prov, provPc, elev, ins, out)
				end
				stepCallTarget(idx, q, code, multiWrite, cur, srcKind, liveRef, prov, provPc, elev, lprod, bigRunMemo, qLines, ins, mrBase)
				pc += ins.size
			else
				pc += 1
			end
		end
		if not out.param and not out.dynTrie and not out.upval and not out.byProto then
			return false
		end
		return out
	end
	local memo = idx.ptUnionMemo
	local blockAt = buildBasicBlocks(q, code)
	local inSet = { [0] = entry }
	local inKind = { [0] = {} }
	local inRef = hasRefCap and { [0] = {} } or nil
	local inProv = entryProv and { [0] = entryProv } or nil
	local inProvPc = hasProv and { [0] = {} } or nil
	local inElev = { [0] = {} }
	local inQueue = { [0] = true }
	local heap = { 0 }
	while #heap > 0 do
		local bPc = pcHeapPop(heap)
		inQueue[bPc] = nil
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(inSet[bPc])
			local sk = table.clone(inKind[bPc])
			local lr = inRef and table.clone(inRef[bPc]) or nil
			local pr = inProv and table.clone(inProv[bPc]) or nil
			local pp = inProvPc and table.clone(inProvPc[bPc]) or nil
			local el = table.clone(inElev[bPc])
			for _, ins in blk.insns do
				stepCallTarget(idx, q, code, multiWrite, cur, sk, lr, pr, pp, el, lprod, bigRunMemo, qLines, ins, mrBase)
			end
			for _, sPc in blk.succs do
				local sin = inSet[sPc]
				if not sin then
					inSet[sPc] = table.clone(cur)
					inKind[sPc] = table.clone(sk)
					if inRef then inRef[sPc] = table.clone(lr) end
					if inProv then inProv[sPc] = table.clone(pr) end
					if inProvPc then inProvPc[sPc] = table.clone(pp) end
					inElev[sPc] = table.clone(el)
					inQueue[sPc] = true
					pcHeapPush(heap, sPc)
				else
					local skIn = inKind[sPc]
					local changed = false
					for r, cv in cur do
						local nv, grew = joinCallValGrew(sin[r], cv, memo)
						if grew then
							sin[r] = nv
							changed = true
						end
					end
					for r, ck in sk do
						local jk = joinSrcKind(skIn[r], ck)
						if jk ~= skIn[r] then
							skIn[r] = jk
							changed = true
						end
					end
					if inRef then
						local sr = inRef[sPc]
						for r in lr do
							if not sr[r] then
								sr[r] = true
								changed = true
							end
						end
					end
					if inProv then
						local sp = inProv[sPc]
						for r, pv in pr do
							local np, grew = joinProvGrew(sp[r], pv, memo)
							if grew then
								sp[r] = np
								changed = true
							end
						end
					end
					if inProvPc then
						local spp = inProvPc[sPc]
						for r, dpc in pp do
							if not spp[r] or dpc > spp[r] then
								spp[r] = dpc
								changed = true
							end
						end
					end
					local sel = inElev[sPc]
					for r, eop in el do
						if not sel[r] then
							sel[r] = eop
							changed = true
						end
					end
					if changed and not inQueue[sPc] then
						inQueue[sPc] = true
						pcHeapPush(heap, sPc)
					end
				end
			end
		end
	end
	for bPc, sin in inSet do
		local blk = blockAt[bPc]
		if blk then
			local cur = table.clone(sin)
			local sk = table.clone(inKind[bPc])
			local lr = inRef and table.clone(inRef[bPc]) or nil
			local pr = inProv and table.clone(inProv[bPc]) or nil
			local pp = inProvPc and table.clone(inProvPc[bPc]) or nil
			local el = table.clone(inElev[bPc])
			for _, ins in blk.insns do
				if ins.op == OP.CALL then
					recordCallTarget(idx, qLines, lo, cur, sk, pr, pp, el, ins, out)
				end
				stepCallTarget(idx, q, code, multiWrite, cur, sk, lr, pr, pp, el, lprod, bigRunMemo, qLines, ins, mrBase)
			end
		end
	end
	if not out.param and not out.dynTrie and not out.upval and not out.byProto then
		return false
	end
	return out
end

-- Check along all control-flow paths from `startPc` that closure register `R` (stored into table
-- register `T` with temp boundary `freeLimit`) is dead after the store: never read (including by
-- RETURN), and before any write `> freeLimit` every path hits either RETURN, a write `w == freeLimit`,
-- or a CALL `< T` consuming `T` as a temporary argument (Astra B1/B7/S6/S11, Sonnet v6 NIT 3).
local function isTempRegDeadAfter(q, code, startPc, R, T, freeLimit)
	local seen = {}
	local stack = { startPc }
	while #stack > 0 do
		local pc = table.remove(stack)
		while pc < q.sizecode do
			if seen[pc] then
				break
			end
			seen[pc] = true
			local ins = code[pc]
			if not ins then
				break
			end
			local reads, writes = readsWrites(ins)
			if table.find(reads, R) then
				return false
			end
			if ins.op == OP.RETURN then
				break
			end
			local minGeF
			for _, w in writes do
				if w >= freeLimit and (not minGeF or w < minGeF) then
					minGeF = w
				end
			end
			if minGeF then
				if minGeF <= freeLimit then
					break
				end
				return false
			end
			if ins.op == OP.CALL and ins.a < T and table.find(reads, T) then
				break
			end
			if jumpTarget(ins) ~= nil then
				for _, t in successors(q, ins) do
					if code[t] and not seen[t] then
						table.insert(stack, t)
					end
				end
				break
			end
			pc += ins.size
		end
	end
	return true
end

-- Lazily identify single-line anonymous table-literal callbacks (`{ __lt = function() ... end,
-- __le = function() ... end }`, `{ [key] = fn1, b = fn2 }`, `{ 1, a = fn1, b = fn2 }`,
-- `{ fn1, fn2 }`): tag each temporary callback with its exact constructor site
-- `(creatorProtoId, tablePc)` so `ownerAllowsCallee` vetoes ONLY pairs `(owner, p)` stored into the
-- EXACT SAME table literal constructor on the same line (Astra B1/S6/S11, Sonnet A).
local function computeTableLitCb(chunk)
	local tableLitCb, notTableLitCb = {}, {}
	for id = 0, #chunk.protos do
		local q = chunk.protos[id]
		local code = q.origCode or q.code
		-- Fast skip: ignore protos that create no closures at all.
		local hasClosure = false
		for _, ins in code do
			if ins.op == OP.NEWCLOSURE or ins.op == OP.DUPCLOSURE then
				hasClosure = true
				break
			end
		end
		if not hasClosure then
			continue
		end
		local leaders = { [0] = true }
		local lpc = 0
		while lpc < q.sizecode do
			local ins = code[lpc]
			if ins then
				local nxtPc = lpc + ins.size
				local succ = successors(q, ins)
				if #succ ~= 1 or succ[1] ~= nxtPc then
					if nxtPc < q.sizecode and code[nxtPc] then
						leaders[nxtPc] = true
					end
					for _, t in succ do
						if code[t] then
							leaders[t] = true
						end
					end
				end
				lpc = nxtPc
			else
				lpc += 1
			end
		end
		local lastTablePc = {}
		local pc = 0
		while pc < q.sizecode do
			if leaders[pc] then
				table.clear(lastTablePc)
			end
			local ins = code[pc]
			if not ins then
				pc += 1
				continue
			end
			local pid
			if ins.op == OP.NEWCLOSURE then
				pid = q.p[ins.d]
			elseif ins.op == OP.DUPCLOSURE then
				local k = q.k[ins.d]
				pid = k and k.proto
			end
			if pid then
				local R = ins.a
				local nxtPc = pc + ins.size
				while code[nxtPc] and code[nxtPc].op == OP.CAPTURE do
					nxtPc += code[nxtPc].size
				end
				local nxt = code[nxtPc]
				local storePc, storeIns, T, freeLimit
				if nxt and not leaders[nxtPc] and nxt.a == R
					and (nxt.op == OP.SETTABLEKS or nxt.op == OP.SETTABLEN or nxt.op == OP.SETTABLE)
					and nxt.b < R and lastTablePc[nxt.b] then
					storePc, storeIns, T, freeLimit = nxtPc, nxt, nxt.b, R
				elseif nxt then
					-- Positional array table literal: consecutive elements above `T` flushed by SETLIST.
					local scanPc = nxtPc
					while scanPc < q.sizecode and not leaders[scanPc] do
						local si = code[scanPc]
						if not si then
							break
						end
						if si.op == OP.SETLIST and si.a < R and si.b <= R
							and (si.c == 0 or R <= si.b + si.c - 2) and lastTablePc[si.a] then
							storePc, storeIns, T, freeLimit = scanPc, si, si.a, si.b
							break
						end
						local bad = false
						for _, w in writesOf(si) do
							if w <= R then
								bad = true
								break
							end
						end
						if bad or jumpTarget(si) ~= nil or si.op == OP.RETURN then
							break
						end
						scanPc += si.size
					end
				end
				local isTempReg = storeIns ~= nil and not liveLocvar(q, R, storePc)
					and isTempRegDeadAfter(q, code, storePc + storeIns.size, R, T, freeLimit)
				if isTempReg then
					local tkey = id * 1048576 + lastTablePc[T]
					local prev = tableLitCb[pid]
					if prev == nil then
						tableLitCb[pid] = tkey
					elseif prev ~= tkey then
						notTableLitCb[pid] = true
					end
				else
					notTableLitCb[pid] = true
				end
			end
			if ins.op == OP.NEWTABLE or ins.op == OP.DUPTABLE then
				lastTablePc[ins.a] = pc
			else
				for _, w in writesOf(ins) do
					lastTablePc[w] = nil
				end
			end
			pc += ins.size
		end
	end
	for pid in notTableLitCb do
		tableLitCb[pid] = nil
	end
	return tableLitCb
end

-- p.p is 0-based (src/bytecode.luau), so child index 0 is valid even when #p.p == 0.
local function eulerTourProto(root, chunk, tin, tout, timer)
	local stack = { { p = root, i = 0 } }
	while #stack > 0 do
		local top = stack[#stack]
		if top.i == 0 then
			timer += 1
			tin[top.p] = timer
		end
		local cid = top.p.p[top.i]
		top.i += 1
		if cid ~= nil then
			local ch = chunk.protos[cid]
			if ch and not tin[ch] then
				table.insert(stack, { p = ch, i = 0 })
			end
		else
			tout[top.p] = timer
			table.remove(stack)
		end
	end
	return timer
end

-- Exact non-trivial opcode+constant key used to check whether a parent proto's instruction sequence
-- on a child's boundary line actually came from inlining that child (Astra S15/S23, Sonnet N2).
local function childBodyOpKey(q, ins)
	local op = ins.op
	if op == OP.MOVE or op == OP.RETURN or op == OP.PREPVARARGS or op == OP.NOP
		or op == OP.NEWCLOSURE or op == OP.DUPCLOSURE or op == OP.CAPTURE then
		return nil
	elseif op == OP.GETIMPORT then
		return "GI:" .. table.concat(importPath(q, ins.aux), ".")
	elseif op == OP.GETGLOBAL or op == OP.GETTABLEKS or op == OP.SETTABLEKS then
		local k = q.k[ins.aux]
		return k and k.type == "string" and (op .. ":" .. k.value) or op
	elseif op == OP.LOADK then
		local k = q.k[ins.d]
		return k and (op .. ":" .. k.type .. ":" .. tostring(k.value)) or op
	elseif op == OP.LOADN then
		return "LN:" .. ins.d
	elseif op == OP.LOADB then
		return "LB:" .. ins.b .. ":" .. ins.c
	elseif (op >= OP.ADDK and op <= OP.POWK) or op == OP.ANDK or op == OP.ORK or op == OP.IDIVK then
		local k = q.k[ins.c]
		return k and (op .. ":" .. tostring(k.value)) or op
	end
	return op
end

local function isBareLoadKey(key)
	if type(key) == "string" then
		local p2 = string.sub(key, 1, 3)
		if p2 == "LN:" or p2 == "LB:" or p2 == "GI:" then
			return true
		end
		local sep = string.find(key, ":", 1, true)
		if sep then
			local op = tonumber(string.sub(key, 1, sep - 1))
			return op == OP.LOADK or op == OP.GETGLOBAL
		end
		return false
	end
	return key == OP.LOADNIL or key == OP.LOADK or key == OP.LOADKX
		or key == OP.GETGLOBAL or key == OP.GETIMPORT or key == OP.GETUPVAL or key == OP.CALL
end

-- Lazily group non-trivial op keys of `q` by line in ONE O(|q.code|) pass, shared by both
-- `buildNoInlineOwnerIndex` and `hasForeignChildLine` (Astra S29, Sonnet v8 S1).
local function getProtoLineOpSeqs(lineSeqCache, q)
	local byLine = lineSeqCache[q]
	if byLine ~= nil then
		return byLine
	end
	byLine = {}
	local code = q.origCode or q.code
	local qLines = q.lines
	if qLines then
		local pc = 0
		while pc < q.sizecode do
			local ins = code[pc]
			if ins then
				local ln = qLines[pc]
				if ln then
					local key = childBodyOpKey(q, ins)
					if key ~= nil then
						local seq = byLine[ln]
						if not seq then
							seq = {}
							byLine[ln] = seq
						end
						table.insert(seq, key)
					end
				end
				pc += ins.size
			else
				pc += 1
			end
		end
	end
	lineSeqCache[q] = byLine
	return byLine
end

-- Linear O(nq + nc) KMP contiguous sequence search (Astra S30).
local function kmpSeqMatch(qSeq, cSeq)
	local nc, nq = #cSeq, #qSeq
	if nc == 0 or nq < nc then
		return false
	end
	if nc == 1 and isBareLoadKey(cSeq[1]) then
		return false
	end
	local pi = table.create(nc, 0)
	local k = 0
	for i = 2, nc do
		local ci = cSeq[i]
		while k > 0 and cSeq[k + 1] ~= ci do
			k = pi[k]
		end
		if cSeq[k + 1] == ci then
			k += 1
			pi[i] = k
		end
	end
	local j = 0
	for i = 1, nq do
		local qi = qSeq[i]
		while j > 0 and cSeq[j + 1] ~= qi do
			j = pi[j]
		end
		if cSeq[j + 1] == qi then
			j += 1
			if j == nc then
				return true
			end
		end
	end
	return false
end

-- Check whether any child in `kids` has its boundary-line body sequence appear contiguously inside
-- `qSeq` in worst-case linear O(|qSeq| + sum |cSeq|) time: uses KMP for a single child and exact
-- Aho-Corasick multi-pattern automaton for >= 2 children (Sonnet v8 S1 + Astra S28/S30).
local function anyBoundaryKidMatches(lineSeqCache, qSeq, kids, ln)
	local nq = #qSeq
	if nq == 0 or not kids or #kids == 0 then
		return false
	end
	if #kids == 1 then
		local cSeq = getProtoLineOpSeqs(lineSeqCache, kids[1])[ln]
		return cSeq ~= nil and kmpSeqMatch(qSeq, cSeq)
	end
	local gotoTbl = { {} }
	local out = {}
	local hasAny = false
	for _, c in kids do
		local cSeq = getProtoLineOpSeqs(lineSeqCache, c)[ln]
		if cSeq then
			local nc = #cSeq
			if nc > 0 and nc <= nq and not (nc == 1 and isBareLoadKey(cSeq[1])) then
				local st = 1
				for j = 1, nc do
					local tok = cSeq[j]
					local row = gotoTbl[st]
					local nxt = row[tok]
					if not nxt then
						nxt = #gotoTbl + 1
						gotoTbl[nxt] = {}
						row[tok] = nxt
					end
					st = nxt
				end
				out[st] = true
				hasAny = true
			end
		end
	end
	if not hasAny then
		return false
	end
	local fail = table.create(#gotoTbl, 1)
	local queue = {}
	for _, nxt in gotoTbl[1] do
		fail[nxt] = 1
		table.insert(queue, nxt)
	end
	local head = 1
	while head <= #queue do
		local u = queue[head]
		head += 1
		local fu = fail[u]
		for tok, v in gotoTbl[u] do
			local f = fu
			while f ~= 1 and not gotoTbl[f][tok] do
				f = fail[f]
			end
			f = gotoTbl[f][tok] or 1
			fail[v] = f
			if out[f] then
				out[v] = true
			end
			table.insert(queue, v)
		end
	end
	local st = 1
	for i = 1, nq do
		local tok = qSeq[i]
		while st ~= 1 and not gotoTbl[st][tok] do
			st = fail[st]
		end
		st = gotoTbl[st][tok] or 1
		if out[st] then
			return true
		end
	end
	return false
end

local function hasNonVarargCallTarget(chunk, ct)
	if not ct then
		return false
	end
	if ct.param or ct.dynTrie or ct.upval then
		return true
	end
	if ct.byProto then
		for _, row in ct.byProto do
			for pid in row do
				local P = chunk.protos[pid]
				if not P or not P.isvararg then
					return true
				end
			end
		end
	end
	return false
end

local function buildNoInlineOwnerIndex(chunk)
	local parents, endLine, inlinedTarget = {}, {}, {}
	local homeParent = {}
	local isTree = true
	for id = 0, #chunk.protos do
		local q = chunk.protos[id]
		for _, cid in q.p do
			local ps = parents[cid]
			if ps then
				isTree = false
				table.insert(ps, q)
			else
				parents[cid] = { q }
				homeParent[cid] = q
			end
		end
	end
	-- O(P) Euler tour on trees -> O(1) isAncestor. On O2 DAGs where an inner child proto is copied
	-- into multiple callers, pick the earliest enclosing parent (smallest proto id) as its lexical home.
	local tin, tout
	if isTree then
		tin, tout = {}, {}
		local timer = 0
		if chunk.main then
			timer = eulerTourProto(chunk.main, chunk, tin, tout, timer)
		end
		for id = 0, #chunk.protos do
			local q = chunk.protos[id]
			if not tin[q] then
				timer = eulerTourProto(q, chunk, tin, tout, timer)
			end
		end
	end
	for id = 0, #chunk.protos do
		protoMaxLine(chunk, chunk.protos[id], endLine)
	end
	-- Group each proto under its lexical home parent (smallest enclosing proto id) so copied child
	-- protos in an O2 inline chain do not truncate an owner's sibling gap.
	local homeKids = {}
	for cid, par in homeParent do
		local ch = chunk.protos[cid]
		if ch and ch.linedefined and ch.linedefined > 0 then
			local list = homeKids[par]
			if not list then
				list = {}
				homeKids[par] = list
			end
			table.insert(list, ch)
		end
	end
	local nextSibLine = {}
	for par, kids in homeKids do
		table.sort(kids, sortProtoByLine)
		local nextDistinct = {}
		local nx = nil
		for i = #kids, 1, -1 do
			if i < #kids and kids[i + 1].linedefined > kids[i].linedefined then
				nx = kids[i + 1].linedefined
			end
			nextDistinct[i] = nx
		end
		for i, ch in kids do
			local lim = nextDistinct[i] and (nextDistinct[i] - 1) or endLine[par]
			if lim and (not nextSibLine[ch] or lim < nextSibLine[ch]) then
				nextSibLine[ch] = lim
			end
		end
	end
	-- Pre-classify each proto once in a single O(code) pass; child boundary sequence checks,
	-- call-target dataflow, and table-literal detection all run lazily only when triggered.
	local lineSeqCache = {}
	local hasInlinedMap, rawCallsMap, intervals = {}, {}, {}
	for id = 0, #chunk.protos do
		local q = chunk.protos[id]
		local lo, hi = q.linedefined, endLine[q]
		if q.lines and lo and hi and lo > 0 then
			local code = q.origCode or q.code
			local qLines = q.lines
			local keepOwner = not q.isvararg and q ~= chunk.main
			local interiorSpans, boundaryKids
			if keepOwner and q.p[0] ~= nil then
				local raw = {}
				for _, cid in q.p do
					local c = chunk.protos[cid]
					local clo, chi = c and c.linedefined, c and endLine[c]
					if clo and chi and clo > lo then
						if chi > clo + 1 then
							table.insert(raw, { lo = clo + 1, hi = chi - 1 })
						end
						boundaryKids = boundaryKids or {}
						local b1 = boundaryKids[clo]
						if not b1 then
							b1 = {}
							boundaryKids[clo] = b1
						end
						table.insert(b1, c)
						if chi ~= clo then
							local b2 = boundaryKids[chi]
							if not b2 then
								b2 = {}
								boundaryKids[chi] = b2
							end
							table.insert(b2, c)
						end
					end
				end
				interiorSpans = mergeSpans(raw)
			end
			local hasInlined, rawCalls, candBound = false, nil, nil
			for pc, ins in code do
				local op = ins.op
				local ln = qLines[pc]
				if ln then
					if ln < lo then
						hasInlined = true
						inlinedTarget[ln] = true
					elseif keepOwner then
						if op == OP.CALL then
							rawCalls = rawCalls or {}
							rawCalls[ln] = true
						elseif interiorSpans and lineInSpans(interiorSpans, ln) then
							if op ~= OP.NEWCLOSURE and op ~= OP.DUPCLOSURE and op ~= OP.CAPTURE and op ~= OP.RETURN then
								hasInlined = true
							end
						elseif not hasInlined and boundaryKids and boundaryKids[ln] then
							if op ~= OP.NEWCLOSURE and op ~= OP.DUPCLOSURE and op ~= OP.CAPTURE
								and op ~= OP.RETURN and op ~= OP.MOVE and op ~= OP.PREPVARARGS and op ~= OP.NOP then
								candBound = candBound or {}
								candBound[ln] = true
							end
						end
					end
				end
			end
			if keepOwner and not hasInlined and candBound then
				local qByLine = getProtoLineOpSeqs(lineSeqCache, q)
				for ln in candBound do
					local qSeq = qByLine[ln]
					if qSeq and anyBoundaryKidMatches(lineSeqCache, qSeq, boundaryKids[ln], ln) then
						hasInlined = true
						break
					end
				end
			end
			if keepOwner then
				local effHi = hi
				-- Extend any proto with an inlined body up to its next lexical sibling so an erased
				-- tail (even after surviving own lines, Astra B5) remains reachable; lines past
				-- `endLine[q]` still require `protoSharesLine(q, callee)` (Astra S8 / S10).
				if hasInlined and nextSibLine[q] and nextSibLine[q] > effHi then
					effHi = nextSibLine[q]
				end
				if hasInlined then
					hasInlinedMap[q] = true
				end
				if rawCalls then
					rawCallsMap[q] = rawCalls
				end
				table.insert(intervals, { p = q, lo = lo, hi = effHi })
			end
		end
	end
	local idx = {
		chunk = chunk,
		parents = parents,
		tin = tin,
		tout = tout,
		endLine = endLine,
		inlinedTarget = inlinedTarget,
		hasInlined = hasInlinedMap,
		rawCalls = rawCallsMap,
		nonGlobalCalls = {},
		upvalCreators = nil,
		protoRegWrites = {},
		upvalTargetCache = {},
		upvalInProg = {},
		ptUnionMemo = {},
		ptAddMemo = {},
		protoRetSummary = {},
		dynRetCache = nil,
		lineSeqCache = lineSeqCache,
		localInlinedProd = {},
		tableLitCb = nil,
		pointIdx = {},
		pointByLine = {},
		foreignLines = {},
		ivTree = nil,
		argIdx = { tin = {}, tout = {}, pos = {}, dag = {}, hit = {}, timer = 0 },
		protoLineSet = {},
		sharesLineMemo = {},
	}
	local active, pointByLine = {}, idx.pointByLine
	for _, iv in intervals do
		local q = iv.p
		if not hasInlinedMap[q] and iv.lo == iv.hi and inlinedTarget[iv.lo] then
			-- A single-line wrapper that inlined an earlier same-line helper (`w1` in a two-line
			-- wrapper chain, Sonnet v6 B2 / v7 N1) may carry only global/import or non-inlinable
			-- vararg calls; treat it as an inlined-body owner when it has no non-vararg local target.
			local raw = rawCallsMap[q]
			local ct = false
			if raw then
				ct = computeCallTargets(idx, q, q.origCode or q.code, q.lines, q.linedefined)
				idx.nonGlobalCalls[q] = ct
			end
			if not hasNonVarargCallTarget(chunk, ct) then
				hasInlinedMap[q] = true
			end
		end
		if hasInlinedMap[q] then
			if iv.lo == iv.hi then
				local list = pointByLine[iv.lo]
				if not list then
					list = {}
					pointByLine[iv.lo] = list
				end
				table.insert(list, q)
			else
				table.insert(active, iv)
			end
		elseif rawCallsMap[q] then
			-- Without an inlined body, `q` can only own its explicit OP.CALL lines; indexing those
			-- lines directly in `pointByLine` avoids building/traversing `ivTree` on non-inlined
			-- chunks (e.g. O1) while remaining 100% equivalent to interval stabbing.
			for ln in rawCallsMap[q] do
				local list = pointByLine[ln]
				if not list then
					list = {}
					pointByLine[ln] = list
				end
				table.insert(list, q)
			end
		end
	end
	idx.ivTree = buildIntervalTree(active)
	return idx
end

local function isAncestorOf(idx, maybeAnc, p)
	if maybeAnc == p then
		return true
	end
	local tin = idx.tin
	if tin then
		local aIn, pIn = tin[maybeAnc], tin[p]
		return aIn ~= nil and pIn ~= nil and aIn <= pIn and idx.tout[p] <= idx.tout[maybeAnc]
	end
	-- Bounded DFS on DAGs without caching O(depth^2) full ancestor tables.
	local visited = { [p] = true }
	local stack = { p }
	while #stack > 0 do
		local cur = table.remove(stack)
		for _, par in idx.parents[cur.id] or EMPTY_LIST do
			if par == maybeAnc then
				return true
			end
			if not visited[par] then
				visited[par] = true
				table.insert(stack, par)
			end
		end
	end
	return false
end

function Printer:inlineOwnerIndex()
	local box = self.noInlineIdxBox
	if not box then
		box = {}
		self.noInlineIdxBox = box
	end
	local idx = box.idx
	if not idx then
		idx = buildNoInlineOwnerIndex(self.chunk)
		box.idx = idx
	end
	return idx
end

-- Lazily check whether `owner` and `callee` share at least one line in their bytecode, memoizing
-- both distinct line sets and `(a, b)` pair results so repeated checks against a large callee are
-- O(1) after the first intersection (Astra S8 / S10 / Sonnet SF2).
local function protoLineSetOf(idx, q)
	local cache = idx.protoLineSet
	local sq = cache[q]
	if sq == nil then
		local set, cnt = {}, 0
		if q.lines then
			for _, ln in q.lines do
				if not set[ln] then
					set[ln] = true
					cnt += 1
				end
			end
		end
		sq = { set = set, n = cnt }
		cache[q] = sq
	end
	return sq
end

local function protoSharesLine(idx, a, b)
	local memo = idx.sharesLineMemo
	local row = memo[a]
	if row then
		local got = row[b]
		if got ~= nil then
			return got
		end
	else
		row = {}
		memo[a] = row
	end
	local sa, sb = protoLineSetOf(idx, a), protoLineSetOf(idx, b)
	local small, big = sa, sb
	if sb.n < sa.n then
		small, big = sb, sa
	end
	local found = false
	for ln in small.set do
		if big.set[ln] then
			found = true
			break
		end
	end
	row[b] = found
	return found
end

local function getCallTargets(idx, q)
	if not idx.rawCalls[q] and q ~= idx.chunk.main and not q.isvararg then
		return false
	end
	local ct = idx.nonGlobalCalls[q]
	if ct == nil then
		ct = computeCallTargets(idx, q, q.origCode or q.code, q.lines, q.linedefined)
		idx.nonGlobalCalls[q] = ct
	end
	return ct
end

local function callTargetsAllow(ct, line, calleeId, sameLine)
	if not ct then
		return false
	end
	if ct.param and ct.param[line] then
		return true
	end
	local dt = ct.dynTrie and ct.dynTrie[line]
	if dt and ptHas(dt, calleeId) then
		return true
	end
	-- On minified/same-line code (`owner` and `p` share one physical line), suppress mutual
	-- wrapping from unrelated same-line functions making direct single-def local/upval calls.
	if sameLine then
		return false
	end
	if ct.upval and ct.upval[line] then
		return true
	end
	local row = ct.byProto and ct.byProto[line]
	return row ~= nil and row[calleeId] == true
end

local function getTableLitCb(idx)
	local t = idx.tableLitCb
	if t == nil then
		t = computeTableLitCb(idx.chunk)
		idx.tableLitCb = t
	end
	return t
end

local function lowerBoundInt(arr, val)
	local lo, hi = 1, #arr + 1
	while lo < hi do
		local mid = (lo + hi) // 2
		if arr[mid] < val then
			lo = mid + 1
		else
			hi = mid
		end
	end
	return lo
end

-- Lazily compute sorted strictly-interior multiline child spans `(clo, chi)` plus verified closing
-- lines `chi` for parent `p` when `not optimizedInput(chunk)` (Astra B6/B8/B11/B16/B19/B20/B24/S16/S17/S20/S27/S29/S36):
--   - Strictly interior lines `(clo, chi)` when `chi > clo + 1`;
--   - Closing line `chi` (`chi > clo`) ONLY when corroborated by:
--     (a) `p` executing an instruction strictly inside `(clo, chi)` (O(log L) lower-bound lookup), OR
--     (b) a non-CALL, non-loop-back, non-table-store backward line transition from `prevLn > chi`
--         into `clo` or `chi` (handles B11 while excluding O0 closing-line code S16 and table stores S27), OR
--     (c) a >= 2-op unstripped contiguous body sequence with a non-bare-load op, OR
--     (d) for a 0-param child `ch.c`: either `idx.hasInlined[ch.c]` with an earlier foreign line
--         `< clo` shared with `p` (copied producer alias B24, 0 O0 collateral), or a shared dynamic
--         reassigned callee `dynTrie[chi]` between `ch.c` and `p` (B16/B19/B20, rejects O0 `f(true)` S36).
local function hasForeignChildLine(idx, p, line)
	local entry = idx.foreignLines[p]
	if entry == nil then
		local raw, kids = {}, nil
		if p.p[0] ~= nil then
			for _, cid in p.p do
				local c = idx.chunk.protos[cid]
				local clo, chi = c and c.linedefined, c and idx.endLine[c]
				if clo and chi and clo >= p.linedefined and chi > clo then
					if chi > clo + 1 then
						table.insert(raw, { lo = clo + 1, hi = chi - 1 })
					end
					kids = kids or {}
					table.insert(kids, { clo = clo, chi = chi, c = c })
				end
			end
		end
		if not kids then
			idx.foreignLines[p] = false
			return false
		end
		local spans = mergeSpans(raw)
		-- Single O(|p.code|) pass: collect distinct lines and backward non-CALL/non-loop/non-store transitions.
		local lineSet, distinctLines, backMax = {}, {}, {}
		local code = p.origCode or p.code
		local pLines = p.lines
		if pLines then
			local prevLn = nil
			local pc = 0
			while pc < p.sizecode do
				local ins = code[pc]
				if ins then
					local ln = pLines[pc]
					if ln then
						if not lineSet[ln] then
							lineSet[ln] = true
							table.insert(distinctLines, ln)
						end
						local op = ins.op
						if prevLn and ln < prevLn
							and op ~= OP.CALL and op ~= OP.FORNLOOP and op ~= OP.FORGLOOP and op ~= OP.JUMPBACK
							and op ~= OP.SETTABLE and op ~= OP.SETTABLEKS and op ~= OP.SETTABLEN and op ~= OP.SETLIST then
							if not backMax[ln] or prevLn > backMax[ln] then
								backMax[ln] = prevLn
							end
						end
						prevLn = ln
					end
					pc += ins.size
				else
					pc += 1
				end
			end
			table.sort(distinctLines)
		end
		-- Single O(C log L) pass over children + shared lazy O(|p.code|) line-op index (Astra S20/S29).
		local closing, pByLine, pCtLoaded, pCt = nil, nil, false, nil
		for _, ch in kids do
			local clo, chi = ch.clo, ch.chi
			local hit = false
			if chi > clo + 1 and #distinctLines > 0 then
				local pos = lowerBoundInt(distinctLines, clo + 1)
				if pos <= #distinctLines and distinctLines[pos] <= chi - 1 then
					hit = true
				end
			end
			if not hit and lineSet[chi] then
				if (backMax[chi] and backMax[chi] > chi)
					or (backMax[clo] and backMax[clo] > chi) then
					hit = true
				elseif ch.c.numparams == 0 and ch.c.sizecode <= 32 then
					if not pByLine then
						pByLine = getProtoLineOpSeqs(idx.lineSeqCache, p)
					end
					local qSeq = pByLine[chi]
					local cSeq = qSeq and getProtoLineOpSeqs(idx.lineSeqCache, ch.c)[chi]
					if cSeq and #cSeq >= 2 and #qSeq >= #cSeq then
						local hasCompute = false
						for _, k in cSeq do
							if not isBareLoadKey(k) then
								hasCompute = true
								break
							end
						end
						if hasCompute and kmpSeqMatch(qSeq, cSeq) then
							hit = true
						end
					end
					if not hit and idx.hasInlined[ch.c] and ch.c.lines then
						-- Child itself inlined an earlier helper (`ln < clo`, e.g. `apply` inlined
						-- `pick`, Astra B24): if `p` also executes that earlier foreign line, `ch.c`'s
						-- body was copied into `p` (zero O0 false positives).
						for _, cln in ch.c.lines do
							if cln < clo and lineSet[cln] then
								hit = true
								break
							end
						end
					end
					if not hit and ch.c.nups > 0 then
						-- Capturing 0-param child (`B16`/`B19`/`B20`): corroborate via shared
						-- reassigned callee `dynTrie[chi]` between `ch.c` and `p` (Astra S36 = 0).
						local cCt = getCallTargets(idx, ch.c)
						local cDt = cCt and cCt.dynTrie and cCt.dynTrie[chi]
						if cDt then
							if not pCtLoaded then
								pCtLoaded = true
								pCt = getCallTargets(idx, p)
							end
							local pDt = pCt and pCt.dynTrie and pCt.dynTrie[chi]
							if pDt then
								local cFlat = {}
								ptCollectToSet(cDt, 0, cFlat)
								for cid in cFlat do
									if cid >= 0 and ptHas(pDt, cid) then
										hit = true
										break
									end
								end
							end
						end
					end
				end
			end
			if hit then
				closing = closing or {}
				closing[chi] = true
			end
		end
		if not spans and not closing then
			idx.foreignLines[p] = false
			return false
		end
		entry = { spans = spans, closing = closing }
		idx.foreignLines[p] = entry
	end
	if entry == false then
		return false
	end
	return (entry.spans ~= nil and lineInSpans(entry.spans, line))
		or (entry.closing ~= nil and entry.closing[line] == true)
end

-- Check whether an owner `owner ~= callee` (already known not to be an ancestor of `p`) can have
-- emitted the residual CALL to `callee` on `line`. (`owner == callee` self-forwarding is handled
-- directly in O(1) inside `inlinedCallAtLine`, Astra S9.)
local function siblingOwnerAllows(idx, p, owner, callee, line)
	local sameLine = owner.linedefined == line and (idx.endLine[owner] or owner.linedefined) == line
		and p.linedefined == line
	if sameLine and not isAncestorOf(idx, p, owner) then
		local tcb = getTableLitCb(idx)
		local okKey = tcb[owner.id]
		if okKey and okKey == tcb[p.id] then
			return false
		end
	end
	-- Lines past `endLine[owner]` only match via `effHi` sibling-gap extension; require `owner`
	-- and `callee` to share at least one bytecode line (since `owner` lost its own lines only by
	-- inlining `callee`) so a trailing sibling never claims unrelated calls (Astra B5 / S8 / S10).
	if line > (idx.endLine[owner] or owner.linedefined) then
		if not protoSharesLine(idx, owner, callee) then
			return false
		end
	end
	if idx.hasInlined[owner] then
		return true
	end
	local raw = idx.rawCalls[owner]
	if not (raw and raw[line]) then
		return false
	end
	return callTargetsAllow(getCallTargets(idx, owner), line, callee.id, sameLine)
end

-- Lazily partition a large point bucket (`#pts > 4`) by exact eligibility class and owner shape
-- (single-line vs multiline, Astra S26) without flattening shared dynamic tries per capturer
-- (Astra S46, Sonnet v10 V10-2):
--   - `wild`: hasInlined / ct.param / multiline ct.upval (capped per table+shape),
--   - `dynTries`: deduplicated immutable dynamic trie roots -> owner list (each unique trie queried
--     in O(1) via `ptHas(trie, callee.id)` instead of O(N^2) leaf expansion!),
--   - `multiWild` (single-line ct.upval) & `protoByCallee[cid]` (single-line ct.byProto): skipped
--     in O(1) when `p.linedefined == line` (Astra S22); multiline `byProto` stays in `dynByCallee`.
local function buildPointLineIndex(idx, line, pts)
	local tcb = idx.tin and getTableLitCb(idx) or nil
	local wild, wildCounts = {}, {}
	local dynTries, dynTrieList, dynTrieCounts = nil, nil, nil
	local dynByCallee, dynCounts = nil, nil
	local multiWild, multiCounts = nil, nil
	local protoByCallee, protoCounts = nil, nil
	for _, owner in pts do
		local tkey = tcb and tcb[owner.id]
		local ownerSingle = owner.linedefined == line and (idx.endLine[owner] or owner.linedefined) == line
		-- Split table-literal representative caps by owner shape (`S:` vs `M:`, Astra S26).
		local shapeKey = tkey and ((ownerSingle and "S:" or "M:") .. tkey) or nil
		if idx.hasInlined[owner] then
			if shapeKey then
				local cnt = (wildCounts[shapeKey] or 0) + 1
				wildCounts[shapeKey] = cnt
				if cnt > 3 then
					continue
				end
			end
			table.insert(wild, owner)
		else
			local ct = getCallTargets(idx, owner)
			if not ct then
				continue
			end
			if (ct.param and ct.param[line]) or (not ownerSingle and ct.upval and ct.upval[line]) then
				if shapeKey then
					local cnt = (wildCounts[shapeKey] or 0) + 1
					wildCounts[shapeKey] = cnt
					if cnt > 3 then
						continue
					end
				end
				table.insert(wild, owner)
			else
				local dt = ct.dynTrie and ct.dynTrie[line]
				if dt then
					-- Deduplicate equal dynamic tries by structural canonical ID (Astra S49) so
					-- independently constructed equal tries share ONE entry in `dynTrieList`!
					local dcid = ptCanonId(idx, dt)
					local skip = false
					if shapeKey then
						dynTrieCounts = dynTrieCounts or {}
						local trRow = dynTrieCounts[dcid]
						if not trRow then
							trRow = {}
							dynTrieCounts[dcid] = trRow
						end
						local cnt = (trRow[shapeKey] or 0) + 1
						trRow[shapeKey] = cnt
						if cnt > 3 then
							skip = true
						end
					end
					if not skip then
						if not dynTries then
							dynTries = {}
							dynTrieList = {}
						end
						local entry = dynTries[dcid]
						if not entry then
							entry = { dt = dt, owners = {} }
							dynTries[dcid] = entry
							table.insert(dynTrieList, entry)
						end
						table.insert(entry.owners, owner)
					end
				end
				if ownerSingle and ct.upval and ct.upval[line] then
					local skip = false
					if shapeKey then
						multiCounts = multiCounts or {}
						local cnt = (multiCounts[shapeKey] or 0) + 1
						multiCounts[shapeKey] = cnt
						if cnt > 3 then
							skip = true
						end
					end
					if not skip then
						multiWild = multiWild or {}
						table.insert(multiWild, owner)
					end
				end
				local bp = ct.byProto and ct.byProto[line]
				if bp then
					if ownerSingle then
						protoByCallee = protoByCallee or {}
						protoCounts = protoCounts or {}
						for cid in bp do
							local skip = false
							if shapeKey then
								local ck = cid .. ":" .. shapeKey
								local cnt = (protoCounts[ck] or 0) + 1
								protoCounts[ck] = cnt
								if cnt > 3 then
									skip = true
								end
							end
							if not skip then
								local lst = protoByCallee[cid]
								if not lst then
									lst = {}
									protoByCallee[cid] = lst
								end
								table.insert(lst, owner)
							end
						end
					else
						dynByCallee = dynByCallee or {}
						dynCounts = dynCounts or {}
						for cid in bp do
							if not (dt and ptHas(dt, cid)) then
								local skip = false
								if shapeKey then
									local ck = cid .. ":" .. shapeKey
									local cnt = (dynCounts[ck] or 0) + 1
									dynCounts[ck] = cnt
									if cnt > 3 then
										skip = true
									end
								end
								if not skip then
									local lst = dynByCallee[cid]
									if not lst then
										lst = {}
										dynByCallee[cid] = lst
									end
									table.insert(lst, owner)
								end
							end
						end
					end
				end
			end
		end
	end
	local pi = {
		wild = wild,
		dynTries = dynTries,
		dynTrieList = dynTrieList,
		dynByCallee = dynByCallee,
		multiWild = multiWild,
		protoByCallee = protoByCallee,
	}
	idx.pointIdx[line] = pi
	return pi
end

local function checkOwnerList(idx, p, line, args, callee, list, argIdx)
	if not list then
		return false
	end
	for _, owner in list do
		if owner ~= callee and not isAncestorOf(idx, owner, p)
			and siblingOwnerAllows(idx, p, owner, callee, line)
			and not argHasClosure(args, owner.id, argIdx) then
			return true
		end
	end
	return false
end

function Printer:inlinedCallAtLine(p, callPc, line, args, callee, callB)
	local idx = self:inlineOwnerIndex()
	local argIdx = idx.argIdx
	-- 0) Caller-local child producer check (`local function pick() ... return note end;
	--    local h = pick(); h(...)`, Astra B18/B23/B25/B27/B28/B29 & Opus OV10_ML_*/OV11_*):
	--    fires ONLY when `p` contains a child producer returning `callee` (or a param-only producer),
	--    `callPc` calls `callee` via a local alias (`aliasPcs`/`aliasDynPcs`) or elevated direct
	--    return, AND forward line provenance (`aliasProvPcs[callPc]` + `aliasProvDefPcs[callPc]` for
	--    S52 per-callee PC order) overlaps that producer's `[lo, hi]` line span (or `not p.lines`).
	if callPc and p.p[0] ~= nil then
		local lprod = getLocalInlinedProducers(idx, p)
		-- Opus S56a: test the alias condition BEFORE resolving per-callee producer spans so
		-- non-alias calls never trigger per-callee producer lookups or span materialization.
		local pct = lprod and getCallTargets(idx, p)
		local adpv = pct and pct.aliasDynPcs and pct.aliasDynPcs[callPc]
		if pct and ((pct.aliasPcs and pct.aliasPcs[callPc] == callee.id)
			or (adpv and ptHas(adpv, callee.id))) then
			local pv = pct.aliasProvPcs and pct.aliasProvPcs[callPc]
			local dpc = pct.aliasProvDefPcs and pct.aliasProvDefPcs[callPc]
			if localProdMatches(idx, lprod, callee.id, p.lines ~= nil, pv, dpc) then
				return true
			end
		end
	end
	-- 0b) Sibling producer check (`PM_sib_param_eff_1l_*`, Astra B40/B44/R6B):
	--     check `hasAnyEnclosingSiblingProducer` FIRST so non-producer functions like `dn #41`
	--     skip `getCallTargets` completely (`q <= 1.06`), then query using the elevated producer
	--     instruction's own line `el.ln or line` (B44) against param producers (MOVE) or closure
	--     producers (GETUPVAL, B40 — keeping `OC30_B40CTL_* = 0`!).
	if callPc and line and p ~= self.chunk.main and hasAnyEnclosingSiblingProducer(idx, p, callee.id) then
		local pct = getCallTargets(idx, p)
		local epv = pct and pct.elevPcs and pct.elevPcs[callPc]
		if epv == callee.id or (type(epv) == "table" and ptHas(epv, callee.id)) then
			local el = pct.elevOps and pct.elevOps[callPc]
			local eop = type(el) == "table" and el.op or el
			local eln = (type(el) == "table" and el.ln) or line
			local isGu = type(el) == "table" and el.gu or false
			if isGu then
				if epv == callee.id and hasEnclosingClosureProducerAtLine(idx, p, callee.id, eln, eop) then
					return true
				end
			else
				if hasEnclosingParamProducerAtLine(idx, p, callee.id, eln, eop) then
					return true
				end
			end
		end
	end
	-- 1) Direct O(1) `owner == callee` check (`df8` / F0b, branchless or constant-folded single-line
	--    self-forwarding `f(x, k)`): fires when `callee` has a parameter/refcap-driven CALL
	--    (`ct.param[line]`) whose bytecode arity (`ins.b`) matches the residual call's arity
	--    (keeping O1 `f(print)` / `apply(tostring, 1)` unwrapped, Sonnet v7/v8 N7), OR when caller
	--    `p`'s own call at `callPc` collapsed a genuine reassigned local alias (`aliasDynPcs`,
	--    Astra B18b & Sonnet v10 V10-1 Variant C — never dead `do`/`for` register reuse!).
	if callee.numparams > 0 and idx.rawCalls[callee] and idx.rawCalls[callee][line]
		and not isAncestorOf(idx, callee, p) then
		local ct = getCallTargets(idx, callee)
		local arityRow = ct and ct.paramArity and ct.paramArity[line]
		if arityRow and not argHasClosure(args, callee.id, argIdx) then
			if callB == nil or arityRow[callB] or arityRow[0] or callB == 0 then
				return true
			elseif callPc then
				local pct = getCallTargets(idx, p)
				local adp = pct and pct.aliasDynPcs and pct.aliasDynPcs[callPc]
				if adp and ptHas(adp, callee.id) then
					return true
				end
			end
		end
	end
	-- 2) Check point intervals (`lo == hi == line`) for `owner ~= callee`: small buckets (<= 4)
	--    scan directly; larger buckets lazily partition by eligibility class (`wild`, deduplicated
	--    `dynTries`, `dynByCallee`, `multiWild`, `protoByCallee`) so same-line queries skip
	--    ineligible direct-call owners in O(1) and shared tries never flatten per capturer (Astra S46).
	local pts = idx.pointByLine[line]
	if pts then
		if #pts <= 4 then
			if checkOwnerList(idx, p, line, args, callee, pts, argIdx) then
				return true
			end
		else
			local pi = idx.pointIdx[line]
			if not pi then
				pi = buildPointLineIndex(idx, line, pts)
			end
			if checkOwnerList(idx, p, line, args, callee, pi.wild, argIdx) then
				return true
			end
			if pi.dynTrieList then
				-- Astra S60: reverse-index `pi.dynTrieList` when `#dynTrieList > 8` (reusing S55's
				-- `buildTrieIndex`/`trieHitsFor`!) so querying an unrelated `callee` across N
				-- distinct `{a, b_i}` tries on one line misses in O(1) instead of O(N)!
				local dtl = pi.dynTrieList
				if #dtl > 8 then
					local dix = pi.dynTrieIx
					if not dix then
						local roots, byRoot = {}, {}
						for i, entry in dtl do
							roots[i] = entry.dt
							byRoot[entry.dt] = entry
						end
						dix = { ix = buildTrieIndex(roots), roots = roots, byRoot = byRoot }
						pi.dynTrieIx = dix
					end
					local hits = trieHitsFor(dix.ix, dix.roots, callee.id)
					local byRoot = dix.byRoot
					for _, dt in hits do
						if checkOwnerList(idx, p, line, args, callee, byRoot[dt].owners, argIdx) then
							return true
						end
					end
				else
					for _, entry in dtl do
						if ptHas(entry.dt, callee.id)
							and checkOwnerList(idx, p, line, args, callee, entry.owners, argIdx) then
							return true
						end
					end
				end
			end
			if pi.dynByCallee and checkOwnerList(idx, p, line, args, callee, pi.dynByCallee[callee.id], argIdx) then
				return true
			end
			if p.linedefined ~= line then
				if checkOwnerList(idx, p, line, args, callee, pi.multiWild, argIdx) then
					return true
				end
				if pi.protoByCallee and checkOwnerList(idx, p, line, args, callee, pi.protoByCallee[callee.id], argIdx) then
					return true
				end
			end
		end
	end
	-- 3) Check multi-line active intervals (`lo <= line <= hi`) via centered interval tree:
	-- O(log P + K) touching only intervals that strictly contain `line` (0 expired visits).
	local node = idx.ivTree
	while node do
		local mid = node.mid
		if line < mid then
			for _, iv in node.byLo do
				if iv.lo > line then
					break
				end
				local owner = iv.p
				if owner ~= callee and not isAncestorOf(idx, owner, p)
					and siblingOwnerAllows(idx, p, owner, callee, line)
					and not argHasClosure(args, owner.id, argIdx) then
					return true
				end
			end
			node = node.left
		elseif line > mid then
			for _, iv in node.byHi do
				if iv.hi < line then
					break
				end
				local owner = iv.p
				if owner ~= callee and not isAncestorOf(idx, owner, p)
					and siblingOwnerAllows(idx, p, owner, callee, line)
					and not argHasClosure(args, owner.id, argIdx) then
					return true
				end
			end
			node = node.right
		else
			for _, iv in node.byLo do
				local owner = iv.p
				if owner ~= callee and not isAncestorOf(idx, owner, p)
					and siblingOwnerAllows(idx, p, owner, callee, line)
					and not argHasClosure(args, owner.id, argIdx) then
					return true
				end
			end
			break
		end
	end
	return false
end

function Printer:noInlineCallee(e, fctx)
	if not e.callPc or e.fastcall or fctx.dispatch then
		return nil
	end
	local fn = e.fn
	if not fn or (fn.t ~= "reg" and fn.t ~= "upval") then
		return nil
	end
	local var = if fn.t == "reg" then fctx:lookup(fn.r) else (fctx.fixfUp and fctx.fixfUp[fn.i])
	local protoId = var and (var.inlineProto or var.aliasProto)
	if not protoId or var.fixfWritten then
		return nil
	end
	local callee = self.chunk.protos[protoId]
	if not callee or callee.isvararg then
		return nil
	end
	-- Luau cannot inline a function into itself or any lexically nested closure inside it (Sonnet SF4).
	local anc = fctx
	while anc and anc.p ~= callee do
		anc = anc.parent
	end
	if anc then
		return nil
	end
	local p = fctx.p
	-- External calls to an immutable self-recursive local function (or immutable alias) are guarded
	-- unconditionally — independent of optimizedInput() and line ownership — so retiring DL R23
	-- `protect` preserves frames on g0, own-line calls (`(nil or f)(x)` second round-trip), and
	-- chunks lacking positive optimized-opcode evidence without breaking DUPCLOSURE sharing.
	if var.selfRef then
		return var
	end
	if not p.lines then
		return nil
	end
	local line = p.lines[e.callPc]
	if not line then
		return nil
	end
	if not optimizedInput(self.chunk) then
		-- Even without chunk-wide positive optimized-opcode witnesses (overwritten globals +
		-- ref-captured closures + `#` length), a CALL attributed to a line strictly before `p`'s
		-- definition or strictly inside a multiline child proto's body proves O2 inlining
		-- (Astra B6 / B8 / S16 / S17).
		if line >= p.linedefined and not hasForeignChildLine(self:inlineOwnerIndex(), p, line) then
			return nil
		end
	end
	local callIns = (p.origCode or p.code)[e.callPc]
	local callB = callIns and callIns.op == OP.CALL and callIns.b or nil
	if self:inlinedCallAtLine(p, e.callPc, line, e.args, callee, callB) then
		return var
	end
	return nil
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

-- Largest array slot written before the last list item, or nil if the
-- prefix may rehash. Only the integer aux + 1 can force growth with
-- hash space left; other numbers outside 1..aux are ordinary hash keys.
function Printer.prefixArrayIndex(items, last, aux, b)
	local cap = b == 0 and 0 or 2 ^ (b - 1)
	local keys, nkeys, index = {}, 0, 0
	for n = 1, last - 1 do
		local k = not items[n].positional and items[n].k
		if not k then
			continue
		elseif k.t ~= "k" or k.kind == "nil" then
			return nil
		elseif k.kind == "number" then
			if not (math.abs(k.v) < math.huge) or k.v == aux + 1 then
				return nil
			elseif k.v >= 1 and k.v <= aux and k.v == math.floor(k.v) then
				index = math.max(index, k.v)
				continue
			end
		end
		if not keys[k.v] then
			keys[k.v] = true
			nkeys += 1
			if nkeys > cap then
				return nil
			end
		end
	end
	return index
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
	local index = Printer.prefixArrayIndex(items, last, aux, e.ntB)
	if not index or index > np then
		return 0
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
-- most 2^(B-1) distinct hash keys. Returns the items and the hash padding recomputed for them.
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
	local index = Printer.prefixArrayIndex(items, last, aux, e.ntB)
	if not index or index <= np then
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

-- #272: a trailing nil can overwrite a key above np or regrow an array that
-- an out-of-range key rehashed. Without a list it also disables indexSize (R016).
function Printer.arrayPadHitsKey(items, np, ntAux)
	if np == 0 then
		return true
	end
	for _, it in items do
		local k = not it.positional and it.k
		if k and (k.t ~= "k" or (k.kind == "number" and not (k.v <= np or k.v > ntAux + 1))) then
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

-- #272 (main's rule, used only when the binding dry run did not run: dispatch, or a failed dry run): how the later write
-- of register r at flat index m relates to the table r got at statement st (flat index n). "same": one web, or a write
-- the printer keeps on that local; "next": a sequential web in st's block, or after it ended; "nested": a confined
-- nested local shadowing st's until the end of the write's block; nil when unknown.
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
		return "next"
	elseif scope[m][1] ~= scope[n][1] then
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

-- v14 (#272): TableShape follows one AstLocal: the printed local an empty sized literal initializes. Which printed local
-- each statement, store and capture uses is decided by Printer:block alone (otherWeb, freshDebugLocal, loopTableSplit,
-- by-value captures, closes, undoIfBranch, hoists, uniqueName ...), never by the shape marks: Printer.shapeDry runs it
-- once on copies of the printer and context state (no child function is printed) and records the exact variable
-- objects. rec.w[stmt][r]: the variable register r's write in stmt printed as; rec.read[regExpr]: the variable a
-- register read printed as (a store target's object); rec.cap[closure][up]: the variable a by-register capture names.
-- A node printed as two different variables records false (unknown).
function Printer.dryNote(rec, kind, node, var, extra)
	local map = rec[kind]
	if var then
		rec.lastK[var] = rec.k
	end
	if kind == "read" then
		local old = map[node]
		map[node] = (old == nil or old == var) and var or false
		return
	end
	local byKey = map[node]
	if not byKey then
		byKey = {}
		map[node] = byKey
	end
	local old = byKey[extra]
	byKey[extra] = (old == nil or old == var) and (var or false) or false
end

-- v14 (#272): the binding dry run of function body stmts (Printer.dryNote), or nil if it failed. One extra
-- Printer:block render per enabled functionBody, on a shadow printer (its own chunk retry state, fix-f / dg / runtime
-- registries) and a shadow context (scopes, variables, names copied; references and unknown code are not noted, scope
-- wraps are not planned). Closures print as stubs after their captures are named (Printer:closure): no child body is
-- rendered, but the printer's helpers keep their usual costs (methodSelfConflict scans a method's descendants) and
-- shared idempotent caches (seedKey, paramHints, an ancestor's upSet) may be filled. Never runs under dispatch.
function Printer:shapeDry(stmts, fctx)
	local copy = Printer.copyAttemptState
	local rec = { w = {}, read = {}, cap = {}, at = {}, lastK = {}, k = 0, elided = {}, alias = {}, aliasUp = {}, child = {},
		childRec = {} }
	-- v20 (review S1): chunk-lifetime caches are shared with the shadow (created here so the clone holds them)
	self.mayAliasCache = self.mayAliasCache or {}
	self.loopSelfCache = self.loopSelfCache or {}
	self.upvalStoreCache = self.upvalStoreCache or {}
	self.upvalArrCache = self.upvalArrCache or {}
	self.hasItemsCache = self.hasItemsCache or {}
	self.noInlineIdxBox = self.noInlineIdxBox or {}
	local shadow = setmetatable(table.clone(self), Printer)
	local ch = table.clone(self.chunk)
	ch.outerSkip, ch.ctorSkip = copy(self.chunk.outerSkip), copy(self.chunk.ctorSkip)
	shadow.chunk, shadow.dryRec, shadow.errors = ch, rec, 0
	shadow.fixfSites, shadow.fixfVars, shadow.singleResultSites = {}, {}, {}
	shadow.fixfLibUnsafe = table.clone(self.fixfLibUnsafe)
	shadow.rtUsed = self.rtUsed and table.clone(self.rtUsed)
	shadow.dgPending, shadow.runtimeCalls, shadow.noInlineSites, shadow.overLimit, shadow.emptyPlans = nil, nil, nil, nil, nil
	shadow.retryCtor, shadow.retryOuter, shadow.specTable, shadow.specClosure, shadow.fixfMemberOf = nil, nil, nil, nil, nil
	local map = {}
	local function cv(v)
		if type(v) ~= "table" then
			return v
		end
		local c = map[v]
		if not c then
			c = table.clone(v)
			c.fixfAssigned = v.fixfAssigned and table.clone(v.fixfAssigned)
			map[v] = c
		end
		return c
	end
	local dry = table.clone(fctx)
	dry.noteRef, dry.noteUnknown, dry.printer = Printer.dryNoop, Printer.dryNoop, shadow
	dry.counts, dry.nameHint = table.clone(fctx.counts), fctx.nameHint and copy(fctx.nameHint)
	dry.scopes = {}
	for k, sc in fctx.scopes do
		local s2 = table.clone(sc)
		map[sc] = s2
		dry.scopes[k] = s2
	end
	for _, s2 in dry.scopes do
		local vars, list, pl = {}, {}, {}
		for r, v in s2.vars do
			vars[r] = cv(v)
		end
		for k, v in s2.list or EMPTY_LIST do
			list[k] = cv(v)
		end
		for k, v in s2.printedLocals or EMPTY_LIST do
			pl[k] = cv(v)
		end
		s2.vars, s2.list, s2.printedLocals, s2.names = vars, s2.list and list, pl, table.clone(s2.names)
		s2.namePos, s2.namePosLen, s2.nameRoots = nil, nil, nil
	end
	for _, c in map do
		if c.scope and map[c.scope] then
			c.scope = map[c.scope]
		end
	end
	local closureVars, printed = {}, {}
	for pc, v in fctx.closureVars do
		closureVars[pc] = cv(v)
	end
	for k, v in fctx.printedLocals do
		printed[k] = cv(v)
	end
	dry.closureVars, dry.printedLocals = closureVars, printed
	dry.closureRoot, dry.frozenBindings, dry.frozenBase = nil, nil, nil
	if fctx.fixfUp then
		local up = {}
		for i, v in fctx.fixfUp do
			up[i] = cv(v)
		end
		dry.fixfUp = up
	end
	if fctx.selfAliasOf then
		local al = {}
		for key, known in fctx.selfAliasOf do
			al[cv(key)] = { out = known.out, var = cv(known.var) }
		end
		dry.selfAliasOf = al
	end
	dry.windows = fctx.windows and table.clone(fctx.windows)
	dry.blockStack, dry.blockNode, dry.capLog, dry.closeLog, dry.loopCarry = nil, nil, nil, nil, nil
	if not pcall(shadow.block, shadow, stmts, dry, {}, true) then
		return nil
	end
	-- the variables recorded are the shadow's copies: map them back where they are copies of fctx's own
	local back = {}
	for v, c in map do
		back[c] = v
	end
	for _, kind in { "w", "cap" } do
		for _, byKey in rec[kind] do
			for k, v in byKey do
				if v and back[v] then
					byKey[k] = back[v]
				end
			end
		end
	end
	for node, v in rec.read do
		if v and back[v] then
			rec.read[node] = back[v]
		end
	end
	local lastK = {}
	for v, k in rec.lastK do
		lastK[back[v] or v] = k
	end
	rec.lastK = lastK
	return rec
end

function Printer.dryNoop() end

-- v19 (review S1): does proto id, or a function nested in it, define a method (Printer.methodAliasCandidate), where
-- Printer:selfAliases may copy captures into alias locals? Memoized per chunk.
function Printer.protoMayAlias(self, id)
	local memo = self.mayAliasCache
	if not memo then
		memo = {}
		self.mayAliasCache = memo
	end
	if memo[id] ~= nil then
		return memo[id]
	end
	memo[id] = false
	local q = self.chunk.protos[id]
	local found = false
	if q and q.ast then
		local acc = {}
		local seen = {}
		for _, st in q.ast do
			Printer.shapeStmtEvents(st, acc, seen, true)
		end
		for _, ev in acc do
			if ev.k == "closure" and (Printer.methodAliasCandidate(self, ev.c, ev.st)
				or Printer.protoMayAlias(self, ev.c.proto)) then
				found = true
				break
			end
		end
	end
	memo[id] = found
	return found
end

-- v18/v20: the names context fctx takes at this point of a binding dry run, as a lazy snapshot: its active scopes with
-- their current lengths (a dry run only appends to scope name lists), the print sequence (closure variables bound so
-- far). The ancestors are linked, not copied: they do not change while the dry run lasts (the live
-- enclosing contexts of the function body, or snapshots already materialized). O(scope depth) per closure.
function Printer.frozenCtx(fctx)
	local lens = {}
	for k, sc in fctx.scopes do
		lens[k] = { sc, #sc.names }
	end
	-- no name hints: FuncCtx:uniqueName only starts its search there (every candidate is still checked with isTaken)
	return { lazyOf = fctx, lens = lens, seq = fctx.seq or 0 }
end

-- A scope's outer prefix is fixed for its lifetime. Share each version
-- among sibling snapshots, even when they are thawed out of print order.
function Printer.frozenNameRoot(fctx, lens)
	local ids = fctx.printer.nameIds
	local root = fctx.frozenBase
	if not root then
		root = fctx.parent and fctx.parent.frozenRoot or EMPTY_LIST
		for name in fctx:upNameSet() do
			root = FuncCtx.addName(ids, root, name)
		end
		fctx.frozenBase = root
	end
	for _, l in lens do
		local sc, len = l[1], l[2]
		local roots = sc.nameRoots
		if not roots then
			roots = { [0] = root }
			sc.nameRoots = roots
		end
		for k = #roots + 1, len do
			roots[k] = FuncCtx.addName(ids, roots[k - 1], sc.names[k])
		end
		root = roots[len]
	end
	return root
end

-- closureVars is keyed by definition pc, not declaration order. Index
-- the final bindings once and select precisely those visible at seq.
function Printer.frozenClosureRoot(fctx, seq)
	local bindings = fctx.frozenBindings
	if not bindings then
		local root = fctx.parent and fctx.parent:closureIndex() or EMPTY_LIST
		bindings = { [0] = { root = root } }
		for _, v in fctx.closureVars do
			table.insert(bindings, { seq = v.declSeq or 0, name = v.name })
		end
		table.sort(bindings, function(a, b) return a.seq < b.seq end)
		for k = 1, #bindings do
			local binding = bindings[k]
			root = FuncCtx.addName(fctx.printer.nameIds, root, binding.name)
			binding.root = root
		end
		fctx.frozenBindings = bindings
	end
	local lo, hi = 0, #bindings
	while lo < hi do
		local mid = (lo + hi + 1) // 2
		if bindings[mid].seq <= seq then
			lo = mid
		else
			hi = mid - 1
		end
	end
	return bindings[lo].root
end

function Printer.thawCtx(fz)
	if not fz or not fz.lazyOf then
		return fz
	end
	local fctx = fz.lazyOf
	local lens, src, seq = fz.lens, fctx.closureVars, fz.seq
	local root = Printer.frozenNameRoot(fctx, lens)
	local counts = setmetatable({}, { __index = function(t, name)
		local n = Printer.frozenCount(lens, name)
		if n > 0 then
			t[name] = n
		end
		return n
	end })
	local function bound(v)
		return v ~= nil and (v.declSeq or 0) <= seq
	end
	local closureVars = setmetatable({}, {
		__index = function(_, pc)
			local v = src[pc]
			return bound(v) and v or nil
		end,
		__iter = function()
			return function(_, k)
				local v
				repeat
					k, v = next(src, k)
				until k == nil or bound(v)
				return k, v
			end, nil, nil
		end,
	})
	-- the first live (not thawed) context above the frozen chain
	local up = fctx.parent
	local liveParent = up
	if up and up.frozenRoot then
		liveParent = up.liveParent
	end
	return setmetatable({ p = fctx.p, printer = fctx.printer, counts = counts, upNames = fctx.upNames, upSet = fctx.upSet,
		closureVars = closureVars, closureRoot = Printer.frozenClosureRoot(fctx, seq), scopes = {}, parent = up,
		frozenRoot = root, liveParent = liveParent }, FuncCtx)
end

-- v21 (review S1): how many times name is declared in the frozen scope prefixes lens ({ scope, length }). A dry run's
-- scope name lists only grow: each scope indexes its names' positions once, shared by every snapshot of it
function Printer.frozenCount(lens, name)
	local n = 0
	for _, l in lens do
		local at = Printer.indexScope(l[1])[name]
		if at then
			-- positions ascend: how many are within the frozen length (binary search)
			local lo, hi = 0, #at
			while lo < hi do
				local mid = (lo + hi + 1) // 2
				if at[mid] <= l[2] then
					lo = mid
				else
					hi = mid - 1
				end
			end
			n += lo
		end
	end
	return n
end

-- v21: scope sc's name positions (name -> ascending positions in sc.names), extended to its current names.
function Printer.indexScope(sc)
	local pos = sc.namePos
	if not pos then
		pos = {}
		sc.namePos, sc.namePosLen = pos, 0
	end
	local names = sc.names
	for k = sc.namePosLen + 1, #names do
		local nm = names[k]
		local at = pos[nm]
		if not at then
			at = {}
			pos[nm] = at
		end
		table.insert(at, k)
	end
	sc.namePosLen = #names
	return pos
end

-- v18: the exact binding record (Printer:shapeDry) of closure occurrence e's body, given the record rec of the function
-- printing e (its frozen child context), or nil (unknown: not recorded, recorded twice, printed through dispatch, or
-- the dry run failed). Cached on rec.
function Printer:childDry(e, rec)
	if not rec then
		return nil
	end
	local got = rec.childRec[e]
	if got ~= nil then
		return got or nil
	end
	rec.childRec[e] = false
	local ctx = rec.child[e]
	if ctx then
		ctx.parent = Printer.thawCtx(ctx.parent) -- v20 (review B3/S2): materialized on demand only
	end
	local q = ctx and self.chunk.protos[e.proto]
	if not q or not q.ast or q.failed or (q.structErrors or 0) > 0 or self.options.forceDispatch then
		return nil
	end
	local stmts = q.ast
	local last = stmts[#stmts]
	if last and last.t == "return" and #last.values == 0 then
		stmts = table.clone(stmts)
		table.remove(stmts)
	end
	-- v20 (Neon B2/B3): this body's literal-with-items predictions, as its real print computes them first, so the dry
	-- run takes the same Printer:replayNamedPrefix decisions (no marks, no dry run). v21 (review B1): for this
	-- occurrence (its inherited loop bounds, ctx.upLoopBound): another occurrence of the proto may predict otherwise.
	-- Only a body with such a literal has any
	if Printer.protoHasItems(self, q) then
		self:shapePrepass(q, ctx, stmts, true)
	end
	local res = self:shapeDry(stmts, ctx)
	rec.childRec[e] = res or false
	return res
end

-- v21: does proto q's body (outside nested functions) initialize a single local with a table literal with items,
-- the literals Printer:shapePrepass predicts with onlyItems? Memoized per chunk.
function Printer.protoHasItems(self, q)
	local memo = self.hasItemsCache
	if not memo then
		memo = {}
		self.hasItemsCache = memo
	end
	local got = memo[q]
	if got == nil then
		local function walk(list)
			for _, st in list do
				if st.t == "assign" and #st.targets == 1 and #st.values == 1 then
					local v = Printer.shapeTableOf(st.values[1])
					if v and #v.items > 0 then
						return true
					end
				end
				for _, k in { "thenB", "elseB", "body" } do
					if type(st[k]) == "table" and walk(st[k]) then
						return true
					end
				end
			end
			return false
		end
		got = walk(q.ast)
		memo[q] = got
	end
	return got
end

-- v15 (Neon B3): the binding dry run's print position moves past the statement just printed (node: a statement printed
-- without Printer:stmt, an elseif, gets that position)
function Printer.dryTick(rec, node)
	if rec then
		rec.k += 1
		if node then
			rec.at[node] = rec.at[node] or rec.k
		end
	end
end

-- v15 (Neon S2): do constructor items contain an inlined call's statements (which may declare locals)? Walked like
-- Printer.shapeStmtEvents (each node once), which lists every statement of an inlined call
function Printer.hasIife(items)
	for _, ev in Printer.shapeStmtEvents({ t = "callstmt", call = { t = "table", items = items } }, {}, {}, false) do
		if ev.k == "stmt" then
			return true
		end
	end
	return false
end

-- v17.1 D1 (review B2/F4; v18: also with debug locals, no live one at the write: Printer:assign): an empty sized table written into the register of a local declared
-- in the same block, inside a loop or branch (pc range rng), starts a local of its own when the old web ends before
-- the new one starts and both stay inside rng (with r's other definitions there): no read after the write (in this
-- block, after it or around the loop) can see the old value, so the new local is the same program; TableShape then
-- predicts it as a declaration. (A loop spanning both webs keeps otherWeb's websSequential from deciding this.)
function Printer.loopTableSplit(p, fctx, old, new, r, rng, v)
	if fctx.dispatch or not (rng and p.webSpan and old and new and old ~= new and v and v.t == "table")
		or #v.items > 0 or not ((v.ntB or 0) > 0 or (v.ntAux or 0) > 0) or (p.refCaptured and p.refCaptured[r]) then
		return false
	end
	local olo, ohi = p.webSpan(old)
	local nlo, nhi = p.webSpan(new)
	return olo ~= nil and ohi ~= nil and nlo ~= nil and nhi ~= nil and olo >= rng[1] and ohi < nlo and nhi < rng[2]
		and fctx:defsWithin(r, rng[1], rng[2])
end

-- #272: the table literal a value initializes (itself, or setmetatable's first argument), else nil.
function Printer.shapeTableOf(v)
	if v.t == "call" and v.fn and v.fn.t == "global" and v.fn.name == "setmetatable" and #v.args == 2 then
		v = v.args[1]
	end
	return v.t == "table" and v or nil
end

-- v17.1 D1: does statement x bind register r to a local of its own without listing it as an assignment target? A
-- loop when it starts (visible in its body): FORNPREP uses A (limit), A + 1 (step), A + 2 (index, s.reg); FORGPREP
-- A .. A + 2 (generator, state, control) and the variables from A + 3 (s.regs, contiguous and ascending as the
-- structurer builds them). A cglocal block (`local tbl = ...` and its stores) declares register x.r; cglocal only
-- occurs in the dispatch fallback's block statements, never in p.ast, so that case is a dispatch-only no-op here.
function Printer.bindsReg(x, r)
	if x.t == "cglocal" then
		return x.r == r
	elseif x.t == "fornum" then
		return type(x.reg) == "number" and r >= x.reg - 2 and r <= x.reg
	elseif x.t == "forin" then
		local regs = x.regs
		return regs ~= nil and #regs > 0 and r >= regs[1] - 3 and r <= regs[#regs]
	end
	return false
end

-- v17.1 D1 (review B3/B5/F5): TableShape's visit order of the expressions of one statement. Appends to acc, in that
-- order: { k = "closure", c = node } for a closure, and for an inlined call's statements (iife: they print in place,
-- `(function() ... end)()`, and TableShape visits them there) { k = "stmt", st = node } followed by that statement's
-- own events, its child lists included ({ k = "enter", st } / { k = "leave" } around a numeric loop body). A flat
-- statement (full = false) lists its own expressions only: its child lists are flat entries of their own, and a
-- repeat's condition is the "repcond" entry after its body. Each node is walked once (seen).
function Printer.shapeStmtEvents(st, acc, seen, full)
	local function ex(e)
		if type(e) ~= "table" or seen[e] then
			return
		end
		seen[e] = true
		local t = e.t
		if t == nil then
			for k = 1, #e do
				ex(e[k])
			end
		elseif t == "closure" then
			if e.caps then
				table.insert(acc, { k = "closure", c = e, st = st })
			end
		elseif t == "iife" then
			for _, s in e.stmts or EMPTY_LIST do
				Printer.shapeStmtEvents(s, acc, seen, true)
			end
			ex(e.value)
		elseif t == "table" then
			for _, it in e.items or EMPTY_LIST do
				ex(it.k)
				ex(it.v)
			end
		elseif t == "call" then
			ex(e.fn)
			ex(e.obj)
			ex(e.args)
		elseif t == "rawcall" then
			ex(e.args)
		elseif t == "index" then
			ex(e.obj)
			ex(e.key)
		elseif t == "bin" then
			ex(e.l)
			ex(e.r)
		elseif t == "un" then
			ex(e.e)
		elseif t == "ife" then
			ex(e.c)
			ex(e.a)
			ex(e.b)
		elseif t == "method" then
			ex(e.obj)
		elseif t == "k" or t == "reg" or t == "regref" or t == "global" or t == "upval" or t == "outerlocal"
			or t == "vararg" or t == "helper" or t == "self" or t == "groupcont" or t == "raw" then
			return
		else
			for k, v in e do
				if type(v) == "table" and k ~= "proto" then
					ex(v)
				end
			end
		end
	end
	if full then
		table.insert(acc, { k = "stmt", st = st })
	end
	local t = st.t
	if t == "assign" then
		-- review R2-F2 (checked against Compiler/src/TableShape.cpp): visit(AstStatAssign) calls assign() on each
		-- target and visits only the values (it returns false), so a closure in a target's object or key is never
		-- visited and its stores never counted; walking the targets would over-predict
		ex(st.values)
	elseif t == "callstmt" then
		ex(st.call)
	elseif t == "return" then
		ex(st.values)
	elseif t == "if" or t == "while" then
		ex(st.cond)
	elseif t == "fornum" then
		ex(st.start)
		ex(st.limit)
		ex(st.step)
	elseif t == "forin" then
		ex(st.exprs)
	elseif t == "repcond" then
		ex(st.cond)
	elseif t ~= "repeat" and t ~= "break" and t ~= "continue" and t ~= "comment" and t ~= "close" and t ~= "rebox" then
		for k, v in st do
			if type(v) == "table" and k ~= "body" and k ~= "thenB" and k ~= "elseB" and k ~= "hoist" and k ~= "targets" then
				ex(v)
			end
		end
	end
	if full then
		if t == "fornum" then
			table.insert(acc, { k = "enter", st = st })
		end
		for _, key in { "thenB", "elseB", "body" } do
			if type(st[key]) == "table" then
				for _, s in st[key] do
					Printer.shapeStmtEvents(s, acc, seen, true)
				end
			end
		end
		if t == "fornum" then
			table.insert(acc, { k = "leave" })
		elseif t == "repeat" then
			ex(st.cond) -- after the body: Luau visits a repeat's body first
		end
	end
	return acc
end

-- v17.1 D1 (review B6/F1): TableShape also counts `t.k = v` in nested functions, where t is the same AstLocal (an
-- upvalue). Per function proto id, per upvalue index, in visit order, only what that function itself does with the
-- upvalue: { tg, x, ti } an identifier-keyed store (target ti of assignment x); an array store TableShape may count
-- (v3, review B1/B2/R2-F1): { arrK = k } a positive integer constant key, { arrLoop = K } the index of a bounded
-- `for i = 1, K` loop of this function, { arrUp = u } an upvalue key (an enclosing function's loop index, resolved
-- along the captures); and { edge = node, proto, up, loops } a closure (node) capturing the upvalue again as its
-- upvalue `up` (loops: this function's numeric loops around it, innermost first, { reg, bound, prev }). Nothing is
-- copied from nested functions: Printer:upvalArr (memoized reachability) and Printer:shapeUpvalResolve (budgeted
-- expansion) follow the edges. Each function's AST is walked once per chunk.
-- v16: does register r hold a debug local named `self` anywhere in p (also a hoisted `local self; self = {}`)?
function Printer.anySelfLocvar(p, r, cache)
	local set = cache.selfRegs
	if not set then
		set = {} -- v17 (review S1): built once per function body
		for _, lv in p.locvars or EMPTY_LIST do
			if lv.name == "self" then
				set[lv.reg] = true
			end
		end
		cache.selfRegs = set
	end
	return set[r] == true
end

-- v16 (review B2, Neon B1): proto of closure c when statement x prints it as a `function a:b()` method definition
-- (Printer:assignFunctionPath: a named function path with a debug `self` parameter), else nil
function Printer.methodAliasCandidate(self, c, x)
	if not (x and x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.values[1] == c) then
		return nil
	end
	local tg = x.targets[1]
	local q = self.chunk.protos[c.proto]
	if not (q and q.locvars and tg.t == "index" and tg.key.t == "k" and tg.key.kind == "string" and q.numparams >= 1
		and self:isFuncPath(tg) and self:namedDef(q, tg.key.v)) then
		return nil
	end
	local startPc = Printer.paramStartPc(q)
	for _, lv in q.locvars do
		if lv.reg == 0 and lv.startpc == startPc and lv.name == "self" then
			return q
		end
	end
	return nil
end

function Printer:upvalStores(id)
	local cache = self.upvalStoreCache
	if not cache then
		cache = {}
		self.upvalStoreCache = cache
	end
	if cache[id] then
		return cache[id]
	end
	local res = {}
	cache[id] = res
	local q = self.chunk.protos[id]
	if not (q and q.ast) or q.failed then
		return res
	end
	local seq = 0 -- v17 (review B6): visit order across upvalue indices (one printed local may have several)
	local function add(i, rec)
		res[i] = res[i] or {}
		rec.seq = rec.seq or seq
		table.insert(res[i], rec)
	end
	local acc, seen = {}, {}
	for _, st in q.ast do
		Printer.shapeStmtEvents(st, acc, seen, true)
	end
	local loops = nil
	for _, ev in acc do
		seq += 1
		if ev.k == "enter" then
			loops = { reg = ev.st.reg, bound = Printer.shapeLoopBound(ev.st), prev = loops, st = ev.st }
		elseif ev.k == "leave" then
			loops = loops and loops.prev
		elseif ev.k == "closure" then
			-- v16/v17 (review B2/B3, Neon B1): a `function a:b()` definition (mq: its proto) may read captures printed
			-- `self` through alias locals Printer:selfAliases declares here (Printer:shapeUpvalResolve decides)
			-- v17: one record per upvalue index it recaptures, with every child upvalue capturing it (ups)
			local mq = Printer.methodAliasCandidate(self, ev.c, ev.st)
			local byUp = {}
			for n, cap in ev.c.caps do
				if cap.kind == "up" then
					local rec = byUp[cap.i]
					if rec then
						table.insert(rec.ups, n - 1)
					else
						rec = { edge = ev.c, proto = ev.c.proto, ups = { n - 1 }, loops = loops, mq = mq }
						byUp[cap.i] = rec
						add(cap.i, rec)
					end
				end
			end
		elseif ev.st.t == "assign" then
			local x = ev.st
			for ti, tg in x.targets do
				seq += 1 -- v17: each target in order (a multi-target assignment)
				if tg.t == "index" and tg.obj.t == "upval" and not Printer.compoundStore(x, tg) then
					local key, i = tg.key, tg.obj.i
					if key.t == "k" and key.kind == "string" then
						if isIdent(key.v) then
							add(i, { tg = tg, x = x, ti = ti, nested = true })
						end
					elseif key.t == "k" and key.kind == "number" then
						if key.v >= 1 and key.v % 1 == 0 then
							add(i, { arrK = key.v, tg = tg })
						end
					elseif key.t == "reg" then
						local bound = Printer.shapeLoopReg(loops, key.r)
						if bound then
							add(i, { arrLoop = bound, tg = tg })
						end
					elseif key.t == "upval" then
						add(i, { arrUp = key.i, tg = tg })
					end
				end
			end
		end
	end
	return res
end

-- v17.1 D1 (v4, review S1/R3-F1): does upvalue i of function proto id lead to an array store, directly or through
-- recapturing closures? Memoized per chunk; a cycle (only possible in malformed input) answers true while open,
-- which only fails closed.
function Printer:upvalArr(id, i)
	local memo = self.upvalArrCache
	if not memo then
		memo = {}
		self.upvalArrCache = memo
	end
	local byId = memo[id]
	if not byId then
		byId = {}
		memo[id] = byId
	end
	if byId[i] ~= nil then
		return byId[i]
	end
	byId[i] = true
	local res = self:upvalStores(id)
	local found = false
	for _, rec in res[i] or EMPTY_LIST do
		if rec.edge then
			for _, u in rec.ups do
				found = found or self:upvalArr(rec.proto, u)
			end
		else
			found = rec.arrK ~= nil or rec.arrLoop ~= nil or rec.arrUp ~= nil
		end
		if found then
			break
		end
	end
	byId[i] = found
	return found
end

-- v17.1 D1: the bound of the innermost numeric loop (a { reg, bound, prev } list) whose index is register r: K for a
-- predicting `for i = 1, K`, nil when that loop cannot predict or no loop binds r.
-- v18 (review B1): the innermost loop record ({ reg, bound, prev, st }) whose index is register r, or nil
function Printer.shapeLoopOf(loops, r)
	while loops do
		if loops.reg == r then
			return loops
		end
		loops = loops.prev
	end
	return nil
end

-- v18 (review B1): is the index of numeric loop statement st of proto q named `self` in the debug info (the first debug
-- local of its register starting in the loop, as Printer:beginNumericFor names it)? Only then can a method's
-- Printer:selfAliases rename it. Cached per loop statement.
function Printer.loopSelfNamed(self, q, st)
	local cache = self.loopSelfCache
	if not cache then
		cache = {}
		self.loopSelfCache = cache
	end
	local named = cache[st]
	if named == nil then
		-- v19 (review S2, Neon S1): FuncCtx:debugName's sorted per-register index, as Printer:beginNumericFor names it
		named = q.locvars ~= nil and FuncCtx.debugName({ p = q }, st.reg, st.pc - 1, st.m) == "self"
		cache[st] = named
	end
	return named
end

-- v20: the subtable t[k] (created on demand)
function Printer.trieSub(t, k)
	local sub = t[k]
	if not sub then
		sub = {}
		t[k] = sub
	end
	return sub
end

-- v20 (review S3): is a loop of q in the loop list (records { reg, bound, prev, st }) named self? Cached per record.
function Printer.loopsAnySelf(self, q, loops)
	local l = loops
	if not l then
		return false
	end
	if l.anySelf == nil then
		l.anySelf = (l.st ~= nil and q ~= nil and Printer.loopSelfNamed(self, q, l.st))
			or (l.prev ~= nil and Printer.loopsAnySelf(self, q, l.prev))
	end
	return l.anySelf
end

-- v19: may a loop index around closure occurrences of this function body (its own loops at, or an enclosing
-- function's captured loop index) be named `self`?
function Printer.rootSelfLoop(p, at, fctx, cache)
	if at then
		if at.rootSelf == nil then
			at.rootSelf = Printer.anySelfLocvar(p, at.reg, cache) or Printer.rootSelfLoop(p, at.prev, fctx, cache)
		end
		return at.rootSelf
	end
	if cache.upLoopSelf == nil then
		cache.upLoopSelf = false
		for i in fctx.upLoopBound or EMPTY_LIST do
			if fctx.upNames[i] == "self" then
				cache.upLoopSelf = true
				break
			end
		end
	end
	return cache.upLoopSelf
end

function Printer.shapeLoopReg(loops, r)
	while loops do
		if loops.reg == r then
			return loops.bound
		end
		loops = loops.prev
	end
	return nil
end

-- v17.1 D1: the nested stores TableShape credits to the local a closure occurrence (node c) captures as its upvalue
-- `up`, in TableShape's visit order (v3, review S1/R2-F4: each record list is replayed with a cursor, a recapturing
-- closure's stores in place): identifier stores go to onStore, array stores to onArr (a positive integer k, or a loop
-- bound K: { k } / { bound }). env(u) is the bound of the loop whose index the occurrence's upvalue u holds (nil:
-- none). A (proto, upvalue) reached again (visited) prints the same identifier stores, whose keys are already
-- counted: it is skipped unless it leads to array stores (Printer:upvalArr, memoized reachability), which repeat
-- in visit order and are expanded again. Every expansion is charged to budget[1] (the records left to expand), so
-- the work stays bounded even when array-bearing paths repeat; spent: true (unknown).
-- v17 (review B6): ups is the list of the occurrence's upvalue indices that denote the local (several when one printed
-- local is captured more than once): their records are replayed merged in visit order, a recapturing closure once with
-- all its matching upvalues. env(u) returns the loop bound of upvalue u and whether that loop's index is printed `self`.
-- selfRoot (v16): the local is printed `self` and captured by value. fctx: the context of the function body being
-- printed (Printer.methodSelfConflict). v17 (review B3/B4): Printer:selfAliases aliases every capture printed `self` of a
-- method definition, or none (one refused name drops the `:` sugar): stores through the table's aliases are skipped, and
-- an aliased loop index is no loop index.
function Printer:shapeUpvalResolve(c, ups, env, visited, onStore, onArr, budget, selfRoot, fctx, rootRec, selfLoop,
	trie)
	local unknown = false

	local function recsOf(id, us)
		local res = self:upvalStores(id)
		if #us == 1 then
			return res[us[1]] or EMPTY_LIST
		end
		local all = {}
		for _, u in us do
			for _, rec in res[u] or EMPTY_LIST do
				table.insert(all, rec)
			end
		end
		table.sort(all, function(x, y)
			return x.seq < y.seq
		end)
		local out, last = {}, nil
		for _, rec in all do
			if rec.edge and last and last.edge == rec.edge then
				for _, u in rec.ups do
					if not table.find(last.ups, u) then
						table.insert(last.ups, u)
					end
				end
			elseif rec.edge then
				last = { edge = rec.edge, proto = rec.proto, ups = table.clone(rec.ups), loops = rec.loops, mq = rec.mq,
					seq = rec.seq }
				table.insert(out, last)
			else
				last = nil
				table.insert(out, rec)
			end
		end
		return out
	end
	local function enter(id, us, envOf)
		local vk = visited[id]
		if not vk then
			vk = {}
			visited[id] = vk
		end
		table.sort(us)
		local key = #us == 1 and us[1] or table.concat(us, ",")
		if vk[key] then
			-- v4 (review S1/R3-F1): a function reached again prints the same identifier stores (already counted);
			-- its array stores (also through recaptures) happen again in visit order: replay them, within budget
			local arr = false
			for _, u in us do
				arr = arr or self:upvalArr(id, u)
			end
			if not arr then
				return nil
			end
		end
		vk[key] = true
		local recs = recsOf(id, us)
		budget[1] -= #recs
		if budget[1] < 0 then
			unknown = true
			return nil
		end
		-- v19 (review S3): each upvalue's provenance is resolved once per frame (a chain of nested functions asks its
		-- ancestors once per upvalue, not once per descendant)
		local memo = {}
		local function env(u)
			local m = memo[u]
			if not m then
				local b, named = envOf(u)
				m = { b, named }
				memo[u] = m
			end
			return m[1], m[2]
		end
		return { recs = recs, idx = 0, env = env, id = id }
	end
	-- v18: the exact binding record of a frame's function occurrence (its node in the enclosing frame's record), on demand
	local function drecOf(fr)
		if fr.drec == nil then
			local parentRec
			if fr.parent then
				parentRec = drecOf(fr.parent)
			else
				parentRec = rootRec and rootRec()
			end
			fr.drec = parentRec and self:childDry(fr.node, parentRec) or false
		end
		return fr.drec or nil
	end
	local stack = {}
	local first = enter(c.proto, table.clone(ups), env)
	if first then
		first.node, first.selfLoop = c, selfLoop -- v19: whether an enclosing loop index may be named self (else no lookups)
		first.trie = trie and Printer.trieSub(trie, c)
		table.insert(stack, first)
	end
	while #stack > 0 and not (unknown and budget[1] < 0) do
		local fr = stack[#stack]
		fr.idx += 1
		local rec = fr.recs[fr.idx]
		if not rec then
			table.remove(stack)
		elseif rec.edge then
			-- the closure's upvalue u: a register of this function (a loop index here?) or this function's upvalue
			local node, loops, outer = rec.edge, rec.loops, fr.env
			local childUps = rec.ups
			local q0 = self.chunk.protos[fr.id]
			-- v18 (review B1/B3/B4): at a method definition, Printer:selfAliases may read captures through alias locals
			-- (all of those printed `self`, or none): the exact dry run of this function tells which (rec.aliasUp). Needed
			-- only when the table may be printed `self` (selfRoot) or the method captures a loop index of this function
			-- whose debug name is `self`; unknown when that record is not available
			local renamed = nil
			-- v20 (review S3): nothing can be aliased unless the table is printed self or a loop index around may be
			local slot = fr.trie and Printer.trieSub(fr.trie, node)
			if rec.mq and (selfRoot or fr.selfLoop or Printer.loopsAnySelf(self, q0, loops)) then
				-- whether a captured loop index may be named self: one decision per occurrence path (slot), shared by
				-- every tracked table walking it
				local loopNeed = slot and slot.loopNeed
				if loopNeed == nil then
					loopNeed = false
					for _, cap in node.caps do
						if cap.kind == "reg" then
							local lp = not cap.ref and Printer.shapeLoopOf(loops, cap.r)
							if lp and lp.bound and lp.st and q0 and Printer.loopSelfNamed(self, q0, lp.st) then
								loopNeed = true
							end
						elseif fr.selfLoop then
							local bound, named = outer(cap.i)
							loopNeed = loopNeed or (bound ~= nil and named == true) -- an enclosing function's loop index
						end
					end
					if slot then
						slot.loopNeed = loopNeed
					end
				end
				if selfRoot or loopNeed then
					local drec = drecOf(fr)
					if drec then
						renamed = drec.aliasUp[node] or EMPTY_LIST
					else
						unknown = true
					end
				end
			end
			local keep = childUps
			if renamed then
				keep = {}
				for _, u in childUps do
					if not renamed[u] then
						table.insert(keep, u) -- the method reads this capture of the table itself
					end
				end
			end
			if #keep > 0 then
				local fr2 = enter(rec.proto, table.clone(keep), function(u)
					local cap = node.caps[u + 1]
					if not cap or (renamed and renamed[u]) then
						return nil -- v17/v18 (review B4): read through an alias local, no loop index
					elseif cap.kind == "reg" then
						local lp = Printer.shapeLoopOf(loops, cap.r)
						if not (lp and lp.bound) then
							return nil
						end
						return lp.bound, not cap.ref and lp.st ~= nil and q0 ~= nil and Printer.loopSelfNamed(self, q0, lp.st)
					end
					local bound, named = outer(cap.i)
					return bound, named and not cap.ref
				end)
				if fr2 then
					fr2.node, fr2.parent, fr2.trie = node, fr, slot
					fr2.selfLoop = fr.selfLoop or Printer.loopsAnySelf(self, q0, loops) -- v21 (review S2): cached
					table.insert(stack, fr2)
				end
			end
		elseif rec.arrK then
			onArr(rec.arrK, nil, rec.tg)
		elseif rec.arrLoop then
			onArr(nil, rec.arrLoop, rec.tg)
		elseif rec.arrUp then
			local bound = fr.env(rec.arrUp)
			if bound then
				onArr(nil, bound, rec.tg)
			end
		else
			onStore(rec)
		end
	end
	return unknown or budget[1] < 0
end

function Printer.eventsFor(eventsAt, m, x)
	local evs = eventsAt[m]
	if not evs then
		evs = Printer.shapeStmtEvents(x, {}, {}, false)
		eventsAt[m] = evs
	end
	return evs
end

-- Both the method identity gate and the nested walk use this occurrence's
-- index. Keep it on the per-render event, never on the shared closure.
function Printer.captureRegs(ev, p, at, fctx, eventsAt)
	if not ev.capsByReg then
		local byReg = {}
		ev.selfCap = false
		for ci, cap in ev.c.caps do
			if cap.kind == "reg" then
				byReg[cap.r] = byReg[cap.r] or {}
				table.insert(byReg[cap.r], ci)
				if Printer.anySelfLocvar(p, cap.r, eventsAt) and Printer.shapeLoopReg(at, cap.r) then
					ev.selfCap = true
				end
			elseif cap.kind == "up" and fctx.upLoopBound and fctx.upLoopBound[cap.i] and fctx.upNames[cap.i] == "self" then
				ev.selfCap = true
			end
		end
		ev.capsByReg = byReg
	end
	return ev.capsByReg
end

-- v17.1 D1: TableShape's nested events of flat statement x (index m) for the empty sized literal in register r:
-- closures capturing r (their nested stores through the upvalue, Printer:shapeUpvalResolve) and an inlined call's
-- statements storing into r, in visit order. New identifier keys go to onNew, array stores to onArr. loops: the
-- numeric loops around x ({ reg, bound, prev }, innermost first). Returns true when the prediction is unknown: another
-- write of r in an inlined call, a binding the exact record does not know, or the work budget is spent. An inlined
-- call's store with a non-string key goes to onDirectArr (v18; it prints in place, like a direct store). occ(c, u) registers closure
-- occurrence c's upvalue u (its marks: Printer.shapeOcc). ident: the exact bindings (Printer:shapeDry) when known: only
-- captures and stores of that printed local count; an unrecorded or ambiguous one is unknown.
function Printer.shapeNestedEvents(self, p, x, m, r, eventsAt, keyStores, namedKeys, visited, occ, budget, onNew,
	onArr, loops, ident, selfName, owner, getIdent, fctx, onDirectArr)
	local evs = Printer.eventsFor(eventsAt, m, x)
	if #evs == 0 then
		return false
	end
	local unknown = false
	local function onStore(rec)
		local kv = rec.tg.key.v
		keyStores[kv] = keyStores[kv] or {}
		table.insert(keyStores[kv], rec)
		if not namedKeys[kv] then
			namedKeys[kv] = true
			onNew(kv)
		end
	end
	budget[1] -= #evs
	if budget[1] < 0 then
		return true
	end
	local inner = loops
	for _, ev in evs do
		if ev.k == "enter" then
			ev.loop = ev.loop or { reg = ev.st.reg, bound = Printer.shapeLoopBound(ev.st), prev = inner }
			inner = ev.loop
		elseif ev.k == "leave" then
			inner = inner and inner.prev
		elseif ev.k == "closure" then
			local node, at = ev.c, inner
			local byReg = Printer.captureRegs(ev, p, at, fctx, eventsAt)
			-- v17 (review B4): a loop index printed `self` may be renamed by Printer:selfAliases: the exact record decides
			if ident == nil and getIdent and ev.selfCap then
				ident = getIdent()
				selfName = ident and ident.var.name == "self" and fctx or nil
			end
			local capVars = ident and ident.rec.cap[node]
			local ups, byVal = {}, true -- v17 (review B6): every capture of this printed local, resolved together
			for _, ci in byReg[r] or EMPTY_LIST do
				local cap = node.caps[ci]
				-- v14: only a capture of this printed local (Printer.shapeDry); an unrecorded one is unknown
				local mine = true
				local cv = capVars and capVars[ci - 1]
				if mine and ident and cv ~= ident.var then
					mine = false
					unknown = unknown or not cv -- v15 (review S1): unrecorded (nil) or ambiguous (false)
				end
				if mine then
					if owner ~= false then
						occ(node, ci - 1) -- v18 (Neon N1): a claimed walk is dry, no mark sets
					end
					table.insert(ups, ci - 1)
					byVal = byVal and not cap.ref
				end
			end
			local renamed = ident and ident.rec.aliasUp[node]
			if #ups > 0 and self:shapeUpvalResolve(node, ups, function(u)
				local c2 = node.caps[u + 1]
				if c2 and c2.kind == "up" then
					-- v19 (review B3): an enclosing function's loop index this function captured (FuncCtx.upLoopBound)
					local ub = fctx.upLoopBound and fctx.upLoopBound[c2.i]
					if not ub or (renamed and renamed[u]) then
						return nil, false
					end
					local named = fctx.upNames[c2.i] == "self" and fctx.upByVal ~= nil and fctx.upByVal[c2.i] == true
					if named and not ident then
						unknown = true -- no exact record for a loop index that Printer:selfAliases may rename
					end
					return ub, named
				end
				local bound = c2 and c2.kind == "reg" and Printer.shapeLoopReg(at, c2.r)
				if not bound then
					return nil, false
				elseif renamed and renamed[u] then
					return nil, false -- v17 (review B4): the method reads an alias local, not the loop index
				end
				local named = Printer.anySelfLocvar(p, c2.r, eventsAt)
				if not ident and named then
					unknown = true -- v17: no exact record for a loop index that Printer:selfAliases may rename
				end
				return bound, named and not c2.ref
			end, visited, onStore, onArr, budget, byVal and selfName or nil, fctx, function()
				if ident == nil and getIdent then
					ident = getIdent()
				end
				return ident and ident.rec or nil
			end, Printer.rootSelfLoop(p, at, fctx, eventsAt), Printer.trieSub(eventsAt, "needTrie")) then
				unknown = true
			end
		elseif ev.k == "stmt" then
			local st = ev.st
			if Printer.bindsReg(st, r) then
				unknown = true
			end
			for ti, tg in st.targets or EMPTY_LIST do
				if tg.t == "reg" and tg.r == r then
					unknown = true
				elseif tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == r and not Printer.compoundStore(st, tg)
					and not (ident and ident.rec.read[tg.obj] ~= ident.var and ident.rec.read[tg.obj]) then
					local key = tg.key
					if ident and not ident.rec.read[tg.obj] then
						unknown = true -- v15 (review S1): unrecorded or ambiguous
					elseif key.t == "k" and key.kind == "string" and isIdent(key.v) then
						if not tg.shapeBracket or not owner then
							onStore({ tg = tg, x = st, ti = ti })
						end
					elseif not (key.t == "k" and key.kind == "string") and onDirectArr then
						-- v18 (review B2): an inlined call's store prints in place, in this function: like a direct store
						-- (a constant, a bounded loop index, or a key that predicts nothing), marked on its own AST
						onDirectArr(key, inner, tg)
					elseif not (key.t == "k" and key.kind == "string") then
						unknown = true
					end
				end
			end
		end
	end
	return unknown
end

-- v17.1 D1 (review B4, v3 B4): the mark set of one table's bracketed nested stores, registered per closure occurrence
-- of the function being printed and per captured upvalue of that occurrence (path: occurrence -> upvalue indices).
-- Printer:closure hands a child only the sets of the upvalues it captures (or recaptures), indexed by its own upvalue
-- index, so a function that does not capture the table never sees them.
function Printer.shapeOcc(occOf, path)
	local set = { marks = {} }
	for node, ups in path do
		local byUp = occOf[node]
		if not byUp then
			byUp = {}
			occOf[node] = byUp
		end
		for u in ups do
			byUp[u] = byUp[u] or {}
			table.insert(byUp[u], set.marks)
		end
	end
	return set
end

-- v17.1 D1 (review B4): the mark sets of child function occurrence e, per upvalue index of the child: from this
-- function's own tables (fctx.upMarkOcc) and, along a recapture, from the upvalue it recaptures (fctx.upMarks).
function Printer.childUpMarks(fctx, e)
	local own = fctx.upMarkOcc and fctx.upMarkOcc[e]
	local up = fctx.upMarks
	if not (own or up) then
		return nil
	end
	local res = nil
	for n, cap in e.caps do
		local sets = nil
		if cap.kind == "reg" then
			sets = own and own[n - 1]
		elseif up then
			sets = up[cap.i]
		end
		if sets then
			res = res or {}
			res[n - 1] = sets
		end
	end
	return res
end

-- v17.1 D1 (review B4): does the function being printed print store target e (through its upvalue) bracketed (kind
-- nil) or with a parenthesized index (kind "paren", v4)?
function Printer.upMarked(fctx, e, kind)
	local sets = fctx.upMarks and e.obj.t == "upval" and fctx.upMarks[e.obj.i]
	for _, set in sets or EMPTY_LIST do
		local mark = set[e]
		if mark and (mark == "paren") == (kind == "paren") then
			return true
		end
	end
	return false
end

-- #272: `t.k op= v` / `t[k] op= v`, printed as a compound assignment (as in Printer:assign),
-- which TableShape never counts.
function Printer.compoundStore(x, tg)
	local v = x.t == "assign" and #x.targets == 1 and #x.values == 1 and x.values[1]
	return v and v.t == "bin" and COMPOUND[v.op] and eqExpr(v.l, tg) or false
end

-- #272: an empty sized literal's identifier stores name more distinct keys than the input's hash
-- size (B) holds: the input had some of them bracketed (`t["q"]`), which TableShape never counts.
-- Bracket the stores of the excess keys, latest first, skipping a key one of whose stores prints as a named
-- function definition (`function t.k()` keeps its debug name; review F6: an anonymous `t["k"] = function` is
-- bracketed like any other value). Applied only when enough keys can be bracketed to reach B exactly. A nested
-- store's mark goes to its closure occurrence's mark set (marks), never to the shared AST node (review B4).
-- Returns the identifier key count TableShape then predicts. dry: only the count, no marks (a claimed reassignment's
-- own layout, v16 review B1).
function Printer:shapeHashBrackets(keyOrder, keyStores, named, ntB, marks, dry)
	local fits = ntB == 0 and 0 or 2 ^ (ntB - 1)
	if encodedHashSize(fits) ~= ntB then
		return named
	end
	local function namedDefIn(key, stores)
		for _, st in stores do
			local x, tg = st.x, st.tg
			local v = x.values and x.values[st.ti]
			if v and v.t == "closure" and #x.targets == 1 and #x.values == 1 and self:isFuncPath(tg)
				and self:namedDef(self.chunk.protos[v.proto], key) then
				return true
			end
		end
		return false
	end
	local picked = {}
	local n = #keyOrder
	while n >= 1 and named - #picked > fits do
		local key = keyOrder[n]
		n -= 1
		if not namedDefIn(key, keyStores[key]) then
			table.insert(picked, key)
		end
	end
	local left = named - #picked
	if left > fits or encodedHashSize(left) ~= ntB then
		return named
	elseif dry then
		return left -- v16 (review B1): the count the stores another walk spells would leave, no marks
	end
	for _, key in picked do
		for _, st in keyStores[key] do
			if st.nested then
				marks.marks[st.tg] = true
			else
				st.tg.shapeBracket = true
			end
		end
	end
	return left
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

-- #272: map each statement to the shared numeric loop chain around it (innermost first). Statements
-- outside every loop have no entry.
-- v17 (review B5): the numeric loops around flat entry x (a repeat's condition entry: those around its repeat)
function Printer.loopsAt(shapeLoops, x)
	return shapeLoops and (shapeLoops[x] or (x.owner and shapeLoops[x.owner])) or nil
end

function Printer.shapeLoopsOf(stmts)
	local loopsOf = {}
	local function walk(list, loops)
		for _, st in list do
			local inner = loops
			if loops then
				loopsOf[st] = loops
			end
			if st.t == "fornum" then
				inner = { reg = st.reg, bound = Printer.shapeLoopBound(st), prev = loops }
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
function Printer.shapeArrayStore(key, loops, arr, tg, events, upLoopBound)
	local ub = key.t == "upval" and upLoopBound and upLoopBound[key.i]
	if ub then
		-- v19 (review B2): an enclosing function's loop index, like one of this function's loops
		if events then
			table.insert(events, { bound = ub, tg = tg })
		end
		return arr == 0 and ub or arr
	end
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
	local bound = key.t == "reg" and Printer.shapeLoopReg(loops, key.r)
	if bound then
		if events then
			table.insert(events, { bound = bound, tg = tg })
		end
		return arr == 0 and bound or arr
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
-- Returns the array size Luau then predicts. dry: only the count, no marks (v17).
function Printer.shapeArrayParens(events, natural, aux, occSet, dry)
	if natural == aux then
		return natural
	end
	-- the count of all events with every event of a node in off suppressed
	local function count(off)
		local arr = 0
		for _, ev in events do
			if not (off[ev.tg or false]) then
				if ev.k then
					if ev.k == arr + 1 then
						arr += 1
					end
				elseif arr == 0 then
					arr = ev.bound
				end
			end
		end
		return arr
	end
	local function replay(first)
		local arr, marks = 0, {}
		for n, ev in events do
			local keep
			if n < first then
				keep = ev.k and ev.k ~= arr + 1 -- a constant that predicts nothing now stays
			elseif ev.k then
				keep = ev.k <= aux or ev.k ~= arr + 1 -- v12 (review B3): one that predicts nothing now stays too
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
				table.insert(marks, ev)
			end
		end
		if arr ~= aux or #marks == 0 then
			return nil
		end
		-- v4/v5 (review B1/S1): a shared function's store reached twice is one printed node, suppressed at every
		-- occurrence: check the emitted set itself, one linear replay with every event of a suppressed node skipped
		local off = {}
		for _, ev in marks do
			off[ev.tg] = true
		end
		return count(off) == aux and off or nil
	end
	-- A kept first store starts the count from zero: k == 1, or a loop bound within aux (with aux 0, every predicting
	-- store is suppressed). The earliest event giving a start value dominates later ones with the same start: at most
	-- 17 linear replays.
	local seen, off = {}, nil
	for first = 1, #events + 1 do
		local ev, start = events[first], nil
		if ev then
			start = (ev.k == 1 and 1) or (not ev.k and ev.bound <= aux and ev.bound) or nil
		elseif aux == 0 then
			start = 0
		end
		if start and not seen[start] then
			seen[start] = true
			off = replay(first)
			if off then
				break
			end
		end
	end
	if not off then
		return natural
	elseif dry then
		return aux -- v17 (review B2): the count a selection would give, no marks (a claimed reassignment's layout)
	end
	for _, ev in events do
		if not (ev.tg and off[ev.tg]) then
			continue
		elseif ev.nested then
			occSet.marks[ev.tg] = "paren" -- v4: printed `[(k)]` by the capturing occurrences only
		else
			ev.tg.shapeParen = true
		end
	end
	return aux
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
	if string.find(flat, "\18", 1, true) then
		for marker in string.gmatch(flat, "\18%d+\19") do
			visibleLength -= #marker - 8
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
		if not self.dryRec then
			v.lastUse = c.seq
		end
		fctx:noteRef(v.name) -- v16k fix_scopes D1
		return v.name
	end
	if self.dryRec then
		return "__outer" .. e.r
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
	local np, multret = 0, false
	for n, it in items do
		if it.positional then
			np += 1
			multret = multret or it.v.multret
		end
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
	-- A dynamic-only prefix can reserve hash space too: leadingArrayPad
	-- supplies the list even when no real positional item survived the cut.
	local arrayReserve = e.ntAux and e.ntAux > 0 and (np > 0 or dynKeys)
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
	if e.ntAux and not multret and np + predArr < e.ntAux
		and not ((intKeys or dynKeys) and Printer.arrayPadHitsKey(items, np, e.ntAux)) then
		pad = e.ntAux - np
	end
	-- v16k read2: array padding makes the emitted literal nonempty too; Luau then predicts neither part (AU, #272).
	if pad > 0 then
		predHash, predArr = 0, 0
	end
	local hpad = 0
	-- v16k read2: intKeys restricts positional nils, not hash padding with a repeated key (R8).
	if e.ntB and e.ntB > 0 and (seedKey or legacyPad or arrayReserve) then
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
			if pc and not self.dryRec then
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
	-- #254: a dynamic key also suppresses trailing nils; leading and split nils are written before it.
	local keyedPad = (intKeys or dynKeys) and pad == 0 and not arrayField
	local leading = self:leadingArrayPad(e, items, hpad, fctx, keyedPad)
	local splitPad, splitPadAt = self:splitArrayPad(e, items, predArr, hpad, fctx, keyedPad)
	-- Keep a real seed at its original insertion point. Without one, [1]
	-- counts toward B but writes nil into the already allocated array slot.
	local out = {}
	if hpad > 0 and not seedKey and (pad > 0 or leading > 0 or (np > 0 and arrayReserve)) then
		out = table.create(hpad, "[1] = nil")
		hpad = 0
	elseif not seedKey and not legacyPad then
		hpad = 0 -- the size cap refused the leading list
	end
	-- Anchor only reservations that survive the size and layout checks.
	if (pad > 0 or hpad > 0 or #out > 0) and self.chunk then
		self.chunk.buAnchored = true
	end
	Printer.appendNils(out, leading)
	return items, out, splitPad, splitPadAt, hpad, seedKey, seedAt, arrayField, bracket, pad, legacyPad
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
			if self.dryRec then
				Printer.dryNote(self.dryRec, "read", e, v)
			end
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
		if key.t == "k" and key.kind == "string" and isIdent(key.v) and not e.shapeBracket and not Printer.upMarked(fctx, e) then
			return obj .. "." .. key.v
		end
		if e.shapeParen or Printer.upMarked(fctx, e, "paren") then -- #272: not a loop variable for TableShape (shapeArrayParens)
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
		else
			local noInlineVar = self:noInlineCallee(e, fctx)
			if noInlineVar then
				-- Defer `(nil or fn)` to fixfResolve (`\18id\19fn\20`) so a later reassignment or SETUPVAL
				-- in a loop or closure clears the guard cleanly without changing statement-start safety.
				local sites = self.noInlineSites or {}
				self.noInlineSites = sites
				table.insert(sites, noInlineVar)
				fn = "\18" .. #sites .. "\19" .. fn .. "\20"
			end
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
			-- v19 (review B1): the binding dry run renders every expression once (its text is discarded)
			ls = "(" .. (self.dryRec and ls or self:expr(l, fctx, 0)) .. ")"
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
			inner = "(" .. (self.dryRec and inner or self:expr(e.e, fctx, 0)) .. ")" -- v19 (review B1): once in a dry run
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
		-- v19 (review B1, Neon B1): a binding dry run (Printer:shapeDry) renders every item once, its text is discarded
		if not self.specTable and not e.reindented and not e.noSpec and #e.items > 0 and not self.dryRec then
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
		local items, out, splitPad, splitPadAt, hpad, seedKey, seedAt, arrayField, bracket, pad, legacyPad =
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
		elseif hpad > 0 and not seedAt then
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
		if string.find(flat, "\n") and not e.reindented and not self.dryRec then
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
		local rec = self.dryRec
		if rename and rename[n - 1] then
			names[n - 1] = rename[n - 1]
			if rec then
				rec.aliasUp[e] = rec.aliasUp[e] or {} -- v17 (review B4): this capture reads an alias local
				rec.aliasUp[e][n - 1] = true
			end
			-- v15 (review B3): the closure reads the alias local, another printed local than the register's
			if rec and c.kind == "reg" then
				local tok = rec.alias[rename[n - 1]] or { alias = rename[n - 1] }
				rec.alias[rename[n - 1]] = tok
				Printer.dryNote(rec, "cap", e, tok, n - 1)
			end
		elseif rec and c.kind == "reg" and vars[n - 1] then
			Printer.dryNote(rec, "cap", e, vars[n - 1], n - 1)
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
Printer.paramStartPc = paramStartPc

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
Printer.methodSelfConflict = methodSelfConflict

-- v16k deinline2 BQ: monotone site refusals reuse the existing print/reparse retry.
function Printer:refuseInlineSites(sites)
	if self.dryRec then
		return
	end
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
	-- v17.1 D1 (review B4): this occurrence's bracketed nested stores, and those of the occurrences around it
	child.upMarks = Printer.childUpMarks(fctx, e)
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
	-- v19 (review B2/B3): which upvalues are an enclosing function's predicting numeric loop index (their bound), read
	-- by name: TableShape sees that loop around a nested function's stores. Not one copied into an alias local
	-- (Printer:selfAliases: rename)
	local upLoopBound = nil
	for n, c in e.caps do
		local bound
		if rename and rename[n - 1] then
			bound = nil
		elseif c.kind == "reg" then
			bound = upVars[n - 1] and upVars[n - 1].loopBound
		else
			bound = fctx.upLoopBound and fctx.upLoopBound[c.i]
		end
		if bound then
			upLoopBound = upLoopBound or {}
			upLoopBound[n - 1] = bound
		end
	end
	child.upLoopBound = upLoopBound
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
	if self.dryRec then
		-- v14: a binding dry run (Printer.shapeDry) never prints the body. v18: it keeps the child's context (its
		-- parameters, upvalue names and the names taken around it, frozen) for an exact dry run of the body on demand
		-- (Printer:childDry). v19 (review S1): only where a method definition below may alias captures
		local rec = self.dryRec
		if not Printer.protoMayAlias(self, e.proto) then
			return (header or "function") .. "() end"
		end
		child.parent = Printer.frozenCtx(fctx)
		if rec.child[e] == nil then
			rec.child[e] = child
		elseif rec.child[e] ~= false then
			rec.child[e] = false -- two lexical occurrences of one closure node (renders are single in a dry run)
		end
		return (header or "function") .. "() end"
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

-- v16: Luau (-O1+) sizes `local t = {}` from the constant keys assigned to t later in the function. Record
-- what the printed code will let it predict, so constructor padding is only added when still needed.
-- v20 (Neon B2/B3): onlyItems: just the literals with items (their predictions decide Printer:replayNamedPrefix), for a
-- binding dry run of a body whose own prepass does not run (Printer:childDry); never a dry run itself.
function Printer:shapePrepass(p, fctx, stmts, onlyItems)
	local flat, lastStore, uncertainStore = {}, {}, {}
	local lastReg, lastBind = {}, {}
	local order, empty = {}, {}
	local hasLoop = false -- #272
	local scope = {} -- #272: per flat index, { depth, last flat index of its list, pc range of its block }
	local function walk(list, loop, depth, rng, tail)
		local entries = {}
		-- v17.1 D1 (review B3): a repeat's condition is a flat entry of its own after the body, inside the body's
		-- scope (it sees the body's locals; TableShape visits it after the body)
		for k = 1, #list + (tail and 1 or 0) do
			local st = list[k] or tail
			table.insert(flat, st)
			local entry = { depth or 0, 0, rng }
			scope[#flat] = entry
			table.insert(entries, entry)
			if st.t == "assign" and not onlyItems then
				for _, target in st.targets do
					if target.t == "index" then
						target.shapeBracket, target.shapeParen = nil, nil
					end
				end
			end
			-- v3 (review R2-F4): an inlined call's statements print in place: reset their marks with this pass
			-- (only a buffered register has any, Lifter: p.bufferedStores)
			if p.bufferedStores and not onlyItems then
				for _, ev in Printer.shapeStmtEvents(st, {}, {}, false) do
					if ev.k == "stmt" and ev.st.t == "assign" then
						for _, target in ev.st.targets do
							if target.t == "index" then
								target.shapeBracket, target.shapeParen = nil, nil
							end
						end
					end
				end
			end
			hasLoop = hasLoop or st.t == "fornum"
			if st.t == "assign" then
				local v = #st.targets == 1 and st.targets[1].t == "reg" and #st.values == 1 and Printer.shapeTableOf(st.values[1])
				if v then
					if #v.items > 0 then
						table.insert(order, #flat)
					elseif not onlyItems then
						table.insert(empty, #flat)
					end
				end
				for _, target in st.targets do
					if target.t == "reg" then
						lastReg[target.r] = #flat
					elseif target.t == "index" and target.obj.r ~= nil then
						local r = target.obj.r
						lastStore[r] = #flat
						-- A loop index may predict a range. The padding scan also
						-- skips parallel assignments and non-register receivers.
						if loop or #st.targets > 1 or target.obj.t ~= "reg" then
							uncertainStore[r] = #flat
						end
					end
				end
			-- Match Printer.bindsReg, including the hidden loop registers.
			elseif st.t == "cglocal" then
				lastBind[st.r] = #flat
			elseif st.t == "fornum" and type(st.reg) == "number" then
				for r = st.reg - 2, st.reg do
					lastBind[r] = #flat
				end
			elseif st.t == "forin" and st.regs and #st.regs > 0 then
				for r = st.regs[1] - 3, st.regs[#st.regs] do
					lastBind[r] = #flat
				end
			end
			for _, k in { "thenB", "elseB", "body" } do
				if type(st[k]) == "table" then
					walk(st[k], loop or st.t == "fornum" or st.t == "forin", (depth or 0) + 1,
						st.s and st.m and { st.s, st.m } or nil,
						st.t == "repeat" and k == "body" and { t = "repcond", cond = st.cond, owner = st } or nil)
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
	-- v17.1 D1: per flat index, TableShape's visit-order events of that statement (built on demand, once);
	-- per closure occurrence of this function, the marks of the nested stores it prints bracketed (review B4:
	-- per rendering context, never on the shared nested AST); a work budget over every table's nested events
	local eventsAt, occOf, budget = {}, {}, { 100000 }
	local claimed = {} -- v15 (review B1): flat indexes of reassignments an earlier literal's walk continued past
	if not onlyItems then
		fctx.upMarkOcc = occOf
	end
	-- v19 (Neon B2): literals with items first. Their predictions decide Printer:replayNamedPrefix (`local x = {}`
	-- before its items' closures), which the binding dry run of an empty literal's walk must already follow; they
	-- never run that dry run themselves (it is needed only by empty sized literals)
	table.move(empty, 1, #empty, #order + 1, order)
	for _, n in order do
		local st = flat[n]
		local tv = st.values[1]
		local shapeOnly = false
		-- v16k read2: Luau also predicts later fields through the builtin setmetatable
		-- initializer. Only trust imports for sized tables (RD7). For an unsized
		-- argument we also need to know if the emitted syntax could enable prediction.
		if tv.t == "call" -- Printer.shapeTableOf matched setmetatable
			and ((tv.fn.import and not ENV_DYNAMIC) or (tv.args[1].ntB == 0 and tv.args[1].ntAux == 0)) then
			-- v16k read2 R29: classify the emitted syntax at O0 too, without granting new RD7 prediction credit.
			shapeOnly = not tv.fn.import or ENV_DYNAMIC
			tv = tv.args[1]
		end
		if tv.t == "table" and (tv.ntB or tv.ntAux) then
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
			if not captured then
				captured = {}
				for _, i in p.origCode or p.code do
					if i.op == OP.CAPTURE and i.a ~= 2 then
						captured[i.b] = true
					end
				end
			end
			local nested = captured[r] or (p.bufferedStores and p.bufferedStores[r])
			local incomplete = unsized and (nested
				or n + 400 < #flat or (uncertainStore[r] or 0) > n)
			-- v16k read2 BT: natural splits need every later store, not a truncated prediction window (R19).
			-- v17.1 D1: TableShape visits nested functions (closures capturing r) and inlined calls' statements in
			-- place; only a captured or buffered register has any (no nested work for the others)
			local scanNested = keyStores and nested
			-- Replaying a named prefix as {} would enable prediction from
			-- nested stores that the items-only pass cannot resolve.
			if sized and #tv.items > 0 and nested then
				unmodeled = true
			end
			local visited, path = {}, {}
			local function occ(node, u)
				path[node] = path[node] or {}
				path[node][u] = true
			end
			local function onNew(kv)
				namedHash += 1
				keyOrder = keyOrder or {}
				table.insert(keyOrder, kv)
			end
			-- v4 (review B1/B2/R3-F2): a nested array store joins the direct ones in visit order: TableShape counts
			-- constant k as the next slot (k == arr + 1) and a bounded loop index while nothing is predicted.
			-- Printer.shapeArrayParens may suppress it like a direct store, through the occurrence's marks.
			local function onArr(k, bound, tg)
				if events then
					table.insert(events, { k = k, bound = bound, tg = tg, nested = true })
				end
				if k and k == shapeArr + 1 then
					shapeArr += 1
				elseif bound and shapeArr == 0 then
					shapeArr = bound
				end
			end
			-- v18 (review B2): a buffered (inlined) store with a non-string key, in visit order (inner: its loops as a
			-- { reg, bound, prev } list)
			local function onDirectArr(key, inner, tg)
				shapeArr = Printer.shapeArrayStore(key, inner, shapeArr, tg, events, fctx.upLoopBound)
				if not (key.t == "k" and key.kind == "number" and key.v >= 1 and key.v % 1 == 0) then
					extra = true
				end
			end
			local continued = false -- the walk went on past a write of r (a reassignment or a nested local)
			-- v15 (review B1): a reassignment an earlier literal's walk continued past is never predicted by Luau: its
			-- stores fund that declaration; it only gets its own layout (v16/v17: counts and selections, no marks)
			local owner = not claimed[n]
			-- v14: which printed local each later write, store and capture of r uses is known exactly
			-- (Printer.shapeDry, run at most once per function body render, only when needed): ident =
			-- { rec, var = the printed local this literal initializes }, false when unknown. Needed (v14-v16) at a
			-- write or loop binding of r, and before nested events that may see another binding of r: a close of r,
			-- a hoist, a nested block or loop, an inlined call's statements, a method definition capturing r, or a
			-- local printed `self` (Printer:selfAliases).
			local ident = nil
			local selfName = nil -- v16 (review B2): fctx when the printed local is named `self` (Printer:selfAliases)
			local function identity()
				if ident == nil then
					if eventsAt.dry == nil then
						eventsAt.dry = not fctx.dispatch and self:shapeDry(stmts, fctx) or false
					end
					local w = eventsAt.dry and eventsAt.dry.w[st]
					ident = w and w[r] and { rec = eventsAt.dry, var = w[r] } or false
					if eventsAt.dry and not ident then
						unmodeled = true -- v15 (review S1): a recorded body that has no single binding for it
					end
					selfName = ident and ident.var.name == "self" and fctx or nil
				end
				return ident
			end
			-- v16 (review B2, Neon B1): a local printed `self` captured by value: a method nested anywhere below may read
			-- it through an alias local; the exact printed name decides
			if scanNested and (fctx:initDebugName(r, st.pc) == "self" or Printer.anySelfLocvar(p, r, eventsAt)) then
				identity()
			end
			-- Without events, a write or binding past the last store cannot change either prediction flag.
			-- With events, those statements can also trigger a binding dry run or claim a reassignment.
			local stopAt = #flat
			if not scanNested then
				stopAt = lastStore[r] or 0
				if events then
					stopAt = math.max(stopAt, lastReg[r] or 0, lastBind[r] or 0)
				end
			end
			local m, broke = n, false
			while m < stopAt do
				m += 1
				local x = flat[m]
				local stop = false
				-- v17.1 D1 (review B7/F8): every continuation stays in the 400-statement window; past it the
				-- prediction is unknown, never exact
				if continued and m > n + 400 then
					unmodeled = unmodeled or events ~= nil
					broke = true
					break
				end
				-- v15 (review B2): a write of r is classified before its own expressions are credited (a recursive
				-- `local function x() x[1] = 1 end` in r captures the new local, never this one)
				if events and ident == nil then
					for _, tg in x.targets or EMPTY_LIST do
						if tg.t == "reg" and tg.r == r then
							identity()
							break
						end
					end
				end
				-- v15 (Neon B2): a close of r, a hoist or a nested block may end the printed local before the first
				-- write of r. v16 (Neon S2): loops too (captureHoists, freshLoopRegs), and an inlined call's statements
				if scanNested and ident == nil and ((x.t == "close" and type(x.r) == "number" and x.r <= r)
					or (x.hoist and #x.hoist > 0) or x.t == "while" or x.t == "repeat" or x.t == "if"
					or x.t == "fornum" or x.t == "forin" or (p.bufferedStores and p.bufferedStores[r])) then
					identity()
				end
				-- v15 (review B3): a method definition capturing r may read it through a `self` alias local
				-- (Printer:selfAliases): only the exact record tells which printed local it stores into
				if scanNested and ident == nil and x.t == "assign" and #x.targets == 1 and x.targets[1].t ~= "reg"
					and #x.values == 1 and x.values[1].t == "closure" and x.values[1].caps then
					local ev = Printer.eventsFor(eventsAt, m, x)[1]
					if Printer.captureRegs(ev, p, Printer.loopsAt(shapeLoops, x), fctx, eventsAt)[r] then
						identity()
					end
				end
				-- v17.1 D1: a loop header's expressions run before it binds its locals
				local headerDone = false
				if scanNested and (x.t == "fornum" or x.t == "forin") then
					headerDone = true
					unmodeled = Printer.shapeNestedEvents(self, p, x, m, r, eventsAt, keyStores, namedKeys, visited,
						occ, budget, onNew, onArr, Printer.loopsAt(shapeLoops, x), ident, selfName, owner, identity, fctx, onDirectArr) or unmodeled
				end
				-- v17.1 D1: a loop binds its own locals (a numeric loop's index and hidden limit / step registers,
				-- a generic loop's variables and hidden iterator / state / control registers), as does a cglocal
				-- block. They hide this table's register: the old value in r is dead from there on (a later read
				-- of the table's local cannot share the register), so no later store of r is this table's.
				-- v14: with exact bindings the walk goes on; the loop's own locals' stores are filtered out below
				if Printer.bindsReg(x, r) then
					if not (events and identity()) then
						incomplete = incomplete or (lastStore[r] or 0) >= m
						broke = true
						break
					elseif (ident.rec.lastK[ident.var] or 0) <= (ident.rec.at[x] or 0) then
						broke = true
						break -- v15 (Neon S1): this printed local is not used after the loop starts
					end
					continued = true
				end
				for ti, tg in x.targets or {} do
					if tg.t == "reg" and tg.r == r then
						stop = true
					elseif tg.t == "index" and tg.obj.t == "reg" and tg.obj.r == r then
						local key = tg.key
						if Printer.compoundStore(x, tg) then
							continue -- #272: TableShape never predicts a compound assignment
						end
						-- v14: a store into another printed local held in r (its own table) is not this one's
						if ident then
							local v = ident.rec.read[tg.obj]
							if v ~= ident.var then
								unmodeled = unmodeled or (not v and events ~= nil) -- v15 (review S1): nil or false
								continue
							end
						end
						local loops = Printer.loopsAt(shapeLoops, x)
						if loops or key.t == "k" or (key.t == "upval" and fctx.upLoopBound) then
							shapeArr = Printer.shapeArrayStore(key, loops, shapeArr, tg, events, fctx.upLoopBound)
						end
						-- v17.1 D1: a store an earlier table's walk bracketed (the printed local is reassigned, and
						-- TableShape credits its stores to the declaration) is no identifier store for this table
						-- v17 (review B1): a claimed reassignment counts its own stores for its independent layout
						if key.t == "k" and key.kind == "string" and isIdent(key.v) and (onlyItems or not tg.shapeBracket or not owner) then
							if keyStores then -- #272: the identifier stores of an empty sized literal
								keyStores[key.v] = keyStores[key.v] or {}
								table.insert(keyStores[key.v], { tg = tg, x = x, ti = ti })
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
				-- v17.1 D1: a closure capturing r here: TableShape visits it in place and counts its identifier
				-- stores through the upvalue as this local's (an input `t["q"]` there was not counted)
				if scanNested and not headerDone then
					unmodeled = Printer.shapeNestedEvents(self, p, x, m, r, eventsAt, keyStores, namedKeys, visited,
						occ, budget, onNew, onArr, Printer.loopsAt(shapeLoops, x), ident, selfName, owner, identity, fctx, onDirectArr) or unmodeled
				end
				if stop and events and identity() then
					-- v14: TableShape follows the printed local (AstLocal) across reassignment: the write keeps it
					-- (go on), or binds another local in r: go on while this one is used later (a nested local's block,
					-- an if arm the printer undid, a loop's next iteration), filtering every later event by identity
					local rec = ident.rec
					local w = rec.w[x]
					w = w and w[r]
					local at = rec.at[x]
					local elided = rec.elided[x] and rec.elided[x][r]
					if not at or not (w or elided) then
						unmodeled = true -- not printed as one register write (unknown)
						broke = true
						break
					elseif w ~= ident.var and (rec.lastK[ident.var] or 0) <= at then
						broke = true
						break -- v15 (review B4): also a write the printer elided (joinResultMoves)
					end
					if w == ident.var then
						claimed[m] = true -- v15 (review B1): this printed local's reassignment, predicted by st only
					end
					continued = true
					stop = false
				end
				if stop then
					-- A register write need not end the printed local's lifetime.
					incomplete = incomplete or (lastStore[r] or 0) >= m
					-- #272: TableShape follows the printed local (AstLocal) across reassignment. In the same
					-- web the write reassigns this local: keep counting its stores for an empty sized literal.
					-- A sequential web is another local; its stores are not this one's. (Without exact bindings.)
					local lifetime = Printer.reassignKind(p, fctx, flat, scope, n, m, r)
					if lifetime == "nested" and events then
						m = scope[m][2] -- #272: skip the nested local's block, which shadows this one
						continued = true
						continue
					elseif lifetime == "same" and events then
						claimed[m] = true -- v15 (review B1)
						continued = true
						continue
					elseif lifetime == "nested" then
						broke = true
						break
					elseif lifetime ~= "next" then
						unmodeled = unmodeled or (lastStore[r] or 0) >= m
							or (events ~= nil and (captured[r] or (p.bufferedStores and p.bufferedStores[r])) and true)
					end
					broke = true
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
			-- A continued walk would still hit the cap in the skipped suffix, unless it stopped early
			-- or jumped over the entire suffix to the end of a shadowing block.
			if not scanNested and not broke and continued and events and m < #flat and #flat > n + 400 then
				unmodeled = true
			end
			local na = 0
			while ints[na + 1] do
				na += 1
			end
			-- #272: suppress wrong loop predictions only where the empty literal can then stay exact. A nested store's
			-- marks go to the capturing occurrences (v4, review B1/B2), never to the shared nested AST.
			local occSet = next(path) ~= nil and Printer.shapeOcc(occOf, path) or { marks = {} }
			-- v15 (review B1): a reassignment of a printed local an earlier literal declared is never predicted by Luau:
			-- its stores already fund that declaration's prediction, and editing them would change it
			if events and #events > 0 and not unmodeled and encodedHashSize(namedHash) >= (tv.ntB or 0) then
				shapeArr = Printer.shapeArrayParens(events, shapeArr, tv.ntAux or 0, occSet, not owner) -- v17 (B2)
			end
			-- #272: likewise bracket identifier stores that over-predict the hash part. v16 (review B1): a claimed
			-- reassignment still gets its own hash-only layout count, without changing any store's spelling
			if keyOrder and not unmodeled and shapeArr == (tv.ntAux or 0) and encodedHashSize(namedHash) > (tv.ntB or 0) then
				namedHash = self:shapeHashBrackets(keyOrder, keyStores, namedHash, tv.ntB or 0, occSet, not owner)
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
	self:shapePrepass(p, fctx, stmts, false)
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
		local rec = self.dryRec
		if not (nx and (nx.t == "return" or nx.t == "break" or nx.t == "continue")) then
			self:stmt(s, fctx, out, n == #stmts)
		end
		if rec and s ~= stmts[n] then
			local written = {}
			for _, tg in s.targets do
				if tg.t == "reg" then
					written[tg.r] = true
				end
			end
			for k = n, consumed do
				local orig = stmts[k]
				rec.w[orig] = rec.w[s] or false -- v14: a joined statement prints its original statements' writes
				rec.at[orig] = rec.at[orig] or rec.at[s]
				-- v15 (review B4): a result temporary it no longer writes: a known elided write, not an unknown one
				for _, tg in orig.targets or EMPTY_LIST do
					if tg.t == "reg" and not written[tg.r] then
						rec.elided[orig] = rec.elided[orig] or {}
						rec.elided[orig][tg.r] = true
					end
				end
			end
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
	if not self.dryRec then -- v15 (Neon N1): the dry run's output is discarded
		self:wrapScopes(node, fctx, sc, list0, seqAt, active)
	end
	if isRoot and not self.dryRec then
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
		-- v17.1 D1 (review B8): an upvalue root prints as a plain name too (`function t.f()` in a nested function)
		return e.key.t == "k" and e.key.kind == "string" and isIdent(e.key.v)
			and (e.obj.t == "reg" or e.obj.t == "upval" or self:isFuncPath(e.obj))
	end
	return false
end

-- statements may not start with '(' (ambiguous with the previous line)
local function guardLine(s)
	local c = string.sub(s, 1, 1)
	if c == "(" or c == "`" or c == '"' or c == "{" or c == "\14" or c == "\18" then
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
	-- v19 (review B2/B3): a predicting `for i = 1, K` index, also for closures capturing it (FuncCtx.upLoopBound)
	lv.loopBound = not fctx.dispatch and Printer.shapeLoopBound(s) or nil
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
	local rec = self.dryRec
	if rec then
		rec.k += 1
		rec.at[s] = rec.at[s] or rec.k -- v14: where the binding dry run printed it (Printer.shapeDry)
	end
	local t = s.t
	if t == "assign" then
		self:assign(s, fctx, out)
		if self.dryRec then
			for _, tg in s.targets do
				if tg.t == "reg" then
					Printer.dryNote(self.dryRec, "w", s, fctx:lookup(tg.r), tg.r)
				end
			end
			Printer.dryTick(self.dryRec, nil) -- v15 (Neon B3): what follows is printed after the write
		end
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
			Printer.dryTick(self.dryRec, e2) -- v15 (Neon B3): a condition printed after the previous arm's statements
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
			Printer.dryTick(self.dryRec, nil) -- v15 (Neon B3)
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

optimizedInput = function(chunk)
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

-- O(1) query against `p.refCapWebs` populated in `buildWebs` (`src/driver.luau`): true iff the
-- specific register web at `(pc, r)` is genuinely REF-captured by an `OP.CAPTURE REF` or collapsed
-- value-region `capRefs` read (Opus N3 / Astra B31+S57: never scans `j.useDefs` and never taints
-- unrelated earlier/later VAL webs of the same register!).
local function webRefCaptured(p, r, pc)
	local rw = p.refCapWebs
	if not rw then return false end
	local webOf = p.webOf
	if not (webOf and pc) then return false end
	local w = webOf(pc, r)
	return w ~= nil and rw[w] == true
end

-- O(1) query against `p.otherCapWebs` populated in `buildWebs` (`src/driver.luau`): true iff
-- the web at `(pc, r)` is captured (VAL or REF) by ANY closure other than its own self-capture
-- (Opus C31 F1: `local tick2; do ... end; tick2 = tick` turns `tick2` into a reassigned local ->
-- later closures capturing `tick2` compile as `CAPTURE REF` / `NEWCLOSURE`, breaking `rawequal`!).
local function webOtherCaptured(p, r, pc)
	local ow = p.otherCapWebs
	if not ow then return false end
	local webOf = p.webOf
	if not (webOf and pc) then return false end
	local w = webOf(pc, r)
	return w ~= nil and ow[w] == true
end

-- Module-level expression walker for `collectProtoGlobalsRec` (0 closure-sharing delta).
local function walkExprGlobals(e, seen, g)
	if seen[e] then return end
	seen[e] = true
	if e.t == "global" and type(e.name) == "string" then
		g[e.name] = true
	end
	for _, x in e do
		if type(x) == "table" then walkExprGlobals(x, seen, g) end
	end
end

-- Lazily collect globals referenced by proto `p` and all its nested descendants (Astra B45):
-- lets a scoped `local function <origName>` safely shadow a chunk-level global (like `print`)
-- whenever `p` itself never reads/writes that global!
local function collectProtoGlobalsRec(chunk, p, cache)
	local hit = cache[p.id]
	if hit then return hit end
	local g = {}
	cache[p.id] = g
	local seen = {}
	local code, sizecode, pk = p.code, p.sizecode, p.k
	local OP_GETGLOBAL, OP_SETGLOBAL, OP_GETIMPORT = OP.GETGLOBAL, OP.SETGLOBAL, OP.GETIMPORT
	local pc = 0
	while pc < sizecode do
		local i = code[pc]
		if i then
			if not i.dead then
				local op = i.op
				if op == OP_GETGLOBAL or op == OP_SETGLOBAL then
					local k = pk[i.aux]
					if k and k.value then g[k.value] = true end
				elseif op == OP_GETIMPORT then
					local k = pk[i.d]
					if k and k.type == "import" then
						local kid = k.id
						if bit32.rshift(kid, 30) >= 1 then
							local kk = pk[bit32.band(bit32.rshift(kid, 20), 1023)]
							if kk and kk.value then g[kk.value] = true end
						end
					end
				elseif i.tree then
					walkExprGlobals(i.tree, seen, g)
				end
			end
			pc += i.size
		else
			pc += 1
		end
	end
	for _, cid in p.p do
		local cp = chunk.protos[cid]
		if cp then
			for nm in collectProtoGlobalsRec(chunk, cp, cache) do g[nm] = true end
		end
	end
	for _, k in pk do
		if k.type == "closure" and k.proto then
			local cp = chunk.protos[k.proto]
			if cp then
				for nm in collectProtoGlobalsRec(chunk, cp, cache) do g[nm] = true end
			end
		end
	end
	return g
end

function Printer:protoUsesGlobal(p, gname)
	local cache = self.protoGlobalsCache
	if not cache then
		cache = {}
		self.protoGlobalsCache = cache
	end
	return collectProtoGlobalsRec(self.chunk, p, cache)[gname] == true
end

function Printer:declareClosure(s, fctx, out, r, v, splitRef)
	local selfRef = false
	local selfValRef = false
	local oldRef = false -- v16k fix_k (AP)
	for _, c in v.caps do
		if c.kind == "reg" and c.r == r then
			selfRef = true
			if not c.ref then
				selfValRef = true
			end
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
	name = fctx:closureName(name, p, r, v.bindPc)
	-- v16: `local function f` for every closure stored in a new local (same behaviour as
	-- `local f = function` unless the body refers to f, and the name is unique so it cannot)
	if not oldRef then
		local declared = fctx:declare(r, name)
		declared.inlineProto = v.proto -- v16k deinline2 BQ: watch this exact lexical binding for later writes.
		declared.selfRef = selfRef
		fctx:bindClosure(v, declared) -- v16j: record this local function's definition (regress R3B_B1a)
		noteWeb(fctx, r, s.pc, v)
		-- v16k read1 (CP): `local function f` names the function f (Printer:namedDef); an anonymous original is
		-- `local f = function`, or `local f` + `f = function` when the body refers to f (only `local function`
		-- puts f in scope inside its own body; Luau inlines neither less nor more: `local f = function` is
		-- inlined like `local function f`, `local f; f = function` never, like the original's assignment)
		-- v17.1 PR F: DL R23 `protect` (`local f; function f(...)`) is retired in favor of call-site `(nil or f)(args)`
		-- so self-recursive local functions keep `local function f` and DUPCLOSURE closure identity (`rawequal`).
		-- Astra B36/B39/B45: restrict closure-sharing to genuine `v.dup` (`DUPCLOSURE`) sites (B39: never
		-- convert a fresh `NEWCLOSURE` into `DUPCLOSURE`), AND when `name ~= p.debugname` emit a scoped
		-- `local <name>; do local function <origName>(...) ... end; <name> = <origName> end` when safe so
		-- recompilation preserves BOTH `DUPCLOSURE` sharing (`rawequal`) AND `debug.info(fn, "n")` (B45)!
		-- Opus N3: when `otherWeb` splits a genuinely REF-captured closure web into a single-def local,
		-- emit `local <name>` + `function <name>(...)` / `<name> = function(...)` so recompilation preserves
		-- `CAPTURE REF` and `NEWCLOSURE` closure identity (`OV12_N3_loop_identity*`, `OV12_N3_clo_split*`).
		if splitRef then
			self:line(out, fctx, "local " .. name)
			fctx:noteRef(name)
			local head = self:namedDef(p, name) and ("function " .. name) or (name .. " = function")
			self:line(out, fctx, self:closure(v, fctx, head))
		elseif self:namedDef(p, name) then
			self:line(out, fctx, self:closure(v, fctx, "local function " .. name))
		elseif selfValRef and p.debugname ~= nil then
			local origName = p.debugname
			local canScopeOrig = isIdent(origName) and origName ~= "_" and not AVOID[origName]
				and origName ~= name
				and not webOtherCaptured(fctx.p, r, s.pc)
				and not self:protoUsesGlobal(p, origName)
			if canScopeOrig then
				for _, c in v.caps do
					if c.kind == "reg" then
						if c.r ~= r then
							local cv = fctx:lookup(c.r)
							if cv and string.match(cv.name, "^[^.]+") == origName then
								canScopeOrig = false; break
							end
						end
					elseif string.match(fctx.upNames[c.i] or "", "^[^.]+") == origName then
						canScopeOrig = false; break
					end
				end
				if canScopeOrig and fctx:closureIndex()
					and FuncCtx.hasName(self.nameIds, fctx:closureIndex(), origName) then
					-- Avoid shadowing an outer de-inlined closure binding if referenced.
					canScopeOrig = false
				end
			end
			if canScopeOrig then
				self:line(out, fctx, "local " .. name)
				self:line(out, fctx, "do")
				fctx.indent += 1
				fctx:pushScope()
				local innerDecl = fctx:declare(r, origName)
				innerDecl.inlineProto = v.proto
				innerDecl.selfRef = selfRef
				if v.dup then
					self:line(out, fctx, self:closure(v, fctx, "local function " .. origName))
				else
					-- B39 + B45 (O0 & NEWCLOSURE): `local <orig>; function <orig>(...)` preserves
					-- BOTH fresh `NEWCLOSURE` allocation (`rawequal == false`) AND `debug.info("n")`!
					self:line(out, fctx, "local " .. origName)
					self:line(out, fctx, self:closure(v, fctx, "function " .. origName))
				end
				self:line(out, fctx, name .. " = " .. origName)
				fctx:popScope()
				fctx.indent -= 1
				self:line(out, fctx, "end")
			elseif v.dup then
				self:line(out, fctx, self:closure(v, fctx, "local function " .. name))
			else
				self:line(out, fctx, "local " .. name)
				self:line(out, fctx, self:closure(v, fctx, name .. " = function"))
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
	if splitRef then
		self:line(out, fctx, "local " .. name)
		fctx:noteRef(name)
		self:line(out, fctx, name .. " = " .. str)
		return
	end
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
	local fxs, srcVars = {}, {}
	for n in targets do
		fxs[n] = self:fixfInit(values[n], fctx)
		local v = values[n]
		if v and (v.t == "reg" or v.t == "upval") then
			srcVars[n] = if v.t == "reg" then fctx:lookup(v.r) else (fctx.fixfUp and fctx.fixfUp[v.i])
		end
	end
	for n, tg in targets do
		names[n] = self:newLocalName(fctx, tg.r, s.pc, #targets == 1 and values[1] or nil, multi and multi[n])
		vars[n] = fctx:declare(tg.r, names[n])
		local srcVar = srcVars[n]
		local srcProto = srcVar and (srcVar.inlineProto or srcVar.aliasProto)
		if srcProto then
			vars[n].aliasProto = srcProto
			vars[n].selfRef = srcVar.selfRef
		end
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
		local splitRef = false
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
			-- v17.1 D1 (review B2): a loop-confined empty sized table gets its own local (Printer.loopTableSplit)
			if not other and var.scope == fctx.scopes[#fctx.scopes] and fctx.p.webOf and s.pc and #values == 1
				and not liveLocvar(fctx.p, r, s.pc)
				and Printer.loopTableSplit(fctx.p, fctx, var.web, fctx.p.webOf(s.pc, r), r,
					fctx.blockNode and fctx.blockNode.range, Printer.shapeTableOf(v)) then
				other = true
			end
			if other then
				if not nested and fctx.p.refCaptured and fctx.p.refCaptured[r] and not fctx.p.locvars
					and webRefCaptured(fctx.p, r, s.pc) then
					splitRef = true
				end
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
		if var and var.aliasProto then
			var.aliasProto = nil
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
			self:declareClosure(s, fctx, out, r, v, splitRef)
			return
		end
		-- v16k read2 BT: only printed identifier fields fund an exact natural module allocation (R19).
		if v.t == "table" and v.ntB and v.ntB > 0 and (v.ntAux or 0) == 0 and #v.items > 0
			and not fctx.dispatch and v.predExtra ~= nil and (v.predLocalArr or 0) == 0 and Printer.shapeArrayExact(v)
			and not v.predUnmodeled and not Printer.hasIife(v.items) then
			-- v15 (Neon S2): never with an inlined call among the items (its statements declare locals before them)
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
		if v.t == "reg" or v.t == "upval" then
			local srcVar = if v.t == "reg" then fctx:lookup(v.r) else (fctx.fixfUp and fctx.fixfUp[v.i])
			local srcProto = srcVar and (srcVar.inlineProto or srcVar.aliasProto)
			if srcProto then
				declared.aliasProto = srcProto
				declared.selfRef = srcVar.selfRef
			end
		end
		if v.t == "table" and #v.items == 0 and v.ntB == 0 and v.ntAux == 0
			and not fctx.p.locvars and fctx.p.refCaptured[r] then
			declared.reusableTable = true
		end
		noteWeb(fctx, r, s.pc, v)
		-- Opus N3: when `otherWeb` splits a genuinely REF-captured local web into a new declaration,
		-- emit `local <name>` + `<name> = <str>` so the recompiler treats `<name>` as mutated and
		-- preserves `CAPTURE REF` (preventing O2 constant-folding/inlining and frame mismatches).
		if splitRef then
			self:line(out, fctx, "local " .. name)
			fctx:noteRef(name)
			self:line(out, fctx, name .. " = " .. str)
			return
		end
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
				if var.aliasProto then
					var.aliasProto = nil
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
				local uvar = fctx.fixfUp and fctx.fixfUp[tg.i]
				if uvar then
					if uvar.inlineProto then
						self:refuseInlineSites(self.chunk.inlineUsers[uvar.inlineProto])
						self:refuseInlineSites(self.chunk.inlineLiterals[uvar.inlineProto])
						uvar.inlineProto = nil
					end
					uvar.aliasProto = nil
					self:fixfAssign(uvar, values[n], fctx) -- v16k fix-f: the outer local
				end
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
			-- v16k read1 (C4, #62): the right-hand side is a whole expression (see the register case above). v20 (review
			-- B1): valueStr above already rendered it; a binding dry run renders it once (its text is discarded)
			if not self.dryRec then
				self:line(out, fctx, guardLine(ts[1] .. " " .. v.op .. "= " .. self:expr(v.r, fctx, 0)))
			end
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
		if self.noInlineSites then
			local noInlineSites = self.noInlineSites
			local out, pos, n = {}, 1, #body
			while true do
				local i = string.find(body, "\18", pos, true)
				if not i then
					if pos == 1 then
						break
					end
					table.insert(out, string.sub(body, pos, n))
					body = table.concat(out)
					break
				end
				local first, last, id, fn = string.find(body, "^\18(%d+)\19([^\20]+)\20", i)
				if first then
					if i > pos then
						table.insert(out, string.sub(body, pos, i - 1))
					end
					local var = noInlineSites[tonumber(id)]
					table.insert(out, var and not var.fixfWritten and ("(nil or " .. fn .. ")") or fn)
					pos = last + 1
				else
					table.insert(out, string.sub(body, pos, i))
					pos = i + 1
				end
			end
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

