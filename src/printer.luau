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

