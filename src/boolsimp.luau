----------------------------------------------------------------------------------------------------
-- Boolean / conditional expression simplification (exact semantics)
-- condCtx = the result is only used for its truthiness
----------------------------------------------------------------------------------------------------
local COMPARE = { ["=="] = true, ["~="] = true, ["<"] = true, ["<="] = true, [">"] = true, [">="] = true }

local function isBoolExpr(e)
	if e.t == "k" then
		return e.kind == "boolean"
	elseif e.t == "un" then
		return e.op == "not"
	elseif e.t == "bin" then
		if COMPARE[e.op] then
			return true
		end
		if e.op == "and" or e.op == "or" then
			return isBoolExpr(e.l) and isBoolExpr(e.r)
		end
	end
	return false
end

local function isTrueK(e)
	return e.t == "k" and e.kind == "boolean" and e.v == true
end
local function isFalseK(e)
	return e.t == "k" and e.kind == "boolean" and e.v == false
end

local function eqExpr(a, b)
	if a == b then
		return true
	end
	if type(a) ~= "table" or type(b) ~= "table" or a.t ~= b.t then
		return false
	end
	for k, v in a do
		if k ~= "seq" and k ~= "outer" and k ~= "seqSide" and k ~= "orderParent" and k ~= "copied" and k ~= "srcOrder"
			and k ~= "kseq" and k ~= "raw" and k ~= "callPc" then -- v16k fix_close (DA): orientation/call marks, not values
			local w = b[k]
			if type(v) == "table" then
				if not eqExpr(v, w) then
					return false
				end
			elseif v ~= w then
				return false
			end
		end
	end
	for k in b do
		if a[k] == nil and k ~= "seq" and k ~= "outer" and k ~= "seqSide" and k ~= "orderParent" and k ~= "copied"
			and k ~= "srcOrder" and k ~= "kseq" and k ~= "raw" and k ~= "callPc" then -- v16k fix_close (DA): both directions (review R8)
			return false
		end
	end
	return true
end

-- v16k fix_k (BI): negate, its helpers, constTruth, foldCompare and the simplify rules are used only here: one block
-- keeps them out of the chunk's locals (Luau allows 200; the composed build is at the limit). simplify is declared above
do
	-- v16k fix_k (BI): `negate` is the wrapper defined after negateCore (it keeps evaluation positions)
	local negate
	local function negateCore(e, condCtx)
		if e.t == "k" and e.kind == "boolean" then
			return K(not e.v, "boolean")
		elseif e.t == "un" and e.op == "not" then
			if condCtx or isBoolExpr(e.e) then
				return e.e
			end
		elseif e.t == "bin" then
			if e.op == "==" then
				return Bin("~=", e.l, e.r)
			elseif e.op == "~=" then
				return Bin("==", e.l, e.r)
			elseif condCtx and (e.op == "and" or e.op == "or") then
				local nl, nr = negate(e.l, true), negate(e.r, true)
				local function cost(x)
					return (x.t == "un" and x.op == "not") and 1 or 0
				end
				if cost(nl) + cost(nr) < 2 then
					return Bin(e.op == "and" and "or" or "and", nl, nr)
				end
			end
		end
		return Un("not", e)
	end

	-- v16k fix_k (BI): r replaces e (it stands for e's value and evaluates e's code). Lifter:get stamped an evaluation
	-- position (seq / seqSide / outer) on e when it consumed e as a pending value; findOrderViolation only orders
	-- nodes that carry one, so a rebuilt node without it would let e's code (a call absorbed by a value region, an
	-- __eq comparison) move after a later call (BI). Returns r with e's position (on a copy: r may be one of e's own
	-- operands). r is returned as it is when nothing is lost: e has no position, r is e or still contains e as an
	-- operand, r is a constant (no code runs), or r carries a position of its own (it is a consumed value whose code
	-- ran there; the rules only drop pure wrappers around it: `not`, and / or, if-expression, constants)
	local function carrySeq(e, r)
		if not e.seq or r == e or r.seq ~= nil or r.t == "k" then
			return r
		end
		if r.e == e or r.l == e or r.r == e or r.c == e or r.a == e or r.b == e then
			return r
		end
		local c = table.clone(r)
		c.seq, c.seqSide, c.outer = e.seq, e.seqSide, e.outer
		return c
	end
	negate = function(e, condCtx)
		return carrySeq(e, negateCore(e, condCtx))
	end

	-- constant truthiness: true / false, nil if unknown
	local function constTruth(e)
		if e.t == "k" then
			if e.kind == "nil" then
				return false
			elseif e.kind == "boolean" then
				return e.v
			end
			return true
		end
		return nil
	end

	local function foldCompare(e)
		if e.t ~= "bin" or not COMPARE[e.op] or e.l.t ~= "k" or e.r.t ~= "k" then
			return nil
		end
		local a, b = e.l, e.r
		if e.op == "==" or e.op == "~=" then
			if a.kind == "vector" or b.kind == "vector" then
				return nil
			end
			local eq = a.kind == b.kind and a.v == b.v
			if e.op == "==" then
				return eq
			end
			return not eq
		end
		if a.kind == "number" and b.kind == "number" then
			if e.op == "<" then
				return a.v < b.v
			elseif e.op == "<=" then
				return a.v <= b.v
			elseif e.op == ">" then
				return a.v > b.v
			end
			return a.v >= b.v
		end
		return nil
	end

	local simp
	-- v16k fix_k (BI): the rules; `simplify` (the wrapper below) keeps evaluation positions (carrySeq)
	local function simplifyCore(e, condCtx, guards)
		local folded = foldCompare(e)
		if folded ~= nil then
			return K(folded, "boolean")
		end
		if e.t == "un" and e.op == "not" then
			local inner = simp(e.e, true)
			local ct = constTruth(inner)
			if ct ~= nil then
				return K(not ct, "boolean")
			end
			return negate(inner, condCtx)
		end
		if e.t == "bin" and (e.op == "and" or e.op == "or") then
			-- the left operand may itself become the result, so it keeps value semantics unless condCtx
			local l = simp(e.l, condCtx, guards)
			local ct = constTruth(l)
			if ct ~= nil then
				if e.op == "and" then
					if ct then
						return simp(e.r, condCtx, guards)
					end
					return l
				end
				if ct then
					return l
				end
				return simp(e.r, condCtx, guards)
			end
			return Bin(e.op, l, simp(e.r, condCtx, guards))
		end
		if e.t ~= "ife" then
			return e
		end
		local c = simp(e.c, true)
		local ct = constTruth(c)
		if ct ~= nil then
			return simp(ct and e.a or e.b, condCtx, guards)
		end
		local a = simp(e.a, condCtx, guards)
		local b = simp(e.b, condCtx, guards)
		-- v16k fix_k (BI): the swapped condition keeps the position of a consumed `not` / `~=` value (an __eq comparison
		-- runs code itself)
		if c.t == "un" and c.op == "not" then
			c, a, b = carrySeq(c, c.e), b, a
		elseif c.t == "bin" and c.op == "~=" then
			c, a, b = carrySeq(c, Bin("==", c.l, c.r)), b, a
		end
		if a.t == "ife" and eqExpr(a.b, b) then
			return simp(IfE(Bin("and", c, a.c), a.a, b), condCtx, guards)
		end
		if b.t == "ife" and eqExpr(b.a, a) then
			return simp(IfE(Bin("or", c, b.c), a, b.b), condCtx, guards)
		end
		if isTrueK(a) and isFalseK(b) then
			if condCtx or isBoolExpr(c) then
				return c
			end
			return Un("not", negate(c, false))
		end
		if isFalseK(a) and isTrueK(b) then
			return negate(c, condCtx)
		end
		if isFalseK(a) then
			return Bin("and", negate(c, condCtx), b)
		end
		if isTrueK(b) then
			return Bin("or", negate(c, condCtx), a)
		end
		if isFalseK(b) and (condCtx or isBoolExpr(c)) then
			return Bin("and", c, a)
		end
		if isTrueK(a) and (condCtx or isBoolExpr(c)) then
			return Bin("or", c, b)
		end
		-- if c then (x or y) else y  ==>  c and x or y
		if a.t == "bin" and a.op == "or" and eqExpr(a.r, b) then
			return Bin("or", Bin("and", c, a.l), b)
		end
		-- #232: keep all arms normalized for parent folds. Record only surviving
		-- comparisons that need ~=, including normalized nodes revisited by a fold.
		local r = IfE(c, a, b)
		if guards and a.t ~= "ife" and b.t ~= "ife" and e.c.t == "bin" and c.op == "=="
			and c.l == e.c.l and c.r == e.c.r then
			local l, rr = c.l, c.r
			local isNil = (l.t == "k" and l.kind == "nil" and rr.t ~= "k")
				or (rr.t == "k" and rr.kind == "nil" and l.t ~= "k")
			-- At O0 nil itself is a register until resolve.
			local sourceNe = e.c.op == (e.raw and "==" or "~=")
			if guards[e] or (sourceNe and (isNil or (e.raw and l.t == "regref" and rr.t == "regref"))) then
				guards[r] = true
			end
		end
		return r
	end
	simp = function(e, condCtx, guards)
		local r = simplifyCore(e, condCtx, guards)
		local result = carrySeq(e, r)
		if guards and result ~= r and guards[r] then
			guards[result] = true
		end
		return result
	end

	local function restoreGuards(e, guards)
		if e.t == "ife" then
			local a, b = restoreGuards(e.a, guards), restoreGuards(e.b, guards)
			if guards[e] then
				local c = e.c
				return carrySeq(e, IfE(carrySeq(c, Bin("~=", c.l, c.r)), b, a))
			elseif a ~= e.a or b ~= e.b then
				return carrySeq(e, IfE(e.c, a, b))
			end
		elseif e.t == "bin" and (e.op == "and" or e.op == "or") then
			local l, r = restoreGuards(e.l, guards), restoreGuards(e.r, guards)
			if l ~= e.l or r ~= e.r then
				return carrySeq(e, Bin(e.op, l, r))
			end
		end
		return e
	end

	simplify = function(e, condCtx)
		local guards = if condCtx then nil else {}
		local r = simp(e, condCtx, guards)
		return if guards and next(guards) then restoreGuards(r, guards) else r
	end
end

