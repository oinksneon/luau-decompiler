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
			and k ~= "kseq" then -- v16k fix_close (DA): orientation marks, not values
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
			and k ~= "srcOrder" and k ~= "kseq" then -- v16k fix_close (DA): both directions (review R8)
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
	local function simplifyCore(e, condCtx)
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
			local l = simp(e.l, condCtx)
			local ct = constTruth(l)
			if ct ~= nil then
				if e.op == "and" then
					if ct then
						return simp(e.r, condCtx)
					end
					return l
				end
				if ct then
					return l
				end
				return simp(e.r, condCtx)
			end
			return Bin(e.op, l, simp(e.r, condCtx))
		end
		if e.t ~= "ife" then
			return e
		end
		local c = simp(e.c, true)
		local ct = constTruth(c)
		if ct ~= nil then
			return simp(ct and e.a or e.b, condCtx)
		end
		local a = simp(e.a, condCtx)
		local b = simp(e.b, condCtx)
		-- v16k fix_k (BI): the swapped condition keeps the position of a consumed `not` / `~=` value (an __eq comparison
		-- runs code itself)
		if c.t == "un" and c.op == "not" then
			c, a, b = carrySeq(c, c.e), b, a
		elseif c.t == "bin" and c.op == "~=" then
			c, a, b = carrySeq(c, Bin("==", c.l, c.r)), b, a
		end
		if a.t == "ife" and eqExpr(a.b, b) then
			return simp(IfE(Bin("and", c, a.c), a.a, b), condCtx)
		end
		if b.t == "ife" and eqExpr(b.a, a) then
			return simp(IfE(Bin("or", c, b.c), a, b.b), condCtx)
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
		return IfE(c, a, b)
	end
	simp = function(e, condCtx)
		return carrySeq(e, simplifyCore(e, condCtx)) -- v16k fix_k (BI)
	end

	-- #232: simplifyCore normalizes a surviving if-expression to `==` (Luau compiles `if x ~= nil then A else B` with
	-- the `== nil` edge taken), so a nil guard prints with its arms reversed. Only the outermost value-context result
	-- is restored to `x ~= nil` when the nil outcome is a constant and the other a non-constant, non-chained value.
	-- Nested if-expressions keep `==`, so the and / or / elseif folds above always compare the normalized arms.
	-- The operands keep their order and the condition keeps its evaluation position (carrySeq)
	local function preferNilGuard(r)
		local c, a, b = r.c, r.a, r.b
		if c.t ~= "bin" or c.op ~= "==" or a.t ~= "k" or b.t == "k" or b.t == "ife" or eqExpr(a, b) then
			return r
		end
		local l, rr = c.l, c.r
		local lNil, rNil = l.t == "k" and l.kind == "nil", rr.t == "k" and rr.kind == "nil"
		if not ((lNil and rr.t ~= "k") or (rNil and l.t ~= "k")) then
			return r
		end
		return carrySeq(r, IfE(carrySeq(c, Bin("~=", l, rr)), b, a))
	end
	simplify = function(e, condCtx)
		local r = simp(e, condCtx)
		if not condCtx and r.t == "ife" then
			return preferNilGuard(r)
		end
		return r
	end
end

