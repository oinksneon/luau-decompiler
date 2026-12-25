--== R272_r5_2106482_metatable_padded_literal_prediction
-- #272: the input's NEWTABLE is (B 4, aux 4): TableShape credits the loop `t[i] = i` (aux 4) and the five named
-- stores. The printer credited the same five names to its literal (no hash padding) but could not credit the loop
-- index, so it printed `{nil, nil, nil, nil}`. That nonempty literal gets no prediction at all: the recompiled table
-- was (B 0, aux 4), grew its hash part by rehashing, and iterated it in a different order (id,kind,c,on).
-- Fixed by Printer.exactEmptyPrediction: credit an empty literal's prediction only when it reproduces both sizes.
-- fuzz_r5 seed 2106482 (2106722 has the same shape), reduced; failed normal / roblox O1g0-O1g2.
local count = 0
local function tick(v)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local MTN = {__newindex = function(s, k, v)
    rawset(s, k, v)
end}
local function set(t, k, v)
end
local function make(flag, ...)
    local t = setmetatable({}, MTN)
    if flag then t.b = "w" end
    t.c = "w"
    t.on = "w"
    for i = 1, 4 do t[i] = i end
    t.kind, t.id = 19, count
    return t
end
show("t2", make(false))

--== R272_r5_2106514_inlined_store_overprediction
-- #272: at O2 `set(t, 1, 67)` is inlined into `t[1] = 67`. The input's NEWTABLE was sized before inlining
-- (B 3, aux 0), but the printed `setmetatable({}, MTN)` followed by `t[1] = 67` predicted aux 1; the extra
-- array slot skipped the rehash that the input took and changed the hash order (e,kind,h,b).
-- fuzz_r5 seed 2106514, reduced; failed normal / roblox O2g0-O2g2.
local count = 0
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local MTN = {__newindex = function(s, k, v)
    rawset(s, k, v)
end}
local function set(t, k, v)
    t[k] = v
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = setmetatable({}, MTN)
        t.h, t.kind = count, {}
        set(t, 1, 67)
        t.b, t.e = count, {}
        t[#t + 1] = nil
        show("t", t)
    end, ...)
end
run(false)

--== R272_r5_2107049_seed_with_int_key_lost_array_pad
-- #272: `inner` has an integer key ([4] = false), so no trailing positional nils were printed (R016), but the
-- split-prefix seed `["d"] = false` was. The recompiled table then had aux 1 instead of 3; SETLIST resized it,
-- which rehashed the seed and moved `d` after `c`/`z`. Positional nils are safe when no integer key lies in the
-- padded range np+1..aux (Printer.arrayPadHitsKey); [4] is outside 2..3.
-- fuzz_r5 seed 2107049, reduced; failed normal / roblox, all nine configurations.
local count = 0
local function tick(v)
    count += 1
end
local function key(k)
end
local function tail(...)
    return ...
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {{select("#", ...), draw = tostring(9), [1] = tick(5), {4}, [1] = tick(8), [3] = flag and 3 or nil, false, [2] = nil, b = tick(4), name = select("#", ...), tail(9, nil)}, inner = {d = flag and 2 or nil, [true] = nil, [4] = false, count, z = if flag then 3 else {id = 3}, c = false, function() return 1 end, tail(nil, 8)}}
        show("inner", t.inner)
    end, ...)
end
run(true, 1, nil, 3)

--== R272_plain_local_padded_literal_prediction
-- #272 control: the same shape as 2106482 with a plain `local t = {}` (failed O1 before the fix on v16j too).
local count = 0
local function tick(v)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local MTN = {__newindex = function(s, k, v)
    rawset(s, k, v)
end}
local function set(t, k, v)
end
local function make(flag, ...)
    local t = {}
    if flag then t.b = "w" end
    t.c = "w"
    t.on = "w"
    for i = 1, 4 do t[i] = i end
    t.kind, t.id = 19, count
    return t
end
show("t2", make(false))

--== R272_short_loop_array_pad_cap
-- #272 review: `for i = 1, 16` predicts 16 array slots in one store instruction, more than the function's code
-- size. An empty literal whose array padding exceeds the size cap (RB001) drops its hash padding too: `{_ = nil}`
-- alone turned the prediction off and `#t` printed 0 instead of 2 (O1, on an earlier head of this fix).
local function make(flag)
	local t = {}
	for i = 1, 16 do
		if flag then t[i] = i end
	end
	t.a = 1
	return t
end
local t = make(false)
t[2] = true
print(#t)

--== R272_bracketed_string_not_predicted
-- #272 review: TableShape counts identifier fields only; `t["!"]` is not credited. Comparing against a count that
-- included it rejected the exact `{}` and padded with `_ = nil`, which collided with a,e,i,m and changed their order.
local function show(flag)
	local t = setmetatable({}, {})
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	if flag then t["!"] = 5 end
	for k in pairs(t) do print(k) end
end
show(false)

--== R272_dynamic_key_in_pad_range
-- #272 review: a dynamic key ([count] = "keep", count == 3) may land in the padded array slots, so no trailing
-- positional nil is printed and the keyed value survives (failed O0 on an earlier head of this fix).
local count = 3
local function tail(...) return ... end
local function run(flag, ...)
	local t = {{select("#", ...), 2}, inner = {d = flag and 2 or nil, [true] = nil, [4] = false, [count] = "keep", count, z = if flag then 3 else {id = 3}, c = false, function() return 1 end, tail()}}
	local inner = t.inner
	print(#inner, rawlen(inner), inner[1], type(inner[2]), inner[3], inner[4], inner.d, inner.c, type(inner.z))
end
run(true, 1, nil, 3)
run(false)

--== R272_bt_target_only_keeps_exact_prediction
-- #272 review: seed 2106482 plus a constructor that makes the chunk follow target sizing (btTargetOnly). The
-- target-selected credit must not bring back `{nil, nil, nil, nil}` without hash padding (B 0, aux 4).
local count = 0
local function show(tag, t)
	local keys = {}
	for k, v in pairs(t) do
		keys[#keys + 1] = tostring(k) .. "=" .. tostring(v)
	end
	print(tag, #t, rawlen(t), table.concat(keys, ","), count)
end
local MTN = {__newindex = function(s, k, v)
	rawset(s, k, v)
end}
local function make(flag, ...)
	local t = setmetatable({}, MTN)
	if flag then t.b = "w" end
	t.c = "w"
	t.on = "w"
	for i = 1, 4 do t[i] = i end
	t.kind, t.id = 19, count
	return t
end
show("t2", make(false))
local q = {[1] = true, k = 3}
print(q.k)

--== R272_loop_store_overprediction
-- #272 review: the input sized `t` before an O2-inlined fill loop; the printed stores must not be credited to an
-- empty `{}` unless they reproduce the input's sizes (failed O2g0 on main).
local function fill(t)
	for i = 1, 4 do t[i] = i end
end
local function make(flag)
	local t = setmetatable({}, {})
	t.a = 1
	t.e = 2
	t.i = 3
	fill(t)
	t.m = 4
	if flag then t.q = 1 end
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
make(false)

--== R272_explicit_step_loop_overprediction
-- #272 review: `for i = 1, 4, 1` is not predicted by TableShape, but the printer drops the unit step and prints
-- `for i = 1, 4 do`, which predicts 4 array slots. The loop credit is modeled, so the printed literal reserves
-- the hash part instead of crediting an empty `{}` (failed O1 on main and v16j).
local function make2(flag)
	local t = {}
	t.a = 1
	t.e = 2
	t.i = 3
	for i = 1, 4, 1 do t[i] = i end
	t.m = 4
	if flag then t.q = 1 end
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
make2(false)

--== R272_symmetric_pad_cap_names
-- #272 review: a table sized by a nested function's 16-slot loop and fields, with keys stored before `fill` would
-- run (`a, A` direct; `~, |` through the caller). Control: the printed layout keeps main's order.
local function make(flag)
	local t = {}
	t.a = 1
	t.A = 2
	t["~"] = 3
	t["|"] = 4
	local function fill()
		for i = 1, 16 do t[i] = i end
		t.b = 1 t.c = 2 t.d = 3 t.e = 5 t.f = 6 t.g = 7 t.h = 8 t.j = 9
		t.k = 10 t.l = 11 t.m = 12 t.n = 13 t.o = 14 t.p = 15 t.q = 16 t.r = 17
	end
	if flag then fill() end
	return t, fill
end
local t = make(false)
local keys = {}
for k in pairs(t) do keys[#keys + 1] = tostring(k) end
print(#t, table.concat(keys, ","))

--== R272_step_two_loop_never_predicts
-- #272 review: `for i = 1, n, 2` can never be predicted (step 2), so the loop must not make the empty `{}` look
-- unmodeled: padding it with `_ = nil` collided with a,e,i,m and changed their order.
local function show(n)
	local t = {}
	for i = 1, n, 2 do t[i] = i end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(0)
show(5)

--== R272_unit_step_loop_over_input_array
-- #272 review: the input's `for i = 1, 4, 1` loop is never predicted (B 3, aux 0). Printed as `for i = 1, 4 do`
-- its `t[i]` would predict aux 4, and `_ = nil` hash padding would collide with a,e,i,m; the store is printed as
-- `t[(i)]` instead. The body is large enough that O2 does not unroll it (failed O1/O2 on main and v16j).
local seen = 0
local function note(a, b, c, d) seen += a + b + c + d end
local function show(n)
	local t = {}
	for i = 1, 4, 1 do
		if n > 0 then t[i] = i end
		note(i, n, i * 2, n * 3)
		note(n, i, n + 1, i + 2)
		note(i * n, i - n, i + n, n - i)
	end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","), seen)
end
show(0)
show(1)

--== R272_shared_loop_nonempty_table
-- #272 review: `a = {false}` is not an empty literal, so Luau never predicts it; it must not decide how the loop
-- shared with the empty `t` is printed (failed O1 on main and on an earlier head of this fix).
local function show(flag)
	local a = {false}
	local t = {}
	for i = 1, 4 do
		if flag then
			a[i] = i
			t[i] = i
		end
	end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, #a, table.concat(keys, ","))
end
show(false)
show(true)

--== R272_shared_loop_two_empty_tables
-- #272 review: two empty tables share one loop with conflicting needs: `t` is (B 3, aux 0) because its store is
-- parenthesized, `u` is (B 1, aux 4). Printing `t[(i)]` suppresses only that store's prediction and keeps `u`'s
-- (failed O1/O2 on main and on an earlier head of this fix). Forced mode prints both as registers, which Luau
-- never predicts; its `_ = nil` reservation collides with a,e,i,m at O2 on main too (not covered here).
--@ modes: normal roblox
local function show(flag)
	local t = {}
	local u = {}
	for i = 1, 4 do
		if flag then
			t[(i)] = i
			u[i] = i
		end
	end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	u.x = 1
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
	print(#u)
end
show(false)
show(true)

--== R272_variable_step_loop_never_predicts
-- #272 review: `for i = 1, 4, d` always prints its step, so Luau never predicts it; it must not count as an
-- unresolved loop that keeps the exact `{}` credit off. `show(-1)` runs no iteration, so no store hides the layout.
local function show(d)
	local t = {}
	for i = 1, 4, d do t[i] = i end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(-1)
show(5)

--== R272_int_key_inside_pad_range_control
-- #272 negative control: `a` (aux 2) and `b` (aux 3) are split prefixes inside an outer constructor with a preceding
-- call element; their keyed integer values lie inside the positional range, so no trailing positional nil may
-- overwrite them (R016), and the zero-result tails leave them in place to be observed.
local function none() end
local function dump(tag, t)
	local keys = {}
	for k, v in pairs(t) do
		keys[#keys + 1] = tostring(k) .. "=" .. (if type(v) == "table" then "table" else tostring(v))
	end
	print(tag, #t, rawlen(t), table.concat(keys, ","))
end
local function make(flag, k)
	local outer = {tostring(k), {d = flag and 2 or nil, [2] = "two", 1, z = if flag then 3 else {id = 3}, none()},
		{[2] = "two", [3] = flag and 3 or nil, x = if flag then 4 else {id = 4}, 7, 8, none()}}
	local a, b = outer[2], outer[3]
	a.c = 1
	b[k] = 4
	b.q = 5
	dump("a", a)
	dump("b", b)
end
make(true, 1)
make(false, "y")

--== R272_shared_loop_already_satisfied
-- #272 review: `t` is (B 3, aux 0) (its input store is parenthesized) and `u` (aux 4) is filled by direct stores too;
-- `t[(i)]` keeps `t` exact without touching `u`.
--@ modes: normal roblox
local function show(flag)
	local t = {}
	local u = {}
	for i = 1, 4 do
		if flag then
			t[(i)] = i
			u[i] = i
		end
	end
	u[1] = 1 u[2] = 2 u[3] = 3 u[4] = 4
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
	print(#u)
end
show(false)

--== R272_shared_loop_padded_other_table
-- #272 review: `t` is (B 3, aux 0); `u` (aux 4) shares the loop and is also filled later by a nested function.
--@ modes: normal roblox
local function show(flag)
	local t = {}
	local u = {}
	for i = 1, 4 do
		if flag then
			t[(i)] = i
			u[i] = i
		end
	end
	local function fill() for j = 1, 5 do u[j] = j end end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
	fill()
	print(#u)
end
show(false)

--== R272_short_loop_before_full_loop
-- #272 review: `t` (aux 4) has `for i = 1, 2, 1` before `for j = 1, 4`; printed without its step, the first loop
-- would take TableShape's single loop credit (2 slots). It is parenthesized, so the second loop predicts aux 4
-- (failed O1 on main and on an earlier head of this fix).
local function show(flag)
	local t = {}
	for i = 1, 2, 1 do if flag then t[i] = i end end
	for j = 1, 4 do if flag then t[j] = j end end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)
show(true)

--== R272_variable_limit_loop_never_predicts
-- #272 review: `for i = 1, d do` prints `d`, which TableShape never predicts, so the exact `{}` keeps its credit
-- (failed O1/O2 on an earlier head of this fix).
local function show(d)
	local t = {}
	for i = 1, d do t[i] = i end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(0)
show(3)

--== R272_split_array_pad_with_seed
-- #272 x #254: `[3] = flag and 9 or nil` lies inside the padded array range, so trailing positional nils are refused;
-- #254's split array padding still reserves the array part, and the seed reservation stays (failed forced O2 on an
-- earlier head of this fix). Based on BT_R5_2101161 (0008-r5-table-residuals.luau) with [5] changed to [3].
local count = 0
local log = {}
local cfg = {n = 1}
local function tick(v)
    count += 1
end
local function key(k)
end
local function tail(...)
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local flag = true
local t = {{[1] = "s3", [2] = K(a), if flag then 5 else {id = 5}, d = cfg.n, if flag then nil else 8, [3] = flag and 9 or nil, "s3", tick(nil), h = #log, [false] = "s6", pos = count}, inner = {pos = tostring(5), [true] = tick(1), [2] = "s4", hp = tick(7), [2] = select("#", ...), if flag then nil else 5, function() return 1 end, name = count, flag and 2 or nil, tail(nil, 8)}}
show("first", t[1])

--== R272_seed_int_key_in_pad_range_kept
-- #272 control: seed 2107049 with `[3] = false` inside the padded range. No trailing nil may overwrite it, and the
-- `["d"] = false` reservation is kept as on main (failed on an earlier head of this fix that dropped it).
local count = 0
local function tick(v)
    count += 1
end
local function key(k)
end
local function tail(...)
    return ...
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        local ty = type(v)
        keys[#keys + 1] = tostring(k) .. "=" .. (if ty == "table" or ty == "function" then ty else tostring(v))
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {{select("#", ...), draw = tostring(9), [1] = tick(5), {4}, [1] = tick(8), [3] = flag and 3 or nil, false, [2] = nil, b = tick(4), name = select("#", ...), tail(9, nil)}, inner = {d = flag and 2 or nil, [true] = nil, [3] = false, count, z = if flag then 3 else {id = 3}, c = false, function() return 1 end, tail(nil, 8)}}
        show("inner", t.inner)
    end, ...)
end
run(true, 1, nil, 3)

--== R272_reused_register_fresh_table
-- #272 review: `t` lives in a `do` block; the later `u = setmetatable({}, {})` reuses its register as a new local,
-- not a reassignment of `t`, so `t`'s exact credit is kept (failed on an earlier head of this fix).
local function show(n)
	do
		local t = {}
		if n > 0 then t[1] = 1 end
		t.a = 1
		t.e = 2
		t.i = 3
		t.m = 4
		local keys = {}
		for k in pairs(t) do keys[#keys + 1] = tostring(k) end
		print(#t, table.concat(keys, ","))
	end
	local u = setmetatable({}, {})
	u.z = n
	u.y = n
	print(u.z)
end
show(0)

--== R272_reused_register_loop_table
-- #272 review: as above, with `t` sized by a loop store (failed O1 on main).
local function show(n)
	do
		local t = {}
		for i = 1, 4 do if n > 0 then t[i] = i end end
		t.a = 1
		t.e = 2
		t.i = 3
		t.m = 4
		local keys = {}
		for k in pairs(t) do keys[#keys + 1] = tostring(k) end
		print(#t, table.concat(keys, ","))
	end
	local u = {}
	u.x = n
	print(u.x)
end
show(0)

--== R272_short_loop_then_constant_store
-- #272 review: `for i = 1, 2, 1` and `for j = 1, 3` before `t[4] = 4` (aux 4). Only the second loop and the
-- constant reach aux; the first loop is parenthesized (failed O1 on main).
local function show(flag)
	local t = {}
	for i = 1, 2, 1 do if flag then t[i] = i end end
	for j = 1, 3 do if flag then t[j] = j end end
	t[4] = 4
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)
show(true)

--== R272_parenthesized_store_then_loop
-- #272 review: a guarded input `t[(1)]` before `for j = 1, 4` (aux 4): printed as `t[1]`, it would take the count to
-- 1 and block the loop's prediction; it is parenthesized again and the loop predicts aux 4 (failed O1 on main).
local function show(flag)
	local t = {}
	if flag then t[(1)] = 0 end
	for j = 1, 4 do if flag then t[j] = j end end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)
show(true)

--== R272_reused_register_table_create
-- #272 review: `t` (in a `do` block) and a later `u = table.create(1)` share a register; `u`'s store is not one of
-- `t`'s (failed O1/O2 on an earlier head of this fix).
local function show(n)
	do
		local t = setmetatable({}, {})
		if n > 0 then t[1] = 1 end
		t.a = 1
		t.e = 2
		t.i = 3
		t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
	end
	local u = table.create(1)
	u.z = n
	print(u.z)
end
show(0)

--== R272_reused_register_alias
-- #272 review: as above with `local u = g` (another table): its store belongs to another value.
local g = {}
local function show(n)
	do
		local t = setmetatable({}, {})
		if n > 0 then t[1] = 1 end
		t.a = 1
		t.e = 2
		t.i = 3
		t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
	end
	local u = g
	u.z = n
	print(u.z)
end
show(0)

--== R272_reassigned_local_same_size
-- #272 review: `t = other; t.m = 4` on one branch only: the store after the reassignment goes to another value, and
-- the identifier `m` is stored to `t` on the other branch anyway (failed O1/O2 on an earlier head of this fix).
local function show(flag, other)
	local t = setmetatable({}, {})
	t.a = 1
	t.e = 2
	t.i = 3
	if flag then
		t = other
		t.m = 4
	else
		t.m = 4
	end
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false, {})

--== R272_compound_store_not_predicted
-- #272 review: `t.q += 1` is a compound assignment, which TableShape never counts (failed O1/O2 on an earlier head
-- of this fix).
--@ modes: normal roblox
local function show(flag)
	local t = {}
	if flag then t.q += 1 end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)

--== R272_compound_index_store_not_predicted
-- #272 review: `t[i] += 1` in a loop keeps its compound form and predicts nothing.
--@ modes: normal roblox
local function show(flag)
	local t = {}
	for i = 1, 4 do if flag then t[i] += 1 end end
	t.a = 1
	t.e = 2
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)

--== R272_bracketed_key_over_prediction
-- #272 review: the input's `t["q"]` is bracketed (B 3 for a,d,i,f); printed as `t.q` it would over-predict B 4.
-- The excess key is bracketed again, so `{}` stays exact (failed O1/O2 on an earlier head of this fix).
--@ modes: normal roblox
local function show(flag)
	local t = {}
	if flag then t["q"] = 1 end
	t.a = 1
	t.d = 1
	t.i = 1
	t.f = 1
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)

--== R272_reassigned_local_keeps_counting
-- #272 review: TableShape follows the printed local across `t = other`, so `t.i`/`t.m` after the reassignment still
-- count for the `setmetatable({}, {})` initializer (B 3 for a,e,i,m); the bracketed `t["!"]` does not (failed O1/O2
-- on an earlier head of this fix).
local function show(flag, other)
	local t = setmetatable({}, {})
	if flag then t["!"] = 5 end
	t.a = 1
	t.e = 2
	if flag then t = other end
	t.i = 3
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false, {})

--== R272_reassigned_local_keeps_bracket
-- #272 review: the scan of `t` continues across `if flag then t = {} end` and brackets the excess `t.m`; the second
-- `{}`'s own scan must not undo that (failed O1/O2 on main and on an earlier head of this fix).
--@ modes: normal roblox
local function show(flag)
	local t = {}
	if flag then t["q"] = 5 end
	t.a = 1
	t.e = 2
	t.i = 3
	if flag then
		t = {}
		print(t)
	end
	t.m = 4
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(#t, table.concat(keys, ","))
end
show(false)

--== R272_reassigned_local_value_reads_old
-- #272 review: `t = other[t.a]` reads the old value, so the printer keeps one local `t`; TableShape then counts the
-- stores after the reassignment for the empty initializer too.
local function show(flag, other)
	local t = setmetatable({}, {})
	if flag then t["!"] = 1 end
	t.a = 1
	t.i = 2
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(table.concat(keys, ","))
	t = other[t.a]
	t.m = 4
	t.q = 5
	print(t.m)
end
show(false, {{}})

--== R272_reassigned_local_live_debug_local
-- #272 review: `t = other` while `t`'s debug local is live (g2) keeps one printed local; its later stores count.
local function show(flag, other)
	local t = setmetatable({}, {})
	if flag then t["!"] = 1 end
	t.a = 1
	t.i = 2
	local keys = {}
	for k in pairs(t) do keys[#keys + 1] = tostring(k) end
	print(table.concat(keys, ","))
	t = other
	t.m = 4
	t.q = 5
	print(t.m)
end
show(false, {})

--== R272_nested_local_not_reassignment
-- #272 review: a later `local u` inside an `if` reuses `t`'s register; the printer declares it as a nested local
-- (D2b), so `u.m` is not one of `t`'s stores and `t` keeps its exact layout (failed O1/O2 on an earlier head).
local function show(flag, other)
	do
		local t = setmetatable({}, {})
		if false then t.z = 0 end
		t.c = 1
		t.a = 2
		local keys = {}
		for k in pairs(t) do keys[#keys + 1] = tostring(k) end
		print(table.concat(keys, ","))
	end
	if flag then
		local u = other[1]
		u.m = 4
		print(u.m)
	end
end
show(false, {{}})

--== R272_nested_local_own_table
-- #272 review control: two `setmetatable({}, {})` tables sharing a register, the second inside an `if` with
-- a,e,i,m stores; each keeps its own layout.
local function show(flag)
	local t = setmetatable({}, {})
	t.z = 1
	print(t.z)
	if flag then
		local u = setmetatable({}, {})
		if flag == 2 then u["!"] = 0 end
		u.a = 1
		u.e = 2
		u.i = 3
		u.m = 4
		local keys = {}
		for k in pairs(u) do keys[#keys + 1] = tostring(k) end
		print(table.concat(keys, ","))
	end
end
show(true)

--== R272_nested_local_after_reads
-- #272 review control: as above, with the outer table read before the `if`.
local function show(flag)
	local t = setmetatable({}, {})
	t.c = 1
	t.a = 2
	print(t.c)
	if flag then
		local u = setmetatable({}, {})
		if flag ~= 1 then u["!"] = 0 end
		u.a = 1
		u.e = 2
		u.i = 3
		u.m = 4
		local keys = {}
		for k in pairs(u) do keys[#keys + 1] = tostring(k) end
		print(table.concat(keys, ","))
	end
end
show(true)

--== R272_nested_local_then_outer_stores
-- #272 review: the nested `local u` (D2b) shadows the outer local only inside its `if`; the later `v` stores go to
-- the outer printed local again and count for its empty initializer (failed O2 on main and on an earlier head).
local function pick(b, a, c)
	if b then print(1); return a else print(2); return c end
end
local function show(flag1, flag2, other)
	do
		local t = setmetatable({}, {})
		t.c = 1; t.a = 2
		local keys = {}
		for k in pairs(t) do keys[#keys + 1] = tostring(k) end
		print(table.concat(keys, ","))
	end
	if flag1 then local u = other[1]; print(u) end
	local v = pick(flag2, other[2], other[3])
	v.m = 4; v.n = 5; v.o = 6; print(v.m)
end
show(false, false, {{}, {}, {}})
