-- Remaining fuzz_r5 table constructor cases for #8: split SETLIST array growth and leading array padding.

--== BT_R5_SPLIT_TAIL_AFTER_STRING_KEYS
-- Hand-written for #8 (r5 residuals), a rejoin control: string-keyed items, an integer key that overwrites a
-- positional slot and a branch-valued positional tail with nil holes. In every config and mode the split SETLIST
-- stores rejoin into one literal (they never reach the setlistgrow replay); this guards that rejoin.
local count = 0
local function tick(v)
    count += 1
    return v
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
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function make(flag)
    local t = {a = tick(1), b = if flag then 2 else {id = 2}, c = tick(3), [1] = count, tick(nil), if flag then 1 else {id = 1}, nil, 4}
    return t
end
show("s1", make(false))
show("s2", make(true))

--== BT_R5_SPLIT_TAIL_HASH_REHASH
-- Hand-written for #8 (r5 residuals), a rejoin control: computed string and integer keys before a positional tail
-- cut by a branch-valued item, followed by string stores. In every config and mode the tail rejoins into one literal
-- (it never reaches the setlistgrow replay); this guards that rejoin.
local count = 0
local function tick(v)
    count += 1
    return v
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
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function key(k)
    return k
end
local function make(flag)
    local t = {[key("p")] = tick(0), [key("q")] = 1, [key(9)] = 2, tick(nil), if flag then 2 else {id = 2}, nil, tick(4)}
    t.x = 1
    t.y = count
    t.z = flag
    return t
end
show("h1", make(false))
show("h2", make(true))

--== BT_R5_1660
-- fuzz_r5 seed 1660 (#8); main triage 50682972774, reduction 50682875544.
-- Same-level triage 50701835922: normal/roblox/forced O2g1 O2g2.
-- Still fails on main 6955605 (run 51576997104): normal/roblox/forced O2g1 O2g2 (pairs order).
-- Passes after #8 r5 residuals: leading nils reserve the key-only prefix's array part (Printer:leadingArrayPad).
local count = 0
local cfg = {n = 1}
local function tick(v)
    count += 1
    return v
end
local function key(k)
    count += 1
    return k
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
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
    return 7
end
local flag = true
local t = {[1] = if flag then nil else 8, [2] = count, [3] = K(a), [key('d')] = missing, cfg.n, [5] = 2, [1] = if flag then 7 else {id = 7}, tostring(4), [3] = tostring(8), kind = function() return 1 end, [9] = flag and 6 or nil, f = tick(7)}
show("t", t)

--== CG_R5_2389
-- fuzz_r5 seed 2389 (#14); main triage 50682972774, reduction 50682887407.
-- Same-level triage 50701835922: forced O1g0 O1g1 O1g2 O2g0 O2g1 O2g2.
-- Still fails on main 6955605 (run 51576997104): forced O1g0 O1g1 O1g2 O2g0 O2g1 O2g2.
-- Moved from #14 (port stack triage 51672505165: a BT case). Passes after #8 r5 residuals: the forced
-- replay of the final split SETLIST grows the array part like SETLIST (Lifter:setlistMayResize).
local count = 0
local function tick(v)
    count += 1
    return v
end
local function key(k)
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
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
    return 7
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {c = 0, [1] = flag and 4 or nil, [2] = function() return 1 end, [3] = tick(nil), [4] = tick(5), [5] = K(a), draw = tick(4), [true] = tick(6), if flag then 4 else {id = 4}}
        show("t", t)
    end, ...)
end
run(true, 1, nil, 3)
run(false)

--== BT_R5_126436
-- fuzz_r5 seed 126436 (#8); main triage 50682972774, reduction 50676726260.
-- Same-level triage 50701835922: normal/roblox/forced O2g1 O2g2.
-- Restored fuzz_r5 show, including the guarded pairs loop and ipairs count.
-- Still fails on main 6955605 (run 51576997104): normal/roblox/forced O2g1 O2g2 (#t changes from 5 to 1).
-- Passes after #8 r5 residuals: the multret SETLIST replay grows the array part like SETLIST (rtRef "setlist").
local cfg = {n = 1}
local function tick(v)
end
local function key(k)
    return k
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
    print(tag, #t, n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
end
local function make(flag, ...)
    local t = {if flag then 5 else {id = 5}, [4] = 5, flag and 1 or nil, [key('b')] = function() return 1 end, [key(5)] = cfg.n, function() return 1 end, tail(9, nil)}
    return t
end
show("t2", make(false))

--== BT_R5_2102841
-- fuzz_r5 seed 2102841 (#254); fresh-seed hunt reduction 51698770684. Full seed: forced O2g1 O2g2, #t and rawlen 3
-- instead of 5 on main 1079230 (inherited from k55; it entered the k-line between k34 and k35, the #28 composition).
-- This reduction fails forced O2g0-g2 on 1079230 (triage 51705184002) and passes with the #8 r5 split-SETLIST replay
-- fixes (7a2823c; triage 51705199635).
local count = 0
local function tick(v)
    count += 1
    return v
end
local function key(k)
    count += 1
    return k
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
local t = {{off = function() return 1 end, if flag then 8 else {id = 8}, {2}, {8}, draw = count, if flag then nil else 7, [4] = if flag then nil else 8, tick(2)}, inner = {name = 0, [1] = missing, [2] = count, [3] = count, [4] = a, [5] = K(a), [key(5)] = tick(nil), {4}, [key(6)] = tick(nil), function() return 1 end, {7}, 4, [false] = count}}
show("first", t[1])

--== BT_R5_2103121
-- fuzz_r5 seed 2103121 (#254); fresh-seed hunt reduction 51698785468. Forced O2g0 O2g1 O2g2: the inner table's
-- pairs order differs on main 1079230 (first fails at 64efe1f, #134; 40eda14 passes; triage 51705184002). Passes with
-- the #8 r5 split-SETLIST replay fixes (7a2823c; triage 51705199635).
local count = 0
local log = {}
local cfg = {n = 1}
local function tick(v)
    count += 1
end
local function key(k)
    count += 1
    return k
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
    return 7
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {{[1] = nil, [2] = K(a), [3] = count, [4] = 8, [5] = K(a), #log, [5] = false, c = select("#", ...), a, draw = if flag then nil else 7, [key('h')] = false, f = #log, cfg.n}, inner = {[1] = tick(nil), [2] = if flag then nil else 1, [3] = K(a), [false] = if flag then nil else 8, kind = cfg.n, cfg.n, count, hp = K(a), {1}, b = "s6", count, tail(9, nil)}}
        show("inner", t.inner)
    end, ...)
end
run(true, 1, nil, 3)

--== BT_R5_2101161
-- fuzz_r5 seed 2101161; fresh-seed hunt on #249 a57af13, reduction 51706036246. Forced O2g0-g2: #t and rawlen 5 instead
-- of 1 on a57af13 (main 2a7d552 and v16j pass). The input's first table is NEWTABLE B=4 aux=4, so its [5] = 9 store
-- lands at sizearray + 1 and rehashes the table into a small hash part that later keys rehash again. The printed split
-- prefix had no array padding (integer keys, R016): aux 2, so [5] went into the 8-slot hash without a rehash, and the
-- growth replay then kept a 5-slot array. The prefix now reserves the input's array part with nils right after its
-- positional items (Printer:splitArrayPad), so the same stores rehash the same way.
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
local t = {{[1] = "s3", [2] = K(a), if flag then 5 else {id = 5}, d = cfg.n, if flag then nil else 8, [5] = flag and 9 or nil, "s3", tick(nil), h = #log, [false] = "s6", pos = count}, inner = {pos = tostring(5), [true] = tick(1), [2] = "s4", hp = tick(7), [2] = select("#", ...), if flag then nil else 5, function() return 1 end, name = count, flag and 2 or nil, tail(nil, 8)}}
show("first", t[1])
