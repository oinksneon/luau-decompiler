-- fuzz_r5 tables_ctor2 residuals for #254 after the split SETLIST growth replay (#9): positional-only split prefixes
-- without a seed key, and keyed array slots stored before the positional items of a split prefix.

--== R254_r5_2107969_positional_prefix_hash_pad
-- #254: `inner` is NEWTABLE (B 3, aux 4). Its split prefix `{missing}` is positional-only and its first later store
-- has a dynamic key (`key(2)`), so there is no seed key; the printer padded only the array part (`{missing, nil, nil,
-- nil}`, B 0). The later `inner.kind = 9` then rehashed the array part away and the SETLIST growth replay kept that
-- layout, so pairs listed b before kind. Fixed by reserving the input's hash size with nil fields (as v16j did) for a
-- positional-only prefix without a seed key.
-- fuzz_r5 seed 2107969; failed normal / forced / roblox, all nine configurations.
local count = 0
local log = {}
local cfg = {n = 1}
local a = tonumber("3")
local function tick(v)
    count += 1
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
    end
    print(tag, #t, rawlen(t), n, tostring((next(t))), table.concat(keys, ","), count)
end
local function K(v)
    return v
end
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {{flag and 9 or nil, #log, hp = if flag then nil else 5, [1] = flag and 7 or nil, c = cfg.n, a, tick(nil), [false] = select("#", ...)}, inner = {missing, [key(2)] = if flag then 4 else {id = 4}, [4] = if flag then nil else 6, kind = flag and 9 or nil, {1}, b = cfg.n, K(a), table.unpack({1, nil, 3}, 1, 3)}}
        show("inner", t.inner)
    end, ...)
end
run(true, 1, nil, 3)
run(false)

--== R254_r5_2109105_keyed_slot_before_positionals
-- #254: `t[1]` is NEWTABLE (B 5, aux 5). Its split prefix stores `[4] = K(a)` before the positional items, so it
-- got no trailing nils (they would overwrite slot 4), was printed with aux 3, and `[4] = K(a)` hit Luau's boundary
-- rehash inside the constructor, shrinking the hash part from 16 nodes to 4. The SETLIST growth replay does not rehash,
-- so the later `off = nil` overflow left name before draw/on. Fixed by Printer.keyedPositionals: the positional items
-- become `[i] = v` at their own positions (same slots, same order) and leadingArrayPad reserves aux 5 up front.
-- fuzz_r5 seed 2109105; failed normal / forced / roblox, all nine configurations.
local count = 0
local log = {}
local cfg = {n = 1}
local function tick(v)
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
local function run(flag, ...)
    local ok = pcall(function(...)
        local t = {{name = cfg.n, [1] = missing, [2] = select("#", ...), [3] = function() return 1 end, [4] = K(a), tostring(7), #log, function() return 1 end, draw = count, on = if flag then 8 else {id = 8}, false, [9] = if flag then nil else 7, off = nil, select("#", ...), [8] = nil}, inner = {[key('f')] = if flag then nil else 1, [4] = function() return 1 end, select("#", ...), {6}, [3] = cfg.n}}
        show("first", t[1])
    end, ...)
end
run(true, 1, nil, 3)
run(false)

--== R254_positional_prefix_dynamic_first_store
-- #254 reduction of 2107969: positional-only prefix, dynamic first later store, then a named store and a split tail.
local count = 0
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
local function run(flag)
    local t = {{flag and 1 or nil, inner = 0}, inner = {9, [key(2)] = if flag then 4 else {id = 4}, kind = flag and 9 or nil, {1}, b = count, count, count + 1}}
    show("inner", t.inner)
end
run(true)
run(false)

--== R254_control_int_key_inside_positionals
-- Control for #254: integer keys within 1..np before the positional items keep splitArrayPad's trailing nils
-- (Printer.keyedPositionals stands down); the positional values overwrite those slots exactly as in the input.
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
local function run(flag)
    local t = {{name = count, [2] = "x", [1] = "y", "a", "b", "c", draw = count, on = if flag then 8 else {id = 8}, false, off = nil, count}}
    show("first", t[1])
end
run(true)
run(false)

--== R254_positional_prefix_branch_first_store
-- #254: a positional-only prefix whose first later store is a branch (`kind = if ...`): seedConstructors stops at the
-- branch, so there is no seed key and the prefix gets `[1] = nil` hash padding (positionalPad). Failed on e06b24f and
-- v16j, normal / roblox, all nine configurations.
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
local function run(flag)
    local t = {{flag and 1 or nil, inner = 0}, inner = {9, kind = if flag then 4 else {id = 4}, z = flag and 9 or nil, {1}, b = count, count, count + 1}}
    show("inner", t.inner)
end
run(true)
run(false)

--== R254_control_positional_prefix_seeded
-- Control for #254: a split prefix `{9, 8, kind = count}` (the split is at the branch-valued `z`) has the seed key
-- `kind`, so it keeps the seed reservation (`["kind"] = false`), not positionalPad's `[1] = nil` fields.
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
local function run(flag)
    local t = {{1}, inner = {9, 8, kind = count, z = if flag then 9 else {id = 9}, {1}, b = count, count}}
    show("inner", t.inner)
end
run(true)
run(false)

--== R254_control_positional_prefix_multret
-- Control for #254: a positional prefix ending in a multret call; nil fields after it would truncate the call to one
-- value, so no hash padding is added.
local count = 0
local function key(k)
    count += 1
    return k
end
local function three()
    return 1, 2, 3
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
local function run(flag)
    local t = {9, three()}
    t[key("k")] = flag
    t.kind = if flag then 4 else {id = 4}
    t.b = count
    show("t", t)
end
run(true)
run(false)

--== R254_r3b_707462_reassigned_empty_loop_table
-- #254: the decompiler gives the loop body one register-backed local for two source locals (`local v13 = CT`, then
-- `v13 = {}`). The input's NEWTABLE is (B 0, aux 5): the source's `local t = {}` is sized by its loop stores. Luau's
-- TableShape predicts only a single-name `local x = {}` declaration, never an assignment, yet
-- Printer.exactEmptyPrediction credited the loop's 5 slots and printed `v13 = {}` (aux 0). Without the array part the
-- holey table's border changed (`#t`, `table.unpack`, ipairs). Fixed by crediting prediction only to a declaration.
-- fuzz_r3b seed 707462 (708960 is the same shape at O2), reduced; failed normal / roblox at O1/O2 g0/g1.
local CT = {0, 0, 0}
local function K(k)
    return k
end
local function h12(x, y)
    return x + y
end
local s = "abcd"
local f = function(p)
    for i = 0, math.min(#s, 4), 0.5 do
        CT[K(2)] %= 3
        print(CT[1], CT[2], CT[3])
        local t = {}
        for j = 1, 5 do
            if j % 2 ~= 0 then
                t[j] = j * h12(p, 0.5)
            end
        end
        print(#t, select("#", table.unpack(t)))
        for k, v in ipairs(t) do
            print("ip", k, v)
        end
    end
end
print(pcall(f, 3))

--== R254_reassigned_setmetatable_loop_table
-- #254 variant: the reused local is reassigned `v = setmetatable({}, mt)`, which gets no TableShape prediction either.
local mt = {}
local CT = {0, 0, 0}
local function K(k)
    return k
end
local function h12(x, y)
    return x + y
end
local s = "abcd"
local f = function(p)
    for i = 0, math.min(#s, 4), 0.5 do
        CT[K(2)] %= 3
        print(CT[1], CT[2], CT[3])
        local t = setmetatable({}, mt)
        for j = 1, 5 do
            if j % 2 ~= 0 then
                t[j] = j * h12(p, 0.5)
            end
        end
        print(#t, select("#", table.unpack(t)))
        for k, v in ipairs(t) do
            print("ip", k, v)
        end
    end
end
print(pcall(f, 3))

--== R254_control_local_empty_loop_table
-- Control for #254: a single-name local declaration keeps TableShape's loop prediction (`local v = {}`).
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        keys[#keys + 1] = tostring(k) .. "=" .. tostring(v)
    end
    print(tag, #t, rawlen(t), table.concat(keys, ","))
end
local function run(n)
    local v = {}
    for j = 1, 5 do
        if j % 2 ~= 0 then
            v[j] = j * n
        end
    end
    show("b", v)
end
run(2)

--== R254_control_multi_local_empty_tables
-- Control for #254: `local a, b = {}, {}` is not a single-name declaration, so neither table is predicted.
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        keys[#keys + 1] = tostring(k) .. "=" .. tostring(v)
    end
    print(tag, #t, rawlen(t), table.concat(keys, ","))
end
local function run(n)
    local a, b = {}, {}
    for j = 1, 5 do
        if j % 2 ~= 0 then
            a[j] = j * n
            b.x, b.y, b.z = j, n, j
        end
    end
    show("a", a)
    show("b", b)
end
run(2)

--== R254_dynamic_key_rehash
-- #254 review: an earlier dynamic key whose value is aux + 1 rehashes the literal, after which `[i] = v` stores and the
-- input's SETLIST grow the array differently. Printer.keyedPositionals accepts only integer keys in 1..aux and at most
-- 2^(B-1) distinct constant keys before the last positional item. Failed normal / roblox O0-O1 on the first PR head.
local count = 0
local function key(k)
    return k
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        keys[#keys + 1] = tostring(k) .. "=" .. tostring(v)
    end
    local n = 0
    for _ in ipairs(t) do
        n += 1
    end
    print(tag, #t, rawlen(t), n, table.concat(keys, ","))
end
local function run(flag)
    local t = {{name = 1, [1] = nil, [key(5)] = 5, 1, 2, 3, name = 2, name = if flag then 8 else {id = 8}, nil, name = if flag then nil else 7}}
    show("t", t[1])
end
run(true)
run(false)

--== R254_dynamic_key_trailing_nil
-- #254 review: a dynamic key ([key(4)] = "KEEP") with no constant integer key skipped Printer.arrayPadHitsKey, so a
-- trailing positional nil overwrote slot 4 (`t[4] == nil`, `#t == 3`). Failed normal / roblox O0-O1 on e06b24f.
local function key(k)
    return k
end
local function none()
end
local function run(flag)
    local t = {{name = 1, [key(4)] = "KEEP", "a", "b", "c", draw = if flag then 8 else {id = 8}, none()}}
    print(t[1][4], #t[1], rawlen(t[1]))
end
run(true)
run(false)

--== R254_keyed_positionals_hash_padding
-- #254 review: `[5] = K(5)` before four positional items (B 3, aux 5). After the items become `[i] = v`, the hash
-- padding must be recomputed for the larger keyed count; the stale `[5] = false` padding made leadingArrayPad refuse
-- and the literal kept aux 4. Failed normal / roblox, all nine configurations, on e06b24f and the first PR head.
local count = 0
local function K(v)
    return v
end
local function show(tag, t)
    local keys = {}
    for k, v in pairs(t) do
        keys[#keys + 1] = tostring(k) .. "=" .. (if type(v) == "table" then "table" else tostring(v))
    end
    print(tag, #t, rawlen(t), table.concat(keys, ","))
end
local function run(flag)
    local t = {{[5] = K(5), "p", "q", "r", "s", x = if flag then 3 else {id = 3}, false, f = count, g = count, h = count}}
    show("t", t[1])
end
run(true)
run(false)

--== R254_dynamic_key_after_positionals
-- #254 review: a dynamic key ([key(4)]) after the positional items suppresses trailing nils (arrayPadHitsKey), so the
-- literal kept aux 3 and [4] hit the boundary rehash. splitArrayPad's nils are written right after "c", before the
-- dynamic key, so they are safe; they now apply when the only non-string key is dynamic.
local count = 0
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
local function run(flag)
    local t = {{name = count, "a", "b", "c", [key(4)] = flag, draw = count, on = if flag then 8 else {id = 8}, false, off = nil, count}}
    show("first", t[1])
end
run(true)
run(false)
