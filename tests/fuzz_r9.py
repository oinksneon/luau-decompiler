"""Control-flow transform tests. Use --dump SEED or BUILD START COUNT [normal forced roblox]."""
import random

from fuzz_r3a2 import run
from fuzz_r8 import PRELUDE, block


def state_dispatch(r):
    start, left, right, join, done = r.sample(range(1, 250), 5)
    first, second = r.sample([left, right], 2)
    return [
        "local function run(x)",
        f"    local state, steps, total = {start}, 0, x",
        "    local function move(nextState, delta)",
        "        total += delta",
        "        state = nextState",
        "    end",
        "    while true do",
        "        steps += 1",
        f"        if steps > {r.randint(10, 16)} then break end",
        "        show(state, steps, total)",
        f"        if state == {start} then",
        f"            move(if total % 2 == 0 then {first} else {second}, steps)",
        f"        elseif state == {left} then",
        f"            move({join}, {r.randint(1, 7)})",
        "            continue",
        f"        elseif state == {right} then",
        '            if x < 0 then return "early", steps, total end',
        f"            move({r.choice([left, join])}, -{r.randint(1, 4)})",
        f"        elseif state == {join} then",
        "            if x == 0 then break end",
        f"            move(if steps < {r.randint(4, 8)} then {start} else {done}, x)",
        "        else",
        "            break",
        "        end",
        '        log("next", state)',
        "    end",
        "    return state, steps, total",
        "end",
        "for x = -2, 2 do show(x, run(x)) end",
    ]


def const_table(r):
    a, b = r.sample(range(2, 30), 2)
    key = r.choice(["amount", "value", "weight"])
    return [
        "local K = {",
        f'    {a}, {b}, "{key}", {r.choice(["true", "false"])},',
        '    function(x, y) return log("+", x + y) end,',
        '    function(x, y) return log("*", x * y) end,',
        f'    {key} = {r.randint(1, 12)}, prefix = "{key[:2]}", enabled = true,',
        "}",
        "for i = 1, 2 do",
        f'    local name = K["prefix"] .. "{key[2:]}"',
        "    local idx = 4 + i",
        "    local row = {K[3], [K[3]] = K[idx](K[i], K[name]), flag = K[4]}",
        '    if K["enabled"] and row.flag == (i == 1) then',
        "        show(row[1], row[name], K[5](row[name], K[2]))",
        "    else",
        "        show(name, row.flag, K[11 - idx](K[3 - i], row[K[3]]))",
        "    end",
        "end",
    ]


def char_strings(r):
    word = r.choice(["shift", "scale", "rotate", "step", "apply"])
    offset, mask = r.randint(1, 40), r.randint(1, 255)
    added = ", ".join(str(ord(c) + offset) for c in word)
    masked = ", ".join(str(ord(c) ^ mask) for c in word)
    return [
        f"local bytes, coded = {{{added}}}, {{{masked}}}",
        "local parts = {}",
        "for i, b in ipairs(bytes) do",
        f"    bytes[i] = b - {offset}",
        f"    parts[i] = string.char(bit32.bxor(coded[i], {mask}))",
        "end",
        "local key = string.char(table.unpack(bytes))",
        "local method = table.concat(parts)",
        "local obj = {",
        f"    value = {r.randint(1, 50)},",
        "    [key] = function(self, n) self.value += n return self.value end,",
        "}",
        "show(key, method, key == method, string.byte(method, 1, #method))",
        f'if key == "{word}" then',
        f"    show(obj[method](obj, string.byte(key, {r.randint(1, len(word))})))",
        f"    show(obj:{word}(#parts))",
        "end",
        "show(obj.value)",
    ]


def arith_expr(r):
    a, b, mask = r.randint(2, 17), r.randint(3, 8), r.randint(1, 255)
    return [
        f'local x = tonumber("{r.randint(10, 200)}")',
        f"local limit = ({a} * x + {b}) - ({a} * x)",
        f"local key = bit32.bxor(x, {mask})",
        f"local base = bit32.band(bit32.bxor(key, {mask}), 255)",
        "local values, sum = {}, 0",
        "for i = 1, (limit * 2 + 1) // 2 do",
        "    local idx = (base + i) % limit + 1",
        f"    local v = ((base * {a} + i * 2) * 0.5 - x * {a} / 2) * limit",
        "    values[idx] = v",
        "    if v // limit <= (limit + 1) // 2 then",
        '        sum += log("low", v + idx)',
        "    else",
        '        sum -= log("high", v - idx)',
        "    end",
        "end",
        "show(limit, base, sum, table.unpack(values))",
    ]


def opaque_pred(r):
    loop, dead, live, choice, stop = r.sample([
        "x * x + 1 > 0", "(x * (x + 1)) % 2 == 0", "bit32.band(x, x) == x",
        "not (nan <= x)", "nan ~= nan",
    ], 5)
    return [
        f'local x = tonumber("{r.randint(1, 60)}")',
        "local nan = math.huge - math.huge",
        "local i, total = 0, 0",
        f"while i < {r.randint(2, 5)} and ({loop}) do",
        "    i += 1",
        f"    if not ({dead}) then",
        '        show("unexpected", {x, i})',
        f"    elseif {live} then",
        '        total += log("live", x + i)',
        "    else",
        '        total = log("other", -1)',
        "    end",
        "    x += 1",
        "end",
        "repeat",
        "    i += 1",
        f'    total += if {choice} then log("add", i) else log("skip", -i)',
        f"until i >= 8 or ({stop})",
        f'show(i, total, not ({live}) and log("dead", x) or log("end", total))',
    ]


def limit_pressure(r):
    # At most 172 named slots including the parameter. Keep even the widest
    # call below 225 registers, and put the captured reads in a separate frame.
    names = [f"x{i}" for i in range(r.randint(152, 168))]
    captured = r.sample(names, r.randint(40, 48))
    wide = r.sample(names, r.randint(32, 48))
    moved = r.sample(wide, r.randint(8, 16))
    lines = ["local function make(p)"]
    for i in range(0, len(names), 8):
        group = names[i:i + 8]
        values = ", ".join(f"p + {i + j}" for j in range(len(group)))
        lines.append(f"    local {', '.join(group)} = {values}")
    lines += [
        "    local function read(d)",
        f"        {captured[0]} += d",
        f"        return {' + '.join(captured)}",
        "    end",
        f"    {', '.join(moved)} = {', '.join(reversed(moved))}",
        f"    local row = {{{', '.join(wide)}}}",
        f"    show({', '.join(reversed(wide))})",
        "    local total = 0",
    ]
    for i in range(0, len(names), 16):
        lines.append(f"    total += {' + '.join(names[i:i + 16])}")
    return lines + [
        "    return read, total, table.concat(row, ',')",
        "end",
        f"local read, total, row = make({r.randint(1, 20)})",
        "show(total, row, read(1), read(2))",
    ]


def giant_jump(r):
    # As in regress.d/0027-ledger-long-loops, each global call uses three
    # words (GETGLOBAL, AUX, CALL). Keep the body flat and run it at most once.
    head, tail = r.choice([
        ("if n > 0 then", 'else log("empty", n) end'),
        ("while i < n and i < 1 do", "end"),
        ("repeat", "until i >= n or i >= 1"),
        ("for k = 1, n do", "end"),
        ("for _, v in ipairs(items) do", "end"),
        ("for _, v in pairs(items) do", "end"),
    ])
    count = r.randint(11000, 11300)
    padding = ["        " + "X()" * min(100, count - i) for i in range(0, count, 100)]
    return [
        "local hits = 0",
        f"function X() hits += {r.randint(1, 5)} end",
        "local function run(n, items)",
        "    local i = 0",
        f"    {head}",
        *(["        if n == 0 then break end"] if head == "repeat" else []),
        "        i += 1",
        *padding,
        f"    {tail}",
        "    return i, hits",
        "end",
        'show(run(tonumber("0"), {}))',
        'show(run(tonumber("1"), {1}))',
    ]


def deep_closures(r):
    depth = r.randint(8, 16)
    mid = r.randint(2, depth - 2)
    body = [
        "local function step(n)",
        "    x0 += 1",
        f"    x{mid} += x0",
        f"    x{depth - 1} += n",
        "    if n > 0 then return step(n - 1) end",
        f"    return x0, x{mid}, x{depth - 1}",
        "end",
        "local function sibling(d)",
        f"    x{mid} -= d",
        f"    return x0, x{mid}, x{depth - 1}",
        "end",
        "return step, sibling",
    ]
    for i in reversed(range(1, depth)):
        body = [
            "return function()",
            f"    local x{i} = x{i - 1} + {r.randint(1, 9)}",
            *block(body, 4),
            "end",
        ]
    return [
        "local saved = {}",
        "local function make()",
        "    for i = 1, 3 do",
        f"        local x0 = i * {r.randint(1, 7)}",
        "        local function chain()",
        *block(body, 12),
        "        end",
        "        saved[i] = chain",
        "        if i == 1 then continue end",
        f'        if i == 2 then {r.choice(["break", "return"])} end',
        "    end",
        "end",
        "make()",
        "for _, chain in ipairs(saved) do",
        "    local f = chain",
        f"    for i = 1, {depth - 1} do f = f() end",
        "    local step, sibling = f()",
        f"    show(step({r.randint(1, 4)}))",
        "    show(sibling(2))",
        "    show(step(0))",
        "end",
    ]


FAMILIES = (state_dispatch, const_table, char_strings, arith_expr, opaque_pred, limit_pressure, giant_jump, deep_closures)


def family_for(seed):
    return FAMILIES[seed % len(FAMILIES)]


def gen(seed):
    body = family_for(seed)(random.Random(seed))
    return "\n".join([*PRELUDE, *body, 'show(table.concat(LOG, ","))', ""])


if __name__ == "__main__":
    run(gen, "fuzz_r9", lambda seed: family_for(seed).__name__, 0)
