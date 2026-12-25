"""Retry-stage differential tests. Use --dump SEED or BUILD START COUNT [normal forced roblox]."""
import random

from fuzz_r3a2 import run
from fuzz_r8 import PRELUDE


def folded_else(r, large):
    # The inlined second operand can fall through a folded false into the else.
    # A returning loop leaves a dead jump marking the end of the then arm.
    count = r.randint(7, 12) if large else 1
    lines = [
        "local calls = 0",
        "local function mark(k, v)",
        "    calls += 1",
        "    show(k, calls)",
        "    return v",
        "end",
        "local function choose(a, b)",
        f'    if mark("a", a) and mark("b", b) or {r.choice(["false", "nil", "3 == 2"])} then',
        r.choice(['        for i = 1, 2 do return "yes" end', '        while true do return "yes" end']),
        "    else",
    ]
    for i in range(count):
        lines.append(f'        show("else", mark({i}, {r.choice(["a", "b", "not a", "not b"])}))')
    return lines + [
        "    end",
        "    return calls",
        "end",
        "report(pcall(choose, false, true))",
        "report(pcall(choose, true, false))",
        "report(pcall(choose, true, true))",
    ]


def copied_else(r):
    return folded_else(r, False)


def shared_else(r):
    return folded_else(r, True)


def early_exit(r):
    limit = r.randint(1, 5)
    if r.randrange(3) == 0:
        return [
            "local total = 0",
            "local function add(n)",
            "    for i = 1, n do",
            "        total += i",
            f"        if total > {limit} then return total end",
            "    end",
            "    return -total",
            "end",
            f"add({r.randint(4, 8)})",
            "show(total)",
            "local read = function() return total end",
            "show(read())",
        ]
    if r.choice([True, False]):
        return [
            "local function choose(x)",
            '    log("start", x)',
            f"    if x > {limit} then",
            f"        do return x + {r.randint(1, 9)} end",
            '        log("dead arm")',
            "    end",
            '    log("late", x)',
            "    do return x end",
            '    log("dead tail")',
            "    return false",
            "end",
            f"for x = 0, {limit + 2} do show(x, choose(x)) end",
        ]
    return [
        "local readers = {}",
        "local function count(items)",
        f"    local n = {limit}",
        "    readers[#readers + 1] = function() return n end",
        "    for _, v in items do",
        "        if v < 0 then return -n end",
        f"        n += {r.randint(1, 4)}",
        "    end",
        "    return n",
        "end",
        "show(count({1, -1, 2}), count({1, 2, 3}), count({}))",
        "for _, read in readers do show(read()) end",
    ]


def sibling_tail(r):
    order = r.sample([1, 2, 3, 5], 4)
    return [
        "local saved = {}",
        "local function test(k, n) show(k, n) return k == n end",
        "local function visit()",
        f"    local x = {r.randint(-9, 9)}",
        f"    for _, k in {{{', '.join(map(str, order))}, 4}} do",
        "        local stop = false",
        "        repeat",
        "            repeat",
        "                if test(k, 5) then stop = true break end",
        '                show("enter", k)',
        "                if test(k, 4) then",
        "                    while true do return x end",
        "                elseif test(k, 2) then",
        '                    show("left", k)',
        "                elseif test(k, 1) then",
        '                    show("skip", k)',
        "                    continue",
        "                elseif test(k, 3) then",
        '                    show("right", k)',
        "                else",
        "                    while true do return -1 end",
        "                end",
        f"                saved[#saved + 1] = function() x += {r.randint(1, 8)} return x end",
        "            until true",
        "            if stop then break end",
        '            show("after", k)',
        "        until true",
        '        show("join", k, stop, #saved)',
        "    end",
        "end",
        "show(visit())",
        "for _, f in saved do show(f()) end",
    ]


def one_shot(r):
    # Only the owner reaches the tail. The other paths return or skip to the join.
    if r.randrange(3) == 0:
        return [
            "local function choose(a, b, c, d)",
            '    if log("guard", a) then',
            "        repeat",
            '            if not log("first", b) or not log("second", c) and false then',
            '            elseif log("skip", c) or log("also", d) then',
            "                continue",
            "            else",
            '                return "early"',
            "            end",
            f'            if log("diamond", d) then show("inside", {r.randint(1, 50)}) end',
            '            show("tail")',
            "        until true",
            "    end",
            '    return "join"',
            "end",
            "for _, b in {false, true} do",
            "    for _, c in {false, true} do",
            "        for _, d in {false, true} do show(choose(true, b, c, d)) end",
            "    end",
            "end",
            "show(choose(false, true, true, true))",
        ]
    tail = f'x = log("tail", x + {r.randint(1, 12)})'
    if r.choice([True, False]):
        tail = f'if log("inside", c) then {tail} else x -= 1 end'
    return [
        "local function choose(a, b, c, x)",
        "    repeat",
        '        if log("owner", a) then',
        '            show("first", x)',
        '        elseif log("second", b) and log("third", c) or false then',
        '            return "early"',
        "        else",
        f'            {r.choice(["break", "continue"])}',
        "        end",
        f"        {tail}",
        "    until true",
        '    return log("join", x)',
        "end",
        "for _, a in {false, true} do",
        "    for _, b in {false, true} do",
        f"        for _, c in {{false, true}} do show(choose(a, b, c, {r.randint(1, 90)})) end",
        "    end",
        "end",
    ]


def staged_condition(r):
    condition = r.choice([
        '(test("a") and test("b") or false) or test("c")',
        '(test("a") and test("b") or nil) or test("c")',
        'test("a") and (test("b") or test("c")) or test("d")',
    ])
    return [
        'local schedule, pos, fuel = "", 0, 0',
        "local function test(k)",
        "    fuel -= 1",
        '    if fuel < 0 then error("fuel", 0) end',
        "    pos = pos % #schedule + 1",
        "    local v = string.byte(schedule, pos) == 49",
        "    show(k, v, pos)",
        "    return v",
        "end",
        "local function choose(s)",
        "    schedule, pos, fuel = s, 0, 4",
        f'    if {condition} then show("yes", pos) else show("no", pos) end',
        '    show("join", fuel)',
        "end",
        f'for _, s in {{"00", "01", "100", "101", "11", "{r.getrandbits(4):04b}"}} do choose(s) end',
    ]


def threaded_test(r):
    expr = r.choice([
        '(a or check("a", i)) and (i == 1 or check("b", i + 1))',
        '(check("a", i) or check("b", i + 1)) and check("c", i + 2)',
        'check("a", i) and check("b", i + 1) or check("c", i + 2)',
    ])
    return [
        "local calls = 0",
        "local function check(k, v)",
        "    calls += 1",
        "    show(k, v, calls)",
        "    if v == 1 then return 0 end",
        "    if v == 2 then return '' end",
        "    if v == 3 then return nil end",
        "    return v ~= 4",
        "end",
        "local function choose(a)",
        "    for i = 1, 4 do",
        f"        if {expr} then",
        *[f'            show("yes", i, calls + {r.randint(1, 12)})' for _ in range(8)],
        '        elseif check("next", i + 2) or not a then',
        *[f'            show("no", i, calls - {r.randint(1, 12)})' for _ in range(8)],
        "        end",
        "        if i == 1 then continue end",
        "        show(calls)",
        "    end",
        "end",
        "choose(true) choose(false)",
    ]


def ordered_reads(r):
    # Each parallel assignment must preserve the call in the preceding product.
    return [
        "local function step(i) return log(tostring(i), i % 5 + 1) end",
        "local function sum(a, b)",
        *[f"    a *= step({i}) a, b = step({i + 1}), a + b" for i in range(1, r.randint(135, 145))],
        "    return a, b",
        "end",
        "show(sum(1, 2))",
    ]


FAMILIES = (copied_else, shared_else, early_exit, sibling_tail, one_shot, staged_condition, threaded_test, ordered_reads)


def family_for(seed):
    return FAMILIES[seed % len(FAMILIES)]


def gen(seed):
    body = family_for(seed)(random.Random(seed))
    return "\n".join([*PRELUDE, *body, 'show(table.concat(LOG, ","))', ""])


if __name__ == "__main__":
    run(gen, "fuzz_r8b", lambda seed: family_for(seed).__name__, 0)
