"""#192 layout enumerator (probe, not for merge): inlined copies of a local function F whose op lands on F's header or
closing line.

Each program defines F inside use(x), which first calls a restorable keep(x) twice (so the BQ4.1 coverage check runs),
then runs F on x, a table whose metamethods log the identity of the frame that triggered them. The log stores the
function object (debug.info(2, "f") inside the metamethod) and maps it through ID only when printing, after use has registered ID[f]. So
the trace never depends on debug names (g0 decompiles invent names). An original run reports "f" (call kept) or
"use" (copy inlined); a sound decompile reproduces the source-config or the target-config trace.

  layout192.py list | show ID
  layout192.py run BASE HEAD [K/N]   decompile O2g1/O2g2 with both builds, recompile at all 9 configs; a program
                                     fails when some target's trace is neither the source-config nor the
                                     target-config original (cross_power's rule). Exit 1 on any HEAD-only failure.
"""
import itertools
import sys

import harness_r3 as H

PRELUDE = """local log = {}
local ID = {}
local function note(...)
	table.insert(log, debug.info(2, "f") or false)
	return 3
end
local mt = {}
mt.__index = note
mt.__add = note
mt.__mul = note
mt.__sub = note
mt.__unm = note
mt.__call = note
mt.__lt = note
local function keep(v)
	local w = v * 2
	return w
end
ID[keep] = "keep"
local M = {}
local U
local obj = { m = function(self, ...) return 1 end }
"""

EPILOGUE = """ID[use] = "use"
print(pcall(use, %s))
local names = {}
for i, f in log do
	names[i] = ID[f] or "other"
end
print(table.concat(names, ","))
return use
"""

# F with a non-glue op on its closing line (or header line for the 3L_header and UV_ cases).
BODIES = {
    "1L_index": "local function f(t, k) local v = t[k] end",
    "1L_add": "local function f(t, k) local v = t + k end",
    "1L_ret": "local function f(t, k) return t[k] end",
    "2L_index": "local function f(t, k) local v = t[\nk] end",
    "2L_add": "local function f(t, k) local v = t +\nk end",
    "2L_kidx": "local function f(t, k) local v = t.\nkk end",
    "2L_call": "local function f(t, k) local v = t(\nk) end",
    "2L_cmp": "local function f(t, k) local v = t <\nt end",
    "2L_unm": "local function f(t, k) local v = -\nt end",
    "2L_ret_index": "local function f(t, k) return t[\nk] end",
    "2L_ret_pair": "local function f(t, k) return t[\nk], k end",
    "2L_nilret": "local function f(t, k) local v = t[k]\nreturn nil end",
    "2L_glue_ret": "local function f(t, k) local v = t[\nk] return v end",
    "3L_index": "local function f(t, k)\n\tlocal a = t[k]\n\tlocal v = t[\nk] end",
    "3L_add": "local function f(t, k)\n\tlocal a = t * 2\n\tlocal v = t +\nk end",
    "3L_header": "local function f(t, k) local a = t *\n2\n\tlocal v = t[k]\nend",
    "3L_ret": "local function f(t, k)\n\tlocal a = t[k]\n\treturn t +\nk end",
    # F's operands are the caller's locals: the copy needs no GETUPVAL, so its op may take F's header line.
    "UV_add": "local function f() local r = x +\ny end",
    "UV_unm": "local function f() local r = -\nx end",
    "UV_index": "local function f() local r = x[\ny] end",
    # ec28727 data-flow rule: F's own code holds a store / CALL of the consumer's family (aliased-parameter cases).
    "DF_store_param": "local function f(t, k) t.kk = k\nlocal v = t[k] end",
    "DF_store_index": "local function f(t, k) t[k] = k\nlocal v = t[k] end",
    "DF_call_param": "local function f(t, k) if type(k) == \"function\" then k(t, 1) end\nlocal v = t[k] end",
    "DF_setglobal": "local function f(t, k) LAYOUT_G2 = k\nlocal v = t[k] end",
    "DF_setupval": "local function f(t, k) U = k\nlocal v = t[k] end",
    "DF_store_1L": "local function f(t, k) t.kk = k local v = t[k] end",
    "DF_call_1L": "local function f(t, k) if type(k) == \"function\" then k(t, 1) end local v = t[k] end",
    "DF_upval_1L": "local function f(t, k) U = k local v = t[k] end",
}

# Statements after F's closing `end` (on the closing line).
TAIL = {
    "call": 'f(x, "s")',
    "expr": "local e = f(x, 1) or 1",
    "constargs": "f(x, 2)",
    "store_field": "M.k = f",
    "store_local": "local g = f",
    "store_global": "LAYOUT_G = f",
    "store_upval": "U = f",
    "ctor_array": "local c = {f}",
    "ctor_field": "local c = {k = f}",
    "method": "obj:m(f)",
    "upval_read": "local u = U",
    "kidx": "local z = M.k",
    "ret": "if p == nil then return f end",
    "self_arg": "f(x, f)",
    "self_arg_M": "f(M, f)",
    "reg": "rawequal(f, f)",
    "keep_arg": "keep(1) M.kf = f",
    "move": "local g = f local h = g",
}
COMBOS = [("call", "store_field"), ("store_field", "call"), ("call", "store_local"), ("store_upval", "call"),
          ("call", "ctor_field"), ("expr", "store_global"), ("call", "method"), ("constargs", "store_field"),
          ("self_arg", "store_field"), ("store_field", "self_arg"), ("self_arg", "store_upval"), ("store_global", "call"),
          ("ctor_array", "call"), ("move", "call"), ("keep_arg", "call")]
# Statements before F on its header line (they cannot name the local f yet).
HEAD = {
    "index": "local h = x[1]",
    "kidx": "local h = x.kk",
    "add": "local h = x + 1",
    "call_keep": "local h = keep(1)",
    "upval_read": "local h = U",
    "store": "M.h = 1",
    "ctor": "local h = {1}",
    "method": "obj:m(1)",
}


def placements():
    for n, s in TAIL.items():
        yield f"C_{n}", "", s
    for a, b in COMBOS:
        yield f"C_{a}+{b}", "", f"{TAIL[a]} {TAIL[b]}"
    for n, s in HEAD.items():
        yield f"H_{n}", s, ""
    for h, t in (("index", "call"), ("upval_read", "call"), ("add", "store_field"), ("call_keep", "call")):
        yield f"HC_{h}+{t}", HEAD[h], TAIL[t]


def build(fname, body, head, tail):
    upval = fname.startswith("UV_")
    if upval:
        tail = tail.replace('f(x, "s")', "f()").replace("f(x, 1)", "f()").replace("f(x, 2)", "f()")
    fn = " ".join(s for s in (head, body, tail) if s)
    out = [PRELUDE, "local function use(x, y)" if upval else "local function use(x)",
           "\tlocal p = keep(x)", "\tlocal q = keep(x)", "\t" + fn.replace("\n", "\n\t"), '\tID[f] = "f"']
    if "f(" not in tail:
        out.append("\tf()" if upval else '\tf(x, "s")')
    out += ["\treturn p, q", "end",
            EPILOGUE % ("setmetatable({}, mt), setmetatable({}, mt)" if upval else "setmetatable({}, mt)")]
    return "\n".join(out)


def programs():
    for (bn, body), (pn, head, tail) in itertools.product(BODIES.items(), placements()):
        if "self_arg_M" in pn and not bn.startswith("DF_"):
            continue  # f(M, f) only exercises the aliased-parameter stores; other bodies would just raise
        yield f"{bn}__{pn}", build(bn, body, head, tail)


def failures(dec, orig):
    out = {}
    for sc in ((2, 1), (2, 2)):
        ok, text, _ = dec.decompile(orig[sc][2])
        if not ok:
            out[f"O2g{sc[1]}"] = "decomp_error"
            continue
        bad = [f"O{t[0]}g{t[1]}" for t in H.CONFIGS
               if (lambda r: not r[0] or r[1] not in (orig[sc][1], orig[t][1]))(H.run_program(text, *t))]
        if bad:
            out[f"O2g{sc[1]}"] = bad
    return out


def main():
    progs = dict(programs())
    if sys.argv[1] == "list":
        print("\n".join(progs))
        return 0
    if sys.argv[1] == "show":
        print(progs[sys.argv[2]])
        return 0
    base, head = H.Decompiler(sys.argv[2]), H.Decompiler(sys.argv[3])
    k, n = map(int, (sys.argv[4] if len(sys.argv) > 4 else "0/1").split("/"))
    st = dict(programs=0, badtest=0, observable=0, head_only=0, both=0, base_only=0)
    for i, (name, src) in enumerate(progs.items()):
        if i % n != k:
            continue
        orig = {c: H.run_program(src, *c) for c in H.CONFIGS}
        if not all(ok for ok, _, _ in orig.values()):
            st["badtest"] += 1
            print(f"BADTEST {name}", flush=True)
            continue
        st["programs"] += 1
        st["observable"] += orig[2, 1][1] != orig[0, 1][1]
        fb, fh = failures(base, orig), failures(head, orig)
        kind = ("head_only" if fh and not fb else "both" if fh else "base_only" if fb else None)
        if kind:
            st[kind] += 1
            print(f"{kind.upper()} {name} head={fh} base={fb}", flush=True)
    print("SUMMARY", st, flush=True)
    return 1 if st["head_only"] else 0


if __name__ == "__main__":
    sys.exit(main())
