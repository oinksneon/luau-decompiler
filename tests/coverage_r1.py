"""Statement coverage of a decompiler build over the suites and the program generators.

python tests/coverage_r1.py instrument BUILD OUT.luau          write the instrumented build (structure self-check)
python tests/coverage_r1.py run BUILD --shard K/N --out F.json  decompile every input with the plain and the
                                                               instrumented build, require identical output, record
                                                               which counters ran, per input corpus
python tests/coverage_r1.py report BUILD F.json... --out R.md   merge shards, map counters to src/ modules and lines

Counters are statements `__COV.c<n>=true;` inserted on the same line as the token they follow, so build line numbers
do not change. They mark function entries (after the parameter list), the bodies of statement-level `then`,
`elseif ... then` and `else` arms, loop bodies (`do` of while and for), `repeat` bodies and plain `do` blocks. An
if statement without an `else` also gets `else __COV.c<n>=true;` before its `end`, which records the fall-through
path. If-expressions are left unchanged.
"""
import argparse
import collections
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

KEYWORDS = {"and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in", "local", "nil",
            "not", "or", "repeat", "return", "then", "true", "until", "while"}
# A token after which `if` starts an if-expression rather than an if statement.
EXPECTS_EXPR = {"=", "(", ",", "{", "[", "+", "-", "*", "/", "//", "%", "^", "..", "==", "~=", "<", "<=", ">", ">=",
                "+=", "-=", "*=", "/=", "//=", "%=", "^=", "..=", "#", "return", "and", "or", "not", "in", "until",
                "while", "if", "elseif", "::"}
SYMBOLS = sorted(["...", "..=", "//=", "==", "~=", "<=", ">=", "+=", "-=", "*=", "/=", "%=", "^=", "//", "..", "::",
                  "->", "+", "-", "*", "/", "%", "^", "#", "&", "|", "<", ">", "=", "(", ")", "{", "}", "[", "]",
                  ";", ":", ",", ".", "?"], key=len, reverse=True)


class Tok:
    __slots__ = ("kind", "text", "start", "end", "line")

    def __init__(self, kind, text, start, end, line):
        self.kind, self.text, self.start, self.end, self.line = kind, text, start, end, line


def long_bracket(src, i):
    """Length of `[==[` at i, or 0."""
    m = re.compile(r"\[(=*)\[").match(src, i)
    return m and m.group(1) is not None and len(m.group(0)) or 0


def tokenize(src):
    toks = []
    line = 1
    i = 0
    n = len(src)
    name = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
    number = re.compile(r"0[xX][0-9A-Fa-f_]+|0[bB][01_]+|(?:\d[\d_]*(?:\.[\d_]*)?|\.\d[\d_]*)(?:[eE][+-]?\d+)?")

    def emit(kind, text, start, end, ln):
        toks.append(Tok(kind, text, start, end, ln))

    def skip_long(i, open_len):
        level = open_len - 2
        close = "]" + "=" * level + "]"
        j = src.find(close, i + open_len)
        if j < 0:
            raise ValueError(f"unterminated long bracket at line {line}")
        return j + len(close)

    def quoted(i, q):
        j = i + 1
        while True:
            c = src[j]
            if c == "\\":
                j += 2
                continue
            if c == q:
                return j + 1
            if c == "\n":
                raise ValueError(f"newline in string at line {line}")
            j += 1

    def interp(i, depth=0):
        # `...{expr}...`: the expressions are tokenized; braces become parentheses for classification.
        nonlocal line
        j = i + 1
        while True:
            c = src[j]
            if c == "\\":
                if src[j + 1] == "\n":
                    line += 1
                j += 2
                continue
            if c == "`":
                return j + 1
            if c == "\n":
                line += 1
            if c == "{":
                emit("op", "(", j, j + 1, line)
                j = lex(j + 1, stop_brace=True)
                emit("op", ")", j - 1, j, line)
                continue
            j += 1

    def lex(i, stop_brace=False):
        nonlocal line
        braces = 0
        while i < n:
            c = src[i]
            if c == "\n":
                line += 1
                i += 1
            elif c in " \t\r\f\v":
                i += 1
            elif src.startswith("--", i):
                lb = long_bracket(src, i + 2)
                if lb:
                    j = skip_long(i + 2, lb)
                    line += src.count("\n", i, j)
                    i = j
                else:
                    j = src.find("\n", i)
                    i = n if j < 0 else j
            elif c in "\"'":
                j = quoted(i, c)
                emit("str", src[i:j], i, j, line)
                line += src.count("\n", i, j)
                i = j
            elif c == "`":
                start, ln = i, line
                j = interp(i)
                emit("str", "`", start, j, ln)
                i = j
            elif c == "[" and long_bracket(src, i):
                j = skip_long(i, long_bracket(src, i))
                emit("str", "[[", i, j, line)
                line += src.count("\n", i, j)
                i = j
            elif c.isdigit() or (c == "." and i + 1 < n and src[i + 1].isdigit()):
                m = number.match(src, i)
                emit("num", m.group(0), i, m.end(), line)
                i = m.end()
            elif c.isalpha() or c == "_":
                m = name.match(src, i)
                w = m.group(0)
                emit("kw" if w in KEYWORDS else "name", w, i, m.end(), line)
                i = m.end()
            else:
                for s in SYMBOLS:
                    if src.startswith(s, i):
                        break
                else:
                    raise ValueError(f"unexpected character {c!r} at line {line}")
                if stop_brace:
                    if s == "{":
                        braces += 1
                    elif s == "}":
                        if braces == 0:
                            return i + 1
                        braces -= 1
                emit("op", s, i, i + len(s), line)
                i += len(s)
        if stop_brace:
            raise ValueError("unterminated interpolation")
        return i

    lex(0)
    return toks


class Block:
    __slots__ = ("kind", "line", "counter", "has_else", "branch", "fn")

    def __init__(self, kind, line, counter=None, fn=None):
        self.kind, self.line, self.counter, self.has_else, self.branch, self.fn = kind, line, counter, False, None, fn


def instrument(src):
    """-> (instrumented text, counters). Each counter: id, kind, line, end (last line of its body), fn (id)."""
    toks = tokenize(src)
    inserts = []
    counters = []
    stack = []

    def counter(kind, tok, fn, at=None):
        cid = len(counters)
        counters.append({"id": cid, "kind": kind, "line": tok.line, "end": None, "fn": fn})
        inserts.append((tok.end if at is None else at, f" __COV.c{cid}=true; " if at is None
                        else f"else __COV.c{cid}=true; "))
        return cid

    def close(cid, line):
        if cid is not None and counters[cid]["end"] is None:
            counters[cid]["end"] = line

    def current_fn():
        for b in reversed(stack):
            if b.kind == "function":
                return b.counter
        return None

    def fn_name(k):
        j = k + 1
        parts = []
        while toks[j].text != "(":
            parts.append(toks[j].text)
            j += 1
        if parts:
            return "".join(parts), j
        # anonymous: `name =`, `a.b =`, `local name =`, `[key] =`, `name = ... (function`
        p = k - 1
        if p >= 1 and toks[p].text == "=" and toks[p - 1].kind in ("name", "str"):
            q = p - 1
            name = toks[q].text
            while q >= 2 and toks[q - 1].text in (".", ":") and toks[q - 2].kind == "name":
                name = toks[q - 2].text + toks[q - 1].text + name
                q -= 2
            return name + " (function)", j
        return "<anonymous>", j

    prev = None  # (text, kind) of the previous significant token, with then/else marked stmt or expr
    k = 0
    while k < len(toks):
        t = toks[k]
        x = t.text
        if t.kind == "kw":
            if x == "if":
                expr = prev is not None and (prev[0] in EXPECTS_EXPR or prev[1] == "expr")
                stack.append(Block("ifexpr" if expr else "if", t.line))
            elif x in ("then", "elseif", "else"):
                if not stack or stack[-1].kind not in ("if", "ifexpr"):
                    raise ValueError(f"line {t.line}: {x} outside an if")
                b = stack[-1]
                if b.kind == "ifexpr":
                    if x == "else":
                        stack.pop()
                    prev = (x, "expr")
                    k += 1
                    continue
                if x == "then":
                    b.branch = counter("elseif" if b.counter == "elseif" else "then", t, current_fn())
                    b.counter = None
                elif x == "elseif":
                    close(b.branch, t.line)
                    b.counter = "elseif"
                else:
                    close(b.branch, t.line)
                    b.has_else = True
                    b.branch = counter("else", t, current_fn())
            elif x in ("while", "for"):
                stack.append(Block("loophead", t.line))
            elif x == "do":
                if stack and stack[-1].kind == "loophead":
                    stack[-1].kind = "loop"
                    stack[-1].branch = counter("loop", t, current_fn())
                else:
                    stack.append(Block("do", t.line))
                    stack[-1].branch = counter("do", t, current_fn())
            elif x == "repeat":
                stack.append(Block("repeat", t.line))
                stack[-1].branch = counter("repeat", t, current_fn())
            elif x == "until":
                if not stack or stack[-1].kind != "repeat":
                    raise ValueError(f"line {t.line}: until without repeat")
                close(stack.pop().branch, t.line)
            elif x == "function":
                name, j = fn_name(k)
                depth = 0
                while True:
                    if toks[j].text == "(":
                        depth += 1
                    elif toks[j].text == ")":
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
                if j + 1 < len(toks) and toks[j + 1].text == ":":
                    raise ValueError(f"line {t.line}: return type annotations are not supported")
                outer = current_fn()
                cid = counter("function", toks[j], outer)
                counters[cid]["name"] = name
                stack.append(Block("function", t.line, cid))
                stack[-1].branch = cid
                prev = (")", "op")
                k = j + 1
                continue
            elif x == "end":
                if not stack or stack[-1].kind in ("ifexpr", "loophead", "repeat"):
                    raise ValueError(f"line {t.line}: unexpected end")
                b = stack.pop()
                close(b.branch, t.line)
                if b.kind == "if" and not b.has_else:
                    # The fall-through path of an if statement without else.
                    cid = counter("noelse", t, current_fn(), at=t.start)
                    counters[cid]["line"] = b.line
                    counters[cid]["end"] = t.line
        prev = (x, t.kind)
        k += 1
    if stack:
        raise ValueError(f"unclosed {stack[-1].kind} from line {stack[-1].line}")
    out = []
    last = 0
    for pos, text in sorted(inserts, key=lambda p: p[0]):
        out.append(src[last:pos])
        out.append(text)
        last = pos
    out.append(src[last:])
    text = "".join(out)
    assert text.count("\n") == src.count("\n")
    return text, counters


def module_lines(build_text):
    """Map each build line to (module, src line) from src/modules.txt; verifies the build matches src/."""
    rows = []
    for line in (ROOT / "src/modules.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            name, kind = line.split()
            rows.append((name, kind))
    build = build_text.split("\n")
    mapping = [None]
    for name, kind in rows:
        text = (ROOT / "src" / f"{name}.luau").read_text()
        lines = text.split("\n")
        if text.endswith("\n"):
            lines = lines[:-1]
        for i, ln in enumerate(lines, 1):
            b = len(mapping)
            if b > len(build) or not build[b - 1].endswith(ln):
                raise ValueError(f"build line {b} does not match src/{name}.luau:{i}; rebuild with build.py")
            mapping.append((name, i))
    return mapping


# ---------------------------------------------------------------------------------------------------------------------
# run

GENERATOR_SEEDS = {
    "fuzz_r1": [(0, 300)],
    "fuzz_r2": [(0, 300)],
    "fuzz_r3a": [(0, 300)],
    "fuzz_r3a2": [(0, 300)],
    "fuzz_r3b": [(0, 300)],
    "fuzz_r4": [(0, 150), (500000, 150)],
    "fuzz_r5": [(0, 100), (1000000, 100), (2000000, 100)],
    "fuzz_r6": [(0, 300)],
    "fuzz_r7": [(0, 300)],
    "fuzz_r8": [(0, 300)],
    "fuzz_r8b": [(0, 300)],
    "fuzz_r9": [(0, 64)],
}


def corpora(seed_scale):
    """Yield (corpus, name, source, allowed modes, opts) for every input."""
    import harness_r3 as H
    from suite_files import suite_text

    for name, src in H.parse_cases(suite_text(HERE)):
        modes, opts = H.case_directives(src)
        yield "suite", name, src, modes, opts
    for corpus, path in (("style", "style.luau"), ("style_forced", "style_forced.luau"),
                         ("modules", "modules/regress_modules.luau")):
        if (HERE / path).exists():
            for name, src in H.load_cases(HERE / path):
                modes, opts = H.case_directives(src)
                yield corpus, name, src, modes, opts
    fixtures = HERE / "modules/regress_modules.modules"
    if fixtures.is_dir():
        for path in sorted(fixtures.glob("*.luau")):
            yield "modules", path.name, path.read_text(), H.CASE_MODES, ()
    import importlib
    for gen, ranges in GENERATOR_SEEDS.items():
        if not (HERE / f"{gen}.py").exists():
            continue
        module = importlib.import_module(gen)
        for start, count in ranges:
            for seed in range(start, start + max(1, count * seed_scale // 100)):
                yield gen, str(seed), module.gen(seed), H.CASE_MODES, ()


def cmd_run(args):
    import time
    import pluau
    import harness_r3 as H

    build_text = Path(args.build).read_text()
    cov_text, counters = instrument(build_text)

    class Dec:
        def __init__(self, text, extra, cov):
            self.L = pluau.Lua()
            if cov:
                self.L.globals().set("__COV", self.L.load_chunk("return {}", name="=cov")()[0])
            self.L.globals().set("DEC", self.L.load_chunk(text, name="=dec")()[0])
            self.f = self.L.load_chunk(
                "local bc, ctor, deinline = ... local o = {header=false, vectorCtor='vector.create'%s}"
                " if ctor ~= nil then o.vectorCtor = ctor end if deinline ~= nil then o.deinline = deinline end"
                " local ok, r = pcall(DEC.decompile, bc, o)"
                " return ok, tostring(r), DEC.lastErrorCount or -1" % extra)
            self.take = cov and self.L.load_chunk(
                "local ks = {} for k in __COV do ks[#ks + 1] = string.sub(k, 2) end table.clear(__COV) "
                "return table.concat(ks, ',')", name="=take")

        def decompile(self, bc, opts):
            ok, r, n = self.f(self.L.create_string(bc), *opts)
            r = r.as_bytes() if hasattr(r, "as_bytes") else str(r).encode()
            return ok, r, n

        def collect(self):
            s = self.take()[0]
            s = s.as_bytes().decode() if hasattr(s, "as_bytes") else str(s)
            return {int(x) for x in s.split(",")} if s else set()

    modes = ("normal", "forced")
    extra = {"normal": "", "forced": ", forceDispatch=true"}
    plain = {m: Dec(build_text, extra[m], False) for m in modes}
    cov = {m: Dec(cov_text, extra[m], True) for m in modes}
    k, n = map(int, args.shard.split("/"))
    hits = collections.defaultdict(set)
    stats = collections.Counter()
    mismatches = []
    t0 = time.monotonic()
    index = -1
    last = None
    for corpus, name, src, allowed, opts in corpora(args.seed_scale):
        index += 1
        if index % n != k:
            continue
        if corpus != last and last is not None:
            for m in modes:
                hits[last] |= cov[m].collect()
        last = corpus
        stats[f"inputs {corpus}"] += 1
        for o, g in H.CONFIGS:
            bc = H.compile_src(src, o, g)
            if bc[:1] == b"\0":
                stats["compile errors"] += 1
                continue
            for m in modes:
                if m not in allowed:
                    continue
                a = plain[m].decompile(bc, opts)
                b = cov[m].decompile(bc, opts)
                stats["decompiles"] += 1
                if a != b:
                    mismatches.append(f"{corpus} {name} O{o}g{g} {m}")
        if index % 200 == k:
            print(f"# {index} inputs, {stats['decompiles']} decompiles, {time.monotonic() - t0:.0f}s", flush=True)
    if last is not None:
        for m in modes:
            hits[last] |= cov[m].collect()
    result = {"shard": args.shard, "counters": len(counters), "stats": dict(stats), "mismatches": mismatches,
              "hits": {c: sorted(s) for c, s in hits.items()}, "elapsed": round(time.monotonic() - t0, 1)}
    Path(args.out).write_text(json.dumps(result))
    print(f"# shard {args.shard}: {stats['decompiles']} decompiles, {len(mismatches)} output differences, "
          f"{len(set().union(*hits.values()) if hits else ())}/{len(counters)} counters, "
          f"{result['elapsed']}s", flush=True)
    for line in mismatches[:50]:
        print("DIFF", line)
    if mismatches:
        sys.exit(1)


# ---------------------------------------------------------------------------------------------------------------------
# report

DEFENSIVE = re.compile(r"^\s*(error\(|assert\(|return\s+nil\s*,\s*[\"'])")


def cmd_report(args):
    build_text = Path(args.build).read_text()
    cov_text, counters = instrument(build_text)
    mapping = module_lines(build_text)
    build_lines = cov_text.split("\n")
    shards = [json.loads(Path(p).read_text()) for p in args.shards]
    hits = collections.defaultdict(set)
    stats = collections.Counter()
    mismatches = []
    for s in shards:
        stats.update(s["stats"])
        mismatches += s["mismatches"]
        for corpus, ids in s["hits"].items():
            hits[corpus] |= set(ids)
    covered = set().union(*hits.values()) if hits else set()
    suite_like = set().union(*(v for c, v in hits.items() if not c.startswith("fuzz_")))
    gens = set().union(*(v for c, v in hits.items() if c.startswith("fuzz_")))

    def where(line):
        mod, ln = mapping[line]
        return mod, ln

    def body_first(c):
        # First source text after the counter (same line), or the next line.
        line = build_lines[c["line"] - 1]
        marker = f"__COV.c{c['id']}=true;"
        tail = line.split(marker, 1)[1] if marker in line else ""
        if not tail.strip() and c["line"] < len(build_lines):
            tail = build_lines[c["line"]]
        return tail.strip()

    def defensive(c):
        if c["kind"] in ("function", "noelse"):
            return False
        size = (c["end"] or c["line"]) - c["line"]
        return bool(DEFENSIVE.match(body_first(c))) and size <= 3

    fn_of = {c["id"]: c for c in counters if c["kind"] == "function"}
    per_mod = collections.defaultdict(lambda: collections.Counter())
    uncovered_fns = collections.defaultdict(list)
    uncovered_br = collections.defaultdict(list)
    for c in counters:
        mod, ln = where(c["line"])
        size = 1 if c["kind"] == "noelse" else (c["end"] or c["line"]) - c["line"] + 1
        kind = "branch" if c["kind"] != "function" else "function"
        per_mod[mod][f"{kind}s"] += 1
        per_mod[mod][f"{kind} lines"] += size
        if c["id"] in covered:
            per_mod[mod][f"{kind}s covered"] += 1
            per_mod[mod][f"{kind} lines covered"] += size
            continue
        owner_ran = c["fn"] is None or c["fn"] in covered
        if c["kind"] == "function":
            if owner_ran:
                uncovered_fns[mod].append((ln, size, c["name"]))
        elif owner_ran and not defensive(c):
            owner = fn_of.get(c["fn"], {}).get("name", "(main)")
            text = build_lines[c["line"] - 1].strip()
            text = re.sub(r"\s*(else\s+)?__COV\.c\d+=true;\s*", " ", text).strip()
            uncovered_br[mod].append((ln, size, c["kind"], owner, text[:110]))
        elif owner_ran:
            per_mod[mod]["defensive"] += 1
    out = ["# Decompiler coverage map", "",
           f"Build `{args.build}` ({build_text.count(chr(10))} lines), {len(counters)} counters "
           f"({sum(1 for c in counters if c['kind'] == 'function')} functions).", ""]
    out.append("Inputs: " + ", ".join(f"{k.removeprefix('inputs ')} {v}" for k, v in sorted(stats.items())
                                      if k.startswith("inputs ")) + ".")
    out.append(f"Decompiles: {stats['decompiles']} in normal and forced mode at nine configs "
               f"({stats['compile errors']} input/config pairs did not compile and were skipped).")
    out.append(f"Instrumented output identical to the plain build: "
               f"{'yes' if not mismatches else f'NO, {len(mismatches)} differences'}.")
    out.append(f"Covered: {len(covered)}/{len(counters)} counters; suites alone {len(suite_like)}, generators alone "
               f"{len(gens)}, only by generators {len(gens - suite_like)}, only by suites {len(suite_like - gens)}.")
    out += ["", "Counters mark function entries, statement-level then/elseif/else arms, loop, repeat and do bodies,",
            "and the fall-through of an if statement without else (`noelse`: the condition was never false).",
            "Lines count the body extent in src/ (1 for `noelse`).",
            "Defensive branches (bodies starting with `error(`, `assert(` or `return nil, \"...\"`, at most 3 lines)",
            "are excluded from the lists.", "",
            "## Per module", "",
            "| Module | Functions covered | Function lines covered | Branches covered | Branch lines covered | "
            "Defensive skipped |", "|---|---|---|---|---|---|"]
    for mod in sorted(per_mod, key=lambda m: -(per_mod[m]["branch lines"] - per_mod[m]["branch lines covered"])):
        p = per_mod[mod]
        out.append(f"| {mod} | {p['functions covered']}/{p['functions']} | {p['function lines covered']}/"
                   f"{p['function lines']} | {p['branchs covered']}/{p['branchs']} | {p['branch lines covered']}/"
                   f"{p['branch lines']} | {p['defensive']} |")
    out += ["", "## Uncovered functions (whose enclosing function ran)", ""]
    for mod in sorted(uncovered_fns):
        out.append(f"### {mod}")
        for ln, size, name in sorted(uncovered_fns[mod]):
            out.append(f"- src/{mod}.luau:{ln} `{name}` ({size} lines)")
        out.append("")
    out += ["## Uncovered branches in functions that ran", "",
            "Largest first within each module. Columns: src line, body lines, kind, enclosing function, code.", ""]
    for mod in sorted(uncovered_br, key=lambda m: -sum(x[1] for x in uncovered_br[m])):
        rows = sorted(uncovered_br[mod], key=lambda x: (-x[1], x[0]))
        out.append(f"### {mod} ({len(rows)} branches, {sum(x[1] for x in rows)} lines)")
        out.append("")
        for ln, size, kind, owner, text in rows:
            out.append(f"- {ln} ({size}) {kind} in `{owner}`: `{text}`")
        out.append("")
    only_gen = sorted(gens - suite_like)
    if only_gen:
        out += ["## Reached only by generators", ""]
        for cid in only_gen[:200]:
            c = counters[cid]
            mod, ln = where(c["line"])
            corp = sorted(k for k, v in hits.items() if cid in v)
            out.append(f"- src/{mod}.luau:{ln} {c['kind']} ({', '.join(corp)})")
        out.append("")
    Path(args.out).write_text("\n".join(out) + "\n")
    data = {"counters": [dict(c, module=where(c["line"])[0], src_line=where(c["line"])[1],
                              covered_by=sorted(k for k, v in hits.items() if c["id"] in v)) for c in counters],
            "stats": dict(stats), "mismatches": mismatches}
    Path(args.out).with_suffix(".json").write_text(json.dumps(data))
    print("\n".join(out[:12]))
    if mismatches:
        sys.exit(1)


def cmd_instrument(args):
    text = Path(args.build).read_text()
    out, counters = instrument(text)
    module_lines(text)
    Path(args.out).write_text(out)
    kinds = collections.Counter(c["kind"] for c in counters)
    print(f"{len(counters)} counters {dict(sorted(kinds.items()))}")


def main():
    sys.path.insert(0, str(HERE))
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("instrument")
    a.add_argument("build")
    a.add_argument("out")
    a = sub.add_parser("run")
    a.add_argument("build")
    a.add_argument("--shard", default="0/1")
    a.add_argument("--out", required=True)
    a.add_argument("--seed-scale", type=int, default=100, help="percent of the default generator seed counts")
    a = sub.add_parser("report")
    a.add_argument("build")
    a.add_argument("shards", nargs="+")
    a.add_argument("--out", required=True)
    args = p.parse_args()
    {"instrument": cmd_instrument, "run": cmd_run, "report": cmd_report}[args.cmd](args)


if __name__ == "__main__":
    main()
