"""readability_r1.py BUILD [BUILD ...] [--gen fuzz_r2] [--seeds S0:N] [--configs O,g;O,g] [--json OUT]
Readability symptoms of normal-mode decompiler output over generated programs, per build (adapted from the
gen_astra readability survey). Counts textual symptoms, not semantic redundancy: some are required for evaluation
order, captures or missing debug information, so compare BUILDS, not absolute numbers.
Per metric: programs affected (program x config) and total occurrences.
  state_machine          functions printed as the `__pc` state machine
  self_assignment        `x = x` / `local x = x`
  nil_padding            `_ = nil` / `_1 = nil` padding items or statements
  single_use_copy        `local a = b` where `a` occurs only twice in the output (declaration + one use)
  double_negation        `not not`
  invented_vN            `vN` names that the source does not use (names lost / not inferred)
  argN_params            `argN` parameter names (no debug names, nothing inferred)
  continue_surplus       more `continue` than the source has
  paren_empty_table      `({})` as a parenthesized expression (not a call `f({})`); strings and comments ignored
  copy_field_store       `local a = b` used only by the next line's field or index store `a.k = ...`
  local_functions        named local function definitions: `local function NAME`, and `function NAME(` for a NAME
                         declared by an earlier `local NAME` (more is better: functions restored by de-inlining)
  local_function_calls   plain calls `name(`, `name"..."`, `name{` to those names (more is better: calls restored
                         instead of printed inline); definitions, `obj.name(` and `obj:name(` are not counted
  lines                  total output lines (smaller is not always better; reported for context)

Comparison over the suites and generators (one CI job per shard, normal mode, all nine configs):
  readability_r1.py compare REF NEW --shard K/N --out F.json [--seed-scale PCT]
  readability_r1.py report F.json... --out R.md
Inputs are those of coverage_r1.py (suites, style, modules, generator seeds). Per metric, the report counts the
program-configs where NEW reads worse than REF and where it reads better, with examples, and lists programs where
NEW falls back to a state machine and REF does not.
"""
import sys, re, json, collections, importlib, time
import harness_r3 as H

WORD = re.compile(r"\b[A-Za-z_]\w*\b")
SELF = re.compile(r"^\s*(?:local\s+)?([A-Za-z_]\w*) = \1\s*$")
COPY = re.compile(r"^\s*local ([A-Za-z_]\w*) = ([A-Za-z_]\w*)\s*$")
NOTE = "emitted as a state machine"
LOCAL_FN = re.compile(r"\blocal[ \t]+function[ \t]+([A-Za-z_]\w*)[ \t]*\(")
# `function NAME(` as a statement (not `local function`, `function a.b(` or `function a:b(`)
STATEMENT_FN = re.compile(r"(?<![\w.:])(?<!local )function[ \t]+([A-Za-z_]\w*)[ \t]*\(")
# `local a, b` without a value: a forward declaration
DECLARED = re.compile(r"\blocal[ \t]+([A-Za-z_]\w*(?:[ \t]*,[ \t]*[A-Za-z_]\w*)*)[ \t]*(?=;|$)", re.M)
# `(` that opens a parenthesized expression, not a call: not after a name, `)`, `]`, `}` or a string end.
PAREN_EMPTY = re.compile(r"(?<![\w)\]}\"'`])\(\{\}\)")
STRINGS = re.compile(r"--\[(=*)\[.*?\]\1\]|--[^\n]*|\[(=*)\[.*?\]\2\]|\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'|`(?:\\.|[^`\\])*`",
                     re.S)


def strip_strings(text):
    """Replace comments and string literals (contents included) with `""` so metrics see only code."""
    return STRINGS.sub(lambda mm: "" if mm.group(0).startswith("--") else '""', text)


def declared_locals(code):
    """Names declared by a `local` statement without a value (`local f` before `function f(`)."""
    return {name.strip() for m in DECLARED.finditer(code) for name in m[1].split(",")} - {"function"}


def named_functions(code):
    """Counter of named local function definitions in code without strings and comments."""
    declared = declared_locals(code)
    return collections.Counter(LOCAL_FN.findall(code) + [n for n in STATEMENT_FN.findall(code) if n in declared])


def calls_to(code, name):
    """Plain calls `name(`, `name""` or `name{` (strings already stripped); not `obj.name(` or `function name(`."""
    return len(re.findall(rf"(?<![.:\w])(?<!function ){re.escape(name)}[ \t]*[(\"{{]", code))


def measure(src, text):
    lines = text.splitlines()
    words = collections.Counter(WORD.findall(text))
    srcw = set(WORD.findall(src))
    m = {}
    m["state_machine"] = sum(1 for l in lines if NOTE in l)
    m["self_assignment"] = sum(1 for l in lines if SELF.match(l))
    m["nil_padding"] = sum(len(re.findall(r"(?:^|[{,]\s*)_\d*\s*=\s*nil\b", l)) for l in lines)
    m["single_use_copy"] = sum(1 for l in lines if (c := COPY.match(l)) and words[c[1]] == 2)
    m["double_negation"] = sum(len(re.findall(r"\bnot\s+not\b", l)) for l in lines)
    m["invented_vN"] = sum(1 for w in words if re.fullmatch(r"v\d+", w) and w not in srcw)
    m["argN_params"] = sum(1 for w in words if re.fullmatch(r"arg\d+", w) and w not in srcw)
    m["continue_surplus"] = max(0, len(re.findall(r"\bcontinue\b", text)) - len(re.findall(r"\bcontinue\b", src)))
    code = strip_strings(text)
    m["paren_empty_table"] = len(PAREN_EMPTY.findall(code))
    m["copy_field_store"] = sum(1 for i in range(len(lines) - 1) if copy_then_store(lines, i))
    defs = named_functions(code)
    m["local_functions"] = sum(defs.values())
    m["local_function_calls"] = sum(calls_to(code, n) for n in defs)
    m["lines"] = len(lines)
    return m


def copy_then_store(lines, i):
    """`local a = b` whose next line stores into a field of a, and a is not read again before its next declaration."""
    c = COPY.match(lines[i])
    if not c or not re.match(rf"^\s*{c[1]}\s*(?:\.[A-Za-z_]\w*|\[[^\]]*\])\s*=[^=]", lines[i + 1]):
        return False
    pat = re.compile(rf"\b{c[1]}\b")
    for later in lines[i + 2:]:
        if re.match(rf"^\s*local {c[1]}\b", later):
            return True
        if pat.search(later):
            return False
    return True


# Metrics where a larger value reads better; for all others a smaller value reads better.
HIGHER_BETTER = {"local_functions", "local_function_calls"}
CONTEXT = {"lines"}


def worse(metric, ref, new):
    return new < ref if metric in HIGHER_BETTER else new > ref


def cmd_compare(argv):
    import argparse
    from pathlib import Path
    from coverage_r1 import corpora
    ap = argparse.ArgumentParser(prog="readability_r1.py compare")
    ap.add_argument("ref")
    ap.add_argument("new")
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed-scale", type=int, default=100)
    a = ap.parse_args(argv)
    k, n = map(int, a.shard.split("/"))
    ref, new = H.Decompiler(a.ref), H.Decompiler(a.new)
    rows, stats = [], collections.Counter()
    t0 = time.time()
    for index, (corpus, name, src, modes, opts) in enumerate(corpora(a.seed_scale)):
        if index % n != k or "normal" not in modes:
            continue
        stats[f"inputs {corpus}"] += 1
        for O, g in H.CONFIGS:
            bc = H.compile_src(src, O, g)
            if bc[:1] == b"\x00":
                continue
            okr, tr, _ = ref.decompile(bc, *opts)
            okn, tn, _ = new.decompile(bc, *opts)
            stats["decompiles"] += 2
            if not okr:
                stats["decompile errors ref"] += 1
            if not okn:
                stats["decompile errors new"] += 1
            if not (okr and okn):
                continue
            mr, mn = measure(src, tr), measure(src, tn)
            diff = {m: [mr[m], mn[m]] for m in mr if mr[m] != mn[m]}
            stats["program-configs"] += 1
            if diff:
                rows.append([corpus, name, f"O{O}g{g}", diff])
        if index % 400 == k:
            print(f"# {index} inputs, {stats['program-configs']} program-configs, {time.time() - t0:.0f}s", flush=True)
    Path(a.out).write_text(json.dumps({"shard": a.shard, "stats": dict(stats), "rows": rows}))
    print(f"# shard {a.shard}: {stats['program-configs']} program-configs, {len(rows)} with differences, "
          f"{time.time() - t0:.0f}s", flush=True)


def cmd_report(argv):
    import argparse
    from pathlib import Path
    ap = argparse.ArgumentParser(prog="readability_r1.py report")
    ap.add_argument("shards", nargs="+")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    stats, rows = collections.Counter(), []
    for path in a.shards:
        d = json.loads(Path(path).read_text())
        stats.update(d["stats"])
        rows += d["rows"]
    keys = list(measure("", "").keys())
    worse_rows, better = collections.defaultdict(list), collections.Counter()
    sm_new = []
    for corpus, name, config, diff in rows:
        for m, (r, v) in diff.items():
            if worse(m, r, v):
                worse_rows[m].append((corpus, name, config, r, v))
            else:
                better[m] += 1
        if "state_machine" in diff and diff["state_machine"][0] == 0:
            sm_new.append((corpus, name, config))

    def programs(items):
        return len({(c, nm) for c, nm, *_ in items})

    out = ["# Readability comparison", "",
           f"Program-configs compared: {stats['program-configs']} (normal mode, nine configs). Inputs: "
           + ", ".join(f"{k.removeprefix('inputs ')} {v}" for k, v in sorted(stats.items()) if k.startswith("inputs "))
           + ".",
           f"Decompile errors: reference {stats['decompile errors ref']}, candidate {stats['decompile errors new']}.",
           "", "Worse/better count program-configs where the candidate reads worse/better than the reference "
           "(for local_functions and local_function_calls a larger value is better). Programs counts distinct inputs.",
           "", "| Metric | Worse | Programs worse | Better | Examples (worse, largest change first) |", "|---|---|---|---|---|"]
    # `lines` is context, not a symptom: reported separately below the ranked table.
    order = sorted((m for m in keys if m not in CONTEXT), key=lambda m: -len(worse_rows[m]))
    for m in order:
        items = sorted(worse_rows[m], key=lambda x: -abs(x[4] - x[3]))
        seen, ex = set(), []
        for c, nm, cfg, r, v in items:
            if (c, nm) not in seen:
                seen.add((c, nm))
                ex.append(f"{c} {nm} {cfg} {r}→{v}")
            if len(ex) == 3:
                break
        out.append(f"| {m} | {len(items)} | {programs(items)} | {better[m]} | {'; '.join(ex)} |")
    for m in CONTEXT:
        out.append(f"| {m} (context only) | longer: {len(worse_rows[m])} | {programs(worse_rows[m])} | "
                   f"shorter: {better[m]} | |")
    out += ["", "## `({})` by config (candidate more / reference more)", "", "| Config | More in candidate | "
            "Programs | More in reference |", "|---|---|---|---|"]
    for cfg in sorted({row[2] for row in rows}):
        w = [x for x in worse_rows["paren_empty_table"] if x[2] == cfg]
        b = sum(1 for c, nm, cf, diff in rows if cf == cfg and "paren_empty_table" in diff
                and diff["paren_empty_table"][1] < diff["paren_empty_table"][0])
        out.append(f"| {cfg} | {len(w)} | {programs(w)} | {b} |")
    out += ["", f"## State-machine fallback only in the candidate ({len(sm_new)} program-configs, "
            f"{programs(sm_new)} programs)", ""]
    for c, nm, cfg in sm_new[:60]:
        out.append(f"- {c} {nm} {cfg}")
    out += ["", "## Worse program-configs per metric (first 40 each)", ""]
    for m in order:
        if worse_rows[m]:
            out.append(f"### {m}")
            for c, nm, cfg, r, v in sorted(worse_rows[m], key=lambda x: -abs(x[4] - x[3]))[:40]:
                out.append(f"- {c} {nm} {cfg}: {r} → {v}")
            out.append("")
    Path(a.out).write_text("\n".join(out) + "\n")
    Path(a.out).with_suffix(".json").write_text(json.dumps({"stats": dict(stats), "rows": rows}))
    print("\n".join(out[:30]))


def main():
    args = sys.argv[1:]
    if args and args[0] in ("compare", "report"):
        return {"compare": cmd_compare, "report": cmd_report}[args[0]](args[1:])
    def opt(name, default):
        if name in args:
            i = args.index(name); v = args[i + 1]; del args[i:i + 2]; return v
        return default
    gen = opt("--gen", "fuzz_r2")
    s0, n = map(int, opt("--seeds", "0:200").split(":"))
    cfgs = [tuple(map(int, c.split(","))) for c in opt("--configs", "1,1;2,2").split(";")]
    out_json = opt("--json", None)
    G = importlib.import_module(gen)
    builds = args
    decs = [H.Decompiler(b) for b in builds]
    progs = [(s, G.gen(s)) for s in range(s0, s0 + n)]
    t0 = time.time()
    res = {}
    for b, d in zip(builds, decs):
        tot, aff = collections.Counter(), collections.Counter()
        errors = 0
        for seed, src in progs:
            for O, g in cfgs:
                bc = H.compile_src(src, O, g)
                if bc[:1] == b"\x00":
                    continue
                ok, text, _ = d.decompile(bc)
                if not ok:
                    errors += 1
                    continue
                for k, v in measure(src, text).items():
                    tot[k] += v
                    aff[k] += v > 0
        res[b] = {"total": dict(tot), "programs": dict(aff), "decompile_errors": errors}
    keys = list(measure("", "").keys())
    print(f"# readability_r1 gen={gen} seeds={s0}..{s0 + n - 1} configs={cfgs} programs={n} elapsed={time.time() - t0:.0f}s")
    w = max(len(b.split("/")[-1]) for b in builds)
    print(f"{'metric':18s} " + " ".join(f"{b.split('/')[-1][:w]:>{w}s}" for b in builds) + "   (total occurrences / affected program-configs)")
    for k in keys:
        cells = [f"{res[b]['total'].get(k, 0)}/{res[b]['programs'].get(k, 0)}" for b in builds]
        print(f"{k:18s} " + " ".join(f"{c:>{w}s}" for c in cells))
    print(f"{'decompile_errors':18s} " + " ".join(f"{res[b]['decompile_errors']:>{w}d}" for b in builds))
    if out_json:
        open(out_json, "w").write(json.dumps({"gen": gen, "seeds": [s0, n], "configs": cfgs, "results": res}, indent=1))
    print("# COMPLETE")


if __name__ == "__main__":
    main()
