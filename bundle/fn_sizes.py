"""Advisory O0g2 function sizes and module budgets. Run with --help for inventory and diff options.

Spans run from linedefined through the last instruction line of the function or any descendant,
not necessarily the textual `end`. Exclusive size removes the union of direct children's spans.
Flat bundles and the shipped --wrap nested format work without a map; --wrap function needs --map.
Anonymous siblings and duplicate sibling names are paired by ordinal in source order.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = str(Path(__file__).resolve().parent)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import luaubc as L
from split import MODULES, section_starts

MAIN = "(bundle main chunk)"
PREFIX = "do (function(...) "
LIMITS = (180, 230, 180)


def last_line(p):
    return max(p.linedefined, max((p.line(ins[0]) for ins in p.code), default=0))


def modules(text, ch, mapping):
    if mapping:
        data = json.loads(mapping.read_text())
        starts = {r["first"]: r["module"] for r in data["modules"] if r["kind"] != "generated"}
        firsts = [r["first"] for r in data["modules"] if r["kind"] == "module"]
        wrap = data.get("wrap", "function")
        wrappers = L.module_wrappers(ch, firsts, wrap == "nested") if wrap in ("nested", "function") else {}
        return starts, wrappers

    lines = text.split("\n")
    sections = section_starts([line.removeprefix(PREFIX) for line in lines])
    starts = {line: name for title, line in sections.items()
              for name, anchor in MODULES if title.startswith(anchor)}
    firsts = [line for line in starts if lines[line - 1].startswith(PREFIX)]
    return starts, L.module_wrappers(ch, firsts, True)


def discover(path, mapping, config):
    """Return the chunk, wrapper budgets' owners and stable function keys with module-relative lines."""
    text = path.read_text()
    ch = L.Chunk(L.compile(text, *config))
    starts, wrappers = modules(text, ch, mapping)
    owners = {MAIN: ch.protos[ch.main]}
    owners.update({starts[line]: p for line, p in wrappers.items()})
    seen = {p.id for p in owners.values()}
    functions = {}
    counts = Counter()

    def visit(parent, prefix):
        for p in sorted((ch.protos[i] for i in parent.children), key=lambda p: p.linedefined):
            if p.id in seen:
                continue
            seen.add(p.id)
            start = max((line for line in starts if line <= p.linedefined), default=0)
            module = starts.get(start, "main")
            key = module, prefix, p.debugname
            counts[key] += 1
            n = counts[key]
            name = p.debugname or f"(anon #{n})"
            if p.debugname and n > 1:
                name += f" #{n}"
            qualified = prefix + name
            functions[module, qualified] = p, p.linedefined - (start or 1) + 1
            visit(p, qualified + " > ")

    for owner in owners.values():
        visit(owner, "")
    return ch, owners, functions


def inventory(path, mapping):
    _, owners, functions = discover(path, mapping, (0, 2))
    budgets = {name: (L.peak_locals(p)[0], p.maxstack, p.nups) for name, p in owners.items()}
    sizes = {}
    spans = {}
    # Discovery visits parents first; process children first to include trailing nested functions.
    for key, (p, line) in reversed(functions.items()):
        end, nested, covered = last_line(p), 0, 0
        covered_until = p.linedefined - 1
        for first, last, count in sorted(spans[i] for i in p.children):
            covered += max(0, last - max(first, covered_until + 1) + 1)
            covered_until = max(covered_until, last)
            end = max(end, last)
            nested += count + 1
        spans[p.id] = p.linedefined, end, nested
        inclusive = end - p.linedefined + 1
        sizes[key] = (inclusive, inclusive - covered, nested, L.peak_locals(p)[0], p.maxstack, p.nups, line)
    return sizes, budgets


def table(title, headers, rows, markdown):
    if not rows:
        return
    print(("### " if markdown else "") + title + "\n")
    if markdown:
        print("| " + " | ".join(headers) + " |")
        print("|" + "---|" * len(headers))
        for row in rows:
            print("| " + " | ".join(str(cell).replace("|", "\\|") for cell in row) + " |")
    else:
        widths = [max(len(str(cell)) for cell in col) for col in zip(headers, *rows)]
        for row in [headers, *rows]:
            print("  ".join(str(cell).ljust(w) for cell, w in zip(row, widths)).rstrip())
    print()


def delta(a, b):
    return f"{a} -> {b} ({b - a:+d})"


def report(new, base, minimum, markdown):
    sizes, budgets = new
    old, previous = base or ({}, {})
    rows = []

    def sort_key(key):
        return -max(old.get(key, (0,))[0], sizes.get(key, (0,))[0]), key

    for key in sorted(old.keys() | sizes.keys(), key=sort_key):
        a, b = old.get(key, (0, 0)), sizes.get(key, (0, 0))
        label = ":".join(key)
        if not base:
            if b[0] >= minimum:
                rows.append((label, b[-1], *b[:-1]))
            continue
        flags = []
        if key not in old or key not in sizes:
            if max(a[0], b[0]) < min(50, minimum):
                continue
            flags.append("added" if key in sizes else "removed")
        elif a[:2] == b[:2] or (max(a[0], b[0]) < minimum and
                                max(abs(a[i] - b[i]) for i in (0, 1)) < 15):
            continue
        for limit in (150, 250, 300):
            if (a[0] >= limit) != (b[0] >= limit):
                flags.append(("up " if b[0] >= limit else "down ") + str(limit))
        rows.append((label, delta(a[0], b[0]), delta(a[1], b[1]), ", ".join(flags)))
    headers = ("Function", "Inclusive", "Exclusive", "Flags") if base else (
        "Function", "Line", "Inclusive", "Exclusive", "Nested", "Peak locals", "Max regs", "Upvalues")
    table("Function sizes (O0g2)", headers, rows, markdown)
    changes = []
    for name in sorted(previous.keys() | budgets.keys()):
        a, b = previous.get(name, (0, 0, 0)), budgets.get(name, (0, 0, 0))
        warn = any(v > limit for v, limit in zip(b, LIMITS))
        if not base or a != b or (warn and (rows or previous != budgets)):
            values = [delta(x, y) for x, y in zip(a, b)] if base else b
            changes.append((name, *values, "warning" if warn else ""))
    table("Wrapper budgets (O0g2)", ("Module", "Peak locals", "Max regs", "Upvalues", "Status"), changes, markdown)
    if not rows and not changes:
        print("No function-size or wrapper-budget changes.")


def arguments(description, sizes=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("bundle", type=Path, nargs="?")
    parser.add_argument("--diff", nargs=2, type=Path, metavar=("BASE", "NEW"))
    for option in ("--map", "--base-map", "--new-map"):
        parser.add_argument(option, type=Path)
    parser.add_argument("--markdown", action="store_true")
    if sizes:
        parser.add_argument("--min", type=int, default=150)
    else:
        parser.add_argument("--config", choices=("both", "O2g1", "O0g2"), default="both")
    args = parser.parse_args()
    if bool(args.bundle) == bool(args.diff):
        parser.error("provide BUNDLE or --diff BASE NEW")
    return args


if __name__ == "__main__":
    args = arguments(__doc__, sizes=True)
    if args.diff:
        base = inventory(args.diff[0], args.base_map)
        new = inventory(args.diff[1], args.new_map)
    else:
        base, new = None, inventory(args.bundle, args.map)
    report(new, base, args.min, args.markdown)
