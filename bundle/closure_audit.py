"""Report closure creation instructions, not runtime invocation counts. Diffs always check both configurations."""
from collections import Counter
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = str(Path(__file__).resolve().parent)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import luaubc as L
from closure_fix import SITES
from fn_sizes import arguments, delta, discover, table

CONFIGS = {"O2g1": (2, 1), "O0g2": (0, 2)}
CACHED_CACHES = {
    anchor.split("(")[0].split()[-1].split(":")[-1].split(".")[-1]: tuple(
        "fmtStringEsc" if cb is None else cb.lstrip("?") + "Shared" for cb in callbacks
    )
    for anchor, callbacks in SITES
}


def inventory(path, mapping, config):
    ch, _, functions = discover(path, mapping, config)
    result = {}
    for key, (p, _) in functions.items():
        dup, new = Counter(), Counter()
        for j, (_, op, _, _, _, d, _) in enumerate(p.code):
            if op == L.OP["NEWCLOSURE"]:
                sites, child = new, ch.protos[p.children[d]]
            elif op == L.OP["DUPCLOSURE"]:
                sites, child = dup, ch.protos[p.k[d][1]]
            else:
                continue
            captures = []
            k = j + 1
            while k < len(p.code) and p.code[k][1] == L.OP["CAPTURE"]:
                captures.append(("VAL", "REF", "UP")[p.code[k][2]])
                k += 1
            sites[child.debugname or "(anon)", child.nups, tuple(captures)] += 1
        result[key] = dup, new, p.debugname, frozenset(p.upnames)
    return result


def targets(sites):
    return "; ".join(f"{name} nups={n}" + (" CAPTURE " + ",".join(kinds) if kinds else "")
                     for name, n, kinds in sites.elements())


def names(sites):
    return Counter(site[0] for site in sites.elements())


def module_counts(functions):
    dup, new = Counter(), Counter()
    for (module, _), (shared, allocated, _, _) in functions.items():
        for counts, sites in ((dup, shared), (new, allocated)):
            for (child, _, _), count in sites.items():
                counts[module, child] += count
    return dup, new


def changes(base, current):
    empty = Counter(), Counter(), None, frozenset()
    for key in sorted(base.keys() | current.keys()):
        dup, new, name, base_ups = base.get(key, empty)
        after_dup, after_new, after_name, after_ups = current.get(key, empty)
        # O0g2 names expose cache removal even when the creation instructions are identical.
        expected = CACHED_CACHES.get(after_name or name, ())
        lost_caches = [cache for cache in expected if cache in base_ups and cache not in after_ups]
        d, n = after_dup.total() - dup.total(), after_new.total() - new.total()
        if not lost_caches and dup == after_dup and new == after_new:
            continue
        lost = names(dup) - names(after_dup)
        gained = names(after_new) - names(new)
        flipped = sorted((lost.keys() & gained.keys()) - {"(anon)"})
        flags = []
        if (d < 0 and n > 0) or flipped:
            flags.append("Potential DUPCLOSURE -> NEWCLOSURE" + (": " + ", ".join(flipped) if flipped else ""))
        if n and key not in base:
            flags.append("added function with NEWCLOSURE")
        elif n and key not in current:
            flags.append("removed function with NEWCLOSURE")
        elif n:
            flags.append("NEWCLOSURE increase" if n > 0 else "NEWCLOSURE decrease")
        if lost_caches:
            flags.append("callback cache removed: " + ", ".join(lost_caches))
        if key in current and after_name in CACHED_CACHES and (d or n):
            flags.append("cached callback counts changed")
        if not flags and not d and not n:
            flags.append("closure captures or target changed")
        if flags:
            yield (":".join(key), delta(dup.total(), after_dup.total()), delta(new.total(), after_new.total()),
                   "; ".join(flags), targets(after_new - new) or targets(after_dup - dup))


def main():
    args = arguments(__doc__)
    changed = False
    for label, config in CONFIGS.items():
        if args.diff:
            base = inventory(args.diff[0], args.base_map, config)
            current = inventory(args.diff[1], args.new_map, config)
            dup, new = module_counts(base)
            after_dup, after_new = module_counts(current)
            rows = []
            for key in sorted((dup - after_dup) & (after_new - new)):
                module, child = key
                if child != "(anon)":
                    rows.append((f"module:{module}", delta(dup[key], after_dup[key]), delta(new[key], after_new[key]),
                                 f"Potential module-level DUPCLOSURE -> NEWCLOSURE: {child}", ""))
            rows.extend(changes(base, current))
            d, n = after_dup.total() - dup.total(), after_new.total() - new.total()
            if rows or d or n:
                changed = True
                print(f"Net non-wrapper delta ({label}): DUP {d:+d}, NEW {n:+d}.\n")
            columns = ("Signal", "Added or changed targets")
        elif args.config in ("both", label):
            current = inventory(args.bundle, args.map, config)
            rows = [(":".join(key), dup.total(), new.total(), targets(dup), targets(new))
                    for key, (dup, new, _, _) in sorted(current.items())]
            columns = ("DUP targets", "NEW targets")
        else:
            continue
        table(f"Closure sharing ({label})", ("Function", "DUPCLOSURE", "NEWCLOSURE", *columns), rows, args.markdown)
    if args.diff and not changed:
        print("No closure-sharing changes at O2g1 or O0g2.")


if __name__ == "__main__":
    main()
