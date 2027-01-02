"""Small hosted checks for the manual workflow helpers."""
import argparse
from contextlib import chdir, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import Mock, patch

sys.dont_write_bytecode = True

import fuzz_r4
import fuzz_r5
import fuzz_r6
import fuzz_r7
import fuzz_r8
import fuzz_r8b
import fuzz_r9
import fuzz_r10
import harness_r3 as H
import hunt_r1
import readability_r1
import scale_r3
from check_robust_lanes import check_shard
from class2_remeasure import classify, cmd_measure, cmd_report, functions, gap_diff, source_functions
from coverage_r1 import GENERATOR_SEEDS
from hunt_r1 import collect, partition
from reduce_ci import optional_seed, oracle, reduce_case, repo_file, source_for
from robust_inputs import expected_inputs, lane_flips
from scale_r3 import FAMILIES, backward_chain, Chunk, series, verdict
from suite_files import suite_text
from suite_stats import ledger_counts

TESTS = Path(__file__).resolve().parent
BUILD = TESTS.parent / "builds/LuauDecompiler_v17_wip.luau"


class BundleAudit(unittest.TestCase):
    def run_tool(self, tool, *args):
        return subprocess.check_output(
            [sys.executable, TESTS.parent / "bundle" / (tool + ".py"), *args], text=True)

    def compare(self, tool, base, new, *args):
        with TemporaryDirectory() as tmp:
            before, after = Path(tmp) / "before.luau", Path(tmp) / "after.luau"
            before.write_text(base)
            after.write_text(new)
            return self.run_tool(tool, "--diff", before, after, "--markdown", *args)

    def test_nested_sizes(self):
        base = """do (function(...) --------------------
-- Opcodes
local function grow(x)
    return x
end
do (function(...) --------------------
-- Instruction classification
local function split(x)
    x += 1
    x += 2
    return x
end
print(split(grow(1)))
end)(...) end end)(...) end
"""
        new = base.replace("local function grow(x)", "local y = 2\nlocal function grow(x)\n    x += y")
        new = new.replace("    x += 1\n    x += 2\n    return x",
                          "    local function helper()\n        return x + 3\n    end\n    return helper()")
        output = self.compare("fn_sizes", base, new, "--min", "1")
        self.assertIn("| bytecode:grow | 2 -> 3 (+1) | 2 -> 3 (+1) |", output)
        self.assertIn("| analysis:split | 4 -> 5 (+1) | 4 -> 3 (-1) |", output)
        self.assertIn("| analysis:split > helper | 0 -> 2 (+2) | 0 -> 2 (+2) | added |", output)
        self.assertIn("| bytecode | 1 -> 2 (+1) |", output)

    def test_callback_sharing(self):
        base = """local function fmtString(x)
    local function callback() return 1 end
    return callback
end
return fmtString
"""
        new = base.replace("return 1", "x += 1 return x")
        output = self.compare("closure_audit", base, new)
        optimized = output.split("Closure sharing (O0g2)")[0]
        self.assertIn("Closure sharing (O2g1)", optimized)
        self.assertIn("Potential DUPCLOSURE -> NEWCLOSURE: callback", optimized)
        self.assertIn("callback nups=1 CAPTURE REF", optimized)
        self.assertIn("cached callback counts changed", optimized)
        hoisted = "local function callback() return 1 end\nlocal function fmtString(x) return callback end\nreturn fmtString"
        output = self.compare("closure_audit", new, hoisted)
        self.assertIn("NEWCLOSURE decrease", output)
        self.assertNotIn("Potential", output)

    def test_capture_only_change(self):
        base = """local function outer(x)
    local function callback() return x end
    return callback
end
return outer
"""
        output = self.compare("closure_audit", base, base.replace("return x", "x += 1 return x"))
        for config in ("O2g1", "O0g2"):
            self.assertIn(f"Net non-wrapper delta ({config}): DUP +0, NEW +0.", output)
        self.assertEqual(output.count("closure captures or target changed | callback nups=1 CAPTURE REF"), 2)

    def test_callback_cache_removed(self):
        base = """local runsShared
local function lateCopyHazard()
    local runs = runsShared
    if not runs then
        function runs() return 1 end
        runsShared = runs
    end
    return runs
end
return lateCopyHazard
"""
        new = """local function lateCopyHazard()
    local function runs() return 1 end
    return runs
end
return lateCopyHazard
"""
        output = self.compare("closure_audit", base, new)
        unoptimized = output.split("Closure sharing (O0g2)")[1]
        self.assertIn("| main:lateCopyHazard | 0 -> 0 (+0) | 1 -> 1 (+0) | callback cache removed: runsShared |",
                      unoptimized)

    def test_extracted_callback(self):
        base = """local function outer(x)
    local function callback() return 1 end
    return callback
end
return outer
"""
        new = """local function helper(x)
    local function callback() x += 1 return x end
    return callback
end
local function outer(x, make) return make(x) end
return outer, helper
"""
        output = self.compare("closure_audit", base, new)
        self.assertEqual(output.count("| main:helper | 0 -> 0 (+0) | 0 -> 1 (+1) | added function with NEWCLOSURE"), 2)
        optimized, unoptimized = output.split("Net non-wrapper delta (O0g2):")
        self.assertIn("Potential module-level DUPCLOSURE -> NEWCLOSURE: callback", optimized)
        self.assertIn("Net non-wrapper delta (O2g1): DUP -1, NEW +1.", optimized)
        # O0 already uses NEWCLOSURE in outer, so the move is neutral.
        self.assertIn("DUP +0, NEW +0.", unoptimized)
        self.assertNotIn("Potential", unoptimized)
        reverse = self.compare("closure_audit", new, base)
        self.assertIn("1 -> 0 (-1) | removed function with NEWCLOSURE", reverse)
        self.assertNotIn("Potential", reverse)

    def test_bundle_self_diff(self):
        for tool, expected in (("fn_sizes", "No function-size or wrapper-budget changes."),
                               ("closure_audit", "No closure-sharing changes at O2g1 or O0g2.")):
            self.assertEqual(self.run_tool(tool, "--diff", BUILD, BUILD).strip(), expected)
        output = self.run_tool("fn_sizes", BUILD, "--markdown")
        budgets = output.split("Wrapper budgets (O0g2)")[1]
        self.assertCountEqual(re.findall(r"^\| (.+?) \| \d+ ", budgets, re.M),
                              ["(bundle main chunk)", "bytecode", "analysis", "expr", "lifter", "evalorder",
                               "boolsimp", "valueregions", "deinline", "blocks", "structurer", "naming",
                               "funcctx", "printer", "driver", "dispatch"])


class ShapeWalk(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Instrument the bundled implementation in memory, not the shipping printer.
        src = BUILD.read_text()
        for marker, extra in (
            ("local FuncCtx = {}", "Decompiler.ctx = FuncCtx"),
            ("local Printer = {}", "Decompiler.printer = Printer; Decompiler.lifter = Lifter"),
            ("while c do\n\t\tif c.frozenRoot then", "Decompiler.visits += 1"),
            ("function FuncCtx:closureIndex()", "Decompiler.visits += 1"),
            ("if at.rootSelf == nil then", "Decompiler.loops += 1"),
            ("for ci, cap in ev.c.caps do", "Decompiler.captures += 1"),
            ("function Printer:shapePrepass(p, fctx, stmts, onlyItems)",
             "Decompiler.shapeOrder, Decompiler.shapeSteps = {}, 0"),
            ("for _, n in order do", "table.insert(Decompiler.shapeOrder, n)"),
            ("local x = flat[m]", "if not scanNested then Decompiler.shapeSteps += 1 end"),
        ):
            if src.count(marker) != 1:
                raise AssertionError(f"missing or ambiguous probe anchor: {marker}")
            src = src.replace(marker, marker + "\n" + extra, 1)
        cls.vm = H.pluau.Lua()
        cls.vm.globals().set("D", cls.vm.load_chunk(src, name="=shape-probe")()[0])

    def test_sibling_frozen_name_scaling(self):
        measure = self.vm.load_chunk("""
            local depth = ...
            local P, C = D.printer, D.ctx
            local method = {id = 1, code = {}, k = {}, p = {}, ast = {}, numparams = 1, debugname = "put",
                locvars = {{reg = 0, startpc = 0, name = "self"}}, upvalnames = {[0] = "outer"}}
            local printer = P.new({protos = {method}}, {})
            D.visits = 0
            local seen, nodes = {}, 0
            local function count(root)
                if seen[root] then return end
                seen[root] = true
                nodes += 1
                for _, child in root do
                    if type(child) == "table" then count(child) end
                end
            end
            local function wrapper(parent)
                local ctx = C.new(printer, {id = 0, code = {}}, parent, {[0] = "self"})
                ctx:pushScope()
                ctx.upByVal = {[0] = true}
                return ctx
            end
            for branch = 1, 2 do
                local ctx = wrapper(nil)
                for i = 1, depth do
                    local name = "f" .. i
                    assert(not ctx:isTaken(name) and ctx:canShadow(name, true))
                    ctx.seq = 1
                    ctx:bindClosure({bindPc = 1}, ctx:declare(1, name))
                    local before = P.frozenCtx(ctx)
                    ctx.seq = 2
                    ctx:bindClosure({bindPc = 2}, ctx:declare(2, "later"))
                    local after = P.thawCtx(P.frozenCtx(ctx))
                    local frozen = P.thawCtx(before)
                    assert(after.upSet == frozen.upSet and after:isTaken("later"))
                    assert(not frozen:isTaken("later") and not frozen.closureVars[2])
                    ctx = wrapper(frozen)
                    assert(ctx:isTaken("f1") and not ctx:canShadow("f1", true))
                    assert(ctx:canShadow("later", true))
                    count(frozen.frozenRoot)
                    count(frozen.closureRoot)
                end
                ctx:declare(0, "o")
                local closure = {t = "closure", proto = 1, caps = {{kind = "up", i = 0}}}
                local target = {t = "index", obj = {t = "reg", r = 0}, key = {t = "k", kind = "string", v = "put"}}
                local rec = printer:shapeDry({{t = "assign", targets = {target}, values = {closure}, pc = 0}}, ctx)
                assert(rec and rec.aliasUp[closure] and rec.aliasUp[closure][0])
                while ctx.parent do
                    ctx = ctx.parent
                    assert(next(ctx.counts) == nil and not ctx.takenMemo)
                end
            end
            return nodes, D.visits
        """)
        small, large = measure(20), measure(40)
        for low, high in zip(small, large):
            self.assertGreater(low, 0)
            self.assertLessEqual(high, 3 * low)

    def test_root_capture_and_loop_visits(self):
        probe = self.vm.load_chunk("""
            local P = D.printer
            local p, ctx, cache = {}, {upNames = {}}, {}
            local node = {t = "closure", caps = {}}
            local st = {t = "assign", values = {node}, targets = {{t = "index"}}}
            local body = {st}
            local n = 32
            for i = 1, n do
                node.caps[i] = {kind = "reg", r = i}
                body = {{t = "fornum", reg = i + n, body = body}}
            end
            local loops = P.shapeLoopsOf(body)[st]
            D.captures, D.loops = 0, 0
            local printer = {shapeUpvalResolve = function() return false end}
            for r = 1, n do
                local ev = P.eventsFor(cache, 1, st)[1]
                assert(P.captureRegs(ev, p, loops, ctx, cache)[r][1] == r)
                assert(not P.shapeNestedEvents(printer, p, st, 1, r, cache, {}, {}, {}, function() end,
                    {100}, nil, nil, loops, nil, nil, true, nil, ctx))
            end
            return D.captures, D.loops
        """)
        self.assertEqual(tuple(probe()), (32, 32))

    def test_multitarget_upvalue_store_order(self):
        # Source multiple returns may lower through register temporaries.
        # Exercise the two indexed targets in one statement independently.
        probe = self.vm.load_chunk("""
            local q = {code = {}}
            local chunk = {protos = {[0] = q}}
            local lift = D.lifter.new(chunk, q, "main")
            local function target(up, key)
                return {t = "index", obj = {t = "upval", i = up}, key = {t = "k", kind = "number", v = key}}
            end
            lift:emit({t = "assign", targets = {target(1, 2), target(0, 1)},
                values = {{t = "call", fn = {t = "reg", r = 0}, args = {}, multret = true}}})
            q.ast = lift.stmts
            local stores = D.printer.new(chunk, {}):upvalStores(0)
            return stores[1][1].arrK, stores[0][1].arrK, stores[1][1].seq < stores[0][1].seq
        """)
        self.assertEqual(tuple(probe()), (2, 1, True))

    def test_items_prepass_ignores_old_store_marks(self):
        probe = self.vm.load_chunk("""
            local p = {code = {}}
            local printer = D.printer.new({protos = {p}}, {})
            local t = {t = "table", ntB = 2, ntAux = 0, items = {{k = {t = "k", kind = "string", v = "a"}}}}
            local r = {t = "reg", r = 0}
            local field = {t = "index", obj = r, key = {t = "k", kind = "string", v = "b"}, shapeBracket = true}
            local stmts = {
                {t = "assign", pc = 0, targets = {r}, values = {t}},
                {t = "assign", pc = 1, targets = {field}, values = {{t = "k", kind = "number", v = 1}}},
            }
            printer:shapePrepass(p, {}, stmts, true)
            return t.predLocalHash, field.shapeBracket
        """)
        self.assertEqual(tuple(probe()), (1, True))

    def test_prepass_skips_unrelated_tail(self):
        measure = self.vm.load_chunk("""
            local n = ...
            local p = {code = {{op = D.OP.CAPTURE, a = 0, b = 1}}}
            local printer = D.printer.new({protos = {p}}, {})
            local function assign(target, value)
                return {t = "assign", targets = {target}, values = {value}}
            end
            local function index(obj, key)
                return {t = "index", obj = obj, key = key}
            end
            local r, s = {t = "reg", r = 0}, {t = "reg", r = 1}
            local t = {t = "table", ntB = 0, ntAux = 1, items = {}}
            local captured = {t = "table", ntB = 0, ntAux = 0, items = {}}
            local one, g = {t = "k", kind = "number", v = 1}, {t = "global", name = "G"}
            local filled = {t = "table", ntB = 0, ntAux = 1, items = {{positional = true, v = one}}}
            local body = {}
            for i = 1, n do
                local field = index(g, {t = "k", kind = "string", v = "n"})
                table.insert(body, assign(field, {t = "bin", op = "+", l = field, r = one}))
                table.insert(body, {t = "if", cond = index(g, {t = "k", kind = "string", v = "stop"}),
                    thenB = {{t = "break"}}})
            end
            local stmts = {
                assign(r, t), assign(index(r, one), one), assign(s, captured),
                assign(g, {t = "table", items = {}}),
                assign({t = "reg", r = 2}, filled),
                {t = "while", cond = g, body = body}, assign(s, one),
            }
            printer:shapePrepass(p, {}, stmts, true)
            assert(#D.shapeOrder == 1 and D.shapeOrder[1] == 5 and D.shapeSteps == 0)
            printer:shapePrepass(p, {}, stmts)
            assert(D.shapeOrder[1] == 5 and D.shapeOrder[2] == 1 and D.shapeOrder[3] == 3)
            return #D.shapeOrder, D.shapeSteps, t.predShapeArr, captured.dgBare
        """)
        for n in (250, 500):
            with self.subTest(n=n):
                self.assertEqual(tuple(measure(n)), (3, 1, 1, False))

    def test_prepass_continuation_cap(self):
        probe = self.vm.load_chunk("""
            -- Force the web fallback: pc 2 reassigns pc 1's local; pc 3 starts a new one.
            local p = {code = {}, webOf = function(pc) return pc == 2 and 1 or pc end,
                websSequential = function(a, b) return a < b end, webSpan = function(w) return w, w end}
            local printer = D.printer.new({protos = {p}}, {})
            function printer:shapeDry() return nil end
            local ctx = {defsWithin = function() return true end}
            local one = {t = "k", kind = "number", v = 1}
            local function write(pc, value)
                return {t = "assign", pc = pc, targets = {{t = "reg", r = 0}}, values = {value}}
            end
            local function predict(count, shadow, after)
                local t = {t = "table", ntB = 0, ntAux = 1, items = {}}
                local stmts = {write(1, t)}
                local tail = stmts
                if shadow then
                    tail = {write(3, one)}
                    table.insert(stmts, {t = "if", cond = one, thenB = tail, s = 3, m = 4})
                else
                    table.insert(stmts, write(2, one))
                end
                if after then table.insert(stmts, after) end
                for i = 1, count do table.insert(tail, {t = "comment"}) end
                printer:shapePrepass(p, ctx, stmts)
                return t.predUnmodeled
            end
            assert(predict(500, false, write(3, one)) == false)
            assert(predict(500, false, {t = "fornum", reg = 2, body = {}}) == false)
            assert(predict(500, false, {t = "forin", regs = {3}, body = {}}) == false)
            assert(predict(500, false, {t = "cglocal", r = 0}) == false)
            return predict(399), predict(400), predict(500, true), predict(500, true, {t = "comment"})
        """)
        self.assertEqual(tuple(probe()), (False, True, False, True))


class HarnessExecution(unittest.TestCase):
    def test_mixed_table_reservation(self):
        from bundle.luaubc import OP

        # Give empty literals the input capacities directly, without any
        # placeholder stores. Compare both the printed operands and the VM
        # trace, including iteration before and after a boundary insertion.
        sizes = range(1, 33)
        src = """
local function observe(t, n)
    print(#t, rawlen(t), next(t))
    t.kind = 1
    t.h = 2
    t.level = 3
    for k in pairs(t) do print(k) end
    t[n] = 1
    t[n + 1] = 2
    print(#t, rawlen(t))
    for k in pairs(t) do print(k) end
end
""" + "\n".join(f"observe({{}}, {aux})" for aux in sizes)
        dec = H.Decompiler(str(BUILD))
        probe, offsets = H.code_offsets(BUILD.read_text())
        for o in range(3):
            bc = H.compile_src(src, o, 1)
            sites = [k for k in offsets(bc) if bc[k] == OP["NEWTABLE"]]
            self.assertEqual(len(sites), len(sizes))
            for b in range(1, 9):
                with self.subTest(O=o, B=b):
                    control = bytearray(bc)
                    for k, aux in zip(sites, sizes):
                        control[k + 2] = b
                        control[k + 4:k + 8] = aux.to_bytes(4, "little")
                    status, detail, text = H.check(dec, src, o, 1, bc=bytes(control))
                    self.assertEqual(status, "pass", detail)
                    printed = Chunk(H.compile_src(text, o, 1))
                    actual = [(size, aux) for p in printed.protos for _, op, _, size, _, _, aux in p.code
                              if op == OP["NEWTABLE"]]
                    self.assertEqual(actual, [(b, aux) for aux in sizes])

    def test_split_table_seed_traces(self):
        dec = H.Decompiler(str(BUILD))
        dispatch = H.Decompiler(str(BUILD), ", forceDispatch=true")
        probe, offsets = H.code_offsets(BUILD.read_text())
        for gen, seeds in ((fuzz_r5.gen, (2313521, 2312921, 2301225, 3113865, 3115969)),
                           (fuzz_r10.gen, (151, 168, 10643, 182, 1000830))):
            for seed in seeds:
                src = gen(seed)
                for o, g in H.CONFIGS:
                    bc = H.compile_src(src, o, g)
                    for mode, decompiler, encoded in (("normal", dec, bc), ("forced", dispatch, bc),
                                                      ("roblox", dec, H.roblox_encode(bc, offsets(bc)))):
                        with self.subTest(seed=seed, O=o, g=g, mode=mode):
                            status, detail, _ = H.check(decompiler, src, o, g, bc=bc, decomp_input=encoded)
                            self.assertEqual(status, "pass", detail)

    def check_identity(self, src, expected):
        for o, g in ((1, 1), (2, 2)):
            with self.subTest(expected=expected, O=o, g=g):
                ok, trace, _ = H.run_program(src, o, g)
                self.assertTrue(ok, trace)
                self.assertEqual(trace, expected + "\n=> RET 0: ")

    def test_loop_closure_identity(self):
        body = """
local u = {}
for i = 1, 2 do u[i] = function() return k() end end
print(rawequal(u[1], u[2]))
"""
        self.check_identity("local function k() return 1 end" + body, "true")
        self.check_identity("local k; k = function() return 1 end" + body, "false")

    def test_factory_closure_identity(self):
        src = """
local function helper(v)
    local w = v + 1
    return w
end
local function mk() return function(x) local y = helper(x) return y end end
local a, b = mk(), mk()
print(rawequal(a, b), a == b, a(1))
"""
        self.check_identity(src, "true\ttrue\t2")
        self.check_identity(src.replace("local function helper", "local helper\nfunction helper"), "false\tfalse\t2")

    def test_r5_closure_sharing(self):
        shared = 0
        for seed in range(2_000_005, 2_000_005 + 8 * 40, 8):
            self.assertIs(fuzz_r5.family_for(seed), fuzz_r5.closure_sharing)
            src = fuzz_r5.gen(seed)
            for o, g in ((1, 1), (2, 2)):
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\n=> RET 0: "), trace)
                    shared += trace.startswith("true\t")
        self.assertGreater(shared, 1)

    def test_r5_closure_sharing_r23(self):
        self.assertIs(fuzz_r5.family_for(2_000_005), fuzz_r5.closure_sharing)
        shared = {"loop": 0, "factory": 0}
        fresh = 0
        for seed in range(fuzz_r5.ROUND3_START + 5, fuzz_r5.ROUND3_START + 5 + 8 * 40, 8):
            self.assertIs(fuzz_r5.family_for(seed), fuzz_r5.closure_sharing_r23)
            src = fuzz_r5.gen(seed)
            shape = "factory" if "function M.make()" in src else "loop"
            for o, g in ((1, 1), (2, 2)):
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\n=> RET 0: "), trace)
                    if o == 2:
                        shared[shape] += trace.startswith("true\t")
                        fresh += trace.startswith("false\t")
        self.assertGreaterEqual(sum(shared.values()), 15, shared)
        self.assertGreater(min(shared.values()), 0, shared)
        self.assertGreaterEqual(fresh, 2)

    def test_global_mutation(self):
        src = """
math.floor, math.abs, string.format, string.gsub, table.concat, table.pack = nil
math, string, table = {}, {}, {}
tostring, type, select, pcall = nil
setmetatable(_G, { __index = function(_, k) error("unexpected global read: " .. k) end })
print(1, "ok", true, nil, 1.5)
"""
        for ending, expected in (('return 2, nil, "done", false, 0.5', "RET 5: 2, nil, done, false, 0.5"),
                                 ('error("boom")', "ERROR: boom")):
            with self.subTest(ending=ending):
                ok, trace, _ = H.run_program(src + ending)
                self.assertTrue(ok, trace)
                self.assertEqual(trace, "1\tok\ttrue\tnil\t1.5\n=> " + expected)

    def test_module_environment(self):
        from modules import harness_ck

        module = H.compile_src("getfenv(2).math = { value = 42 }", 1, 1)
        chunk = H.compile_src('local original = math; require("swap"); print(math.value, _G.math == original)', 1, 1)
        with patch.dict(harness_ck.MODULES, {"swap": module}, clear=True):
            ok, trace = harness_ck.run_bytecode_ck(chunk)
        self.assertTrue(ok, trace)
        self.assertEqual(trace, "42\ttrue\n=> RET 0: ")


class WorkflowTools(unittest.TestCase):
    def test_generator_workflow_options(self):
        generators = list(hunt_r1.GENERATORS)
        for workflow, expected in (("hunt", generators), ("reduce", ["suite", *generators])):
            with self.subTest(workflow=workflow):
                text = (TESTS.parent / f".github/workflows/{workflow}.yml").read_text()
                match = re.search(r"^      generator:\n(?:        .*\n)*?        options: \[(.*)\]$", text, re.M)
                self.assertIsNotNone(match, "generator options not found")
                self.assertEqual(match[1].split(", "), expected)
        for name in generators:
            with self.subTest(generator=name):
                self.assertTrue((TESTS / f"{name}.py").is_file())
                self.assertIn(name, GENERATOR_SEEDS)

    def test_pr_gate_groups(self):
        common = [f"suite_{i}" for i in range(8)] + ["seeds", "style", "style_forced", "modules", "frames_f0b", "fbcount"]
        robust = [f"robust_{i}" for i in range(4)]
        for draft, count, lanes in ((False, 8, 1), (True, 2, 1), (False, 8, 8)):
            with self.subTest(draft=draft, lanes=lanes):
                env = dict(os.environ, BUILD="builds/LuauDecompiler_v17_wip.luau", TAG="pr",
                           FROZEN="", KNOWN="tests/known/v17_wip.txt", SUITE_SHARDS="8",
                           ROBUST_SHARDS="24", ROBUST_SUBSET="4", ROBUST="false" if draft else "true",
                           FUZZ1="0" if draft else "5000:200", FUZZ2="0" if draft else "350:100",
                           FUZZ3B="0", FUZZ3A2="0", SKIP="stress" if draft else "")
                env.pop("ROBUST_LANES", None)
                if lanes > 1:
                    env["ROBUST_LANES"] = str(lanes)
                plan = json.loads(subprocess.check_output(
                    ["bash", ".github/gate.sh", "--list-parts", "--groups", str(count)],
                    cwd=Path(__file__).resolve().parents[1], env=env))
                groups = [group["parts"].split(",") for group in plan["groups"]]
                workers = robust if lanes == 1 else [f"{s}_lane_{i}" for s in robust for i in range(lanes)]
                expected = common if draft else common + workers + ["stress", "fuzz_r1_5000", "fuzz_r1_5100", "fuzz_r2_350"]
                self.assertEqual(len(groups), count)
                self.assertCountEqual([part["name"] for part in plan["parts"]], expected)
                self.assertCountEqual([part for group in groups for part in group], expected)
                if lanes > 1:
                    for i, group in enumerate(groups):
                        self.assertEqual(group[:4], [f"{s}_lane_{i}" for s in robust])
                elif not draft:
                    for shard in robust:
                        self.assertIn([shard], groups)

    def test_robust_lane_offsets(self):
        with TemporaryDirectory() as tmp:
            suite = Path(tmp) / "small.luau"
            suite.write_text('--== both\nreturn 1\n--== plain\n--@ modes: forced\nreturn "hello"\n'
                             '--== encoded\n--@ modes: roblox\nreturn "' + "a" * 50000 + '"\n')
            variants, points = check_shard(BUILD, suite, "0/1")
            expected, _ = expected_inputs(H.load_cases(suite), 8)
            self.assertEqual(variants, 12)
            self.assertEqual(points, expected[1])

    def test_robust_lane_mutations(self):
        original = random.Random(1234)
        streams = [random.Random(1234) for _ in range(8)]
        for source in (bytes(range(70)), bytes(range(201)), b"short"):
            expected = []
            for _ in range(30):
                b = bytearray(source)
                for _ in range(original.randint(1, 4)):
                    b[original.randrange(1, len(b))] = original.randrange(256)
                expected.append(bytes(b))
            for lane, rng in enumerate(streams):
                self.assertEqual(list(lane_flips(rng, source, 300, lane, 8)), expected[lane::8])
                self.assertEqual(rng.getstate(), original.getstate())

    def test_r7_reference(self):
        seeds = range(20 * len(fuzz_r7.FAMILIES))
        for seed in seeds:
            src = source_for("", "", "fuzz_r7", seed)
            self.assertEqual(src, fuzz_r7.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\nmain\ttrue\n=> RET 0: "), trace[-200:])
                    self.assertNotRegex(trace, r"(?:table|function): 0x[0-9a-fA-F]+")
        print(f"fuzz_r7 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r6_reference(self):
        seeds = range(20 * len(fuzz_r6.FAMILIES))
        for seed in seeds:
            src = source_for("", "", "fuzz_r6", seed)
            self.assertEqual(src, fuzz_r6.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertTrue(trace.endswith("\n=> RET 0: "), trace[-200:])
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r6 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")

    def test_scaling_final_rounds(self):
        for screen, initial in ((True, 0.5), (False, 2), (False, 1.5)):
            with self.subTest(screen=screen, initial=initial):
                order = []

                def runner(index):
                    times = iter([0, 0.25, 0.25, 0.25, 0, 0.5, 0.5, 0.5, 0] +
                                 [initial] * 3 + [1] * 5 + [0.375 + index / 8])

                    def run(bc):
                        order.append(index)
                        return next(times), b"output"

                    return Mock(run=run)

                points = series("straight", 2, 0, [runner(0), runner(1)], screen)["points"]
                self.assertEqual([p["n"] for p in points], [256, 512, 1024])
                short = [0, 1, 0, 1, 1, 0, 0, 1]
                self.assertEqual(order, short * 3 + [1, 0, 0, 1] * 3)
                for i, build in enumerate(points[-1]["builds"]):
                    self.assertEqual(build["samples"], [initial] * 3 + [1] * 5 + [0.375 + i / 8])
                    self.assertEqual(build["cpu_ratio"], (0.75, 1)[i])
        # Slow builds (> 10 s after three rounds) skip extra refinement while fast builds still take all nine samples.
        mixed_speed = [Mock(run=Mock(side_effect=[(0, b"a"), (11, b"a"), (12, b"a"), (13, b"a")])),
                       Mock(run=Mock(side_effect=[(0, b"a"), *[(0.5, b"a")] * 8, (0.4, b"a")]))]
        builds, final = scale_r3.measure(mixed_speed, b"", True, None)
        self.assertTrue(final)
        self.assertEqual([len(b["samples"]) for b in builds], [3, 9])
        self.assertEqual([b["cpu"] for b in builds], [11, 0.4])
        # When every build exceeds 10 s, skip extra refinement for all of them.
        all_slow = [Mock(run=Mock(side_effect=[(0, b"a"), (11, b"a"), (12, b"a"), (13, b"a")])),
                    Mock(run=Mock(side_effect=[(0, b"a"), (10.5, b"a"), (11, b"a"), (12, b"a")]))]
        builds, final = scale_r3.measure(all_slow, b"", True, None)
        self.assertTrue(final)
        self.assertEqual([len(b["samples"]) for b in builds], [3, 3])
        self.assertEqual([b["cpu"] for b in builds], [11, 10.5])

    def test_scaling_family_configs(self):
        args = ["scale_r3.py", "--base", "base", "--candidates", "copy", "--families", "straight,deinline_methods"]
        build = {"spec": "test", "commit": "test", "sha256": "same"}
        with (TemporaryDirectory() as tmp, chdir(tmp), patch("sys.argv", args),
              patch("scale_r3.resolve", return_value=(build, b"")), patch("scale_r3.Runner") as runner):
            runner.return_value.run.return_value = (2, b"output")
            scale_r3.main()
            shard = Path("scale-0.json")
            data = json.loads(shard.read_text())
            rows = data["rows"]
            self.assertEqual([(r["family"], r["config"]) for r in rows],
                             [("straight", "O2g0"), ("straight", "O1g2"),
                              ("deinline_methods", "O2g1"), ("deinline_methods", "O2g2")])
            self.assertEqual(scale_r3.report([shard]), 0)
            # Verify series() records distinct serialized bytecode length and instruction word count.
            for row in rows:
                fam = FAMILIES[row["family"]]
                opt, dbg = int(row["config"][1]), int(row["config"][3])
                last = row["points"][-1]
                bc = H.compile_src(fam.source(last["n"]), opt, dbg)
                self.assertEqual(last["bytecode"], len(bc))
                self.assertEqual(last["code_words"], sum(p.sizecode for p in Chunk(bc).protos))
                self.assertNotEqual(last["code_words"], last["bytecode"])
            # Verify series() also counts code_words after backward_chain on du.
            stub = [Mock(run=Mock(return_value=(2, b"out"))), Mock(run=Mock(return_value=(2, b"out")))]
            du_pt = series("du", 2, 0, stub, screen=True)["points"][0]
            du_bc = backward_chain(H.compile_src(FAMILIES["du"].source(du_pt["n"]), 2, 0), du_pt["n"])
            self.assertEqual(du_pt["bytecode"], len(du_bc))
            self.assertEqual(du_pt["code_words"], sum(p.sizecode for p in Chunk(du_bc).protos))
            self.assertNotEqual(du_pt["code_words"], du_pt["bytecode"])
            # Legacy shards without code_words must fail schema validation clearly instead of KeyError.
            legacy = Path("legacy.json")
            legacy_data = json.loads(shard.read_text())
            del legacy_data["rows"][0]["points"][0]["code_words"]
            legacy.write_text(json.dumps(legacy_data))
            with self.assertRaisesRegex(ValueError, "code_words"):
                scale_r3.report([legacy])
            # Mixed shards (one valid, one legacy) must also fail clearly.
            shard0 = Path("mix-0.json")
            shard1 = Path("mix-1.json")
            shard0.write_text(json.dumps({**data, "rows": data["rows"][:2]}))
            mixed_rows = json.loads(shard.read_text())["rows"][2:]
            del mixed_rows[0]["points"][-1]["code_words"]
            shard1.write_text(json.dumps({**data, "rows": mixed_rows}))
            with self.assertRaisesRegex(ValueError, "code_words"):
                scale_r3.report([shard0, shard1])

    def test_scaling_verdict(self):
        def check(times, sizes=(1, 2, 4), name="straight", base_sizes=(1, 2, 4), source=(1, 2, 4),
                  code_words=(1, 2, 4)):
            points = [{"source": text, "code_words": words,
                       "builds": [{"cpu": base, "bytes": ref},
                                  {"cpu": cpu, "bytes": size, "equal": size == ref}]}
                      for base, cpu, size, ref, text, words in zip((1, 2, 4), times, sizes, base_sizes, source, code_words)]
            return verdict(points, 1, FAMILIES[name])[:2]

        self.assertEqual(check((1, 2, 4.4)), ("PASS", []))
        self.assertEqual(check((1.2, 2.4, 4.8)), ("FAIL", ["time"]))
        self.assertEqual(check((0.75, 2, 4)), ("PASS", []))
        self.assertEqual(check((0.75, 2, 4.3)), ("FAIL", ["slope"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn"), ("FAIL", ["bytes-slope", "bytes"]))
        self.assertEqual(check((1, 2, 4), (1, 4, 16), "dn", (1, 4, 16)), ("XFAIL", ["bytes"]))
        self.assertEqual(check((1, 2, 4), name="dn"), ("XPASS", []))
        self.assertEqual(check((1, 4, 16), name="dn"), ("FAIL", ["slope", "time", "class"]))
        # Crossing JUMPX raises code_words p to ~1.30, raising the CPU limit to code_words_p + 0.15 (~1.45).
        cw_jumpx = (100, 200, 605)
        for last_cpu, reasons in ((7.3, []), (7.6, ["class"])):
            times = (1, 2.4, last_cpu)
            points = [{"source": s, "code_words": words,
                       "builds": [{"cpu": t, "bytes": s}, {"cpu": t, "bytes": s, "equal": True}]}
                      for t, s, words in zip(times, (1, 2, 4), cw_jumpx)]
            self.assertEqual(verdict(points, 1, FAMILIES["guards"], identical=True)[:2],
                             ("FAIL" if reasons else "PASS", reasons))
        # Debug-table bloat (large bytecode bytes, linear code_words) must NOT raise the CPU floor above 1.30.
        for last_cpu, reasons in ((6.0, []), (6.2, ["class"])):
            times = (1, 2.4, last_cpu)
            points = [{"source": s, "bytecode": bc, "code_words": s,
                       "builds": [{"cpu": t, "bytes": s}, {"cpu": t, "bytes": s, "equal": True}]}
                      for t, s, bc in zip(times, (1, 2, 4), (100, 200, 700))]
            self.assertEqual(verdict(points, 1, FAMILIES["many_captured"], identical=True)[:2],
                             ("FAIL" if reasons else "PASS", reasons))
        # A quadratic source (p 2.0) raises the output-byte limit to 2.05: p 2.04 passes, p 2.06 fails.
        for size, reasons in ((1690, []), (1740, ["bytes"])):
            sizes = (100, 400, size)
            self.assertEqual(check((1, 2, 4), sizes, base_sizes=sizes, source=(100, 400, 1600)),
                             ("FAIL" if reasons else "PASS", reasons))

        for base, candidate, reasons in (
            ((300, 612, 1272), (204, 486, 1110), []),
            ((300, 600, 1200), (200, 500, 1130), []),
            ((300, 600, 1200), (200, 500, 1131), ["bytes-slope"]),
            ((10000, 20000, 40000), (100, 400, 1600), ["bytes-slope", "bytes"]),
            ((1000, 2000, 4000), (1000, 2600, 6760), ["bytes-slope", "bytes"]),
            ((100, 100, 100), (50, 60, 80), ["bytes-slope"]),
            ((120, 110, 100), (100, 110, 120), ["bytes-slope"]),
        ):
            with self.subTest(base=base, candidate=candidate):
                self.assertEqual(check((1, 2, 4), candidate, base_sizes=base),
                                 ("FAIL" if reasons else "PASS", reasons))

    def test_scaling_backward_children(self):
        for config in ((2, 0), (1, 2)):
            seed = H.compile_src(FAMILIES["du"].source(128), *config)
            chunk = Chunk(backward_chain(seed, 128))
            self.assertEqual(chunk.main, 129)
            self.assertEqual([p.children for p in chunk.protos], [[]] + [[i] for i in range(129)])
            for kind, value in chunk.protos[-1].k:
                if kind == "closure":
                    self.assertEqual(value, 128)

    def test_scaling_many_captured(self):
        from bundle.luaubc import OP

        family = FAMILIES["many_captured"]
        for config in H.CONFIGS:
            with self.subTest(config=config):
                chunk = Chunk(H.compile_src(family.source(family.cap), *config))
                refs = [b for _, op, a, b, *_ in chunk.protos[chunk.main].code if op == OP["CAPTURE"] and a == 1]
                self.assertEqual(len(set(refs)), family.cap)

    def test_scaling_guards_jumpx(self):
        from bundle.luaubc import OP

        family = FAMILIES["guards"]
        for config in family.configs:
            with self.subTest(config=config):
                chunk = Chunk(H.compile_src(family.source(family.cap), *config))
                self.assertIn(OP["JUMPX"], {op for proto in chunk.protos for _, op, *_ in proto.code})

    def test_scaling_code_words_floor_tight(self):
        import math

        # Only guards@16000 (JUMPX) should raise the CPU class floor above 1.30 at cap.
        for name, family in FAMILIES.items():
            ns = []
            n = family.start
            while n <= family.cap:
                ns.append(n)
                n *= 2
            if len(ns) < 3:
                continue
            for opt, dbg in family.configs:
                with self.subTest(family=name, config=f"O{opt}g{dbg}"):
                    def words(size):
                        bc = H.compile_src(family.source(size), opt, dbg)
                        if name == "du":
                            bc = backward_chain(bc, size)
                        return sum(proto.sizecode for proto in Chunk(bc).protos)

                    p = math.log2(words(ns[-1]) / words(ns[-3])) / 2
                    if name == "guards":
                        self.assertGreater(p + 0.15, 1.30)
                    else:
                        self.assertLessEqual(p + 0.15, 1.30)

    def test_scaling_xfail_tags_documented(self):
        import ast

        def assert_tags_documented(source):
            lines = source.splitlines()
            tree = ast.parse(source)
            assigns = [node for node in tree.body
                       if isinstance(node, ast.Assign)
                       and any(isinstance(t, ast.Name) and t.id == "FAMILIES" for t in node.targets)]
            self.assertEqual(len(assigns), 1, "Expected one top-level FAMILIES dict assignment")
            families_assign = assigns[0]
            families_dict = families_assign.value
            self.assertIsInstance(families_dict, ast.Dict)

            def extract_issue(call):
                self.assertIsInstance(call, ast.Call, f"Expected Family(...) call at line {call.lineno}")
                self.assertTrue(isinstance(call.func, ast.Name) and call.func.id == "Family",
                                f"Unrecognized FAMILIES entry call at line {call.lineno}")
                self.assertFalse(any(isinstance(a, ast.Starred) for a in call.args),
                                 f"Unpacked *args not allowed on Family call at line {call.lineno}")
                self.assertFalse(any(kw.arg is None for kw in call.keywords),
                                 f"Unpacked **kwargs not allowed on Family call at line {call.lineno}")
                kw_issues = [kw.value for kw in call.keywords if kw.arg == "issue"]
                pos_issue = call.args[3] if len(call.args) >= 4 else None
                self.assertLessEqual(len(kw_issues) + int(pos_issue is not None), 1,
                                     f"Duplicate issue argument at line {call.lineno}")
                arg = kw_issues[0] if kw_issues else pos_issue
                if arg is None:
                    return None
                if isinstance(arg, ast.Constant) and (
                        arg.value is None or (isinstance(arg.value, int) and not isinstance(arg.value, bool))):
                    return arg.value
                self.fail(f"Unrecognized dynamic issue expression at line {call.lineno}")

            def check_comment(lineno, issue, label):
                self.assertGreaterEqual(lineno, 2, f"{label} (#{issue}) missing preceding comment line")
                prev = lines[lineno - 2].strip()
                token = rf"(?<!\d)#{issue}(?!\d)"
                self.assertTrue(prev.startswith("#") and re.search(token, prev),
                                f"{label} (#{issue}) needs an explanatory comment with exact #{issue} immediately above it")
                body = re.sub(r"^[#\s:-]+|[\s:-]+$", "", re.sub(token, "", prev))
                self.assertGreater(len(body), 10,
                                   f"{label} (#{issue}) comment must explain why the tag stays")

            seen_issues = set()
            visited_family_calls = set()
            for key, value in zip(families_dict.keys, families_dict.values):
                if key is not None:
                    self.assertTrue(isinstance(key, ast.Constant) and isinstance(key.value, str),
                                    f"Expected literal string family key at line {key.lineno}")
                    issue = extract_issue(value)
                    visited_family_calls.add(id(value))
                    if issue is not None:
                        check_comment(key.lineno, issue, key.value)
                        seen_issues.add(issue)
                else:
                    self.assertIsInstance(value, ast.DictComp,
                                          f"Unrecognized unpacked expression in FAMILIES at line {value.lineno}")
                    issue = extract_issue(value.value)
                    visited_family_calls.add(id(value.value))
                    if issue is not None:
                        check_comment(value.lineno, issue, f"dictcomp@{value.lineno}")
                        seen_issues.add(issue)

            # Enforce single-dictionary convention across the entire module: reject any Family(...)
            # call outside FAMILIES, any reference to Family outside its class definition and those
            # visited calls, and any mutation/rebinding of FAMILIES (subscript, .update(), |=, etc.).
            visited_family_names = {id(node.func) for node in ast.walk(families_dict)
                                    if isinstance(node, ast.Call) and id(node) in visited_family_calls}
            assign_target_ids = {id(t) for t in families_assign.targets}
            for node in ast.walk(tree):
                if isinstance(node, ast.Name) and node.id == "Family":
                    self.assertIn(id(node), visited_family_names,
                                  f"Unexpected Family reference outside FAMILIES dict at line {node.lineno}")
                elif isinstance(node, ast.Name) and node.id == "FAMILIES":
                    if not isinstance(node.ctx, ast.Load):
                        self.assertIn(id(node), assign_target_ids,
                                      f"Unexpected FAMILIES write/rebinding at line {node.lineno}")
                elif isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id == "FAMILIES":
                    self.assertIsInstance(node.ctx, ast.Load,
                                          f"Unexpected FAMILIES subscript mutation at line {node.lineno}")
                elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "FAMILIES":
                    self.assertIn(node.attr, {"items", "keys", "values", "get"},
                                  f"Unexpected FAMILIES attribute access '.{node.attr}' at line {node.lineno}")
            return seen_issues

        source = (TESTS / "scale_r3.py").read_text()
        allowed = {
            "de": 273,
            "dn": 41,
            "nested_functions": 95,
            **{f"inline{seed}": 64 for seed in range(5)},
            "deinline_methods": 192,
        }
        tagged = {name: family.issue for name, family in FAMILIES.items() if family.issue is not None}
        # Pin the exact allowed XFAIL tag set locally (no network/GitHub state lookup).
        self.assertEqual(tagged, allowed)
        self.assertEqual(assert_tags_documented(source), set(allowed.values()))

        # Boundary positive checks on self-contained fixtures: 11-char compact and spaced explanations pass.
        for label, fixture in (
            ("compact_11", 'FAMILIES = {\n    #95: 0123456789a\n    "a": Family(f, 1, 2, 95),\n}\n'),
            ("spaced_11", 'FAMILIES = {\n    # #95: 0123456789a\n    "a": Family(f, 1, 2, 95),\n}\n'),
        ):
            with self.subTest(positive=label):
                self.assertEqual(assert_tags_documented(fixture), {95})

        # Negative checks on self-contained fixtures: bypasses via comprehensions, argument unpacking,
        # keyword issues, issue-number prefixes, short comments, and dynamic/unrecognized forms must fail.
        for label, fixture in (
            ("split_comprehension", (
                'FAMILIES = {\n'
                '    # #64: documented explanation for first four seeds\n'
                '    **{f"inline{s}": Family(f, 1, 2, 64) for s in range(4)},\n'
                '    **{f"inline{k}": Family(f, 1, 2, 64) for k in [4]},\n'
                '}\n'
            )),
            ("overwrite_key", (
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '    **{"dn": Family(f, 1, 2, 41) for _ in [0]},\n'
                '}\n'
            )),
            ("starred_args_literal", (
                'FAMILIES = {\n'
                '    "dn": Family(*(f, 1, 2, 41)),\n'
                '}\n'
            )),
            ("starred_args_comp", (
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '    **{"dn": Family(*(f, 1, 2, 41)) for _ in [0]},\n'
                '}\n'
            )),
            ("double_star_kwargs_literal", (
                'FAMILIES = {\n'
                '    "dn": Family(f, 1, 2, **{"issue": 41}),\n'
                '}\n'
            )),
            ("double_star_kwargs_comp", (
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '    **{"dn": Family(f, 1, 2, **{"issue": 41 if i else None}) for i in [1]},\n'
                '}\n'
            )),
            ("keyword_issue_uncommented", (
                'FAMILIES = {\n'
                '    "cb": Family(f, 1, 2, issue=11),\n'
                '}\n'
            )),
            ("wrong_issue_prefix", (
                'FAMILIES = {\n'
                '    # #410: wrong issue number prefix explanation\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '}\n'
            )),
            ("compact_too_short", (
                'FAMILIES = {\n'
                '    #95: too short\n'
                '    "a": Family(f, 1, 2, 95),\n'
                '}\n'
            )),
            ("compact_boundary_10", (
                'FAMILIES = {\n'
                '    #95: 0123456789\n'
                '    "a": Family(f, 1, 2, 95),\n'
                '}\n'
            )),
            ("spaced_boundary_10", (
                'FAMILIES = {\n'
                '    # #95: 0123456789\n'
                '    "a": Family(f, 1, 2, 95),\n'
                '}\n'
            )),
            ("tab_boundary_10", (
                'FAMILIES = {\n'
                '    #95:\t0123456789\n'
                '    "a": Family(f, 1, 2, 95),\n'
                '}\n'
            )),
            ("post_dict_subscript", (
                'FAMILIES = {\n'
                '    # #64: documented explanation for first four seeds\n'
                '    **{f"inline{s}": Family(f, 1, 2, 64) for s in range(4)},\n'
                '}\n'
                'FAMILIES["inline4"] = Family(f, 1, 2, issue=64)\n'
            )),
            ("post_dict_update", (
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '}\n'
                'FAMILIES.update({"dn": Family(f, 1, 2, 41)})\n'
            )),
            ("post_dict_ior", (
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '}\n'
                'FAMILIES |= {"dn": Family(f, 1, 2, 41)}\n'
            )),
            ("family_alias_helper", (
                'def make(): return Family(f, 1, 2, 41)\n'
                'FAMILIES = {\n'
                '    # #41: documented explanation for dn\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '}\n'
            )),
            ("terse_comment", (
                'FAMILIES = {\n'
                '    # #41\n'
                '    "dn": Family(f, 1, 2, 41),\n'
                '}\n'
            )),
            ("dynamic_issue", (
                'FAMILIES = {\n'
                '    **{k: Family(f, 1, 2, 97 if k == "x" else None) for k in ("x",)},\n'
                '}\n'
            )),
            ("unrecognized_unpack", (
                'FAMILIES = {\n'
                '    **extra_families,\n'
                '}\n'
            )),
        ):
            with self.subTest(negative=label):
                with self.assertRaises(AssertionError):
                    assert_tags_documented(fixture)

    def test_suite_stats(self):
        report = subprocess.check_output([sys.executable, TESTS / "suite_stats.py"], text=True)
        lines = report.splitlines()
        for path in [TESTS / "open_bugs.luau", *TESTS.glob("regress.d/*.luau")]:
            self.assertIn(f"{len(H.load_cases(path)):5,}  {path.relative_to(TESTS)}", lines)

    def test_ledger_counts(self):
        case = dict(merge="", k_step="", producer_task="ledger", file="tests/open_bugs.luau")
        self.assertEqual(ledger_counts([
            case, dict(case, file="tests/style.luau"), dict(case, file="tests/regress.d/example.luau"),
            dict(case, producer_task="fuzz_r3b"), dict(case, producer_task="fuzz_r5"),
            dict(case, producer_task="promo_open_bugs"),
            dict(case, merge="base", k_step="base"),
        ]), (2, 1))

    def test_suite_assembly(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = ("hand_r1.luau", "hand_r2.luau", "regress.luau")
            for name in files:
                (root / name).write_bytes((Path(__file__).parent / name).read_bytes())
            legacy = b"".join((root / name).read_bytes() for name in files)
            self.assertEqual(suite_text(root).encode(), legacy)
            extra = root / "regress.d"
            extra.mkdir()
            self.assertEqual(suite_text(root).encode(), legacy)
            (extra / "002.luau").write_text("--== second_extra\nreturn 2\n")
            (extra / "001.luau").write_text("--== first_extra\nreturn 1")
            suffix = "--== first_extra\nreturn 1\n--== second_extra\nreturn 2\n"
            self.assertEqual(suite_text(root), legacy.decode() + suffix)
            self.assertEqual(suite_text(root, regress_only=True), (root / files[-1]).read_text() + suffix)
            (extra / "003.luau").write_text("--== basic_arith  \nreturn 3\n")
            with self.assertRaisesRegex(ValueError, "basic_arith.*hand_r1.*003"):
                suite_text(root)

    def test_r4_reference(self):
        start = fuzz_r4.EXTENDED_START
        seeds = [*range(60), *range(start, start + 10 * len(fuzz_r4.FAMILIES))]
        for seed in seeds:
            src = source_for("", "", "fuzz_r4", seed)
            self.assertEqual(src, fuzz_r4.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r4 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")

    def test_r5_reference(self):
        tuned = fuzz_r5.TUNED_START
        seeds = [*range(5 * len(fuzz_r5.FAMILIES)), *range(tuned, tuned + 8 * len(fuzz_r5.TUNED)),
                 *range(fuzz_r5.ROUND2_START, fuzz_r5.ROUND2_START + 8 * len(fuzz_r5.ROUND2)),
                 *range(fuzz_r5.ROUND3_START, fuzz_r5.ROUND3_START + 4 * len(fuzz_r5.ROUND3))]
        for seed in seeds:
            src = source_for("", "", "fuzz_r5", seed)
            self.assertEqual(src, fuzz_r5.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
        print(f"fuzz_r5 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs")
        for shape, count in fuzz_r5.PARAM_LIMITS.items():
            src = "\n".join(fuzz_r5.pressure_params(random.Random(count), shape, count)) + "\n"
            for o, g in H.CONFIGS:
                with self.subTest(shape=shape, count=count, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)

    def test_r8_reference(self):
        self.check_reference(fuzz_r8)

    def test_r8b_reference(self):
        self.check_reference(fuzz_r8b)

    def test_r9_reference(self):
        self.check_reference(fuzz_r9)

    def test_r10_reference(self):
        self.assertEqual(len(fuzz_r10.DISC), 130)
        seeds = [*range(1, 49), 4434]
        self.assertEqual({fuzz_r10.family_for(seed) for seed in seeds}, set(fuzz_r10.FAMILIES))
        for seed in seeds:
            src = source_for("", "", "fuzz_r10", seed)
            self.assertEqual(src, fuzz_r10.gen(seed))
            # A program that adds no table to out prints nothing.
            silent = not re.search(r"^\t?out\[#out \+ 1\] = (t|make\(\))$", src, re.M)
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertEqual(trace.startswith("\n=>"), silent, trace)
                    self.assertNotRegex(trace, r"(?:table|function|thread): 0x[0-9a-fA-F]+")
        print(f"fuzz_r10 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r10_round2_reference(self):
        base = fuzz_r10.ROUND2_START
        seeds = [*range(base + 1, base + 49), base + 58, base + 1524]
        self.assertEqual({fuzz_r10.family_for(seed) for seed in seeds}, set(fuzz_r10.ROUND2_FAMILIES))
        self.assertEqual(fuzz_r10.family_for(base + 58), "sibling")
        reassigned = fuzz_r10.gen(base + 1524)
        self.assertEqual(len(re.findall(r"^\t*t = \{\}$", reassigned, re.M)), 3)
        self.assertIn("function() return t end", reassigned)
        for seed in seeds:
            src = source_for("", "", "fuzz_r10", seed)
            self.assertEqual(src, fuzz_r10.gen(seed))
            silent = not re.search(r"^\t*out\[#out \+ 1\] = (t|u|make\(\))$", src, re.M)
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertEqual(trace.startswith("\n=>"), silent, trace)
                    self.assertNotRegex(trace, r"(?:table|function|thread): 0x[0-9a-fA-F]+")
        print(f"fuzz_r10 round 2 reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r9_predicates(self):
        lines = ["local nan = math.huge - math.huge", "for x = 1, 80 do"]
        for expected, predicates in (("true", fuzz_r9.TRUE_PREDS), ("false", fuzz_r9.FALSE_PREDS)):
            for pred in predicates:
                lines.append(f'    assert(({pred}) == {expected}, "{pred}")')
        src = "\n".join([*lines, "end"])
        for o, g in H.CONFIGS:
            with self.subTest(O=o, g=g):
                ok, trace, _ = H.run_program(src, o, g)
                self.assertTrue(ok, trace)
                self.assertIn("\n=> RET ", trace)

    def test_r9_pressure(self):
        # Exercise the widest case even if the reference seeds miss it.
        r = random.Random(0)
        with patch.object(r, "randint", side_effect=lambda lo, hi: hi):
            src = "\n".join([*fuzz_r9.PRELUDE, *fuzz_r9.limit_pressure(r)])
        probe, _ = H.code_offsets(BUILD.read_text())
        pressure = probe.load_chunk("""
            local bc = ...
            local chunk = PROBE.parseChunk(bc, {opcodeKey = false})
            local captures, readStack, stack = 0, 0, 0
            for _, p in chunk.protos do
                if p.nups > captures then
                    captures, readStack = p.nups, p.maxstack
                end
                stack = math.max(stack, p.maxstack)
            end
            return captures, readStack, stack
        """)
        for o, g in H.CONFIGS:
            with self.subTest(O=o, g=g):
                bc = H.compile_src(src, o, g)
                self.assertNotEqual(bc[:1], b"\0", bc[:200])
                captures, read_stack, stack = pressure(probe.create_string(bc))
                self.assertEqual(captures, 180)
                self.assertLess(read_stack, 20)
                self.assertLess(stack, 255)

    def test_r9_jumpx(self):
        probe, offsets = H.code_offsets(BUILD.read_text())
        jumpx = probe.load_chunk("return PROBE.OP.JUMPX")()[0]
        shapes = ("if n > 0", "while i < n", "repeat", "for k =", "for _, v in ipairs", "for _, v in pairs")
        start = time.monotonic()
        for variant, shape in enumerate(shapes):
            seed = fuzz_r9.FAMILIES.index(fuzz_r9.giant_jump) + variant * len(fuzz_r9.FAMILIES)
            src = fuzz_r9.gen(seed)
            with self.subTest(seed=seed, shape=shape):
                self.assertIn(f"\n    {shape}", src)
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, shape=shape, O=o, g=g):
                    bc = H.compile_src(src, o, g)
                    self.assertNotEqual(bc[:1], b"\0", bc[:200])
                    self.assertTrue(any(bc[k] == jumpx for k in offsets(bc)))
        print(f"fuzz_r9 JUMPX: {len(shapes)} shapes x {len(H.CONFIGS)} configs in {time.monotonic() - start:.2f}s")

    def test_roblox_encode_preserves_folded_cond_aux(self):
        # The long repeat body puts a JUMPBACK trampoline just after the until comparison.
        src = dict(H.load_cases(TESTS / "held_guards.luau"))["G10_repeat_huge"]
        bc = H.compile_src(src, 1, 0)
        self.assertNotEqual(bc[:1], b"\0", bc[:200])
        probe, offsets = H.code_offsets(BUILD.read_text())
        offs = offsets(bc)
        enc = H.roblox_encode(bc, offs)
        check_chunk = probe.load_chunk("""
            local bc, enc = ...
            local plain = PROBE.parseChunk(bc, {opcodeKey = false})
            local decoded = PROBE.parseChunk(enc, {opcodeKey = 227})
            local folded = {}
            for id, p in plain.protos do
                local q = decoded.protos[id]
                for pc, i in p.code do
                    local j = q.code[pc]
                    assert(j and j.op == i.op and j.size == i.size and j.aux == i.aux,
                        `decoded instruction differs at proto {id}, pc {pc}`)
                    if i.aux ~= nil then
                        local pos = p.codeStart + pc * 4
                        assert(bc:sub(pos + 4, pos + 7) == enc:sub(pos + 4, pos + 7),
                            `AUX changed at proto {id}, pc {pc}`)
                        if i.size > 2 then
                            assert(i.size == 4 and bc:byte(pos + 8) == PROBE.OP.JUMP
                                and bc:byte(pos + 12) == PROBE.OP.JUMPX)
                            table.insert(folded, pos - 1)
                        end
                    end
                end
            end
            return table.unpack(folded)
        """)
        folded = check_chunk(probe.create_string(bc), probe.create_string(enc))
        self.assertTrue(folded, "expected a folded conditional with AUX")
        for start in folded:
            self.assertEqual([k for k in offs if start <= k < start + 16], [start, start + 8, start + 12])

        status, detail, _ = H.check(H.Decompiler(str(BUILD)), src, 1, 0, bc=bc, decomp_input=enc)
        self.assertEqual(status, "pass", detail)

    def check_reference(self, generator):
        seeds = range(6 * len(generator.FAMILIES))
        for seed in seeds:
            src = source_for("", "", generator.__name__, seed)
            self.assertEqual(src, generator.gen(seed))
            for o, g in H.CONFIGS:
                with self.subTest(seed=seed, O=o, g=g):
                    ok, trace, _ = H.run_program(src, o, g)
                    self.assertTrue(ok, trace)
                    self.assertIn("\n=> RET ", trace)
                    self.assertFalse(trace.startswith("\n=>"), trace)
                    self.assertNotRegex(trace, r"(?:table|function|thread): 0x[0-9a-fA-F]+")
        print(f"{generator.__name__} reference: {len(seeds)} seeds x {len(H.CONFIGS)} configs", flush=True)

    def test_r4_detects_wrong_addition(self):
        build = Path("builds/LuauDecompiler_v17_wip.luau")
        changed = Path(".scratch/r4-wrong-addition.luau")
        changed.parent.mkdir(exist_ok=True)
        text = build.read_text()
        for op in ("ADD", "ADDK"):
            text = text.replace(f'[OP.{op}] = "+"', f'[OP.{op}] = "-"', 1)
        changed.write_text(text)
        original = H.Decompiler(build)
        control = H.Decompiler(changed)
        for seed in (500001, 500002, 500003):
            src = fuzz_r4.gen(seed)
            with self.subTest(seed=seed):
                status, detail, _ = H.check(original, src, 0, 2)
                self.assertEqual(status, "pass", detail)
                status, detail, _ = H.check(control, src, 0, 2)
                self.assertEqual(status, "mismatch", detail)
                print(f"fuzz_r4 {seed} {fuzz_r4.family_for(seed).__name__} O0g2: pass -> {status}")

    def test_hunt_ranges_and_findings(self):
        groups = partition("5000:5", 2)
        self.assertEqual([n for item in groups for n in range(item["start"], item["start"] + item["count"])],
                         list(range(5000, 5005)))
        with self.assertRaises(ValueError):
            partition("5000:5", 9)
        directory = Path(".scratch/hunt")
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "hunt-0.txt").write_text(
            "FAIL [forced] seed=5000 O1g1 mismatch: details\n"
            "FAIL [normal] seed=5001 O0g0 badtest: TIMEOUT\n# COMPLETE\n")
        (directory / "hunt-1.txt").write_text("FAIL [normal] seed=5004 O2g0 timeout: details\n# COMPLETE\n")
        known = {"fuzz_r1 [forced] 5000 O1g1 mismatch"}
        self.assertEqual(collect(directory, "fuzz_r1", groups, known), (["fuzz_r1 [normal] 5004 O2g0 timeout"], []))
        (directory / "hunt-1.txt").unlink()
        self.assertTrue(collect(directory, "fuzz_r1", groups, known)[1])

    def test_reduce_inputs(self):
        self.assertIsNone(optional_seed(""))
        self.assertEqual(optional_seed("0"), 0)
        for seed in ("-1", "1_000", " 2"):
            with self.assertRaises(argparse.ArgumentTypeError):
                optional_seed(seed)
        self.assertEqual(repo_file("tests/hand_r1.luau"), Path("tests/hand_r1.luau").resolve())
        for path in ("tests", "../outside.luau", str(Path("tests/hand_r1.luau").resolve())):
            with self.assertRaises(argparse.ArgumentTypeError):
                repo_file(path)
        with self.assertRaises(ValueError):
            source_for("tests/hand_r1.luau", "basic_arith", "fuzz_r1", 0)

    def test_cross_hunt_and_collection(self):
        build = "builds/LuauDecompiler_v17_wip.luau"
        args = ["hunt_r1.py", "run-cross", "--generator", "fuzz_r1", "--build", build,
                "--seeds", "7:1", "--shards", "1", "--modes", "normal,forced,roblox"]
        with (patch("sys.argv", args), patch("fuzz_r1.gen", return_value="return 7"),
              patch.object(H, "Decompiler") as dec, redirect_stdout(StringIO()) as log):
            dec.return_value.decompile.return_value = (True, 'print("different")', 0)
            hunt_r1.main()
        configs = ["O0g2->O1g2", "O0g2->O2g2"] + [
            f"O{o}g{g}->O{3-o}g{g}" for o in (1, 2) for g in range(3)]
        keys = sorted(f"cross:fuzz_r1 [{mode}] 7 {cfg} mismatch"
                      for mode in ("normal", "roblox") for cfg in configs)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "hunt-0.txt").write_text(log.getvalue())
            groups = partition("7:1", 1)
            self.assertEqual(collect(directory, "fuzz_r1", groups, set(keys), cross=True), (keys, []))
            self.assertTrue(collect(directory, "fuzz_r1", groups, set())[1])

    def test_cross_reduction_requires_one_whole_endpoint(self):
        tail = "\n" + "x" * 250
        with patch.object(H, "Decompiler") as dec, patch.object(H, "run_program") as run:
            dec.return_value.decompile.return_value = (True, "output", 0)
            status = oracle(None, "o1g1->o2g1", "normal", "mismatch")
            left, right = "A\nB", "C\n0x123"

            def check(got):
                run.side_effect = [(True, trace + tail, b"bc") for trace in (left, right, got)]
                return status("source")

            self.assertEqual(check(left), "pass")
            self.assertEqual(check(right), "pass")
            self.assertEqual(check("C\n0xabc"), "address_only")
            self.assertEqual(check("A\n0x123"), "mismatch")
            self.assertEqual(check("C\nB"), "different_mismatch")
            with self.assertRaises(ValueError):
                oracle(None, "O0g1->O2g1", "normal", "mismatch")
            with self.assertRaises(ValueError):
                oracle(None, "O1g1->O2g1", "forced", "mismatch")

    def test_reduce_preserves_first_non_address_difference(self):
        with patch.object(H, "Decompiler") as decompiler:
            status = oracle(None, "O1g0", "normal", "mismatch")
        tail = 'print(string.rep("x", 250))\n'
        decompiler.return_value.decompile.return_value = (True, 'print("table: 0xAbC")\n' + tail, 0)
        addresses = 'print("table: 0x123")\n' + tail
        with self.assertRaisesRegex(ValueError, "got address_only"):
            reduce_case(addresses, status, "mismatch")
        self.assertEqual(status('print("before")\n' + addresses), "mismatch")
        self.assertEqual(status('print("other")\n' + addresses), "different_mismatch")
        self.assertEqual(status(addresses), "address_only")

    def test_reduce_reproduces_requested_kind(self):
        build = Path(".scratch/mutant.luau")
        build.parent.mkdir(exist_ok=True)
        original = Path("builds/LuauDecompiler_v16j_verified.luau").read_text()
        build.write_text(original.replace('[OP.MUL] = "*"', '[OP.MUL] = "+"', 1))
        src = source_for("tests/hand_r1.luau", "basic_arith", "", None)
        status = oracle(build, "O0g0", "normal", "mismatch")
        reduced = reduce_case(src, status, "mismatch")
        self.assertLess(len(reduced), len(src))
        self.assertEqual(status(reduced), "mismatch")
        with self.assertRaises(ValueError):
            reduce_case(src, status, "recompile")
        self.assertTrue(source_for("", "", "fuzz_r1", 0))

    def test_class2_classify(self):
        src = ("local function mirror(v)\n\treturn v * 2 + 1\nend\nlocal function twice(v)\n\treturn v + v\nend\n"
               "print(mirror(1), mirror(2), twice(3))\n")
        ref = ("local function mirror(arg1)\n\treturn arg1 * 2 + 1\nend\nlocal function twice(arg1)\n\treturn arg1 + arg1\n"
               "end\nprint(mirror(1), mirror(2), twice(3))\n")
        inline = "local function twice(arg1)\n\treturn arg1 + arg1\nend\nprint(3, 5, twice(3))\n"
        self.assertEqual(classify(src, ref, ref)[0], "recovered")
        self.assertEqual(classify(src, ref, inline)[:4],
                         ("real gap", "fewer calls to a function, some printed inline only", 2, ["mirror"]))
        # Extra calls to one function never offset the calls another one lost.
        offset = ref.replace("print(mirror(1), mirror(2), twice(3))", "print(3, mirror(2), twice(3), twice(twice(1)))")
        self.assertEqual(classify(src, ref, offset)[:3], ("real gap", "fewer calls to a function", 1))
        # `function f(` defines a local declared earlier by `local f`; it is matched to `local function f` by name.
        declared = ref.replace("local function mirror(arg1)", "local mirror\nfunction mirror(arg1)")
        self.assertEqual(classify(src, declared, ref)[0], "recovered")
        self.assertEqual(classify(src, declared, inline)[2], 2)
        self.assertEqual(readability_r1.measure(src, declared)["local_function_calls"], 3)
        # At g0 the names are generated: functions are matched by their normalised bodies.
        g0_ref = ref.replace("mirror", "fn1").replace("twice", "fn2")
        g0_cand = ref.replace("mirror", "fn7").replace("twice", "fn3").replace("print(fn7(1), ", "print(3, ")
        self.assertEqual(classify(src, g0_ref, g0_cand)[:3], ("real gap", "fewer calls to a function", 1))
        # REF calls beyond the source's own calls are not counted as missing.
        self.assertEqual(classify(src.replace("mirror(2)", "2"), ref, ref.replace("mirror(2)", "5"))[0], "recovered")

    def test_noinline_callsite_fallback_and_guardline(self):
        # C8 PR #48 byte-identical O2g1 fallback tests (P1 & S2), local alias, and statement-position guardLine.
        p1 = """local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function use(x)
	local q = apply(weight, x)
	return q
end
local function unrelated(a, b, c)
	return (a and b) + c
end
print(pcall(use, w2))
local n = #log
print((true and n) + 1)
print(table.concat(log, ","))
return unrelated
"""
        s2 = """local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	local w = v * 2
	return w - 6
end
local function apply(g, x)
	local r = g(x)
	return r
end
local function unrelated(h, g, x)
	return h(g, x)
end
local function use(x)
	local a = apply
	local q = apply(weight, x)
	return q, a
end
print(pcall(use, w2))
print(table.concat(log, ","))
return unrelated
"""
        alias = """local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d)
	return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v)
	return v * 2 - 6
end
local wAlias = nil or weight
local function apply(g, x)
	return g(x)
end
local function use(x)
	local q = apply(wAlias, x)
	return q
end
print(pcall(use, w2))
print(table.concat(log, ","))
"""
        b3_multi = """local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end
	return d
end
local obj = setmetatable({}, { __mul = note })
local function h0(x) return x * 2 end
local function h1(x)
	return h0(x)
end
local function h2(x) return h1(x) end
local function h3(x) return h2(x) end
local function h4(x) return h3(x) end
local function h5(x) return h4(x) end
print(h5(obj))
"""
        b3_single = b3_multi.replace(
            "local function h0(x) return x * 2 end\nlocal function h1(x)\n\treturn h0(x)\nend",
            "local function h0(x) return x * 2 end local function h1(x) return h0(x) end",
        )
        b2_nested_multi = """local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end
	return d
end
local obj = setmetatable({}, { __mul = note })
local function h1(x)
	local function h0(v) return v * 2 end
	return h0(x)
end
local function h2(x) return h1(x) end
local function h3(x) return h2(x) end
local function h4(x) return h3(x) end
local function h5(x) return h4(x) end
print(h5(obj))
"""
        b2_nested_same = b2_nested_multi.replace(
            "\tlocal function h0(v) return v * 2 end\n\treturn h0(x)",
            "\tlocal function h0(v) return v * 2 end return h0(x)",
        )
        dec_noinline = H.Decompiler(str(BUILD), ", deinline=false")
        dec_plain = H.Decompiler(str(BUILD))
        for label, src, dec, want in (
            ("P1", p1, dec_noinline, "\n7\n"),
            ("S2", s2, dec_noinline, "\n7\n"),
            ("alias", alias, dec_plain, "\n7\n"),
            ("B3_multi", b3_multi, dec_plain, "5\n"),
            ("B3_single", b3_single, dec_plain, "5\n"),
            ("B2_nested_multi", b2_nested_multi, dec_plain, "5\n"),
            ("B2_nested_same", b2_nested_same, dec_plain, "5\n"),
        ):
            for g in (1, 2):
                with self.subTest(case=label, config=f"O2g{g}"):
                    ok0, exp, bc = H.run_program(src, 2, g)
                    self.assertTrue(ok0, exp)
                    self.assertIn(want, exp)
                    okd, text, errs = dec.decompile(bc)
                    self.assertTrue(okd and errs == 0, text)
                    self.assertIn("(nil or ", text)
                    if label == "alias":
                        self.assertRegex(text, r"\(nil or (?:wAlias|v2)\)")
                        self.assertNotIn("(nil or weight)", text)
                    ok1, got, _ = H.run_program(text, 2, g)
                    self.assertTrue(ok1, got)
                    self.assertEqual(got, exp)
        # Sole child (`p.p[0]`) and first-of-many child must be recognized as descendants of `outer`
        # in the Euler tour so O1g2 calls inside child 0 are not spuriously wrapped (Astra S1).
        euler_sole = """local function f(x) return x + 1 end
local function outer(a) local function first(x) return f(x) end print(first(a)) return first end
return (nil or outer)(0)(1)
"""
        euler_first_of_many = """local function f(x) return x + 1 end
local function outer(a)
	local function first(x) return f(x) end
	local function second(x) return x * 2 end
	print(first(a), second(a))
	return first
end
return (nil or outer)(0)(1)
"""
        for label, src in (("euler_sole", euler_sole), ("euler_first_of_many", euler_first_of_many)):
            with self.subTest(case=label, config="O1g2"):
                ok0, exp, bc = H.run_program(src, 1, 2)
                self.assertTrue(ok0, exp)
                okd, text, errs = dec_plain.decompile(bc)
                self.assertTrue(okd and errs == 0, text)
                self.assertNotIn("(nil or f)", text)
                ok1, got, _ = H.run_program(text, 1, 2)
                self.assertTrue(ok1 and got == exp, got)
        # Statement-position `(nil or f)(args)` after an expression-ending line must use guardLine (`do ... end`),
        # and succeed with non-error output (no `table.concat` error masking).
        r23_cases = dict(H.load_cases(TESTS / "regress.d/0274-noinline-callsite-r23-identity.luau"))
        gl_src = r23_cases["PRF_GUARDLINE_STMT_AFTER_EXPR"]
        for g in (0, 1, 2):
            with self.subTest(case="guardLine_stmt", config=f"O2g{g}"):
                ok0, exp, bc = H.run_program(gl_src, 2, g)
                self.assertTrue(ok0, exp)
                self.assertIn("true\tok\n", exp)
                okd, text, errs = dec_plain.decompile(bc)
                self.assertTrue(okd and errs == 0, text)
                self.assertIn("do (nil or ", text)
                ok1, got, _ = H.run_program(text, 2, g)
                self.assertTrue(ok1, got)
                self.assertEqual(got, exp)
        # Indexed store directly on a guarded call result must also wrap via guardLine (`do (nil or ...).hit = 9 end`).
        gl_idx_src = r23_cases["PRF_GUARDLINE_INDEX_ASSIGN"]
        for g in (0, 1, 2):
            with self.subTest(case="guardLine_index", config=f"O2g{g}"):
                ok0, exp, bc = H.run_program(gl_idx_src, 2, g)
                self.assertTrue(ok0, exp)
                self.assertIn("true\t9\tok\n", exp)
                okd, text, errs = dec_plain.decompile(bc)
                self.assertTrue(okd and errs == 0, text)
                self.assertRegex(text, r"do \(nil or \w+\)\(0\)\.hit = 9 end")
                ok1, got, _ = H.run_program(text, 2, g)
                self.assertTrue(ok1, got)
                self.assertEqual(got, exp)
        # Second round-trip idempotence on self-recursive own-line guard + GETIMPORT-free module (B1/B2).
        rt_src = r23_cases["PRF_NO_IMPORTS_SELFREC"]
        for g in (0, 1, 2):
            with self.subTest(case="second_round_trip", config=f"O2g{g}"):
                ok0, exp, bc1 = H.run_program(rt_src, 2, g)
                self.assertTrue(ok0 and "RET 2: true, true" in exp, exp)
                okd1, txt1, errs1 = dec_plain.decompile(bc1)
                self.assertTrue(okd1 and errs1 == 0, txt1)
                ok1, got1, bc2 = H.run_program(txt1, 2, g)
                self.assertTrue(ok1 and got1 == exp, got1)
                okd2, txt2, errs2 = dec_plain.decompile(bc2)
                self.assertTrue(okd2 and errs2 == 0, txt2)
                ok2, got2, _ = H.run_program(txt2, 2, g)
                self.assertTrue(ok2 and got2 == exp, got2)

        # v4 review regressions (Astra B1/B2/B3/S4 & Sonnet F1/F2/F3/SF2/SF4/N7):
        b1_field = """local sink = {}
local function f(a)
	return a.x
end
local function apply(h, x)
	local v = h(x)
	return v
end
sink.apply = apply
local function use(x)
	local y = apply(f, x)
	return y
end
local mt = {__index = function() return debug.info(2, "f") == f end}
print(pcall(use, setmetatable({}, mt)))
return sink
"""
        b1_refcap = """local sink = {}
local flag = 0
local function f(a) return a.x end
local function apply(h, x) flag += 1 local v = h(x) return v end
sink.apply = apply
local function use(x) local y = apply(f, x) return y end
local mt = {__index = function() return debug.info(2, "f") == f end}
print(pcall(use, setmetatable({}, mt)), flag)
return sink
"""
        b1_sameproto = """local function f(a) return a.x end
local function use(x)
	local sink = {}
	local function apply(h, v) local r = h(v) return r end
	sink.apply = apply
	local y = apply(f, x)
	return y, sink
end
local mt = {__index = function() return debug.info(2, "f") == f end}
print(pcall(use, setmetatable({}, mt)))
"""
        b1_oneline = (
            'local sink = {} local function f(a) return a.x end '
            'local function apply(h, x) local v = h(x) return v end '
            'sink.apply = apply local function use(x) local y = apply(f, x) return y end '
            'local mt = {__index = function() return debug.info(2, "f") == f end} '
            'print(pcall(use, setmetatable({}, mt))) return sink\n'
        )
        b2_branch = """local function f(x, k, n)
	if n > 0 then
		local a = (if n == 1 then k else print)(x, nil, n - 1)
		return a
	end
	return x.v
end
local x = setmetatable({}, {__index = function() return debug.info(2, "f") == f end})
print(f(x, f, 1))
"""
        b3_fwd = """local function f(x, k, n) if n > 0 then local a = k(x, k, n - 1) return a end return x.v end
local x = setmetatable({}, {__index = function() return debug.info(2, "f") == f end})
print(f(x, f, 1))
"""
        b3_fwd_1line = (
            "local function f(x, k, n) if n > 0 then local a = k(x, k, n - 1) return a end return x.v end "
            'local x = setmetatable({}, {__index = function() return debug.info(2, "f") == f end}) '
            "print(f(x, f, 1))\n"
        )
        # v5 review regressions (Astra v4 B1, B3, S5, S6, S7, S8):
        b1_lower_write_cb = """local function f(a) return a.x end
local mt = {__index = function() return debug.info(2, "f") == f end}
local n = 0
local sink = {}
local function apply(h, x) local v = h(x) return v end sink.apply = apply n += 1 local t = {use = function(x) local y = apply(f, x) return y end}
print(pcall(t.use, setmetatable({}, mt)))
return sink, n
"""
        b3_branchless_nested = """local function run(x)
	local function f(x, k) print(debug.info(1, "a")) return k(k, x) end
	f(x, f)
end
print(pcall(run, type))
"""
        b3_branchless_1line = (
            'local function f(x, k) local me = debug.info(1, "f") local r = k(k, x) return me, r end '
            "local a, b = f(type, f) print(a == f, b == f)\n"
        )
        b3_branchless_stmt = (
            'local function f(x, k) print(debug.info(1, "a")) k(k, x) end f(type, f)\n'
        )
        b3_minimal_fwd = "local function f(x, k) return k(k, x) end local a = f(type, f) print(a)\n"
        b3_stmt_folded = (
            'local function f(x, k, n) if n > 0 then k(x, k, n - 1) return end '
            'print(debug.info(1, "f") == f) end f(1, f, 1)\n'
        )
        # Sonnet v4 A1/A2/ifret and B1/B2/B3 (constant-folded single-line self-forwarding where O2g1
        # bytecode is byte-identical to O1g1 literal residual call):
        sonnet_pfx = 'local function note() return debug.info(2, "f") end '
        sonnet_a1 = (
            sonnet_pfx
            + "local x = 0 local t = {} do local function f(k) local r = k() return r end "
            + "t.f = f x = nil t.u = { g = function() return f(note) end, n = 1 } end "
            + "print(t.u.g() == t.u.g)\n"
        )
        sonnet_a_ifret = (
            sonnet_pfx
            + "local n = ... local M = {} local function map(k) local r = k() return r end "
            + "M.map = map if n then return end M.ops = { g = function() return map(note) end, n = 1 } "
            + "print(M.ops.g() == M.ops.g)\n"
        )
        sonnet_b1_2line = (
            'local function f(x, k) if x > 0 then k(x - 1, k) else print(debug.info(1, "n")) end end\n'
            "f(1, f)\n"
        )
        sonnet_b1_1line = (
            'local function f(x, k) if x > 0 then k(x - 1, k) else print(debug.info(1, "n")) end end f(1, f)\n'
        )
        sonnet_b2 = (
            'local function stop() return debug.info(3, "n") end\n'
            "local function f(k, k2) return k(k2, stop) end local r = f(f, f)\nprint(r)\n"
        )
        sonnet_b3 = (
            'local function f(x, k) return if x > 0 then k(x - 1, k) else debug.info(1, "n") end '
            "local r = f(1, f) print(r)\n"
        )
        n7_multi_alias = """local log = {}
local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end table.insert(log, d) return 4
end
local w2 = setmetatable({}, { __mul = note })
local function weight(v) return v * 2 - 6 end
local function apply(g, x) return g(x) end
local function use(x)
	local a, b = nil or weight, 1
	return apply(a, x), b
end
print(pcall(use, w2), table.concat(log, ","))
"""
        b5_partial_tail = """local function note()
	local d = 0 while debug.info(d + 1, "f") do d += 1 end
	return d
end
local obj = setmetatable({}, { __mul = note })
local function h0(x) return x * 2 end
local function h1(x)
	x.x = 42
	return h0(x)
end
local function h2(x) return h1(x) end
local function h3(x) return h2(x) end
local function h4(x) return h3(x) end
local function h5(x) return h4(x) end
print(h5(obj))
"""
        b6_no_opt_nonrec = """debug = debug
pcall = pcall
local level = #{true}
local flag
local function f() flag = nil return debug.info(level, "f") end
local function apply(k) flag = true local r = k() return r end
local function use() return apply(f) == f end
return pcall(use)
"""
        b7_mid_local_clear = (
            'local function note() return debug.info(2, "f") end\n'
            "local M = {}\nlocal n = ...\n"
            "local function map(k) local r = k() return r end M.map = map n = nil "
            "M.use = function() return map(note) end\n"
            "print(M.use() == M.use)\nreturn M, n\n"
        )
        b8_shared_hdr_child = """debug = debug
pcall = pcall
local level = #{true}
local flag
local function f() flag = nil return debug.info(level, "f") end
local function use() local function apply(k)
flag = true
local r = k()
return r
end
return apply(f) == f
end
return pcall(use)
"""
        b8_shared_hdr_chi = b8_shared_hdr_child.replace("local r = k()\nreturn r", "return k()")
        sonnet_v6_note = 'local function note() return debug.info(1, "f") end '
        sonnet_v6_b1a_reassign = sonnet_v6_note + (
            "local function other() return 1 end "
            "local function g(c) local h = other h = note return h() == note end "
            "local function p() return g(true) end local r = p() return r\n"
        )
        sonnet_v6_b1a_ifelse = sonnet_v6_note + (
            "local function other() return 1 end "
            "local function g(c) local h if c then h = note else h = other end return h() == note end "
            "local function p() return g(true) end local r = p() return r\n"
        )
        sonnet_v6_b1a_ifexpr = sonnet_v6_note + (
            "local function other() return 1 end "
            "local function g(c) local h = if c then note else other return h() == note end "
            "local function p() return g(true) end local r = p() return r\n"
        )
        sonnet_v6_b1a_ifthen = sonnet_v6_note + (
            "local function other() return 1 end "
            "local function g(c) local h = other if c then h = note end return h() == note end "
            "local function p() return g(true) end local r = p() return r\n"
        )
        sonnet_v6_b1b_or = sonnet_v6_note + (
            "local function g(cb, dflt) local h = cb or dflt return h() == dflt end "
            "local function p() return g(nil, note) end local r = p() return r\n"
        )
        sonnet_v6_b1b_and = sonnet_v6_note + (
            "local function g(flag, dflt) local h = flag and dflt return h() == dflt end "
            "local function p() return g(true, note) end local r = p() return r\n"
        )
        sonnet_v6_b1b_call = (
            'local function note() return debug.info(1, "f") end\n'
            "local function id(x) return x end\n"
            "local function g(w, cb)\n"
            " local h = w(cb)\n"
            " return h() == cb\n"
            "end\n"
            "local function p() return g(id, note) end\n"
            "local r = p() return r\n"
        )
        sonnet_v6_b2_2line = (
            'local function f() return debug.info(1, "f") end '
            "local function w1() local r = f() == f return r end\n"
            "local function w2() local r = w1() return r end "
            "local function w3() local r = w2() return r end "
            "local function w4() local r = w3() return r end "
            "local function w5() local r = w4() return r end "
            "local function w6() local r = w5() return r end "
            "local t = {} t.a = w6 local r = t.a() return r\n"
        )
        b11_last_line = """debug = debug
pcall = pcall
local level = #{true}
local flag
local function f() flag = nil return debug.info(level, "f") end
local function use()
    local function apply(k)
        flag = true return k()
    end
    return apply(f) == f
end
return pcall(use)
"""
        b11_header_flag = b11_last_line.replace(
            "local function apply(k)\n        flag = true return k()",
            "local function apply(k) flag = true\n        return k()",
        )
        b12_param_once = (
            'local function note()\n    return debug.info(1,"f")\nend\n'
            "local function outer() local function g(c) c = note return c() == note end local r = g(true) return r end\n"
            "return pcall(outer)\n"
        )
        b12_one_line = 'local function note() return debug.info(1,"f") end local function g(c) c = note return c() == note end local r=g(true) return r\n'
        b13_unres_upval = (
            'print("hi")\nlocal function note()\n    return debug.info(1,"f")\nend\n'
            "local function outer() local function g() local h = print h = note return h() == note end local r=g() return r end\n"
            "return pcall(outer)\n"
        )
        b13_sonnet_prefixed = 'print("hi") ' + sonnet_v6_b1a_reassign
        s7_s2_1 = 'local function g(h) local function note() return debug.info(1, "f") end h = note return h() == note end local r = g(print) return r\n'
        s7_s2_2 = sonnet_v6_note + "local function g(h) h = note return h() == note end local function p() return g(print) end local t = {p} local r = t[1]() return r\n"
        s7_n1_vararg_b2 = (
            'local function f() return debug.info(1, "f") end local function v(...) end '
            "local function w1() local r = f() == f v() return r end\n"
            "local function w2() local r = w1() return r end "
            "local function w3() local r = w2() return r end "
            "local function w4() local r = w3() return r end "
            "local function w5() local r = w4() return r end "
            "local function w6() local r = w5() return r end "
            "local t = {} t.a = w6 local r = t.a() return r\n"
        )
        s7_move_closure = 'local function other() return 1 end local function g(c) local h = other h = function() return debug.info(1, "f") end return h() == h end local function p() return g(true) end local r = p() return r\n'
        s7_info_reassigned_upval = sonnet_v6_note + "local function other() return 1 end local h = other h = note local function g() return h() == note end local r = g() return r\n"
        # PR #53 v9 regressions (Astra v8 B14-B17): shared-child DAG join, ref-captured enclosing
        # upval reassignment, capture-stripped 0-param child copy, and inlined 1-hop producer.
        b14_shared_child_join = 'local function note() return debug.info(1,"f") end local function outer() local function g(c) local h = if c then note else print return h()==note end local r=g(true) return r end local a=outer() return a\n'
        b15_refcap_upval = 'local function note() return debug.info(1,"f") end\nlocal function parent() local h=print h=note local function g() return h() == note end local r=g() return r end\nreturn pcall(parent)\n'
        b16_zero_param_cap = 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag = nil return debug.info(level, "f") end\nlocal function apply()\n flag=true local h=false h=f return h()\nend\nreturn apply() == f\n'
        b17_inlined_producer = 'local function note() return debug.info(1,"f") end\nlocal function parent() local function pick() return note end local function g() local h=pick() return h()==note end local r=g() return r end\nreturn pcall(parent)\n'
        # PR #53 v10 regressions (Astra v9 B18-B22): arity+alias/reassignment collapse, nested B19
        # capture-stripped cache, upval initializer B20, arg-between B21, and slot-2 producer B22.
        b18_arity_alias = 'local function note(x) x() return debug.info(1,"f") end local function g() local function pick() return note end local h=pick() return h(print)==note end return pcall(g)\n'
        b18b_reassign_arity = 'local function note(x) x() return debug.info(1,"f") end local h=print h=note return h(print)==note\n'
        b19_nested = 'debug = debug\npcall = pcall\nlocal level = #{true}\nlocal flag\nlocal function use()\nlocal function f() flag = nil return debug.info(level, "f") end\nlocal function apply()\n flag=true local h=false h=f return h()\nend\nreturn apply() == f\nend\nreturn pcall(use)\n'
        b20_upval_init = 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag = nil return debug.info(level, "f") end\nlocal function apply()\n local h=flag h=f return h()\nend\nreturn apply() == f\n'
        b21_arg_between = 'local function note(x) return debug.info(1,"f") end\nlocal function parent() local function pick() return note end local function g() local h=pick() return h(1)==note end local r=g() return r end\nreturn pcall(parent)\n'
        b22_second_result = 'local function note() return debug.info(1,"f") end\nlocal function parent() local function pick() return print,note end local function g() local _,h=pick() return h()==note end local r=g() return r end\nreturn pcall(parent)\n'
        b5_1line_chain = (
            'local function note() local d = 0 while debug.info(d + 1, "f") do d += 1 end return d end '
            "local obj = setmetatable({}, { __mul = note }) "
            "local function h0(x) return x * 2 end local function h1(x) return h0(x) end "
            "local function h2(x) return h1(x) end local function h3(x) return h2(x) end "
            "local function h4(x) return h3(x) end local function h5(x) return h4(x) end "
            "print(h5(obj))\n"
        )
        sonnet_v5_b1 = (
            'local function f() return debug.info(1, "f") end '
            "local function w1() local r = f() == f return r end "
            "local function w2() local r = w1() return r end "
            "local function w3() local r = w2() return r end "
            "local function w4() local r = w3() return r end "
            "local function w5() local r = w4() return r end "
            "local function w6() local r = w5() return r end "
            "local t = {} t.a = w6 local r = t.a() return r\n"
        )
        s12_refcap_behav = """local function k(x) return x.v end
local mt = {__index = function() return debug.info(2, "f") == k end}
local function f(x, cb)
	local a = print
	local function change() a = cb end
	pcall(change)
	local r = a(x)
	return r
end
local function use(x) return f(x, k) end
print(pcall(use, setmetatable({}, mt)))
"""
        for label, src in (
            ("B1_field", b1_field),
            ("B1_array", b1_field.replace("sink.apply = apply", "sink[1] = apply")),
            ("B1_key", b1_field.replace("sink.apply = apply", "local key = 'k'; sink[key] = apply")),
            ("B1_global", b1_field.replace("sink.apply = apply", "stored = apply")),
            ("B1_ctor", b1_field.replace("local sink = {}\n", "").replace("sink.apply = apply", "local sink = { apply = apply }")),
            ("B1_refcap", b1_refcap),
            ("B1_sameproto", b1_sameproto),
            ("B1_oneline", b1_oneline),
            ("B1_lower_write_cb", b1_lower_write_cb),
            ("B1_lower_write_array", b1_lower_write_cb.replace("sink.apply = apply", "sink[1] = apply")),
            ("B1_lower_write_dynkey", b1_lower_write_cb.replace("local sink = {}\n", "local sink = {}\nlocal key = tostring(n)\n").replace("sink.apply = apply", "sink[key] = apply")),
            ("B1_lower_write_refcap", b1_lower_write_cb.replace("local v = h(x)", "n += 1 local v = h(x)")),
            ("B1_lower_write_sametable", b1_lower_write_cb.replace("local t = {use = function(x) local y = apply(f, x) return y end}", "sink.use = function(x) local y = apply(f, x) return y end").replace("t.use", "sink.use")),
            ("Sonnet_A1", sonnet_a1),
            ("Sonnet_A_ifret", sonnet_a_ifret),
            ("B7_mid_local_clear", b7_mid_local_clear),
            ("B2_branch_import", b2_branch),
            ("B2_branch_global", "print = print\n" + b2_branch),
            ("B3_fwd_3line", b3_fwd),
            ("B3_fwd_1line", b3_fwd_1line),
            ("B3_branchless_nested", b3_branchless_nested),
            ("B3_branchless_1line", b3_branchless_1line),
            ("B3_branchless_stmt", b3_branchless_stmt),
            ("B3_minimal_fwd", b3_minimal_fwd),
            ("B3_stmt_folded", b3_stmt_folded),
            ("Sonnet_B1_2line", sonnet_b1_2line),
            ("Sonnet_B1_1line", sonnet_b1_1line),
            ("Sonnet_B2", sonnet_b2),
            ("Sonnet_B3", sonnet_b3),
            ("B5_partial_tail", b5_partial_tail),
            ("B6_no_opt_nonrec", b6_no_opt_nonrec),
            ("B8_shared_hdr_child", b8_shared_hdr_child),
            ("B8_shared_hdr_chi", b8_shared_hdr_chi),
            ("Sonnet_v6_B1a_reassign", sonnet_v6_b1a_reassign),
            ("Sonnet_v6_B1a_ifelse", sonnet_v6_b1a_ifelse),
            ("Sonnet_v6_B1a_ifexpr", sonnet_v6_b1a_ifexpr),
            ("Sonnet_v6_B1a_ifthen", sonnet_v6_b1a_ifthen),
            ("Sonnet_v6_B1b_or", sonnet_v6_b1b_or),
            ("Sonnet_v6_B1b_and", sonnet_v6_b1b_and),
            ("Sonnet_v6_B1b_call", sonnet_v6_b1b_call),
            ("Sonnet_v6_B2_2line", sonnet_v6_b2_2line),
            ("B11_last_line", b11_last_line),
            ("B11_header_flag", b11_header_flag),
            ("B12_param_once", b12_param_once),
            ("B12_one_line", b12_one_line),
            ("B13_unres_upval", b13_unres_upval),
            ("B13_sonnet_prefixed", b13_sonnet_prefixed),
            ("Sonnet_v7_S2_1", s7_s2_1),
            ("Sonnet_v7_S2_2", s7_s2_2),
            ("Sonnet_v7_N1_vararg_b2", s7_n1_vararg_b2),
            ("N7_multi_alias", n7_multi_alias),
            ("B14_shared_child_join", b14_shared_child_join),
            ("B16_zero_param_cap", b16_zero_param_cap),
            ("B16_zero_param_cap_nil", b16_zero_param_cap.replace("local h=false", "local h=nil")),
            ("B17_inlined_producer", b17_inlined_producer),
            ("B18_arity_alias", b18_arity_alias),
            ("B19_nested_false", b19_nested),
            ("B19_nested_nil", b19_nested.replace("local h=false", "local h=nil")),
            ("B19_nested_uninit", b19_nested.replace("local h=false", "local h")),
            ("B20_upval_init", b20_upval_init),
            ("B21_arg_between_1", b21_arg_between),
            ("B21_arg_between_nil", b21_arg_between.replace("h(1)", "h(nil)")),
            ("B22_second_result", b22_second_result),
            # Astra v10 B23/B24/B25 + Opus v10 multi-line producer-alias + B17_ownline_4lines (now passing!).
            ("B17_ownline_4lines", 'local function note() return debug.info(1,"f") end\nlocal function pick() return note end\nlocal h=pick()\nreturn h()==note\n'),
            ("B23_visibility_unused_sibling", 'local function note() return debug.info(1,"f") end local function a() local h=note return h() end local function g() local function pick() return note end local h=pick() return h()==note end return pcall(g)\n'),
            ("B23_no_a", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end local h=pick() return h()==note end return pcall(g)\n'),
            ("B24_literal_arg_copied_alias", 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag=nil return debug.info(level,"f") end\nlocal function pick() flag=nil return f end\nlocal function apply()\n local h=pick() return h(true)\nend\nreturn apply() == f\n'),
            ("B24_var_arg", 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag=nil return debug.info(level,"f") end\nlocal function pick() flag=nil return f end\nlocal function apply()\n local x=1 local h=pick() return h(x)\nend\nreturn apply() == f\n'),
            ("B24_flag_true", 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag=nil return debug.info(level,"f") end\nlocal function pick() flag=true return f end\nlocal function apply()\n local h=pick() return h(true)\nend\nreturn apply() == f\n'),
            ("B25_producer_with_call", 'local function note(x) x() return debug.info(1,"f") end local function g() local function pick() print(1) return note end local h=pick() return h(print)==note end return pcall(g)\n'),
            ("B25_math_random_tail", 'local function note(x) x() return debug.info(1,"f") end local function g() local function pick() return note, math.random() end local h=pick() return h(print)==note end return pcall(g)\n'),
            ("B25_tostring_tail", 'local function note(x) x() return debug.info(1,"f") end local function g() local function pick() return note, tostring(1) end local h=pick() return h(print)==note end return pcall(g)\n'),
            ("OV10_ML_prod_alias_0p", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local function pick() return note end\n local h=pick()\n return h()==note\nend\nreturn pcall(g)\n'),
            ("OV10_ML_prod_alias_1p", 'local function note(x) x() return debug.info(1,"f") end\nlocal function g()\n local function pick() return note end\n local h=pick()\n return h(print)==note\nend\nreturn pcall(g)\n'),
            ("OV10_ML_prod_call_1p", 'local function note(x) x() return debug.info(1,"f") end\nlocal function g()\n local function pick() print(1) return note end\n local h=pick()\n return h(print)==note\nend\nreturn pcall(g)\n'),
            ("SV10_V1_for_loop_observer", 'for i = 1, 2 do print(i) end local function f(x) x() return 1 end print(f(function() print(debug.info(2, "s")) end))\n'),
            # Opus v11 pre-check contract & provenance coverage pins.
            ("OV11_pick_referenced", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end print(pick ~= nil) local h=pick() return h()==note end return pcall(g)\n'),
            ("OV11_pick_two_results", 'local function note() return debug.info(1,"f") end local function other() return debug.info(1,"f") end local function g() local function pick() return note, other end local a, b = pick() return a()==note, b()==other end return pcall(g)\n'),
            ("OV11_nested_child_pick2", 'local function note() return debug.info(1,"f") end local function g()\n local function pick2() return note end\n local function pick() return pick2() end\n local h=pick()\n return h()==note\nend\nreturn pcall(g)\n'),
            ("OV11_alias_of_alias", 'local function note() return debug.info(1,"f") end local function g()\n local function pick() return note end\n local h=pick()\n local k=h\n return k()==note\nend\nreturn pcall(g)\n'),
            ("OV11_seq2", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end local h0=pick() local a=h0()==note local h1=pick() local b=h1()==note return a and b end return pcall(g)\n'),
            ("OV11_seq2_ml", 'local function note() return debug.info(1,"f") end local function g()\n local function pick() return note end\n local h0=pick()\n local a=h0()==note\n local h1=pick()\n local b=h1()==note\n return a and b\nend\nreturn pcall(g)\n'),
            ("OV11_seq20", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end local t={} ' + " ".join(f"local h{i}=pick() t[{i+1}]=h{i}()==note" for i in range(20)) + ' for _,v in t do if not v then return false end end return true end return pcall(g)\n'),
            # Opus v11b fix7 O2 soundness pins (captured-local return & param-return via bare MOVE).
            ("OV11_capret_direct_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local note2 = note\n local function pick()\n  return note2\n end\n return pick()() == note\nend\nreturn pcall(g)\n'),
            ("OV11_capret_direct_1l", 'local function note() return debug.info(1,"f") end local function g() local note2 = note local function pick() return note2 end return pick()() == note end return pcall(g)\n'),
            ("OV11_paramret_constfold_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local n = note\n local function pick(x, c)\n  if c then return x end\n  return note\n end\n return pick(n, true)() == note\nend\nreturn pcall(g)\n'),
            ("OV11_shape_and_param_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local h = note\n local function pick(c) return c and h end\n return pick(true)() == note\nend\nreturn pcall(g)\n'),
            # Opus v11c fix8 AND/OR right-operand O2 soundness twins.
            ("OV11_andor_right_and_1l", 'local function note() return debug.info(1,"f") end\nlocal function g() local h = note local function pick(x) local t = x == 1 local y = h return t and y end return pick(1)() == note end return pcall(g)\n'),
            ("OV11_andor_right_and_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local h = note\n local function pick(x)\n  local t = x == 1\n  local y = h\n  return t and y\n end\n return pick(1)() == note\nend\nreturn pcall(g)\n'),
            ("OV11_andor_right_or_1l", 'local function note() return debug.info(1,"f") end\nlocal function g() local h = note local function pick(x) local t = x ~= 1 local y = h return t or y end return pick(1)() == note end return pcall(g)\n'),
            ("OV11_andor_right_or_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local h = note\n local function pick(x)\n  local t = x ~= 1\n  local y = h\n  return t or y\n end\n return pick(1)() == note\nend\nreturn pcall(g)\n'),
            ("OV11_andor_right_not_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local h = note\n local function pick(x)\n  local t = not x\n  local y = h\n  return t and y\n end\n return pick(false)() == note\nend\nreturn pcall(g)\n'),
            # Sonnet v11 depth-limit regression + Astra v11 B27/B28/B29/B30 + sibling/direct CONTRACT pins.
            ("SV11_depth_limit_flag", 'local function note() return debug.info(1,"f") end local function other() return 0 end local function pick() return note end local function X(cond) if cond then print("c") end local t = note local y = t local function o(c) local function n1() local function n2() local function n3() local function n4() local function n5() local function n6() local function n7() local function n8() print(y) end n8() end n7() end n6() end n5() end n4() end n3() end n2() end local z = c and y or other z() return n1 end return o end local function g() local h = pick() return h() == note end local a, b = pcall(g) return b, X\n'),
            ("A11_B27_param_only_producer", 'local function note() return debug.info(1,"f") end\nlocal function pick(x) print(1) return x end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("A11_B28_direct_pick_call", 'local function note() return debug.info(1,"f") end\nlocal function pick() print(1) return note end\nreturn pick()()==note\n'),
            ("A11_B29_large_producer_34w", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick() x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 return note end\nlocal h=pick()\nreturn h()==note\n'),
            ("PM_sib_param_eff_1l_direct", 'local function note() return debug.info(1,"f") end local function other() return 0 end local function pick(y) print(1) return y end local function g() return pick(note)()==note end local ok, v = pcall(g) return ok, v\n'),
            ("PM_child_local_big_1l_alias", 'local function note() return debug.info(1,"f") end local function other() return 0 end local x={} local function g() local function pick() x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 local f=note return f end local h=pick() return h()==note end local ok, v = pcall(g) return ok, v\n'),
        ):
            for g in (1, 2):
                with self.subTest(case=label, config=f"O2g{g}"):
                    ok0, exp, bc = H.run_program(src, 2, g)
                    self.assertTrue(ok0, exp)
                    okd, text, errs = dec_plain.decompile(bc)
                    self.assertTrue(okd and errs == 0, text)
                    self.assertIn("(nil or ", text)
                    ok1, got, _ = H.run_program(text, 2, g)
                    self.assertTrue(ok1 and got == exp, f"{label} O2g{g}: exp={exp!r} got={got!r}\n{text}")
        # Also gate key behaviour cases across normal O2g1/g2, roblox O2g1/g2, and forced O2g0 (Astra v8 NIT 2).
        dec_forced = H.Decompiler(str(BUILD), ", forceDispatch=true")
        _vm, code_offsets = H.code_offsets(BUILD.read_text())
        for label, src in (
            ("B1_lower_write_cb", b1_lower_write_cb),
            ("B1_lower_write_array", b1_lower_write_cb.replace("sink.apply = apply", "sink[1] = apply")),
            ("B3_branchless_nested", b3_branchless_nested),
            ("B3_branchless_1line", b3_branchless_1line),
            ("B3_branchless_stmt", b3_branchless_stmt),
            ("B5_partial_tail", b5_partial_tail),
            ("B6_no_opt_nonrec", b6_no_opt_nonrec),
            ("B7_mid_local_clear", b7_mid_local_clear),
            ("B8_shared_hdr_child", b8_shared_hdr_child),
            ("B8_shared_hdr_chi", b8_shared_hdr_chi),
            ("Sonnet_v6_B1a_reassign", sonnet_v6_b1a_reassign),
            ("Sonnet_v6_B1b_or", sonnet_v6_b1b_or),
            ("Sonnet_v6_B1b_call", sonnet_v6_b1b_call),
            ("Sonnet_v6_B2_2line", sonnet_v6_b2_2line),
            ("B11_last_line", b11_last_line),
            ("B11_header_flag", b11_header_flag),
            ("B12_param_once", b12_param_once),
            ("B13_unres_upval", b13_unres_upval),
            ("B14_shared_child_join", b14_shared_child_join),
            ("B15_refcap_upval", b15_refcap_upval),
            ("B16_zero_param_cap", b16_zero_param_cap),
            ("B17_inlined_producer", b17_inlined_producer),
            ("B17_ownline_4lines", 'local function note() return debug.info(1,"f") end\nlocal function pick() return note end\nlocal h=pick()\nreturn h()==note\n'),
            ("B18_arity_alias", b18_arity_alias),
            ("B18b_reassign_arity", b18b_reassign_arity),
            ("B19_nested_false", b19_nested),
            ("B20_upval_init", b20_upval_init),
            ("B21_arg_between_1", b21_arg_between),
            ("B22_second_result", b22_second_result),
            ("B23_no_a", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end local h=pick() return h()==note end return pcall(g)\n'),
            ("B24_literal_arg_copied_alias", 'debug = debug\nlocal level = #{true}\nlocal flag\nlocal function f() flag=nil return debug.info(level,"f") end\nlocal function pick() flag=nil return f end\nlocal function apply()\n local h=pick() return h(true)\nend\nreturn apply() == f\n'),
            ("B25_producer_with_call", 'local function note(x) x() return debug.info(1,"f") end local function g() local function pick() print(1) return note end local h=pick() return h(print)==note end return pcall(g)\n'),
            ("OV10_ML_prod_call_1p", 'local function note(x) x() return debug.info(1,"f") end\nlocal function g()\n local function pick() print(1) return note end\n local h=pick()\n return h(print)==note\nend\nreturn pcall(g)\n'),
            ("OV11_pick_referenced", 'local function note() return debug.info(1,"f") end local function g() local function pick() return note end print(pick ~= nil) local h=pick() return h()==note end return pcall(g)\n'),
            ("OV11_seq2_ml", 'local function note() return debug.info(1,"f") end local function g()\n local function pick() return note end\n local h0=pick()\n local a=h0()==note\n local h1=pick()\n local b=h1()==note\n return a and b\nend\nreturn pcall(g)\n'),
            ("OV11_capret_direct_ml", 'local function note() return debug.info(1,"f") end\nlocal function g()\n local note2 = note\n local function pick()\n  return note2\n end\n return pick()() == note\nend\nreturn pcall(g)\n'),
            ("A11_B27_param_only_producer", 'local function note() return debug.info(1,"f") end\nlocal function pick(x) print(1) return x end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("A11_B28_direct_pick_call", 'local function note() return debug.info(1,"f") end\nlocal function pick() print(1) return note end\nreturn pick()()==note\n'),
            ("A11_B29_large_producer_34w", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick() x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 return note end\nlocal h=pick()\nreturn h()==note\n'),
            ("A11_B30_ref_capture_producer", 'local function note() return debug.info(1,"f") end\nlocal h=print h=note\nlocal function pick() return h end\nlocal a=pick()\nreturn a()==note\n'),
            ("PM_sib_ref_bare_ml_alias", 'local function note() return debug.info(1,"f") end\nlocal function other() return 0 end\nlocal r=print\nr=note\nlocal function pick()\nreturn r\nend\nlocal function g()\nlocal h=pick()\nreturn h()==note\nend\nlocal ok, v = pcall(g)\nreturn ok, v\n'),
            ("OV12_N2_twin_pure_1l_x20", 'local function note() return debug.info(1,"f") end local function other() return debug.info(1,"f") end local function g(c) local x = {} local function p(y) x.a = 1 return y end print(p) local h = p(other) ' + "print(h() == other) " * 20 + "end print(pcall(g, true))\n"),
            ("OV12_N2_twin_pure_ml_x20", 'local function note() return debug.info(1,"f") end local function other() return debug.info(1,"f") end\nlocal function g(c)\nlocal x = {}\nlocal function p(y) x.a = 1 return y end\nprint(p)\nlocal h = p(other)\n' + "print(h() == other)\n" * 20 + "end\nprint(pcall(g, true))\n"),
            ("OV12_N3_clo_split", 'local r = print\nr = function() return debug.info(1, "f") end\nlocal function keep() return r end\nprint(keep)\nprint(r() == r, keep() == r)\n'),
            ("OV12_N3_clo_split_1l", 'local r = print r = function() return debug.info(1, "f") end local function keep() return r end print(keep) print(r() == r, keep() == r)\n'),
            ("OV12_N3_clo_split_fn", 'local function f()\n\tlocal r = print\n\tr = function() return debug.info(1, "f") end\n\tlocal function keep() return r end\n\tprint(keep)\n\treturn r() == r, keep() == r\nend\nprint(f())\n'),
            ("AV12E_B32_pick_call_arg", 'local function note(x) return debug.info(1,"f") end\nlocal function pick() print(1) return note end\nreturn pick()(1)==note\n'),
            ("AV12E_B32_param", 'local function note(x) return debug.info(1,"f") end\nlocal function pick(y) print(1) return y end\nreturn pick(note)(1)==note\n'),
            ("AV12E_B32_ctrl_noarg", 'local function note(x) return debug.info(1,"f") end\nlocal function pick() print(1) return note end\nreturn pick()()==note\n'),
            ("AV12E_B33_field_read", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x.a=1 local v=x.a return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV12E_B33_getimport", 'local function note() return debug.info(1,"f") end\nlocal function pick(y) local f=print return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV12E_B34_small_shadows_big", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick() x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 return note end local function small(y) print(y) return y end\nlocal h=pick()\nreturn h()==note\n'),
            ("AV12E_B34_ctrl_nextline", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick() x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 return note end\nlocal function small(y) print(y) return y end\nlocal h=pick()\nreturn h()==note\n'),
            ("AV12E_R3b_sibling_0b", 'local function note() return debug.info(1,"f") end local x={} local function pick(y) x.a=1 return y end local function g() local function extra(z) print(z) return z end return pick(note)()==note end local ok,v=pcall(g) return ok,v\n'),
            ("AV13_B35_store_param", 'local function note(x) return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x.a=y return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV13_B35_idx1", 'local function note(x) return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x[1]=y return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV13_B35_idxy", 'local function note(x) return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x[y]=y return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV13_B35_global", 'local function note(x) return debug.info(1,"f") end\nlocal function pick(y) G=y return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV13_B37a_b32_b33", 'local function note(x) return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x.a=1 local v=x.a return y end\nreturn pick(note)(1)==note\n'),
            ("AV13_B37b_big_read", 'local function note(x) return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x.a=1 x.b=2 x.c=3 x.d=4 x.e=5 x.f=6 x.g=7 x.h=8 local v=x.a return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            ("AV13_B38a_sparse_len", 'local function note(x) return debug.info(1,"f") end local x={} local function pick(y) print(1) return y end return pick(note)(x.a,1)==note\n'),
            ("AV13_B38b_four_args", 'local function note(x) return debug.info(1,"f") end local x={} local function pick(y) print(1) return y end return pick(note)(1,2,3,4)==note\n'),
            ("AV13_B38c_three_args", 'local function note(x) return debug.info(1,"f") end local x={} local function pick(y) print(1) return y end return pick(note)(1,2,3)==note\n'),
            ("SV13_S_addk", 'local function note(x) return debug.info(1,"f") end\nlocal n=0\nlocal function idx(x) n+=1 return x end\nlocal h=idx(note)\nprint(h(1)==note)\n'),
            ("SV13_S_concat", 'local function note(x) return debug.info(1,"f") end\nlocal s=""\nlocal function idx(x) s=s.."a" return x end\nlocal h=idx(note)\nprint(h(1)==note)\n'),
            ("SV13_S_store_k", 'local function note(x) return debug.info(1,"f") end\nlocal t, k = {}, 1\nlocal function idx(x) t.v = k return x end\nlocal h=idx(note)\nprint(h(1)==note)\n'),
            ("SV13_S_b32_pad", 'print()\nprint()\nprint()\nprint()\nlocal function note(x) return debug.info(1,"f") end local function pick() print(1) return note end print(pick()(1)==note)\n'),
            ("SV13_S_big_print", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pick(y) x.a=1 x.b=1 x.c=1 x.d=1 x.e=1 x.f=1 x.g=1 x.h=1 local f=print return y end\nlocal h=pick(note)\nreturn h()==note\n'),
            # Opus C28 O2 identity pins (DECL, DM1, DLC, R4TW/R4I, R2SI/R2SI2, MULTI, PRE):
            ("OC28_DECL_self_ml", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function p(y) t.p = p return y end\nlocal h=p(note)\nprint(h()==note)\n'),
            ("OC28_DECL_qstore_ml", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function k() end\nlocal function q(y) t.v = k return y end\nlocal h=q(note)\nprint(h()==note)\n'),
            ("OC28_DECL_qglob_ml", 'local function note() return debug.info(1,"f") end\nlocal function k() end\nlocal function q(y) G = k return y end\nlocal h=q(note)\nprint(h()==note)\n'),
            ("OC28_DECL_qidx_ml", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function k() end\nlocal function q(y) t[1] = k return y end\nlocal h=q(note)\nprint(h()==note)\n'),
            ("OC28_DECL_eff_1l", 'local function note() return debug.info(1,"f") end\nlocal t={} local function k() end local function p(y) print(1) t.v = k return y end local h=p(note) print(h()==note)\n'),
            ("OC28_DM1_param_ml", 'local function note() return debug.info(1,"f") end\nlocal function p(tt, y) tt[y] = true return y end\nlocal t = {}\nlocal h = p(t, note)\nprint(h()==note)\n'),
            ("OC28_DM1_kv_ml", 'local function note() return debug.info(1,"f") end\nlocal function p(tt, kk, y) tt[kk] = 1 return y end\nlocal t = {}\nlocal h = p(t, {}, note)\nprint(h()==note)\n'),
            ("OC28_DLC_mvcall_st", 'local function note() return debug.info(1,"f") end\nlocal t = {} local x = 0 local s = ""\nlocal function p(y) t.v = y return y end\nx = tonumber("1")\nlocal h = p(note)\nprint(h() == note)\n'),
            ("OC28_DLC_cat_st", 'local function note() return debug.info(1,"f") end\nlocal t = {} local x = 0 local s = ""\nlocal function p(y) t.v = y return y end\ns = s .. tostring(x)\nlocal h = p(note)\nprint(h() == note)\n'),
            ("OC28_DLC_gcall_G", 'local function note() return debug.info(1,"f") end\nlocal t = {} local x = 0 local s = ""\nlocal function p(y) G = y return y end\nG2 = tonumber("1")\nlocal h = p(note)\nprint(h() == note)\n'),
            ("OC28_DLC_cmp_st", 'local function note() return debug.info(1,"f") end\nlocal t = {} local x = 0 local s = ""\nlocal function p(y) t.v = y return y end\nx = (tonumber("1") == 1) and 1 or 0\nlocal h = p(note)\nprint(h() == note)\n'),
            ("OC28_R4TW_b33", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) local f=x.a return y end do local a={} end local h=p(note)\nprint(h()==note)\n'),
            ("OC28_R4TW_print", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) local f=print return y end do local a={} end local h=p(note)\nprint(h()==note)\n'),
            ("OC28_R4I_b33", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) local f=x.a return y end do local a={} local v=x.a end local h=if true then note else print\nprint(h()==note)\n'),
            ("OC28_R4I_print", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) local f=print return y end do local a={} local v=print end local h=if true then note else print\nprint(h()==note)\n'),
            ("OV13_R2SI_ident", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function p(y) t.v = y return y end t.p = p local h=if true then note else print\nprint(h()==note)\n'),
            ("OV13_R2SI_G_ident", 'local function note() return debug.info(1,"f") end\nlocal function p(y) G = y return y end G = p local h=if true then note else print\nprint(h()==note)\n'),
            ("OV13_R2SI_vst_ident", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function p(y) t.v = y return y end t.v = p local h=if true then note else print\nprint(h()==note)\n'),
            ("OC28_R2SI2_ident", 'local function note() return debug.info(1,"f") end\nlocal t, k = {}, 1\nlocal function p(y) t.v = k return y end t.p = p local h=if true then note else print\nprint(h()==note)\n'),
            ("OC28_MULTI_call_1l", 'local function note() return debug.info(1,"f") end local t={d=1} local function p(y) print(y) return y end local h0=p(note) t.c=t.d local h1=p(note) t.c=t.d local h2=p(note) t.c=t.d\nt.b=1\nt.b=2\nprint(h0()==note, h1()==note, h2()==note)\n'),
            ("OC28_MULTI_st_1l", 'local function note() return debug.info(1,"f") end local t={d=1} local function p(y) t.a=y return y end local h0=p(note) t.c=t.d local h1=p(note) t.c=t.d local h2=p(note) t.c=t.d\nt.b=1\nt.b=2\nprint(h0()==note, h1()==note, h2()==note)\n'),
            ("OC28_PRE_RD_1l", 'local function note() return debug.info(1,"f") end\nlocal x={} local function p(y) local f=x.a return y end local h=p(note) print(h()==note)\n'),
            ("OC28_PRE_RD_blk", 'local function note() return debug.info(1,"f") end\nlocal x={} local function p(y) local f=x.a return y end do local a=1 print() end local h=p(note) print(h()==note)\n'),
            ("OC28_PRE_RD_dc", 'local function note() return debug.info(1,"f") end\nlocal x={} local function p(y) local f=x.a return y end do local a=1 print() end print(p(note)()==note)\n'),
            ("OC28_PRE_RD_1l_declk", 'local function note() return debug.info(1,"f") end\nlocal t={} local x={} local function k() end local function p(y) t.v = k local f=x.a return y end local h=p(note) print(h()==note)\n'),
            ("OC28_PRE_BIG_decl_1l", 'local function note() return debug.info(1,"f") end\nlocal t={} local function k() end local function q() ' + " ".join(f"t.f{i}={i}" for i in range(14)) + ' t.v = k return note end local h=q() print(h()==note)\n'),
            ("OC28_PRE_BIG_decl_ml", 'local function note() return debug.info(1,"f") end\nlocal t={} local function k() end\nlocal function q() ' + " ".join(f"t.f{i}={i}" for i in range(14)) + ' t.v = k return note end\nlocal h=q()\nprint(h()==note)\n'),
            ("OC28_PRE_BIG_none_1l", 'local function note() return debug.info(1,"f") end\nlocal t={} local function q() ' + " ".join(f"t.f{i}={i}" for i in range(14)) + ' return note end local h=q() print(h()==note)\n'),
            ("OC28_PRE_BIG_q_blk", 'local function note() return debug.info(1,"f") end\nlocal t={} local function q() ' + " ".join(f"t.f{i}={i}" for i in range(14)) + ' return note end do local a=0 end local h=q() print(h()==note)\n'),
            # Astra v14b (B39-B45), Sonnet v14b (1/2/3), and Opus C30 (ARGTW, E2STW, R6TW) O2 pins:
            ("AV14B_B39_newclo_selfval", 'local function tick() end\nlocal t={}\nfor i=1,tonumber("2") do\n    local y=t\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return y\n    end\n    t[i]=tick\nend\nreturn rawequal(t[1],t[2])\n'),
            ("AV14B_B40_getupval_sib", 'local function note() return debug.info(1,"f") end\nlocal function q(y) print(1) return y end local function p() print(1) return note end local function g() return p()()==note end return pcall(g)\n'),
            ("AV14B_B41_b32_arg", 'local function note(x) return debug.info(1,"f") end local x={} local function p(y) x.a=y return y end return p(note)(1)==note\n'),
            ("AV14B_B41_b32_read", 'local function note(x) return debug.info(1,"f") end local x={} local function p(y) local v=x.a return y end return p(note)(1)==note\n'),
            ("AV14B_B41_b32_read_print", 'local function note(x) return debug.info(1,"f") end local x={} local function p(y) local v=x.a print(1) return y end return p(note)(1)==note\n'),
            ("AV14B_B41_b38_branch_arg", 'local function note(x) return debug.info(1,"f") end local x={} local function p(y) print(1) return y end return p(note)(1, if x.a then 1 else 3)==note\n'),
            ("AV14B_B42_dlc_direct", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) x.a=y return y end\nx.b=tonumber("4")\nreturn p(note)()==note\n'),
            ("AV14B_B42_dlc_direct_blk", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function p(y) x.a=y return y end\ndo local a={} local b={} end\nreturn p(note)()==note\n'),
            ("AV14B_B43_overlap_q", 'local function note() return debug.info(1,"f") end\nlocal x={}\nlocal function pre() x.a=1 end\nlocal function p(y) local f=x.a return y end local h=p(note) print(h()==note)\nlocal function q(y) pre() return y end\n'),
            ("AV14B_B44_sib_line", 'local function note() return debug.info(1,"f") end\nlocal function pick(y) print(1) return y end\nlocal function g() return pick(note)()==note end\nreturn pcall(g)\n'),
            ("SV14B_1a_getupval_arg", 'local function onClick(x) return debug.info(1,"f") end\nlocal function main()\n\tlocal state = {count = 0}\n\tlocal function getHandler() state.count = 1 return onClick end\n\tprint(getHandler()(1) == onClick)\nend\nreturn main()\n'),
            ("SV14B_1b_getupval_read", 'local function onClick(x) return debug.info(1,"f") end\nlocal function main()\n\tlocal x = {a = 1}\n\tlocal function pick() local v=x.a return onClick end\n\tprint(pick()()==onClick)\nend\nreturn main()\n'),
            ("SV14B_2a_up_arg", 'local function note(x) return debug.info(1,"f") end\nlocal x={a=1} local function pick() x.a=1 return note end print(pick()(1)==note)\n'),
            ("SV14B_2i_local_g2", 'local function note(x) return debug.info(1,"f") end\nlocal function pick() local v=1 print(v) return note end print(pick()(1)==note)\n'),
            ("SV14B_3a_blk", 'local function note() return debug.info(1,"f") end\nlocal x={} local function p(y) local f=x.a return y end do local a={} end local h=p(note) print(h()==note)\n'),
            ("SV14B_3_re_print", 'local function note() return debug.info(1,"f") end\nlocal x={} local function p(y) local f=x.a return y end local h=print h=p(note) print(h()==note)\n'),
            ("OC30_ARGTW_big_q_dc_ident", 'local function note(x) return debug.info(1,"f") end\nlocal t={} local function q() ' + " ".join(f"t.f{i}={i}" for i in range(14)) + ' return note end do local a=0 end print(q()(1)==note)\n'),
            ("OC30_R6TW_selfstore_direct_ident", 'local function note() return debug.info(1,"f") end\nlocal t={}\nlocal function p(y) t.p = p return y end print(p(note)()==note) print(p(note)()==note) print(p(note)()==note)\n'),
            ("OC30_E2STW_selfstore_arg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={}\nlocal function k() end\nlocal function p(y) t.p = p return y end print(p(note)(1)==note) print(p(note)(1)==note) print(p(note)(1)==note)\n'),
            ("OC30_E2STW_kstore_arg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={}\nlocal function k() end\nlocal function p(y) t.v = k return y end print(p(note)(1)==note) print(p(note)(1)==note) print(p(note)(1)==note)\n'),
            ("OC30_E2STW_parstore_arg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={}\nlocal function k() end\nlocal function p(y) t.v = y return y end print(p(note)(1)==note) print(p(note)(1)==note) print(p(note)(1)==note)\n'),
            ("OC31_MRET_tvk_n1_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal c=0\nlocal function k() end\nlocal function p(y) t.v=k return y, 1 end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC31_MRET_tvy_yy_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal c=0\nlocal function k() end\nlocal function p(y) t.v=y return y, y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC31_MRET_gy_three_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal c=0\nlocal function k() end\nlocal function p(y) G=y return y, 1, 2 end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC31_MRET_tvk_concat_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal s=tostring(1)\nlocal function k() end\nlocal function p(y) t.v=k return y, s.."a" end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC31_MRET_tvk_eq_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal function k() end\nlocal function p(y) t.v=k return y, y==note end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC32_F3N_par2_k_dir_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local c=0 local s="key" local b=true local f=1.5 local z=nil local m=0 m=m+1\nlocal function k() end\nG2={}\nlocal function p(y, w) t.v=w return y end print(p(note, k)()==note) print(p(note, k)()==note)\nreturn 1\n'),
            ("OC32_F3N_parup_n_dir_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local c=0 local s="key" local b=true local f=1.5 local z=nil local m=0 m=m+1\nlocal function k() end\nG2={}\nlocal function p(w) t.v=w return note end print(p(5)()==note) print(p(5)()==note)\nreturn 1\n'),
            ("OC32_F3N_val_c_dir_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local c=0 local s="key" local b=true local f=1.5 local z=nil local m=0 m=m+1\nlocal function k() end\nG2={}\nlocal function p(y) t.v=c return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC32_MX4G_neg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local s=tostring(1) local m=0 m=m+1\nlocal function k() end\nlocal function p(y) t.v=k return y, -m end print(p(note)(-m)==note) print(p(note)(-m)==note)\nreturn 1\n'),
            ("OC32_GEN_two_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local tt={t} local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.a=1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("G1_reused_reg_after_call_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1}\nlocal function p(y, w) t.v = w return y end\ndo local a = tonumber("2") print(p(note, a)()==note) print(p(note, a)()==note) end\ndo local tmp = 0 print(tmp) end\nreturn 1\n'),
            ("G2_mx4g_1_neg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local function k() end\nlocal function p(y) t.v=k return y, 1, -m end print(p(note)(1)==note) print(p(note)(1)==note)\nreturn 1\n'),
            # Opus C33 H1 (multi-line producers) + H2 genuine pins (must pass with 2 guards at O2g1/O2g2):
            ("OC33_H1_ML_ml_two_1l_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n t.a=1\n t.b=k\n return y\nend\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H1_ML_ml_call_1l_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n print(1)\n t.b=k\n return y\nend\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H1_ML_ml_glb_1l_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n G=k\n t.b=k\n return y\nend\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H1_ML2_ex_nl_neg_1l_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n t.v=k\n return y,\n -m\nend\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H1_MLT_half_endl_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.a=1\n t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H1_XLG_mx_alias_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n t.v=k\n return y,\n -m\nend\nlocal h=p(note)\nprint(h()==note)\nlocal h2=p(note) print(h2()==note)\nreturn 1\n'),
            ("OC33_H1_BK_pr_1l_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y)\n t.a=1\n t.b=k return y end local function q1(y) u.a=1 return y end local function q2(y) u.b=1 return y end local function q3(y) u.c=1 return y end local function q4(y) u.d=1 return y end \nprint(q1(1), q2(2), q3(3), q4(4))\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_BR_br_if_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) if m>0 then t.a=1 end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_BR_br_andor_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) local x = m>0 and 1 or 2 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_BR_rd_idx_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) local x=t.a t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_BR_rd_glb_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) local x=G t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_ALX_rd_g_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) local x=t.a t.b=k return y end local h=p(note) print(h()==note) local h2=p(note) print(h2()==note)\nreturn 1\n'),
            ("OC33_H2_ALX_mx_g_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.b=k return y, -m end local h=p(note) print(h()==note) local h2=p(note) print(h2()==note)\nreturn 1\n'),
            ("OC33_H2_NSF_mx_neg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.b=k return y, -m end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_NSF_comp_add_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.b=m+1 return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC33_H2_NSF_upd_neg_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) m=-m return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("C34_prior_mut_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) m=-m t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("C34_mut_with_extra_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) m=-m return y, -m end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            # Opus C34 genuine pins (K1 >= 3, R2 >= 2, KL_call >= 1, R1 >= 2; all pass with 2 guards at O2g1/O2g2):
            ("OC34_K1_k1_mid_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local b=false b=not b local z=nil z=1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.a=1 n=1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, s, z, b\n'),
            ("OC34_K1_mov_last2_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local b=false b=not b local z=nil z=1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.a=1 t.c=2 n=m t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, s, z, b\n'),
            ("OC34_K1_gcall_only_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local b=false b=not b local z=nil z=1\nlocal function k() end local function f(x) return x end\nlocal function p(y) n=tostring(1) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, s, z, b\n'),
            ("OC34_R2_a_set1_b_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.a=1 n=1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, m, s\n'),
            ("OC34_R2_loc_then_set_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) local x=t.x n=x t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, m, s\n'),
            ("OC34_KL_call_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={x=2} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) n=f(1) return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, m, s\n'),
            ("OC34_R1_mut_in_if_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) if m>0 then n=n+1 end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC34_R1_mut_after_if_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) if m>0 then t.a=1 end n=n+1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            # Pre-C35 adversarial pins (R1 mutMove in/after if, K1 intervening tmpmov, byBr sig 2muts):
            ("OC34_ADV_R1_gcall_in_if", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) if m>0 then n=tostring(1) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_R1_tmpmov_in_if", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) if m>0 then local x=t.x n=x end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_R1_gcall_after_if", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) if m>0 then t.a=1 end n=tostring(1) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_K1_intervening_tmpmov", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) local x=t.x t.a=1 n=x t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_K1_arith_intervening", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) local x=m+1 t.a=1 n=x t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_K1_call_intervening", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end\nlocal function p(y) local x=tostring(1) t.a=1 n=x t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC34_ADV_SIG_while_2muts", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0\nlocal function k() end\nlocal function q1(y) u.a=1 return y end local function q2(y) u.b=1 return y end local function q3(y) u.c=1 return y end local function p1(y) while q do n=n+1 q=nil end n=n+1 t.b=k return y end local function p2(y) while q do m=m+1 q=nil end m=m+1 t.b=k return y end print(q1(1),q2(2),q3(3)) print(p1(note)()==note) print(p2(note)()==note)\nreturn n, m\n'),
            ("OC34_ADV_SIG_ifelse_2muts", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0\nlocal function k() end\nlocal function q1(y) u.a=1 return y end local function q2(y) u.b=1 return y end local function q3(y) u.c=1 return y end local function p1(y) if q then n=n+1 else t.a=1 end n=n+1 t.b=k return y end local function p2(y) if q then m=m+1 else t.a=1 end m=m+1 t.b=k return y end print(q1(1),q2(2),q3(3)) print(p1(note)()==note) print(p2(note)()==note)\nreturn n, m\n'),
            # Opus C35 genuine pins (R3, R3b, ST3, CCM, BIG; all pass with 2 guards at O2g1/O2g2):
            ("OC35_R3_fm_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x, z) return x end local function h(x) return x+1 end\nlocal function p(y) n=f(m) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3_fm_in_if_else_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x, z) return x end local function h(x) return x+1 end\nlocal function p(y) if q then n=f(m) else t.c=k end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3_hm_mid_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x, z) return x end local function h(x) return x+1 end\nlocal function p(y) t.a=1 n=h(m) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3_ftx_pre_if_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x, z) return x end local function h(x) return x+1 end\nlocal function p(y) n=f(t.x) if q then t.a=k end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3_gfm_in_for_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x, z) return x end local function h(x) return x+1 end\nlocal function p(y) for i=1,2 do n=g(f(m), 2) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3b_gcs_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f2(x) t.z=x return x end local function g2(a,b) return a+b end local function gu() return m end local function gc(x) return x..\'a\' end local function gn(x) return -x end local function gl(x) return #x end local function gi(x) return x.x end local function gk() return 7 end local function gnot(x) return not x end local function f(x) return x end\nlocal function p(y) n=gc(s) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_R3b_git_lead_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f2(x) t.z=x return x end local function g2(a,b) return a+b end local function gu() return m end local function gc(x) return x..\'a\' end local function gn(x) return -x end local function gl(x) return #x end local function gi(x) return x.x end local function gk() return 7 end local function gnot(x) return not x end local function f(x) return x end\nlocal function p(y) n=gi(t) t.a=1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_ST3_setn_m_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function h(x) return x+1 end local function inc() n=n+1 end local function setn(v) n=v end local function sta() t.a=k end local function stv(v) t.a=v end\nlocal function p(y) setn(m) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_ST3_ta_hm_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function h(x) return x+1 end local function inc() n=n+1 end local function setn(v) n=v end local function sta() t.a=k end local function stv(v) t.a=v end\nlocal function p(y) t.a=h(m) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_ST3_if_setn_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function h(x) return x+1 end local function inc() n=n+1 end local function setn(v) n=v end local function sta() t.a=k end local function stv(v) t.a=v end\nlocal function p(y) if q then setn(m) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_CCM_fq_nfm_else", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x) return x end\nlocal function p(y) if f(q) then n=f(m) else t.c=k end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_CCM_pre_nfm", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function g(x) return x end\nlocal function p(y) n=f(m) if f(q) then t.a=k end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_BIG_br4_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local q=G0 local w=G1 local v=G2 local z=G3\nlocal function k() end local function f(x) return x end\nlocal function p(y) if m>0 then t.a0=k end if m>1 then t.a1=k end if m>2 then t.a2=k end if m>3 then t.a3=k end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m\n'),
            ("OC35_C36_gu_ml_gen", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local n=0 n=n+1\nlocal function k() end local function gu() return m end\nlocal function p(y)\n n=gu()\n t.b=k\n return y\nend\nprint(p(note)()==note) print(p(note)()==note)\nreturn n, t.b\n'),
            ("OC35_C36_p1_second_true_gen", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local q=G0\nlocal function k() end\nlocal function p(y, z) if q then t.a=k end if z then t.c=k end t.b=k return y end print(p(note, true)()==note) print(p(note, true)()==note)\nreturn t.b\n'),
            # Opus C36 §5 genuine pins (AS, MWN, MW, MW2, MW3, T36; all pass with 2 guards at O2g1/O2g2):
            ("OC36_AS_ta2_loc_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local m=0 m=m+1 local n=0 n=n+1 local q=G0\nlocal function k() end\nlocal function p(y) t.a=k t.a=k t.b=k return y end t.a=k local r=p(note)()==note print(r) t.a=k local r=p(note)()==note print(r)\nreturn t.b, n, m\n'),
            ("OC36_AS_inc2_asg_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local m=0 m=m+1 local n=0 n=n+1 local q=G0\nlocal function k() end\nlocal function p(y) n=n+1 n=n+1 t.b=k return y end local r n=n+1 r=p(note)()==note print(r) local r n=n+1 r=p(note)()==note print(r)\nreturn t.b, n, m\n'),
            ("OC36_MW2_set2a_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function setst(v) n=v t.c=v end local function stset(v) t.c=v n=v end\nlocal function p(y) set2(m+1) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW2_set2c_mid_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function setst(v) n=v t.c=v end local function stset(v) t.c=v n=v end\nlocal function p(y) t.a=1 set2(s..\'a\') t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW_set2m_in_if_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function set3(v) n=v r=v m=v end local function inc2() n=n+1 r=r+1 end local function setst(v) n=v t.c=v end local function sw() n, r = r, n end local function set2k() n=1 r=2 end\nlocal function p(y) if q then set2(m) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW_setst_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function set3(v) n=v r=v m=v end local function inc2() n=n+1 r=r+1 end local function setst(v) n=v t.c=v end local function sw() n, r = r, n end local function set2k() n=1 r=2 end\nlocal function p(y) setst(s) t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW_sw_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function set3(v) n=v r=v m=v end local function inc2() n=n+1 r=r+1 end local function setst(v) n=v t.c=v end local function sw() n, r = r, n end local function set2k() n=1 r=2 end\nlocal function p(y) sw() t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW2_stsets_in_if_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function set2(v) n=v r=v end local function setst(v) n=v t.c=v end local function stset(v) t.c=v n=v end\nlocal function p(y) if q then stset(s) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_MW3_sw3_only_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end\nlocal function sw2() local a, b = r, n n = a r = b end local function sw3() r, n = n, r end local function sw4() local a = r r = n n = a end\nlocal function p(y) sw3() t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            ("OC36_T36_g_br_set2_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1,y=2} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end local function f(x) return x end local function h(x) return x+1 end local function f2(x, y) return x end\nlocal function setn(v) n=v end local function set2(v) n=v r=v end local function hk(x) return 1+x end local function cc(x) return \'a\'..x end\nlocal function p(y) if q then set2(m) end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            # Pre-C37 audit pins (final-statement if, foreign-callee last writes/swaps; all fail on v15f):
            ("OC36_C37_last_if_store", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local q=G0\nlocal function k() end\nlocal function p(y) if q then t.a=k end return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.a\n'),
            ("OC36_C37_last_if_add", 'local function note(a) return debug.info(1,"f") end\nlocal n=0 n=n+1 local q=G0\nlocal function p(y) if q then n=n+1 end return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC36_C37_last_fm", 'local function note(a) return debug.info(1,"f") end\nlocal m=0 m=m+1 local n=0 n=n+1\nlocal function f(x) return x end\nlocal function p(y) n=f(m) return y end print(p(note)()==note) print(p(note)()==note)\nreturn n\n'),
            ("OC36_C37_last_sw", 'local function note(a) return debug.info(1,"f") end\nlocal n=0 n=n+1 local r=0 r=r+1\nlocal function sw() n, r = r, n end\nlocal function p(y) sw() return y end print(p(note)()==note) print(p(note)()==note)\nreturn n, r\n'),
            # Opus C37 §5 B2 genuine pins (value diamonds + self-assignments; all pass with 2 guards, fail on v15g):
            ("OC37_VJ_and_pre_1l_ident", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local function ba(x) return x and r end local function bx(x) return x or r end local function be(x) return x == r end local function bl(x) return x < r end local function bi(x) return if x then r else m end  local function p(y) n=q and r t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_VJ_eq_pre_1l_ident", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local function ba(x) return x and r end local function bx(x) return x or r end local function be(x) return x == r end local function bl(x) return x < r end local function bi(x) return if x then r else m end  local function p(y) n=m == r t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_VJ2_eqk_pre_1l_ident", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local s3=tostring(3)  local function p(y) n=m == 1 t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_VJ3_xret_and_1l_ident", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1  local function p(y) t.b=k return y, q and r end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_GC37_0051_1l_ident", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local s3=tostring(3)  local function p(y) if not q then n += 1 else t.a = \'a\' end if m > 0 then t.c = nil else r = r end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_GC37_0314_ml_ident", 'local function note(a) return debug.info(1,"f") end \nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local s3=tostring(3) \nlocal function p(y) r = q or 2 while m == nil do r = r end n = true t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC37_SA_if_ident", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0\nlocal function k() end\nlocal function p(y) if q then r = r end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, n, m, r\n'),
            # Pre-C38 audit genuine pins (enclosing if/else bounds, scN, >4 same-line unfused sc, vd+sa, core/elif/not/ifxk diamonds):
            ("OC37_C38_p1x_in_else", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local q=G0 local w=G1\nlocal function k() end\nlocal function p(y, z) if z then t.c=k else t.d=k end t.a=k t.b=k return y end\nif w then t.x=1 else print(p(note, true)()==note) print(p(note, true)()==note) end\nreturn t.a, t.b, t.c, t.d\n'),
            ("OC37_C38_ie2z_in_if", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local w=G1\nlocal function k() end\nlocal function p(y, z) if z then t.c=k else t.d=k end return y end\nif not w then print(p(note, true)()==note) print(p(note, true)()==note) end\nreturn t.c, t.d\n'),
            ("OC37_C38_and4", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end\nlocal function p(y) n = q and r and m and w t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, n\n'),
            ("OC37_C38_many_andcall", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local r=0 r=r+1 local q=G0\nlocal function k() end local function f(x) return x end local function k0(x) end\nlocal function p1(y) k0(q and f(r)) t.b=k return y end; local function p2(y) k0(q and f(r)) t.b=k return y end; local function p3(y) k0(q and f(r)) t.b=k return y end; local function p4(y) k0(q and f(r)) t.b=k return y end; local function p5(y) k0(q and f(r)) t.b=k return y end\nprint(p5(note)()==note) print(p5(note)()==note)\nreturn t.b\n'),
            ("OC37_C38_vd_then_sa", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local r=0 r=r+1 local q=G0\nlocal function p(y) local lv = q and r r = r t.a=lv return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.a, r\n'),
            ("OC37_C38_ifx_add", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0\nlocal function k() end\nlocal function p(y) n = if q then m + 1 else r t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, n\n'),
            ("OC37_C38_ifx_elif", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1\nlocal function k() end\nlocal function p(y) n = if q then r elseif w then m else 1 t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, n\n'),
            ("OC37_C38_not_and", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local n=0 n=n+1 local r=0 r=r+1 local q=G0\nlocal function k() end\nlocal function p(y) n = not (q and r) t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, n\n'),
            # Opus C38/C39 genuine identity pins (Option b1 v15i: bigWin D2/D3, MS, KOV, P2, CF, D6, KG5, GX249, KGC46, F8b):
            ("OC38_D2_gc0359_1l", 'local function note(a) return debug.info(1,"f") end  local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local s3=tostring(3)  local function p(y) if f(q) then r = if q then r else m else r += m2 end t.a = s .. \'a\' if m2 < r then k(#s) else u[1] = m + r end t.b=k return y end print(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("OC38b_MS_cmp_if_1l", 'local function note(a) return debug.info(1,"f") end\nlocal m=0 m=m+1 local r=0 r=r+1 local q=G0 local function k(x) end\nlocal function p(y) if q then k(m == r) end return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn m, r\n'),
            ("OC38b_MS_nil_1l", 'local function note(a) return debug.info(1,"f") end\nlocal function k(x) end\nlocal function p(y) k(k()) return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn 1\n'),
            ("OC38b_D6_kov_k299", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local m=0 m=m+1 local function k() end\nlocal PAD={' + ",".join(f'"k{i}"' for i in range(300)) + '}\nlocal function p(y) if m > 0 then t.a = m + 1 t.c = m + 2 t.d = m + 3 t.e = m + 4 t.f = m + 5 t.g = m + 6 t.h = m + 7 t.i = m + 8 t.j = m + 9 end t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, PAD[1]\n'),
            ("OC39_GX249_0053_needPrevStore", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local function k(x) end\nlocal function p(a, y) t.b=k k(a+1) return y end\nprint(p(1, note)()==note) print(p(2, note)()==note)\nreturn t.b\n'),
            ("OC39b_F8b_oadd_else_1l", 'local function note(a) return debug.info(1,"f") end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 local q=G0 local w=G1 local function k() end local function f(x) return x end local m2=0 m2=m2+1 local s3=tostring(3)\nlocal function p(y) if q then t.zz = m else n = t.x + m t.a = m t.c = r t.d = s t.e = m2 t.f = s3 t.g = w t.h = q t.i = f t.j = u end t.b=k return y end\nprint(p(note)()==note) print(p(note)()==note)\nreturn t.b, t.a, t.c, n, m, r\n'),
            ("SV11_depth_limit_flag", 'local function note() return debug.info(1,"f") end local function other() return 0 end local function pick() return note end local function X(cond) if cond then print("c") end local t = note local y = t local function o(c) local function n1() local function n2() local function n3() local function n4() local function n5() local function n6() local function n7() local function n8() print(y) end n8() end n7() end n6() end n5() end n4() end n3() end n2() end local z = c and y or other z() return n1 end return o end local function g() local h = pick() return h() == note end local a, b = pcall(g) return b, X\n'),
            ("Sonnet_v7_S2_1", s7_s2_1),
            ("Sonnet_v7_N1_vararg_b2", s7_n1_vararg_b2),
            ("Sonnet_v7_MOVE_closure", s7_move_closure),
            ("Sonnet_v7_reassigned_upval", s7_info_reassigned_upval),
            ("S12_refcap_behav", s12_refcap_behav),
        ):
            for g in (1, 2):
                with self.subTest(case=label, mode="normal", config=f"O2g{g}"):
                    bc = H.compile_src(src, 2, g)
                    status, detail, out = H.check(dec_plain, src, 2, g, bc=bc)
                    self.assertEqual(status, "pass", detail)
                    if label.startswith(("OC33_H1_", "OC34_", "OC35_", "OC36_", "OC37_", "OC38", "OC39")):
                        self.assertEqual((out or "").count("(nil or "), 2, f"{label} O2g{g} expected 2 guards")
                with self.subTest(case=label, mode="roblox", config=f"O2g{g}"):
                    bc = H.compile_src(src, 2, g)
                    status, detail, _ = H.check(
                        dec_plain, src, 2, g, bc=bc, decomp_input=H.roblox_encode(bc, code_offsets(bc))
                    )
                    self.assertEqual(status, "pass", detail)
            with self.subTest(case=label, mode="forced", config="O2g0"):
                status, detail, _ = H.check(dec_forced, src, 2, 0)
                self.assertEqual(status, "pass", detail)
        # O1/O2 readability controls: table-literal callbacks, >12-arg / local-aliased globals,
        # plain O1 1-line `f(x, f)`, and trailing-sibling `effHi` gap (Sonnet SF2 / Astra S4).
        o1_mt = (
            "local n = 0\nlocal function note() n += 1 end\n"
            "local mt = setmetatable({}, { __lt = function() note() return true end, "
            "__le = function() note() return true end })\nprint(mt, n)\nreturn mt\n"
        )
        o1_long_global = "local function k(x) print(x,1,2,3,4,5,6,7,8,9,10,11,12,13) end k(1) k(2)\n"
        o1_local_global = "local function k(x) local y = print; y(x) end k(1) k(2)\n"
        sf2_trailing = """local log = {}
local function big(n)
	local s = 0
	for i = 1, n do s += i * 2 s = s % 1000 table.insert(log, s) table.insert(log, -s) print(s, -s, s * s) end
	return s
end
local function small(x) return x + 1 end
local function user(y) return small(y) * 2 end
print(user(2))
print(big(1))
print(big(2))
"""
        s6_closeupvals = (
            "local n = 0\nlocal function note() n += 1 end\n"
            "local mt = { __lt = function() note() return true end, "
            "__le = function() note() return true end, __eq = function() note() return true end }\n"
            "return mt\n"
        )
        s6_setlist = (
            "local n = 0\nlocal function note() n += 1 end\n"
            "local mt = { function() note() return true end, function() note() return true end }\n"
            "return mt\n"
        )
        s8_multiline_args = """local function big(n) for i = 1, n do print(i) print(n) print(i * n) end return n end
local function small(x) return x + 1 end
local function user(y) return small(y) * 2 end
print(user(2))
print(big(
	1
))
print(big(2))
"""
        s11_dyn = (
            "local n = 0\nlocal function note() n += 1 end\nlocal key = tostring(n)\n"
            "local t = {[key] = function() note() end, b = function() note() end}\n"
            "t[key]() t.b() return n\n"
        )
        s11_mixed = (
            "local n = 0\nlocal function note() n += 1 end\n"
            "local t = {1, a = function() note() end, b = function() note() end}\n"
            "t.a() t.b() return n\n"
        )
        s11_branch = (
            "local n = 0\nlocal function note() n += 1 end\nlocal x = ...\n"
            "local t = {a = function() note() end, b = function() note() end}\n"
            "if x then return t end return nil\n"
        )
        s13_print = "local function note() return 1 end\nlocal function f() local function g() end print(g) end print(note()) return f\n"
        s13_ret = "local function note() return 1 end\nlocal function f() local function g() end return g end print(note()) return f\n"
        s14_xv = (
            "local function f(x) return x.v end "
            "local function g1(x) return x.v + 1 end local function g2(x) return x.v + 2 end "
            "local function g3(x) return x.v + 3 end local function g4(x) return x.v + 4 end "
            "print(f({v = 3})) return g1, g2, g3, g4\n"
        )
        s15_ret2 = "local function note() return 1 end\nlocal function f()\nlocal function g() return 2 end print(g)\nend print(note()) return f\n"
        s15_vararg = "local function note() return 1 end\nlocal function f()\nlocal function g(...) end print(g)\nend print(note()) return f\n"
        s16_o0 = "local function f() return true end\nlocal function g(k)\n return k() end print(f()) return g\n"
        s19_regreuse = 'local function f() return 9 end local function g() print("abc") local function h() return 1 end return h() end print(f()) return g\n'
        s21_dyn_last = 'local function note() return debug.info(1,"f") end local function f() return 1 end local t={function() note() end,function() note() end,function() note() end,function() local h=print h=note return h()==note end} print(f()) return t\n'
        s21_dyn_first = 'local function note() return debug.info(1,"f") end local function f() return 1 end local t={function() local h=print h=note return h()==note end,function() note() end,function() note() end,function() note() end} print(f()) return t\n'
        s23_print = 'local function note() return 1 end\nlocal function f()\nlocal function g() print("xyz") end print(g)\nend print(note()) return f\n'
        s23_ret2 = "local function note() return 1 end\nlocal function f()\nlocal function g() return 2 end print(2)\nend print(note()) return f\n"
        s27_o0_store = "local function f() return 1 end\nlocal function g(k)\n return k() end local a = {x=f(),y=\n 1}\n return a,g\n"
        s28_lone_import = "local function note() return 1 end\nlocal function f()\nlocal function g() return print end local a=print\nreturn a end print(note()) return f\n"
        sv8_s2b_jump = "local function a() return 1 end local function b() return 2 end local function mk() return function() return 3 end end if a() then end a() b() local h = mk() local function use() return h() end local function c() return a() + b() end return use(), c()\n"
        sv8_na_print = 'local function note() return 1 end local function a() print("x") local y = 1 local h = note return h(), y end local function b() return note() end return a(), b()\n'
        n7_apply_tostring = "local function apply(g, v) return g(v) end return apply(tostring, 1)\n"
        n7_f_print = "local function f(x) x() end f(print)\n"
        s35_unrel_prod = "local function note() return 1 end local function factory() local function pick() return note end return pick end local function g() local h=note return h() end " + "print(note()) " * 20 + "return factory,g\n"
        s35_sib_prod = "local function note() return 1 end local function factory() return note end local function g() local h=note return h() end " + "print(note()) " * 20 + "return factory,g\n"
        s36_o0_strip = "local function f() return 1 end\nlocal function g()\n return f(true) end " + "f(true) " * 20 + "return g\n"
        s37_singleton_upval = "local function note() return 1 end\nlocal function f()\nlocal function g() return note end local a=note\nreturn a end " + "print(note()) " * 20 + "return f\n"
        sv9_sf2 = "local function note() return 1 end local function pick() return note end local function g() local h = note return h() end local function b() return note() + note() + note() end return pick()(), g(), b()\n"
        sv9_sf3_str = "local function note() return 1 end note() note() local h h = function() return 2 end local function use() return h() end local function b() return note() + note() end return use(), b()\n"
        sv9_sf3_br = "local function note() return 1 end if note() then note() end local h h = function() return 2 end local function use() return h() end local function b() return note() + note() end return use(), b()\n"
        # Astra v10 S39 / S40 + Sonnet v10 V10-1 + Opus fuzz_r2_3600023 zero-guard controls.
        s39_unused = "".join(f"do local function z{i}() return {i} end local function pick() return print,z{i} end local function a() local h=z{i} return h() end local function b() local h=z{i} return h() end print(a,b,pick) end " for i in range(20)) + "\n"
        s39_one = "local function note() return 1 end local function pick() return print,note end " + "do local function g() local h=note return h() end print(g) end " * 20 + "return pick\n"
        s40_scratch = "local function note() return 1 end local function run() print(1) local h=print h=note local function use() return h end return use end " + "".join(f"do local function z{i}() return {i} end print(z{i}()) end " for i in range(20)) + "return note(),run\n"
        s40_converse = "local function note() return 1 end do local h=print h=note local function use() return h end print(use) end print(1) " + "".join(f"do local function z{i}() return {i} end print(z{i}()) end " for i in range(20)) + "return note()\n"
        sv10_f = "local function f(x) x() return 1 end "
        sv10_do_tmp = "do local tmp = 5 print(tmp) end " + sv10_f + "print(f(print), f(print))\n"
        sv10_for_loop = "for i = 1, 2 do print(i) end " + sv10_f + "print(f(function() end))\n"
        sv10_do_x20 = "do local tmp = 5 print(tmp) end " + sv10_f + "print(f(print)) " * 20 + "\n"
        sv10_ml_pre = "local a = 1\nlocal b = a + 2\nprint(b)\ndo local tmp = 5 print(tmp) end " + sv10_f + "print(f(print), f(print))\n"
        ov10_r2_base = (
            "local LOG = {} local function log(...) LOG[#LOG + 1] = select('#', ...) end "
            "function RANGE(n) return function() i += 1 if n then end end end "
            "local function main(a0) local c8 = 0 local w6 = 0 repeat w6 += 1 local function mk8(base) return function(d) "
            "return function() c8 += d base += 1 end end end local g8 = mk8(w6)(2) log(g8(), c8) until w6 >= 1 return a0 end "
        )
        # Opus v11 pre-check multi-line plain-alias cliff controls (0 guards at O1; x20/many_picks/ref_ml 0 at O1 & O2).
        ov11_big = "local function note() " + " ".join(f"print({i})" for i in range(40)) + " return 1 end "
        ov11_dead_ml = ov11_big + "\nlocal function g()\n local function pick()\n  return note\n end\n local h=note\n return h()\nend\nreturn g()\n"
        ov11_dead_ml_x20 = ov11_big + "\nlocal function g()\n local function pick()\n  return note\n end\n" + "".join(f" local h{i}=note\n h{i}()\n" for i in range(20)) + "end\nreturn g()\n"
        ov11_many_ml_x5 = "".join(f"local function z{i}() print({i}) return {i} end\n" for i in range(5)) + "local function g()\n" + "".join(f" local function p{i}() return z{i} end\n" for i in range(5)) + "".join(f" local h{i}=z{i}\n h{i}()\n" for i in range(5)) + "end\nreturn g()\n"
        ov11_ref_ml_x20 = ov11_big + "\nlocal function g()\n local function pick()\n  return note\n end\n print(pick~=nil)\n" + "".join(f" local h{i}=note\n h{i}()\n" for i in range(20)) + "end\nreturn g()\n"
        ov11_getter_ml_x20 = "local function note(x) print(x) end\nlocal function g()\n local function getf() return note end\n" + "".join(f" local h{i}=getf()\n h{i}({i})\n" for i in range(20)) + "end\ng()\n"
        # Opus v11b pre-check Bug 1-4 cliff controls (span aliasing, header/end boundaries, PC order,
        # non-returned captures, two-producer caps isolation, param-return mixed header -> all 0).
        ov11_oth = "local function other() " + " ".join(f"print({i})" for i in range(40)) + " return 2 end\n"
        ov11_span_alias_if = ov11_big + "\n" + ov11_oth + "local function g(c)\n local function a() return note end local function b(c2)\n  if c2 then return other end\n end local h = note h()\nend\nreturn g()\n"
        ov11_span_end_alias = ov11_big + "\nlocal function g()\n local function a(c2)\n  if c2 then return note end\n end local h = note h()\nend\nreturn g()\n"
        ov11_span_hdr_alias = ov11_big + "\nlocal function g()\n local h = note local function pick()\n  return note\n end\n h()\nend\nreturn g()\n"
        ov11_pcorder_2prod = ov11_big + "\n" + ov11_oth + "local function g()\n local function p1() return note end\n " + " ".join(f"local h{i} = other" for i in range(20)) + " local function p2() return other\n end\n" + "".join(f" h{i}()\n" for i in range(20)) + "end\nreturn g()\n"
        ov11_capnoret_1l = ov11_big + "local function g() local h = note local function pick() print(h) return note end " + " ".join("h()" for _ in range(20)) + " end return g()\n"
        ov11_twoprod_diffcaps = ov11_big + "local function g() local h = note local k = note local function p1() return h end local function p2() local _ = k return note end " + " ".join("k()" for _ in range(20)) + " end return g()\n"
        ov11_paramret_mixed_hdr = ov11_big + "\nlocal function g(c)\n local h = note\n " + " ".join("h()" for _ in range(20)) + " local function pick(x)\n  if c then return x end\n  return note\n end\nend\nreturn g()\n"
        # Opus v11c fix8 ANDK/ORK & AND/OR left-operand cliff controls (all 0 at O1 and O2).
        ov11_andor_orK_1l = ov11_big + "local function g() local h = note local k = note local function pick() return h or 1 end " + " ".join("h()" for _ in range(20)) + " end return g()\n"
        ov11_andor_andK_1l = ov11_big + "local function g() local h = note local k = note local function pick() return h and 1 end " + " ".join("h()" for _ in range(20)) + " end return g()\n"
        ov11_andor_orLocal_1l = ov11_big + "local function g() local h = note local k = note local function pick() local y = k return h or y end " + " ".join("h()" for _ in range(20)) + " end return g()\n"
        ov11_andor_yorLocal_1l = ov11_big + "local function g() local h = note local k = note local function pick() local y = h local z = k return y or z end " + " ".join("h()" for _ in range(20)) + " end return g()\n"
        # Astra v11 S52/S53 + Opus v12bar OV12_bigprod zero-guard cliff controls (all 0 at O1 & O2).
        a11_s52 = "local function note() for i=1,100 do end end\nlocal function other() for i=1,100 do end end\nlocal function g()\nlocal function p1() return note end local h=other local function p2() return other end\n" + "h()\n" * 20 + "end\nreturn g()\n"
        a11_s53_ork = "local function note() for i=1,100 do end end\nlocal function g()\nlocal h=note local k=note local function pick() do local z=h print(z) end return k or 1 end " + "h() " * 20 + "end\nreturn g()\n"
        a11_s53_andk = a11_s53_ork.replace("return k or 1", "return k and 1")
        ov12_big_body = " ".join(f"x.a{i}=1" for i in range(14))
        ov12_big_scoped = f'local function note() return debug.info(1,"f") end local x={{}} local function g() do local function p() {ov12_big_body} return note end print(p) end local h=note ' + "print(h()==note) " * 20 + "return h()==note end local ok, v = pcall(g) return ok, v\n"
        ov12_big_open = ov12_big_scoped.replace("do local function p()", "local function p()").replace("print(p) end", "print(p)")
        ov12_big_fp = ov12_big_open.replace("local h=note", f"{ov12_big_body} local h=note")
        # Opus v12b N1, N2, N3, and N3 gate pins (zero guards + exact semantics across O0/O1/O2).
        ov12_note = 'local function note() return debug.info(1,"f") end'
        ov12_note2 = ov12_note + ' local function other() return debug.info(1,"f") end'
        ov12_blk = "if c then local a = x.w x.p = x.q x.r = x.s x.t = x.u x.v = x.y end"
        ov12_x20 = "print(h() == note) " * 20
        ov12_n1_aliasif = ov12_note + f" local function g(c) local x = {{}} local function p() {ov12_big_body} return note end print(p) {ov12_blk} local h = note if h then print(2) end {ov12_x20}end print(pcall(g, true))\n"
        ov12_n1_store = ov12_note + f" local function g(c) local x = {{}} local function p() {ov12_big_body} return note end print(p) {ov12_blk} local h = note x.z = h {ov12_x20}end print(pcall(g, true))\n"
        ov12_n1_ml = ov12_note + f"\nlocal function g(c)\nlocal x = {{}}\nlocal function p() {ov12_big_body} return note end\nprint(p)\n{ov12_blk}\nlocal h = note\nif h then print(2) end\n" + "print(h() == note)\n" * 20 + "end\nprint(pcall(g, true))\n"
        ov12_n2_param = ov12_note + " local function g(c) local x = {} local function p(y) x.a = 1 return y end print(p) x.p = x.q local h = note " + ov12_x20 + "end print(pcall(g, true))\n"
        ov12_n2_nostore = ov12_note + " local function g(c) local x = {} local function p(y) x.a = 1 return y end print(p) local h = note " + ov12_x20 + "end print(pcall(g, true))\n"
        ov12_n2_other = ov12_note2 + " local function g(c) local x = {} local function p(y) x.a = 1 return y end print(p) local h = other " + "print(h() == other) " * 20 + "end print(pcall(g, true))\n"
        ov12_n2_c18 = ov12_note2 + " local function g(c) local function pick(x) if c then return x end return note end print(pick) local h = other " + "print(h() == other) " * 20 + "end print(pcall(g, true))\n"
        ov12_n2_twin_1l = ov12_note2 + " local function g(c) local x = {} local function p(y) x.a = 1 return y end print(p) local h = p(other) " + "print(h() == other) " * 20 + "end print(pcall(g, true))\n"
        ov12_n2_twin_ml = ov12_note2 + "\nlocal function g(c)\nlocal x = {}\nlocal function p(y) x.a = 1 return y end\nprint(p)\nlocal h = p(other)\n" + "print(h() == other)\n" * 20 + "end\nprint(pcall(g, true))\n"
        ov12_n3_loop_id = "local function note() return 1 end\nlocal r = print\nr = note\nlocal t = {}\nfor i = 1, 2 do\n\tt[i] = function() return r end\nend\nprint(rawequal(t[1], t[2]), r() == 1)\n"
        ov12_n3_loop_id_1l = "local function note() return 1 end local r = print r = note local t = {} for i = 1, 2 do t[i] = function() return r end end print(rawequal(t[1], t[2]), r())\n"
        ov12_n3_retcall = ov12_note + " local r = print r = note local function keep() return r end print(keep() == note) " + "print(r() == note) " * 20 + "\n"
        ov12_n3_sm_ml = 'local function idle()\n\treturn 1\nend\nlocal function running()\n\treturn debug.info(1, "f")\nend\nlocal state = idle\nstate = running\nlocal function current()\n\treturn state\nend\nprint(state() == running)\nprint(current()() == running)\n'
        ov12_n3_fn_keep = ov12_note + "\nlocal function f()\n\tlocal r = print\n\tr = note\n\tlocal function keep() return r end\n\treturn keep() == note, r() == note\nend\nprint(f())\n"
        ov12_n3_fn_loop = ov12_note + "\nlocal function f()\n\tlocal r = print\n\tr = note\n\tlocal t = {}\n\tfor i = 1, 2 do\n\t\tt[i] = function() return r end\n\tend\n\treturn rawequal(t[1], t[2]), r() == note\nend\nprint(f())\n"
        ov12_n3_pre = 'local function note() return 1 end\nlocal n = tonumber("2")\ndo\n\tlocal a = print\n\ta = note\n\tlocal k = function() return a end\n\tprint(k() == note)\nend\n'
        ov12_n3_gate_valtbl = ov12_n3_pre + "local b = {}\nlocal t = {}\nfor i = 1, n do\n\tt[i] = function() return b end\nend\nprint(rawequal(t[1], t[2]), t[1]() == b)\n"
        ov12_n3_gate_valcall = ov12_n3_pre + "local b = tostring(n)\nlocal t = {}\nfor i = 1, n do\n\tt[i] = function() return b end\nend\nprint(rawequal(t[1], t[2]), t[1]())\n"
        ov12_n3_gate_valcall_fn = "local function note() return 1 end\nlocal function f(n)\n\tdo\n\t\tlocal a = print\n\t\ta = note\n\t\tlocal k = function() return a end\n\t\tprint(k() == note)\n\tend\n\tlocal b = tostring(n)\n\tlocal t = {}\n\tfor i = 1, n do\n\t\tt[i] = function() return b end\n\tend\n\treturn rawequal(t[1], t[2]), t[1]()\nend\nprint(f(2))\n"
        # Astra v12e B31 (VAL-earlier/REF-later & REF-earlier/VAL-later, collapsed if-region vs plain
        # closure) at O1g0, O1g1, O2g0, O2g1 + R1 (S52 multi-line defPc) & R2 (N2 print(p) alias).
        b31_tmpl = 'local n=tonumber("2")\ndo local z=print print(z) end\ndo {B} local t={{}} for i=1,n do t[i]=function() return b end end print(rawequal(t[1],t[2])) end\nlocal a=print a=n local k={K} print(k())\n'
        b31_rev_collapsed = 'local n=tonumber("2")\ndo local z=print print(z) end\ndo local a=print a=n local k=if n then function() return a end else nil print(k()) end\nlocal b={} local t={} for i=1,n do t[i]=function() return b end end print(rawequal(t[1],t[2]))\n'
        for b31_lbl, b31_src in (
            ("AV12E_B31_n3_val_web", b31_tmpl.format(B="local b={}", K="if n then function() return a end else nil")),
            ("AV12E_B31_tostring", b31_tmpl.format(B="local b=tostring(n)", K="if n then function() return a end else nil")),
            ("AV12E_B31_localfn", b31_tmpl.format(B="local function b() return n end", K="if n then function() return a end else nil")),
            ("AV12E_B31_anonfn", b31_tmpl.format(B="local b=function() return 1 end", K="if n then function() return a end else nil")),
            ("AV12E_B31_ctrl_plainclo", b31_tmpl.format(B="local b={}", K="function() return a end")),
            ("AV12E_B31_ref_earlier_collapsed", b31_rev_collapsed),
        ):
            for opt in (1, 2):
                for g in (0, 1):
                    with self.subTest(case=b31_lbl, config=f"O{opt}g{g}"):
                        bc = H.compile_src(b31_src, opt, g)
                        status, detail, txt = H.check(dec_plain, b31_src, opt, g, bc=bc)
                        self.assertEqual(status, "pass", f"{b31_lbl} O{opt}g{g}: {detail}")
                        self.assertNotIn("(nil or ", txt or "")
        av12e_r1 = (
            "local function note() for i=1,100 do end end\n"
            "local function other() for i=1,100 do end end\nlocal function g()\n"
            "local function p1() return note end local h=other\n"
            "local function p2(x,c) if c then return note end return x end local z=if true then h else print local function p3() return other end\n"
            + "z()\n" * 20 + "end\nreturn g()\n"
        )
        av12e_r2 = (
            "local function note() for i = 1, 100 do end end\n"
            "local function p(y) print(y) return y end print(p) local h=if true then note else print\n"
            + "h()\n" * 20
        )
        # Astra v13 B36 + v14b B39/B45 (DUPCLOSURE vs NEWCLOSURE sharing + debug.info("n") preservation,
        # normal + forced across O0/O1/O2 g1/g2) + R5/R6/R6ARG + Opus C28/C30 ceilings.
        for b36_lbl, b36_src, opts in (
            ("AV13_B36_rec_rename", 'local function tick() end\nlocal t={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    t[i]=tick\nend\nreturn rawequal(t[1],t[2])\n', (1, 2)),
            ("AV13_B36_print", 'print(1)\nlocal t={}\nfor i=1,tonumber("2") do\n    local function print(j)\n        if j>0 then return print(j-1) end\n        return j\n    end\n    t[i]=print\nend\nreturn rawequal(t[1],t[2])\n', (1, 2)),
            ("AV14B_B45_name", 'local function tick() end\nlocal t={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    t[i]=tick\nend\nreturn rawequal(t[1],t[2]), debug.info(t[1],"n")\n', (0, 1, 2)),
            ("AV14B_B45_name_digit", 'local function tick() end\nlocal t={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    t[i]=tick\nend\nreturn string.find(debug.info(t[1],"n"),"%d")~=nil\n', (0, 1, 2)),
            ("AV14B_B45_print_name", 'print(1)\nlocal t={}\nfor i=1,tonumber("2") do\n    local function print(j)\n        if j>0 then return print(j-1) end\n        return j\n    end\n    t[i]=print\nend\nreturn rawequal(t[1],t[2]), debug.info(t[1],"n")\n', (0, 1, 2)),
            ("OC31_B45NAME_outer_live", 'local function tick() return "outer" end\nlocal t={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    t[i]=tick\nend\nreturn rawequal(t[1],t[2]), debug.info(t[1],"n"), tick()\n', (0, 1, 2)),
        ):
            for opt in opts:
                for g in (1, 2):
                    for mode, dec_m in (("normal", dec_plain), ("forced", dec_forced)):
                        with self.subTest(case=b36_lbl, mode=mode, config=f"O{opt}g{g}"):
                            bc = H.compile_src(b36_src, opt, g)
                            status, detail, _ = H.check(dec_m, b36_src, opt, g, bc=bc)
                            self.assertEqual(status, "pass", f"{b36_lbl} {mode} O{opt}g{g}: {detail}")
        # Opus C31 F1: later closure capturing a shadowed recursive local function must preserve
        # CAPTURE VAL / DUPCLOSURE closure identity (no reassigned scoped alias).
        for b45cap_lbl, b45cap_src in (
            ("OC31_B45CAP_only_u", 'local function tick() end\nlocal u={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    u[i]=function() return tick end\nend\nreturn rawequal(u[1],u[2])\n'),
            ("OC31_B45CAP_chain", 'local function tick() end\nlocal u={}\nfor i=1,tonumber("2") do\n    local function tick(j)\n        if j>0 then return tick(j-1) end\n        return j\n    end\n    local function a() return tick end\n    local function b() return a end\n    u[i]=b\nend\nreturn rawequal(u[1],u[2]), rawequal(u[1](),u[2]())\n'),
        ):
            for opt in (0, 1, 2):
                for g in (1, 2):
                    with self.subTest(case=b45cap_lbl, mode="normal", config=f"O{opt}g{g}"):
                        bc = H.compile_src(b45cap_src, opt, g)
                        status, detail, _ = H.check(dec_plain, b45cap_src, opt, g, bc=bc)
                        self.assertEqual(status, "pass", f"{b45cap_lbl} normal O{opt}g{g}: {detail}")
        av13_r_pre = "local function note() for i=1,100 do end end\nlocal x={}\n"
        av13_r4_b33 = av13_r_pre + "local function p(y) local f=x.a return y end do local a={} local v=x.a end local h=if true then note else print\n" + "h()\n" * 20
        av13_r4_print = av13_r_pre + "local function p(y) local f=print return y end do local a={} local v=print end local h=if true then note else print\n" + "h()\n" * 20
        av13_r5 = av13_r_pre + "local function pre() x.a=1 end\nlocal function pa() return note end\nlocal h=if true then note else print\nlocal function pb() pre() return note end\n" + "h()\n" * 20
        r5_param_mixed = av13_r_pre + "local function pre() x.a=1 end\nlocal function pa(y, c) if c then return note end return y end\nlocal h=if true then note else print\nlocal function pb(y) pre() return y end\nprint(pa, pb)\n" + "h()\n" * 20
        r5_cross_s_p = av13_r_pre + "local function pre() x.a=1 end\nlocal function pa() return note end\nlocal h=if true then note else print\nlocal function pb(y) pre() return y end\n" + "h()\n" * 20
        r5_cross_p_s = av13_r_pre + "local function pre() x.a=1 end\nlocal function pa(y) print(y) return y end\nlocal h=if true then note else print\nlocal function pb() pre() return note end\n" + "h()\n" * 20
        sv13_store_t_p = "local function note() for i=1,100 do end end\nlocal t={}\nlocal function p(y) t.v = y return y end t.p = p local h=if true then note else print\n" + "h()\n" * 20
        sv13_store_t_p_2 = "local function note() for i=1,100 do end end\nlocal t, k = {}, 1\nlocal function p(y) t.v = k return y end t.p = p local h=if true then note else print\n" + "h()\n" * 20
        av14b_r6a = "local function note() for i=1,100 do end end\nlocal t={}\nlocal function p(y) t.v=1 print(y) return y end " + "t.p=p note() " * 20 + "\nreturn t.v, t.p==p\n"
        av14b_r6b = "local t={}\nlocal function pre() t.z=1 end\nlocal function g()\nlocal function h() for i=1,100 do end end\nlocal u={}\n" + "u.a=h h()\n" * 20 + "end\nlocal function q(y) pre() return y end\nreturn pcall(g)\n"
        oc30_r6_tpk = "local function note() for i=1,100 do end end\nlocal t={}\nlocal function k() end\nlocal function p(y) t.v=1 print(y) return y end " + "t.p=k note() " * 20 + "\nreturn t.v\n"
        oc30_r6_tpv = "local function note() for i=1,100 do end end\nlocal t={}\nlocal v={}\nlocal function p(y) t.v=1 print(y) return y end " + "t.p=v note() " * 20 + "\nreturn t.v\n"
        oc30_r6_tvv = "local function note() for i=1,100 do end end\nlocal t={}\nlocal v={}\nlocal function p(y) t.v=1 print(y) return y end " + "t.v=v note() " * 20 + "\nreturn t.v\n"
        oc30_r6arg_tpp = "local function note(a) for i=1,100 do end end\nlocal t={}\nlocal function k() end\nlocal v={}\nlocal function p(y) t.v=1 print(y) return y end " + "t.p=p note(1) " * 20 + "\nreturn t.v\n"
        oc31_pre = "local function note(a) for i=1,100 do end end\nlocal t={x=1}\nlocal u={}\nlocal c=0\nlocal function k() end\nlocal v={}\n"
        oc31_mret_c18 = oc31_pre + "local function p(y) t.v=k return y, 1 end " + "t.v=k note() " * 20 + "\nreturn t.v, t.p==p, G\n"
        oc31_mret_neg = oc31_pre + "local function p(y) t.v=1 print(y) return y, 1 end " + "t.v=k note() " * 20 + "\nreturn t.v, t.p==p\n"
        oc31_r6key_key = oc31_pre + "local function p(y) t.v=k return y end " + "t.p=k note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_tbl = oc31_pre + "local function p(y) t.v=k return y end " + "u.v=k note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_val = oc31_pre + "local function p(y) t.v=k return y end " + "t.v=v note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_glb = oc31_pre + "local function p(y) G=y return y end " + "H=note note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_par = oc31_pre + "local function p(y) t.v=y return y end " + "t.v=k note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_idx = oc31_pre + "local function p(y) t[1]=k return y end " + "t[2]=k note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_mret = oc31_pre + "local function p(y) t.v=k return y, 1 end " + "t.p=k note() " * 20 + "\nreturn t.v, t.p, u.v, G, H\n"
        oc31_r6key_const = oc31_pre + "local function p(y) t.v=1 return y end " + "t.v=k note() " * 20 + "\nreturn t.v\n"
        oc31_mret_neg_concat = oc31_pre + 'local s=tostring(1)\nlocal function p(y) t.v=1 print(y) return y, s.."a" end ' + "t.v=k note() " * 20 + "\nreturn t.v\n"
        oc31_r6key_val_G_k = oc31_pre + "local function p(y) t.v=G return y end " + "t.v=k note() " * 20 + "\nreturn t.v\n"
        oc31_r6key_val_msin_k = oc31_pre + "local function p(y) t.v=math.sin return y end " + "t.v=k note() " * 20 + "\nreturn t.v\n"
        oc32_ctl_tmp_ma = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local tt={t} local c=0 local m=0 m=m+1\nlocal function k() end\nlocal function p(y, w) u.v=w return y end ' + 't.v, u.v = 5, 6 note() ' * 20 + '\nreturn t.v\n'
        oc32_rw_cf2_cd = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local c=0 local d=0 local e=1 local s="key"\nlocal function k() end\nlocal function p(y) t.v=c return y end ' + 't.v=d note() ' * 20 + '\nreturn t.v\n'
        oc32_rw_cf2_par2_c = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local c=0 local d=0 local e=1 local s="key"\nlocal function k() end\nlocal function p(y, w) t.v=w return y end ' + 't.v=c note() ' * 20 + '\nreturn t.v\n'
        oc32_rw_mx2_concat = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local tt={t} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.v=k return y, s.."a" end ' + 't.v=k note() ' * 20 + '\nreturn t.v\n'
        oc32_rw_fp_mret_idx = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local tt={t} local c=0 local n=2 local s="key" local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.v=k return y, t.x end ' + 't.v=k note() ' * 20 + '\nreturn t.v\n'
        oc32_rw_mx3g_neg = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local tt={t} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y) t.v=k return y, -m end ' + 't.v=k note(1) ' * 20 + '\nreturn t.v\n'
        oc32_rw_mx4t_neg = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local s=tostring(1) local m=0 m=m+1\nlocal function k() end\nlocal function p(y) t.v=k return y, -m end ' + 't.v=k note(-m) ' * 20 + '\nreturn t.v\n'
        g2_mx4t_nested_arg = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local m=0 m=m+1 local function k() end local function f(x) return x + 1 end\nlocal function p(y) t.v=k return y, -m end ' + 't.v=k note(f(-m)) ' * 20 + '\nreturn t.v\n'
        oc33_hdr = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\n'
        oc33_lb_xlt_ml_prev = oc33_hdr + 'local function p(y)\n t.a=1\n t.b=k\n return y\nend\n' + 't.a=1\nt.b=k note()\n' * 20 + 'return t.b, t.v\n'
        oc33_lb_xlt_mx_argnext = oc33_hdr + 'local function p(y)\n t.v=k\n return y,\n -m\nend\n' + 't.v=k note(\n-m)\n' * 20 + 'return t.b, t.v\n'
        oc33_lb_xl2_glb_prev = oc33_hdr + 'local function p(y)\n G=k\n t.b=k\n return y\nend\n' + 'G=k\nt.b=k note()\n' * 20 + 'return t.b\n'
        oc33_lb_xl2_set2_same_ml = oc33_hdr + 'local function p(y)\n t.a=k\n t.b=k\n return y\nend\n' + 't.a=k t.b=k note()\n' * 20 + 'return t.b\n'
        # Opus C38/C39 Option (b1) must-be-0 twin pins (VW3_wcall, F1, F2, F3, F4, F4b, F6a, F6b, F8, B4_orf, B5_orr):
        oc39_hdr = (
            'local function note(a) for i=1,100 do end end\n'
            'local t={x=1} local u={} local s=tostring(1) local m=0 m=m+1 local n=0 n=n+1 local r=0 r=r+1 '
            'local q=G0 local w=G1 local function k() end local function f(x) return x end '
            'local m2=0 m2=m2+1 local s3=tostring(3) local tt={x={}}\n'
        )
        oc39_st10 = 't.a=m t.c=r t.d=s t.e=m2 t.f=s3 t.g=w t.h=q t.i=f t.j=u'
        oc38_vw3_wcall = oc39_hdr + 'local function p(y)\n n = q and t.x\n t.b = k\n return y\nend\n' + 'n = q and t.x t.b = k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f1_otbl = oc39_hdr + f'local function p(y) if q then {oc39_st10} end t.b=k return y end ' + f'if q then u.a=m t.c=r t.d=s t.e=m2 t.f=s3 t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f1_reord = oc39_hdr + f'local function p(y) if q then {oc39_st10} end t.b=k return y end ' + f'if q then t.c=r t.a=m t.d=s t.e=m2 t.f=s3 t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f1_wh_exact = oc39_hdr + f'local function p(y) while q do {oc39_st10} end t.b=k return y end ' + f'while q do {oc39_st10} end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f2_or_flat = oc39_hdr + 'local function p(y) if m == r then n = q or r end return y end ' + 'n = q or r note() ' * 20 + '\nreturn n\n'
        oc39_f2_or_wrongbr = oc39_hdr + 'local function p(y) if m == r then n = q or r end return y end ' + 'if m ~= r then n = q or r end note() ' * 20 + '\nreturn n\n'
        oc39_b5_orr_np = oc39_hdr + 'local function p(y) t.b=k n = q or r return y end ' + 'n = q or r note() ' * 20 + '\nreturn t.b, n\n'
        oc39_b4_orf_o1 = oc39_hdr + 'local function p(y) n = f(m) or r return y end ' + 'n = m or r note() ' * 20 + '\nreturn n\n'
        oc39_f3_kk = oc39_hdr + 'local function p(y) t.b=k k(k()) return y end ' + 't.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f3_add = oc39_hdr + 'local function p(y) t.b=k k(m+1) return y end ' + 't.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f4_k2 = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=m+1 t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=m+2 t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f4_src = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=m+1 t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=r+1 t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f4b_or_rhs = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=q or r t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=q or m t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f4b_ife_sw = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=if q then r else m t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=if q then m else r t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f4b_lt_gt = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=m<r t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=m>r t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f4b_tbl_k = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n={} t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=5 t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc39_f6a_noret = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 return y end t.g=w t.h=q t.i=f t.j=u t.l=n t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 end t.g=w t.h=q t.i=f t.j=u t.l=n t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f6b_pz_half = oc39_hdr + 'local function p(y, z) if z then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 end t.g=w t.h=q t.i=f t.j=u t.l=n t.b=k return y end ' + 't.a=m t.c=r t.g=w t.h=q t.i=f t.j=u t.l=n t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f6b_pze_both = oc39_hdr + 'local function p(y, z) if z then t.a=m t.c=r t.d=s t.e=m2 else t.f=s3 t.g=w t.h=q end t.i=f t.j=u t.l=n t.b=k return y end ' + 't.a=m t.c=r t.d=s t.e=m2 t.f=s3 t.g=w t.h=q t.i=f t.j=u t.l=n t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f6b_pze_none = oc39_hdr + 'local function p(y, z) if z then t.a=m t.c=r t.d=s t.e=m2 else t.f=s3 t.g=w t.h=q end t.i=f t.j=u t.l=n t.b=k return y end ' + 't.i=f t.j=u t.l=n t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f8_val_loc = oc39_hdr + f'local function p(y) if q then t.z={{}} {oc39_st10} end t.b=k return y end ' + f'if q then t.z=m {oc39_st10} end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f8_tbl_loc = oc39_hdr + f'local function p(y) if q then tt.x.y=m {oc39_st10} end t.b=k return y end ' + f'if q then u.y=m {oc39_st10} end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f8_key_loc = oc39_hdr + f'local function p(y) if q then t[m+1]=r {oc39_st10} end t.b=k return y end ' + f'if q then t[m]=r {oc39_st10} end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f8_br_loc = oc39_hdr + f'local function p(y) if #s == r then {oc39_st10} t.l=n end t.b=k return y end ' + f'if n == r then {oc39_st10} t.l=n end t.b=k note() ' * 20 + '\nreturn t.b\n'
        oc39_f8_om_loc = oc39_hdr + 'local function p(y) if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=t.x+m t.g=w t.h=q t.i=f t.j=u end t.b=k return y end ' + 'if q then t.a=m t.c=r t.d=s t.e=m2 t.f=s3 n=r+m t.g=w t.h=q t.i=f t.j=u end t.b=k note() ' * 20 + '\nreturn t.b, n\n'
        oc32_c18_par2k = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local u={} local tt={t} local s=tostring(1) local m=0 m=m+1\nlocal function k() end local function f(x) return x end\nlocal function p(y, w) t.v=w return y end ' + 't.v=k note() ' * 20 + '\nreturn t.v\n'
        oc32_c18g2_cf_c = 'local function note(a) for i=1,100 do end end\nlocal t={x=1} local c=0 local s="key"\nlocal function k() end\nlocal function p(y) t.v=c return y end ' + 't.v=c note() ' * 20 + '\nreturn t.v\n'
        oc30_r6arg_stpar = "local function note(a) for i=1,100 do end end\nlocal t={}\nlocal function k() end\nlocal v={}\nlocal function p(y) t.v=y return y end " + "t.v=k note(1) " * 20 + "\nreturn t.v\n"
        oc30_r6c18_self = "local function note() for i=1,100 do end end\nlocal t={}\nlocal function p(y) t.p = p return y end " + "t.p=p note() " * 20 + "\nreturn t.v, t.p==p\n"
        oc30_r6arg_c18_par = "local function note(a) for i=1,100 do end end\nlocal t={}\nlocal function k() end\nlocal v={}\nlocal function p(y) t.v=y return y end " + "t.v=note note(1) " * 20 + "\nreturn t.v\n"
        oc30_b40ctl_r104 = 'local events = {} local function V(tag, n) events[#events + 1] = tag .. ":" .. tostring(n) return n end local function B(b) return b end local function run(n) local i = 0 while i < 4 do i += 1 if B(i == 3) then continue end if (B(n == 7) and V("x", -n) >= V("y", 2)) or B(false) then elseif V("v", i) <= 1 then break elseif i <= n then return n end end return -i end print(run(0), run(1), run(2), run(7)) print(table.concat(events, " "))\n'
        oc30_e2actl_r104 = 'local LOG = {} local function T(k) LOG[#LOG + 1] = "T " .. tostring(k) return k end local function f(a) T(1) if a > 1 then do return "early" end T(2) end T(3) do return a end T(4) return "dead" end for a = 0, 3 do LOG[#LOG + 1] = tostring(f(a)) end print(table.concat(LOG, " ")) return #LOG\n'
        oc30_re_tw_x2 = "local function note() for i=1,100 do end end\nlocal x={} local function p(y) local f=x.a return y end local h=print do local f=x.a end h=note h() h()\n"
        oc30_argctl_x20 = "local function note() for i=1,100 do end end\nlocal t={} local function q() " + " ".join(f"t.f{i}={i}" for i in range(14)) + " return note end do local a=0 " + " ".join(f"t.f{i}={i}" for i in range(14)) + " end local h=note" + " h(1)" * 20 + "\n"
        s7_forloop = "local function note() return 1 end local function a(t) for _, v in t do end local function y() return 2 end return y(), 1 end local function b() return note() end return a({}), b()\n"
        s7_ifblock = "local function note() return 1 end local function a(c) if c then local t = {} print(t ~= nil) end local function y() return 2 end return y(), 1 end local function b() return note() end return a(true), b()\n"
        s7_wrapcall = "local function note() return 1 end local function a() return note() end local function b() return coroutine.wrap(note)() end return a(), b()\n"
        s7_select = "local function note() return 1 end local function a() return note() end local function b() return select(1, tostring)(0) end return a(), b()\n"
        s7_ornoop = "local function note() return 1 end local function noop() end local function a() return note() end local function b(o) local h = o.cb or noop return h() end return a(), b({})\n"
        s7_n2_settableks = "local function note() return 1 end\nlocal function setup(M)\n\tM.a = function(t) t.n = 1 end\n\treturn M end local function z() return note() end\nreturn setup, z, note\n"
        opus_cowrap_n4 = (
            " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(4))
            + " local function run() local co = coroutine.wrap(function() return 1 end) return co() end local s = 0 "
            + " ".join(f"s = f{i}(s, {i})" for i in range(4))
            + " print(run()) print(s) return s\n"
        )
        sonnet_v6_o1_mutual = (
            "local n = 0 local function note() n += 1 end "
            "local function a() note() return 1 end "
            "local function b() note() return 2 end "
            "local function c() note() return 3 end "
            "return a(), b(), c(), n\n"
        )
        sonnet_v6_nit1_getters = (
            "local function no() return false end "
            "local function g0() return false end local function g1() return false end "
            "local function g2() return false end local function g3() return false end "
            "return no(), g0, g1, g2, g3\n"
        )
        sonnet_namecall = "local t = { Kick = function(self) return 1 end } local function onAdded(p) return p:Kick() end print(onAdded(t))\n"
        for label, src, opt, forbid in (
            ("O1_table_lit_mt", o1_mt, 1, "(nil or "),
            ("S6_closeupvals", s6_closeupvals, 1, "(nil or "),
            ("S6_setglobal", s6_closeupvals.replace("return mt", "stored = mt\nreturn mt"), 1, "(nil or "),
            ("S6_setlist", s6_setlist, 1, "(nil or "),
            ("S11_dynkey", s11_dyn, 1, "(nil or "),
            ("S11_mixed_array_hash", s11_mixed, 1, "(nil or "),
            ("S11_trailing_branch", s11_branch, 1, "(nil or "),
            ("S13_empty_child_print", s13_print, 1, "(nil or "),
            ("S13_empty_child_ret", s13_ret, 1, "(nil or "),
            ("S14_b5_1line_O1", b5_1line_chain, 1, "(nil or "),
            ("S14_sonnet_v5_b1_O1", sonnet_v5_b1, 1, "(nil or "),
            ("S14_xv_O1", s14_xv, 1, "(nil or "),
            ("S15_ret2", s15_ret2, 1, "(nil or "),
            ("S15_vararg", s15_vararg, 1, "(nil or "),
            ("S16_o0_closing", s16_o0, 0, "(nil or "),
            ("S19_regreuse", s19_regreuse, 1, "(nil or "),
            ("S21_dyn_last", s21_dyn_last, 1, "(nil or "),
            ("S21_dyn_first", s21_dyn_first, 1, "(nil or "),
            ("S23_print", s23_print, 1, "(nil or "),
            ("S23_ret2", s23_ret2, 1, "(nil or "),
            ("S27_o0_store", s27_o0_store, 0, "(nil or "),
            ("S27_o0_store_call", s27_o0_store.replace("\n 1}", "\n f()}"), 0, "(nil or "),
            ("S28_lone_import", s28_lone_import, 1, "(nil or "),
            ("Sonnet_v8_S2b_jump", sv8_s2b_jump, 1, "(nil or "),
            ("Sonnet_v8_Na_print", sv8_na_print, 1, "(nil or "),
            ("Sonnet_v8_N7_apply", n7_apply_tostring, 1, "(nil or "),
            ("Sonnet_v8_N7_f_print", n7_f_print, 1, "(nil or "),
            ("S35_unrelated_producer", s35_unrel_prod, 1, "(nil or "),
            ("S35_sibling_producer", s35_sib_prod, 1, "(nil or "),
            ("S36_o0_stripped", s36_o0_strip, 0, "(nil or "),
            ("S37_singleton_upval", s37_singleton_upval, 1, "(nil or "),
            ("Sonnet_v9_SF2", sv9_sf2, 1, "(nil or "),
            ("Sonnet_v9_SF3_straight", sv9_sf3_str, 1, "(nil or "),
            ("Sonnet_v9_SF3_branch", sv9_sf3_br, 1, "(nil or "),
            ("S39_unused_second_result", s39_unused, 1, "(nil or "),
            ("S39_one_producer", s39_one, 1, "(nil or "),
            ("S40_scratch_call_wildcard", s40_scratch, 1, "(nil or "),
            ("S40_converse_close", s40_converse, 1, "(nil or "),
            ("SV10_V1_do_tmp_O1", sv10_do_tmp, 1, "(nil or "),
            ("SV10_V1_do_tmp_O2", sv10_do_tmp, 2, "(nil or "),
            ("SV10_V1_for_loop_O1", sv10_for_loop, 1, "(nil or "),
            ("SV10_V1_do_x20_O1", sv10_do_x20, 1, "(nil or "),
            ("SV10_V1_do_x20_O2", sv10_do_x20, 2, "(nil or "),
            ("SV10_V1_ml_pre_O1", sv10_ml_pre, 1, "(nil or "),
            ("SV10_V1_ml_pre_O2", sv10_ml_pre, 2, "(nil or "),
            ("OV10_fuzz_r2_3600023_min_O1", ov10_r2_base + "log(main(3))\n", 1, "(nil or "),
            ("OV10_fuzz_r2_3600023_min_O2", ov10_r2_base + "log(main(3))\n", 2, "(nil or "),
            ("OV10_fuzz_r2_3600023_x20_O1", ov10_r2_base + "log(main(1)) " * 20 + "\n", 1, "(nil or "),
            ("OV10_fuzz_r2_3600023_x20_O2", ov10_r2_base + "log(main(1)) " * 20 + "\n", 2, "(nil or "),
            ("OV11_dead_pick_plain_alias_ml_O1", ov11_dead_ml, 1, "(nil or "),
            ("OV11_dead_pick_plain_alias_ml_x20_O1", ov11_dead_ml_x20, 1, "(nil or "),
            ("OV11_dead_pick_plain_alias_ml_x20_O2", ov11_dead_ml_x20, 2, "(nil or "),
            ("OV11_many_dead_picks_ml_x5_O1", ov11_many_ml_x5, 1, "(nil or "),
            ("OV11_many_dead_picks_ml_x5_O2", ov11_many_ml_x5, 2, "(nil or "),
            ("OV11_ref_plain_alias_ml_x20_O1", ov11_ref_ml_x20, 1, "(nil or "),
            ("OV11_ref_plain_alias_ml_x20_O2", ov11_ref_ml_x20, 2, "(nil or "),
            ("OV11_getter_alias_ml_x20_O1", ov11_getter_ml_x20, 1, "(nil or "),
            ("OV11_span_alias_if_O1", ov11_span_alias_if, 1, "(nil or "),
            ("OV11_span_alias_if_O2", ov11_span_alias_if, 2, "(nil or "),
            ("OV11_span_end_alias_O1", ov11_span_end_alias, 1, "(nil or "),
            ("OV11_span_end_alias_O2", ov11_span_end_alias, 2, "(nil or "),
            ("OV11_span_hdr_alias_O1", ov11_span_hdr_alias, 1, "(nil or "),
            ("OV11_pcorder_2prod_O1", ov11_pcorder_2prod, 1, "(nil or "),
            ("OV11_pcorder_2prod_O2", ov11_pcorder_2prod, 2, "(nil or "),
            ("OV11_capnoret_1l_O1", ov11_capnoret_1l, 1, "(nil or "),
            ("OV11_capnoret_1l_O2", ov11_capnoret_1l, 2, "(nil or "),
            ("OV11_twoprod_diffcaps_O1", ov11_twoprod_diffcaps, 1, "(nil or "),
            ("OV11_twoprod_diffcaps_O2", ov11_twoprod_diffcaps, 2, "(nil or "),
            ("OV11_paramret_mixed_hdr_O1", ov11_paramret_mixed_hdr, 1, "(nil or "),
            ("OV11_paramret_mixed_hdr_O2", ov11_paramret_mixed_hdr, 2, "(nil or "),
            ("OV11_andor_orK_1l_O1", ov11_andor_orK_1l, 1, "(nil or "),
            ("OV11_andor_orK_1l_O2", ov11_andor_orK_1l, 2, "(nil or "),
            ("OV11_andor_andK_1l_O1", ov11_andor_andK_1l, 1, "(nil or "),
            ("OV11_andor_andK_1l_O2", ov11_andor_andK_1l, 2, "(nil or "),
            ("OV11_andor_orLocal_1l_O1", ov11_andor_orLocal_1l, 1, "(nil or "),
            ("OV11_andor_orLocal_1l_O2", ov11_andor_orLocal_1l, 2, "(nil or "),
            ("OV11_andor_yorLocal_1l_O1", ov11_andor_yorLocal_1l, 1, "(nil or "),
            ("OV11_andor_yorLocal_1l_O2", ov11_andor_yorLocal_1l, 2, "(nil or "),
            ("A11_S52_overlap_O1", a11_s52, 1, "(nil or "),
            ("A11_S52_overlap_O2", a11_s52, 2, "(nil or "),
            ("A11_S53_ork_O1", a11_s53_ork, 1, "(nil or "),
            ("A11_S53_ork_O2", a11_s53_ork, 2, "(nil or "),
            ("A11_S53_andk_O1", a11_s53_andk, 1, "(nil or "),
            ("A11_S53_andk_O2", a11_s53_andk, 2, "(nil or "),
            ("OV12_bigprod_scoped_1l_O1", ov12_big_scoped, 1, "(nil or "),
            ("OV12_bigprod_open_1l_O1", ov12_big_open, 1, "(nil or "),
            ("OV12_bigprod_fp_1l_O1", ov12_big_fp, 1, "(nil or "),
            ("OV12_N1_big_aliasif_O1", ov12_n1_aliasif, 1, "(nil or "),
            ("OV12_N1_big_store_O1", ov12_n1_store, 1, "(nil or "),
            ("OV12_N1_big_ml_O1", ov12_n1_ml, 1, "(nil or "),
            ("OV12_N2_param_O1", ov12_n2_param, 1, "(nil or "),
            ("OV12_N2_nostore_O1", ov12_n2_nostore, 1, "(nil or "),
            ("OV12_N2_pure_other_O1", ov12_n2_other, 1, "(nil or "),
            ("OV12_N2_c18_other_O1", ov12_n2_c18, 1, "(nil or "),
            ("OV12_N2_twin_1l_O1", ov12_n2_twin_1l, 1, "(nil or "),
            ("OV12_N2_twin_ml_O1", ov12_n2_twin_ml, 1, "(nil or "),
            ("OV12_N3_loop_id_O1", ov12_n3_loop_id, 1, "(nil or "),
            ("OV12_N3_loop_id_O2", ov12_n3_loop_id, 2, "(nil or "),
            ("OV12_N3_loop_id_1l_O1", ov12_n3_loop_id_1l, 1, "(nil or "),
            ("OV12_N3_loop_id_1l_O2", ov12_n3_loop_id_1l, 2, "(nil or "),
            ("OV12_N3_retcall_O1", ov12_n3_retcall, 1, "(nil or "),
            ("OV12_N3_retcall_O2", ov12_n3_retcall, 2, "(nil or "),
            ("OV12_N3_sm_ml_O1", ov12_n3_sm_ml, 1, "(nil or "),
            ("OV12_N3_sm_ml_O2", ov12_n3_sm_ml, 2, "(nil or "),
            ("OV12_N3_fn_keep_O1", ov12_n3_fn_keep, 1, "(nil or "),
            ("OV12_N3_fn_keep_O2", ov12_n3_fn_keep, 2, "(nil or "),
            ("OV12_N3_fn_loop_O1", ov12_n3_fn_loop, 1, "(nil or "),
            ("OV12_N3_fn_loop_O2", ov12_n3_fn_loop, 2, "(nil or "),
            ("OV12_N3_gate_valtbl_O0", ov12_n3_gate_valtbl, 0, "(nil or "),
            ("OV12_N3_gate_valtbl_O1", ov12_n3_gate_valtbl, 1, "(nil or "),
            ("OV12_N3_gate_valtbl_O2", ov12_n3_gate_valtbl, 2, "(nil or "),
            ("OV12_N3_gate_valcall_O0", ov12_n3_gate_valcall, 0, "(nil or "),
            ("OV12_N3_gate_valcall_O1", ov12_n3_gate_valcall, 1, "(nil or "),
            ("OV12_N3_gate_valcall_O2", ov12_n3_gate_valcall, 2, "(nil or "),
            ("OV12_N3_gate_valcall_fn_O0", ov12_n3_gate_valcall_fn, 0, "(nil or "),
            ("OV12_N3_gate_valcall_fn_O1", ov12_n3_gate_valcall_fn, 1, "(nil or "),
            ("OV12_N3_gate_valcall_fn_O2", ov12_n3_gate_valcall_fn, 2, "(nil or "),
            ("AV12E_R1_s52_multiline_defpc_O1", av12e_r1, 1, "(nil or "),
            ("AV12E_R1_s52_multiline_defpc_O2", av12e_r1, 2, "(nil or "),
            ("AV12E_R2_n2_printp_alias_O1", av12e_r2, 1, "(nil or "),
            ("AV12E_R2_n2_printp_alias_O2", av12e_r2, 2, "(nil or "),
            ("AV13_R5_merged_cpc_O1", av13_r5, 1, "(nil or "),
            ("AV13_R5_merged_cpc_O2", av13_r5, 2, "(nil or "),
            ("R5_param_mixed_O1", r5_param_mixed, 1, "(nil or "),
            ("R5_param_mixed_O2", r5_param_mixed, 2, "(nil or "),
            ("R5_cross_s_p_O1", r5_cross_s_p, 1, "(nil or "),
            ("R5_cross_s_p_O2", r5_cross_s_p, 2, "(nil or "),
            ("R5_cross_p_s_O1", r5_cross_p_s, 1, "(nil or "),
            ("R5_cross_p_s_O2", r5_cross_p_s, 2, "(nil or "),
            ("AV14B_R6A_O1", av14b_r6a, 1, "(nil or "),
            ("AV14B_R6A_O2", av14b_r6a, 2, "(nil or "),
            ("AV14B_R6B_O1", av14b_r6b, 1, "(nil or "),
            ("AV14B_R6B_O2", av14b_r6b, 2, "(nil or "),
            ("OC30_R6_tpk_O1", oc30_r6_tpk, 1, "(nil or "),
            ("OC30_R6_tpk_O2", oc30_r6_tpk, 2, "(nil or "),
            ("OC30_R6_tpv_O1", oc30_r6_tpv, 1, "(nil or "),
            ("OC30_R6_tpv_O2", oc30_r6_tpv, 2, "(nil or "),
            ("OC30_R6_tvv_O1", oc30_r6_tvv, 1, "(nil or "),
            ("OC30_R6_tvv_O2", oc30_r6_tvv, 2, "(nil or "),
            ("OC30_R6ARG_tpp_O1", oc30_r6arg_tpp, 1, "(nil or "),
            ("OC30_R6ARG_tpp_O2", oc30_r6arg_tpp, 2, "(nil or "),
            ("OC30_R6ARG_stpar_O1", oc30_r6arg_stpar, 1, "(nil or "),
            ("OC30_R6ARG_stpar_O2", oc30_r6arg_stpar, 2, "(nil or "),
            ("OC30_B40CTL_R104_O1", oc30_b40ctl_r104, 1, "(nil or "),
            ("OC30_B40CTL_R104_O2", oc30_b40ctl_r104, 2, "(nil or "),
            ("OC30_E2ACTL_R104_O1", oc30_e2actl_r104, 1, "(nil or "),
            ("OC30_E2ACTL_R104_O2", oc30_e2actl_r104, 2, "(nil or "),
            ("OC31_MRET_NEG_O1", oc31_mret_neg, 1, "(nil or "),
            ("OC31_MRET_NEG_O2", oc31_mret_neg, 2, "(nil or "),
            ("OC31_R6KEY_key_O1", oc31_r6key_key, 1, "(nil or "),
            ("OC31_R6KEY_key_O2", oc31_r6key_key, 2, "(nil or "),
            ("OC31_R6KEY_tbl_O1", oc31_r6key_tbl, 1, "(nil or "),
            ("OC31_R6KEY_tbl_O2", oc31_r6key_tbl, 2, "(nil or "),
            ("OC31_R6KEY_val_O1", oc31_r6key_val, 1, "(nil or "),
            ("OC31_R6KEY_val_O2", oc31_r6key_val, 2, "(nil or "),
            ("OC31_R6KEY_glb_O1", oc31_r6key_glb, 1, "(nil or "),
            ("OC31_R6KEY_glb_O2", oc31_r6key_glb, 2, "(nil or "),
            ("OC31_R6KEY_par_O1", oc31_r6key_par, 1, "(nil or "),
            ("OC31_R6KEY_par_O2", oc31_r6key_par, 2, "(nil or "),
            ("OC31_R6KEY_idx_O1", oc31_r6key_idx, 1, "(nil or "),
            ("OC31_R6KEY_idx_O2", oc31_r6key_idx, 2, "(nil or "),
            ("OC31_R6KEY_MRET_key_O1", oc31_r6key_mret, 1, "(nil or "),
            ("OC31_R6KEY_MRET_key_O2", oc31_r6key_mret, 2, "(nil or "),
            ("OC31_R6KEY_const_1_vs_k_O1", oc31_r6key_const, 1, "(nil or "),
            ("OC31_R6KEY_const_1_vs_k_O2", oc31_r6key_const, 2, "(nil or "),
            ("OC31_MRET_NEG_concat_O1", oc31_mret_neg_concat, 1, "(nil or "),
            ("OC31_MRET_NEG_concat_O2", oc31_mret_neg_concat, 2, "(nil or "),
            ("OC31_R6KEY_val_G_k_O1", oc31_r6key_val_G_k, 1, "(nil or "),
            ("OC31_R6KEY_val_G_k_O2", oc31_r6key_val_G_k, 2, "(nil or "),
            ("OC31_R6KEY_val_msin_k_O1", oc31_r6key_val_msin_k, 1, "(nil or "),
            ("OC31_R6KEY_val_msin_k_O2", oc31_r6key_val_msin_k, 2, "(nil or "),
            ("OC32_CTL_TMP_ma_O1", oc32_ctl_tmp_ma, 1, "(nil or "),
            ("OC32_CTL_TMP_ma_O2", oc32_ctl_tmp_ma, 2, "(nil or "),
            ("OC32_RW_CF2_cd_same0_O1", oc32_rw_cf2_cd, 1, "(nil or "),
            ("OC32_RW_CF2_cd_same0_O2", oc32_rw_cf2_cd, 2, "(nil or "),
            ("OC32_RW_CF2_par2_c_O1", oc32_rw_cf2_par2_c, 1, "(nil or "),
            ("OC32_RW_CF2_par2_c_O2", oc32_rw_cf2_par2_c, 2, "(nil or "),
            ("OC32_RW_MX2_concat_O1", oc32_rw_mx2_concat, 1, "(nil or "),
            ("OC32_RW_MX2_concat_O2", oc32_rw_mx2_concat, 2, "(nil or "),
            ("OC32_RW_FP_mret_idx_O1", oc32_rw_fp_mret_idx, 1, "(nil or "),
            ("OC32_RW_FP_mret_idx_O2", oc32_rw_fp_mret_idx, 2, "(nil or "),
            ("OC32_RW_MX3G_neg_O1", oc32_rw_mx3g_neg, 1, "(nil or "),
            ("OC32_RW_MX3G_neg_O2", oc32_rw_mx3g_neg, 2, "(nil or "),
            ("OC32_RW_MX4T_neg_O1", oc32_rw_mx4t_neg, 1, "(nil or "),
            ("OC32_RW_MX4T_neg_O2", oc32_rw_mx4t_neg, 2, "(nil or "),
            ("G2_mx4t_nested_call_arg_O1", g2_mx4t_nested_arg, 1, "(nil or "),
            ("G2_mx4t_nested_call_arg_O2", g2_mx4t_nested_arg, 2, "(nil or "),
            ("OC33_LB_XLT_ml_prevline_O1", oc33_lb_xlt_ml_prev, 1, "(nil or "),
            ("OC33_LB_XLT_ml_prevline_O2", oc33_lb_xlt_ml_prev, 2, "(nil or "),
            ("OC33_LB_XLT_mx_argnext_O1", oc33_lb_xlt_mx_argnext, 1, "(nil or "),
            ("OC33_LB_XLT_mx_argnext_O2", oc33_lb_xlt_mx_argnext, 2, "(nil or "),
            ("OC33_LB_XL2_glb_prevline_ml_O1", oc33_lb_xl2_glb_prev, 1, "(nil or "),
            ("OC33_LB_XL2_glb_prevline_ml_O2", oc33_lb_xl2_glb_prev, 2, "(nil or "),
            ("OC33_LB_XL2_set2_sameline_ml_O1", oc33_lb_xl2_set2_same_ml, 1, "(nil or "),
            ("OC33_LB_XL2_set2_sameline_ml_O2", oc33_lb_xl2_set2_same_ml, 2, "(nil or "),
            # Opus C38/C39 Option (b1) must-be-0 twin pins (VW3_wcall, F1, F2, F3, F4, F4b, F6a, F6b, F8, B4_orf, B5_orr):
            ("OC38_VW3_wcall_O2", oc38_vw3_wcall, 2, "(nil or "),
            ("OC39b_F1_otbl_O1", oc39_f1_otbl, 1, "(nil or "),
            ("OC39b_F1_otbl_O2", oc39_f1_otbl, 2, "(nil or "),
            ("OC39b_F1_reord_O1", oc39_f1_reord, 1, "(nil or "),
            ("OC39b_F1_reord_O2", oc39_f1_reord, 2, "(nil or "),
            ("OC39b_F1_wh_exact_O1", oc39_f1_wh_exact, 1, "(nil or "),
            ("OC39b_F1_wh_exact_O2", oc39_f1_wh_exact, 2, "(nil or "),
            ("OC39b_F2_or_flat_O1", oc39_f2_or_flat, 1, "(nil or "),
            ("OC39b_F2_or_flat_O2", oc39_f2_or_flat, 2, "(nil or "),
            ("OC39b_F2_or_wrongbr_O1", oc39_f2_or_wrongbr, 1, "(nil or "),
            ("OC39b_F2_or_wrongbr_O2", oc39_f2_or_wrongbr, 2, "(nil or "),
            ("OC39b_B5_orr_exactNP_O1", oc39_b5_orr_np, 1, "(nil or "),
            ("OC39b_B5_orr_exactNP_O2", oc39_b5_orr_np, 2, "(nil or "),
            ("OC39b_B4_orf_flat_O1", oc39_b4_orf_o1, 1, "(nil or "),
            ("OC39b_F3_kk_O1", oc39_f3_kk, 1, "(nil or "),
            ("OC39b_F3_kk_O2", oc39_f3_kk, 2, "(nil or "),
            ("OC39b_F3_add_O1", oc39_f3_add, 1, "(nil or "),
            ("OC39b_F3_add_O2", oc39_f3_add, 2, "(nil or "),
            ("OC39b_F4_k2_O1", oc39_f4_k2, 1, "(nil or "),
            ("OC39b_F4_k2_O2", oc39_f4_k2, 2, "(nil or "),
            ("OC39b_F4_src_O1", oc39_f4_src, 1, "(nil or "),
            ("OC39b_F4_src_O2", oc39_f4_src, 2, "(nil or "),
            ("OC39b_F4b_or_rhs_O1", oc39_f4b_or_rhs, 1, "(nil or "),
            ("OC39b_F4b_or_rhs_O2", oc39_f4b_or_rhs, 2, "(nil or "),
            ("OC39b_F4b_ife_sw_O1", oc39_f4b_ife_sw, 1, "(nil or "),
            ("OC39b_F4b_ife_sw_O2", oc39_f4b_ife_sw, 2, "(nil or "),
            ("OC39b_F4b_lt_gt_O1", oc39_f4b_lt_gt, 1, "(nil or "),
            ("OC39b_F4b_lt_gt_O2", oc39_f4b_lt_gt, 2, "(nil or "),
            ("OC39b_F4b_tbl_k_O1", oc39_f4b_tbl_k, 1, "(nil or "),
            ("OC39b_F4b_tbl_k_O2", oc39_f4b_tbl_k, 2, "(nil or "),
            ("OC39b_F6a_noret_O1", oc39_f6a_noret, 1, "(nil or "),
            ("OC39b_F6a_noret_O2", oc39_f6a_noret, 2, "(nil or "),
            ("OC39b_F6b_pz_half_O1", oc39_f6b_pz_half, 1, "(nil or "),
            ("OC39b_F6b_pz_half_O2", oc39_f6b_pz_half, 2, "(nil or "),
            ("OC39b_F6b_pze_both_O1", oc39_f6b_pze_both, 1, "(nil or "),
            ("OC39b_F6b_pze_both_O2", oc39_f6b_pze_both, 2, "(nil or "),
            ("OC39b_F6b_pze_none_O1", oc39_f6b_pze_none, 1, "(nil or "),
            ("OC39b_F6b_pze_none_O2", oc39_f6b_pze_none, 2, "(nil or "),
            ("OC39b_F8_val_loc_O1", oc39_f8_val_loc, 1, "(nil or "),
            ("OC39b_F8_val_loc_O2", oc39_f8_val_loc, 2, "(nil or "),
            ("OC39b_F8_tbl_loc_O1", oc39_f8_tbl_loc, 1, "(nil or "),
            ("OC39b_F8_tbl_loc_O2", oc39_f8_tbl_loc, 2, "(nil or "),
            ("OC39b_F8_key_loc_O1", oc39_f8_key_loc, 1, "(nil or "),
            ("OC39b_F8_key_loc_O2", oc39_f8_key_loc, 2, "(nil or "),
            ("OC39b_F8_br_loc_O1", oc39_f8_br_loc, 1, "(nil or "),
            ("OC39b_F8_br_loc_O2", oc39_f8_br_loc, 2, "(nil or "),
            ("OC39b_F8_om_loc_O1", oc39_f8_om_loc, 1, "(nil or "),
            ("OC39b_F8_om_loc_O2", oc39_f8_om_loc, 2, "(nil or "),
            ("Sonnet_v7_forloop", s7_forloop, 1, "(nil or "),
            ("Sonnet_v7_ifblock", s7_ifblock, 1, "(nil or "),
            ("Sonnet_v7_wrapcall", s7_wrapcall, 1, "(nil or "),
            ("Sonnet_v7_select", s7_select, 1, "(nil or "),
            ("Sonnet_v7_ornoop", s7_ornoop, 1, "(nil or "),
            ("Sonnet_v7_N2_settableks", s7_n2_settableks, 1, "(nil or "),
            ("Opus_cowrap_N4", opus_cowrap_n4, 1, "(nil or "),
            ("Sonnet_v6_O1_mutual", sonnet_v6_o1_mutual, 1, "(nil or "),
            ("Sonnet_v6_NIT1_getters", sonnet_v6_nit1_getters, 1, "(nil or "),
            ("Sonnet_namecall_1line", sonnet_namecall, 1, "(nil or "),
            ("S4_long_global", o1_long_global, 1, "(nil or "),
            ("S4_local_global", o1_local_global, 1, "(nil or "),
            ("SF2_trailing_gap", sf2_trailing, 2, "(nil or big)"),
            ("S8_multiline_args", s8_multiline_args, 2, "(nil or big)"),
        ):
            for g in (1, 2):
                with self.subTest(case=label, config=f"O{opt}g{g}"):
                    ok0, exp, bc = H.run_program(src, opt, g)
                    self.assertTrue(ok0, exp)
                    okd, text, errs = dec_plain.decompile(bc)
                    self.assertTrue(okd and errs == 0, text)
                    self.assertNotIn(forbid, text)
                    ok1, got, _ = H.run_program(text, opt, g)
                    self.assertTrue(ok1 and got == exp, got)
        # Opus C28/C30: exact guard counts on byte/code-identical twins:
        for label, src, opt, g_exp in (
            ("AV13_R4_b33_O1", av13_r4_b33, 1, {1: 20, 2: 20}),
            ("AV13_R4_b33_O2", av13_r4_b33, 2, {1: 20, 2: 20}),
            ("AV13_R4_both_print_O1", av13_r4_print, 1, {1: 20, 2: 20}),
            ("AV13_R4_both_print_O2", av13_r4_print, 2, {1: 20, 2: 20}),
            ("SV13_S_store_t_p_O1", sv13_store_t_p, 1, {1: 20, 2: 20}),
            ("SV13_S_store_t_p_O2", sv13_store_t_p, 2, {1: 20, 2: 20}),
            ("SV13_S_store_t_p_2_O1", sv13_store_t_p_2, 1, {1: 20, 2: 20}),
            ("SV13_S_store_t_p_2_O2", sv13_store_t_p_2, 2, {1: 20, 2: 20}),
            ("OC30_R6C18_selfstore_O1", oc30_r6c18_self, 1, {1: 20, 2: 20}),
            ("OC30_R6C18_selfstore_O2", oc30_r6c18_self, 2, {1: 20, 2: 20}),
            ("OC30_R6ARG_C18_parstore_O1", oc30_r6arg_c18_par, 1, {1: 20, 2: 20}),
            ("OC30_R6ARG_C18_parstore_O2", oc30_r6arg_c18_par, 2, {1: 20, 2: 20}),
            ("OC30_RE_TW_x2_O1", oc30_re_tw_x2, 1, {1: 2, 2: 0}),
            ("OC30_RE_TW_x2_O2", oc30_re_tw_x2, 2, {1: 2, 2: 0}),
            ("OC28_PRE_TW_big_q_blk_arg_ctl_O1", oc30_argctl_x20, 1, {1: 0, 2: 1}),
            ("OC28_PRE_TW_big_q_blk_arg_ctl_O2", oc30_argctl_x20, 2, {1: 0, 2: 1}),
            ("OC31_MRET_C18_tvk_n1_O1", oc31_mret_c18, 1, {1: 20, 2: 20}),
            ("OC31_MRET_C18_tvk_n1_O2", oc31_mret_c18, 2, {1: 20, 2: 20}),
            ("OC32_C18_PAR2K_O1", oc32_c18_par2k, 1, {1: 20, 2: 20}),
            ("OC32_C18_PAR2K_O2", oc32_c18_par2k, 2, {1: 20, 2: 20}),
            ("OC32_C18G2_CF_c_O1", oc32_c18g2_cf_c, 1, {1: 0, 2: 20}),
            ("OC32_C18G2_CF_c_O2", oc32_c18g2_cf_c, 2, {1: 0, 2: 20}),
        ):
            for g in (1, 2):
                with self.subTest(case=label, config=f"O{opt}g{g}"):
                    ok0, exp, bc = H.run_program(src, opt, g)
                    self.assertTrue(ok0, exp)
                    okd, text, errs = dec_plain.decompile(bc)
                    self.assertTrue(okd and errs == 0, text)
                    self.assertEqual(text.count("(nil or "), g_exp[g], f"{label} O{opt}g{g} expected {g_exp[g]} guards")
                    ok1, got, _ = H.run_program(text, opt, g)
                    self.assertTrue(ok1 and got == exp, got)
        # Astra S21 permutation invariance: a >4-element table mixing 4 direct-call callbacks with a
        # dynamic callback calling `note` must produce identical guarding whether the dynamic entry
        # is first or last in the constructor.
        s21_perm_first = (
            'local function note() return debug.info(1,"f") end '
            "local t={function() local h=print h=note return h()==note end,"
            "function() note() end,function() note() end,function() note() end,function() note() end} "
            "print(note()) return t\n"
        )
        s21_perm_last = (
            'local function note() return debug.info(1,"f") end '
            "local t={function() note() end,function() note() end,function() note() end,function() note() end,"
            "function() local h=print h=note return h()==note end} "
            "print(note()) return t\n"
        )
        _, t_first, _ = dec_plain.decompile(H.compile_src(s21_perm_first, 1, 1))
        _, t_last, _ = dec_plain.decompile(H.compile_src(s21_perm_last, 1, 1))
        self.assertEqual(t_first.count("(nil or "), t_last.count("(nil or "))
        self.assertEqual(t_first.count("(nil or "), 1)
        # Astra S26: >4 point bucket splits representatives by owner shape (single-line vs multiline)
        # so 3 single-line callbacks never evict a multiline callback from the same table literal.
        s26_src = (
            "local function note() return 1 end\n"
            "local t={function() return note() end,function(k) k() end,function(k) k() end,"
            "function(k) k() end,function(k) k()\nreturn 1 end} return t\n"
        )
        for g in (1, 2):
            okd, s26_txt, errs = dec_plain.decompile(H.compile_src(s26_src, 1, g))
            self.assertTrue(okd and errs == 0, s26_txt)
            self.assertEqual(re.findall(r"\(nil or ([A-Za-z0-9_]+)\)", s26_txt), ["note"], s26_txt)
        # Sonnet v8 S2a: self-capture (`DUPCLOSURE R; CAPTURE VAL R`) must resolve to `fact`, not stale
        # scratch `note` (only 1 self-recursive guard on `fact`, 0 on `note`).
        for lbl, s2a_src in (
            ("SV8_S2a_andor", "local function note() return 1 end note() note() local function fact(n) return n == 0 and 1 or fact(n - 1) end local function b() return note() end return fact(3), b()\n"),
            ("SV8_S2a_if", "local function note() return 1 end note() note() local function fact(n) if n == 0 then return 1 end return fact(n - 1) end local function b() return note() end return fact(3), b()\n"),
        ):
            for g in (1, 2):
                okd, s2a_txt, errs = dec_plain.decompile(H.compile_src(s2a_src, 1, g))
                self.assertTrue(okd and errs == 0, s2a_txt)
                self.assertEqual(re.findall(r"\(nil or ([A-Za-z0-9_]+)\)", s2a_txt), ["fact"], f"{lbl} O1g{g}: {s2a_txt}")
        # Astra S25 & S38 & Opus v8 cliff pins: exact parameter/result-slot CFG return summaries
        # (including open RETURN fixed prefixes, S38) + no `-4` wildcard overflow on 17-way dispatchers.
        s25_base = "local function f0() return 1 end local function f1() return 2 end local function f2() return 3 end "
        s25_tail = " return f0(),f1(),f2(),run(4)\n"
        for lbl, mid, exp_g in (
            ("S25_unused_param", "local function pick(x,y) return x end local function run(c) local h=pick(f0,c) return h() end", ["f0"]),
            ("S25_slot2", "local function pick() return f0,f1 end local function run() local _,h=pick() return h() end", ["f1"]),
            ("S25_cfg_join", "local function pick(c) local v=f0 if c then v=f1 end return v end local function run() local h=pick(false) return h() end", ["f0", "f1"]),
            ("S25_multret_prefix", "local function pick(x,y) return x end local function run(c) local h=pick(f0,math.random()) return h() end", ["f0"]),
            ("S38_open_ret_call", "local function pick() return f0,f1,math.random() end local function run() local _,h=pick() return h() end", ["f1"]),
            ("S38_open_ret_vararg", "local function pick(...) return f0,f1,... end local function run() local _,h=pick() return h() end", ["f1"]),
        ):
            for g in (1, 2):
                okd, s25_txt, errs = dec_plain.decompile(H.compile_src(s25_base + mid + s25_tail, 1, g))
                self.assertTrue(okd and errs == 0, s25_txt)
                got_g = sorted(re.findall(r"\(nil or ([A-Za-z0-9_]+)\)", s25_txt))
                self.assertEqual(got_g, exp_g, f"{lbl} O1g{g}: {s25_txt}")
        # Opus C13, C14 (all 6), and C14b (all 3) exact-callee O1g1/O1g2 readability ceilings +
        # `cliff_v8.py` + Astra S41 exact callee pins (asserting decompile success and exact names).
        opus_dyn_or_n4 = (
            " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(4))
            + " local function run(c) local h = (c and f1) or f2 return h(1, 2) end local s = 0 "
            + " ".join(f"s = f{i}(s, {i})" for i in range(4))
            + " print(run(true)) print(s) return s\n"
        )
        opus_dyn_or_rep10 = (
            " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(4))
            + " local function run(c) local h = (c and f1) or f2 return h(1, 2) end local s = 0 "
            + " ".join(["s = f1(s, 1)"] * 10)
            + " print(run(true)) print(s) return s\n"
        )
        sv8_na_settableks = 'local function note() return 1 end local function a(t) t.x = "s" local h = note return h() end local function b() return note() end return a({}), b()\n'
        s34_recycled_ref = (
            "local function note() return 1 end "
            + "".join(f"do local function z{i}() return {i} end print(z{i}()) end " for i in range(20))
            + "local h=print h=note local function a() return h() end return note(),a\n"
        )
        ov10_s34_no_z = "local function note() return 1 end local h=print h=note local function a() return h() end return note(),a\n"
        ov10_s34_note_x20 = (
            "local function note() return 1 end "
            + "".join(f"do local function z{i}() return {i} end print(z{i}()) end " for i in range(3))
            + "local h=print h=note local function a() return h() end "
            + "print(note()) " * 20 + "return a\n"
        )
        nit4_pre = "local function note() return 1 end local function other() return 2 end "
        nit4_body = "local function run(c) local h if c then h = note else h = other end local function use() return h() end return use end "
        nit4_two_branch = nit4_pre + nit4_body + "local function b() return note() + other() end return run(true)(), b()\n"
        nit4_ref_form = nit4_pre + "local function run(c) local h local function use() return h() end if c then h = note else h = other end return use end local function b() return note() + other() end return run(true)(), b()\n"
        nit4_unrel20 = (
            nit4_pre + nit4_body
            + " ".join(f"local function u{i}() return {i} end" for i in range(20))
            + " local function b() return note() + other() end return run(true)(), b(), "
            + ", ".join(f"u{i}()" for i in range(20)) + "\n"
        )
        nit4_rep10 = nit4_pre + nit4_body + "local function b() local s = 0 " + " ".join(["s = s + note() + other()"] * 10) + " return s end return run(true)(), b()\n"
        nit4_20b = nit4_pre + nit4_body + " ".join(f"local function b{i}() return note() end" for i in range(20)) + " return run(true)(), " + ", ".join(f"b{i}()" for i in range(20)) + "\n"
        s41_or_kill = "local function note() return 1 end local function other() return 2 end local h=print local function use() return h() end h=other or c return note(),other(),use\n"
        s41_or_write = "local function note() return 1 end local function other() return 2 end if c then print(c) end local h=print local function use() return h() end h=c or note return note(),other(),use\n"
        acc20_defs = " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(20))
        acc20_body = " ".join(f"s = f{i}(s, {i})" for i in range(20))
        s25_acc20 = f"{acc20_defs} local function pick(x,y) return x end local function run(c) local h=pick(f0,c) return h(1,2) end local s = 0 {acc20_body} print(run(4)) print(s) return s\n"
        d17_defs = " ".join(f"local function d{i}(a, b) return a * b + {i} end" for i in range(17))
        d17_br = " ".join(f"elseif c == {i} then h = d{i}" for i in range(1, 17))
        d17_src = f"{acc20_defs} {d17_defs} local function run(c) local h if c == 0 then h = d0 {d17_br} end return h(1, 2) end local s = 0 {acc20_body} print(run(3)) print(s) return s\n"
        for lbl, csrc, exp_names in (
            ("C13_OPUS_dyn_or_N4", opus_dyn_or_n4, ["f1", "f2"]),
            ("C13_SV8_Na_settableks_temp", sv8_na_settableks, ["note"]),
            ("C13_cliff_S25_acc20_pick_unused", s25_acc20, ["f0"]),
            ("C13_cliff_overflow_disp17_unrel20", d17_src, []),
            ("C14_SV9_NIT4_two_branch", nit4_two_branch, ["note", "other"]),
            ("C14_OV9_NIT4_ref_form", nit4_ref_form, ["note", "other"]),
            ("C14_OV9_NIT4_unrel20", nit4_unrel20, ["note", "other"]),
            ("C14_OV9_NIT4_rep10", nit4_rep10, sorted(["note"] * 10 + ["other"] * 10)),
            ("C14_OV9_NIT4_20b", nit4_20b, ["note"] * 20),
            ("C14_OV9_C13_dyn_or_rep10", opus_dyn_or_rep10, ["f1"] * 10),
            ("C14b_S34_recycled_ref_straight", s34_recycled_ref, ["note"]),
            ("C14b_S34_recycled_ref_branch", "if ... then print(1) end " + s34_recycled_ref, ["note"]),
            ("C14b_OV10_S34_no_z", ov10_s34_no_z, ["note"]),
            ("C14b_OV10_S34_note_x20", ov10_s34_note_x20, ["note"] * 20),
            ("S41_or_kill", s41_or_kill, ["other"]),
            ("S41_or_write", s41_or_write, ["note"]),
        ):
            for g in (1, 2):
                with self.subTest(case=lbl, config=f"O1g{g}"):
                    okd, ctxt, errs = dec_plain.decompile(H.compile_src(csrc, 1, g))
                    self.assertTrue(okd and errs == 0, ctxt)
                    self.assertEqual(sorted(re.findall(r"\(nil or ([A-Za-z0-9_]+)\)", ctxt)), exp_names, ctxt)
        # Opus v8 dynamic-callee scoping pin: on one-line N=20 accumulators with a dynamic trigger
        # (`cowrap` = 0, `or`/`join` <= 2, `reassign`/`callres` <= 1), unrelated helpers stay unwrapped.
        for trig_name, trig_def, trig_call, max_g in (
            ("cowrap_N20", "local function run() local co = coroutine.wrap(function() return 1 end) return co() end", "print(run())", 0),
            ("or_N20", "local function run(c) local h = (c and f1) or f2 return h(1, 2) end", "print(run(true))", 2),
            ("join_N20", "local function run(c) local h if c then h = f1 else h = f2 end return h(1, 2) end", "print(run(true))", 2),
            ("reassign_N20", "local function run() local h = f1 h = f2 return h(1, 2) end", "print(run())", 1),
            ("callres_N20", "local function pick() return f0 end local function run() local h = pick() return h(1, 2) end", "print(run())", 1),
        ):
            with self.subTest(case=f"Opus_dyn_{trig_name}"):
                defs = " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(20))
                calls = " ".join(f"s = f{i}(s, {i})" for i in range(20))
                src = f"{defs} {trig_def} local s = 0 {calls} {trig_call} print(s) return s\n"
                okd, txt, errs = dec_plain.decompile(H.compile_src(src, 1, 1))
                self.assertTrue(okd and errs == 0, txt)
                self.assertLessEqual(txt.count("(nil or "), max_g, txt)
        # Opus C12 one-line zero-guard pins (no helper-count cliff): N=20 O1g1, R029 one-line O1g1, N=160 O2g1.
        for label, n, opt in (("C12_N20_O1g1", 20, 1), ("C12_N160_O2g1", 160, 2)):
            with self.subTest(case=label):
                funcs = " ".join(f"local function f{i}(a, b) return a + b + {i % 3} end" for i in range(n))
                calls = " ".join(f"total += f{i}(total, {i})" for i in range(n))
                src = f"local total = 0 {funcs} {calls} print(total)\n"
                bc = H.compile_src(src, opt, 1)
                okd, text, errs = dec_plain.decompile(bc)
                self.assertTrue(okd and errs == 0, text)
                self.assertNotIn("(nil or ", text)
        r029_src = dict(H.load_cases(TESTS / "regress.luau"))["R029_deep_call_accumulator"]
        r029_1line = " ".join(
            ln.strip() for ln in r029_src.splitlines() if ln.strip() and not ln.strip().startswith("--")
        )
        okd, r029_text, errs = dec_plain.decompile(H.compile_src(r029_1line, 1, 1))
        self.assertTrue(okd and errs == 0, r029_text)
        self.assertNotIn("(nil or ", r029_text)
        # Deterministic visit-count scaling checks (Astra S5, S9, S10, S17, S20, S22; Sonnet v5 S1):
        # - S5: computeCallTargets linear on straight-line and loop local global aliases;
        # - S9 / S22 / Sonnet S1: partitioned point index keeps minified table callbacks AND untagged
        #   same-line helpers O(N) (zero visits on direct-only same-line helpers);
        # - S10: protoSharesLine pair memoization avoids rescanning large callees per call (O(1) repeat);
        # - S17 / S20: hasForeignChildLine precomputes spans + lower-bound closing check -> O(N) on BOTH
        #   O0 empty children AND O2 zero-opt-witness multiline children (both loops counted).
        import pluau
        bundle_src = BUILD.read_text()
        m_s5_str_call = "\tstepCallTarget(idx, q, code, multiWrite, cur, srcKind, liveRef, prov, provPc, elev, lprod, bigRunMemo, qLines, ins, mrBase)"
        m_s5_blk_call = "\tstepCallTarget(idx, q, code, multiWrite, cur, sk, lr, pr, pp, el, lprod, bigRunMemo, qLines, ins, mrBase)"
        m_s5_str = "if ins.op == OP.CALL then\n\t\t\t\t\trecordCallTarget("
        m_s9 = "for _, owner in list do\n\t\tif owner ~= callee and not isAncestorOf("
        m_s10 = "for ln in small.set do"
        m_s17 = "for _, cid in p.p do\n\t\t\t\tlocal c = idx.chunk.protos[cid]"
        m_s20 = "for _, ch in kids do\n\t\t\tlocal clo, chi = ch.clo, ch.chi"
        m_s29 = "while pc < q.sizecode do\n\t\t\tlocal ins = code[pc]\n\t\t\tif ins then\n\t\t\t\tlocal ln = qLines[pc]"
        m_s30_for = "for i = 1, nq do\n\t\tlocal qi = qSeq[i]"
        m_s30_wh = "while j > 0 and cSeq[j + 1] ~= qi do"
        m_ac_for = "for i = 1, nq do\n\t\tlocal tok = qSeq[i]"
        m_ac_wh = "while st ~= 1 and not gotoTbl[st][tok] do"
        m_pt_add = "local c3 = n3 and table.clone(n3) or {}"
        m_pt_ul1 = "for s, k in b do\n\t\t\tif a[s] == nil then"
        m_pt_ul2 = "for s, bc in b do\n\t\t\tlocal mc, grew = ptUnionLvl(a[s], bc, lvl + 1, memo)"
        m_r7_leaf = "for _, pid in node do\n\t\t\tif pid == -2 then"
        m_ref_scc = "for sid = 1, #sccs do"
        m_cw_fold = "for i = n, 1, -1 do\n\t\tlocal sameSeg = i < n and closeAt[i] == closeAt[i + 1]"
        m_dyn_probe = "for _, entry in dtl do\n\t\t\t\t\t\tif ptHas(entry.dt, callee.id)"
        m_dyn_hits = "for _, dt in hits do\n\t\t\t\t\t\tif checkOwnerList("
        m_prov_leaf = "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\tlocal sp = spanAt(spans, k)\n\t\t\tif sp then\n\t\t\t\tlocal c = sp.cpc or -1"
        m_prov_memo_w = "row[spans] = best"
        m_s57_lazy_cap = "if j.a == 1 then\n\t\t\t\t\tlocal w = duRun.readWeb(j, j.b, find)"
        m_s57_lazy_cr = "if j.capRefs then\n\t\t\t\t\tfor cr in j.capRefs do"
        m_s57_eager_cap = "if (jop == OP.CAPTURE and j.a == 1 and r == j.b) or (j.capRefs and j.capRefs[r]) then"
        m_n1_bigstep = "for _, op in ix.presentOps do\n\t\tif not bodyOps[op] then"
        m_s55_ix_leaf = "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\tlocal l = keyLeaves[k]"
        m_s55_ix_ch = "local nxt = byLvl[lvl + 1]\n\tfor _, ch in node do"
        m_s55_ix_rc = "for _, pn in par[n] do\n\t\t\t\tc += rc[pn]"
        m_s55_up = "for _, pn in par[n] do\n\t\t\t\tif not seen[pn] then"
        m_s60_walk = "while #stack > 0 do\n\t\t\tlocal n = table.remove(stack)\n\t\t\tlocal i = rootPos[n]"
        m_s65_dense = "for _, tr in tl do\n\t\t\tif ptHas(tr, k) then\n\t\t\t\tpos[#pos + 1] = tr"
        m_s69_hits = "hm[k] = pos\n\treturn pos"
        m_s62_leaf = "for _, lf in leaves do\n\t\tm += rc[lf]"
        m_s67_pv = "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\tlocal c = trieSegMinCpcAtLine(tsi, calleeId, k, unionMemo)"
        m_s68_seg = "local c = trieNodeMinCpc(tree[nodeIdx], calleeId, memo)\n\t\t\t\tif c < best then best = c end"
        m_s58_sgl = "local function getSingleProdSpans(lprod, calleeId)"
        m_s58_tpm = "local function trieProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)"
        m_s58_tli = "local function getTrieSegIndex(lprod)"
        m_s59_he_small = "for _, e in lprod.paramEntries do\n\t\t\t\t\tif e.pid ~= calleeId and e.pid ~= qId"
        m_s63_he_node = "local function addHeEntryToNode(node, e)"
        m_s63_he_query = "if heNodeMatches(tree[nodeIdx], calleeId, qId, elevOp) then"
        m_s56_pe_build = "local cpc1, id1 = hCpc[1], hId[1]"
        m_s56_pe_entry = "local function localProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)"
        m_s56_pe_exc = "local c = (sp.pid1 == calleeId) and (sp.cpc2 or math.huge) or (sp.cpc or -1)\n\t\t\t\tif c < best then best = c end"
        m_s66_rw = "local function readsWrites(i)"
        m_s71_mlp = "local b = ix.byOp[pop]\n\tlocal allowPo = (ins.op ~= OP.GETUPVAL)"
        m_s71_b40 = "local cix = getCloCalleeIndex(lprod, calleeId)"
        for m, exp_cnt in (
            (m_s5_str_call, 1), (m_s5_blk_call, 2), (m_s5_str, 2), (m_s9, 1), (m_s10, 1),
            (m_s17, 1), (m_s20, 1), (m_s29, 1), (m_s30_for, 1), (m_s30_wh, 1),
            (m_ac_for, 1), (m_ac_wh, 1), (m_pt_add, 1), (m_pt_ul1, 1), (m_pt_ul2, 1),
            (m_r7_leaf, 1), (m_ref_scc, 1), (m_cw_fold, 1), (m_dyn_probe, 1), (m_dyn_hits, 1), (m_prov_leaf, 1), (m_prov_memo_w, 1),
            (m_s57_lazy_cap, 1), (m_s57_lazy_cr, 1), (m_s57_eager_cap, 1), (m_n1_bigstep, 1),
            (m_s55_ix_leaf, 1), (m_s55_ix_ch, 1), (m_s55_ix_rc, 1), (m_s55_up, 1), (m_s60_walk, 1), (m_s65_dense, 1), (m_s69_hits, 1),
            (m_s62_leaf, 1), (m_s67_pv, 1), (m_s68_seg, 1),
            (m_s58_sgl, 1), (m_s58_tpm, 1), (m_s58_tli, 1),
            (m_s59_he_small, 1), (m_s63_he_node, 1), (m_s63_he_query, 1),
            (m_s56_pe_build, 1), (m_s56_pe_entry, 1), (m_s56_pe_exc, 1), (m_s66_rw, 1), (m_s71_mlp, 1), (m_s71_b40, 1),
        ):
            self.assertEqual(bundle_src.count(m), exp_cnt, f"marker count mismatch for {m!r}")
        inst_src = (
            bundle_src
            .replace(m_s5_str_call, "\t_G.__S5_VISITS = (_G.__S5_VISITS or 0) + 1\n\t\t\t" + m_s5_str_call, 1)
            .replace(m_s5_blk_call, "\t_G.__S5_VISITS = (_G.__S5_VISITS or 0) + 1\n\t\t\t" + m_s5_blk_call)
            .replace(m_s9, "for _, owner in list do\n\t\t_G.__S9_VISITS = (_G.__S9_VISITS or 0) + 1\n\t\tif owner ~= callee and not isAncestorOf(", 1)
            .replace(m_s10, "for ln in small.set do _G.__S10_VISITS = (_G.__S10_VISITS or 0) + 1", 1)
            .replace(m_s17, "for _, cid in p.p do\n\t\t\t\t_G.__S17_VISITS = (_G.__S17_VISITS or 0) + 1\n\t\t\t\tlocal c = idx.chunk.protos[cid]", 1)
            .replace(m_s20, "for _, ch in kids do\n\t\t\t_G.__S20_VISITS = (_G.__S20_VISITS or 0) + 1\n\t\t\tlocal clo, chi = ch.clo, ch.chi", 1)
            .replace(m_s29, "while pc < q.sizecode do\n\t\t\t_G.__S29_VISITS = (_G.__S29_VISITS or 0) + 1\n\t\t\tlocal ins = code[pc]\n\t\t\tif ins then\n\t\t\t\tlocal ln = qLines[pc]", 1)
            .replace(m_s30_for, "for i = 1, nq do\n\t\t_G.__S30_VISITS = (_G.__S30_VISITS or 0) + 1\n\t\tlocal qi = qSeq[i]", 1)
            .replace(m_s30_wh, "while j > 0 and cSeq[j + 1] ~= qi do _G.__S30_VISITS = (_G.__S30_VISITS or 0) + 1", 1)
            .replace(m_ac_for, "for i = 1, nq do\n\t\t_G.__AC_VISITS = (_G.__AC_VISITS or 0) + 1\n\t\tlocal tok = qSeq[i]", 1)
            .replace(m_ac_wh, "while st ~= 1 and not gotoTbl[st][tok] do _G.__AC_VISITS = (_G.__AC_VISITS or 0) + 1", 1)
            .replace(m_pt_add, "_G.__PT_VISITS = (_G.__PT_VISITS or 0) + 1\n\t" + m_pt_add, 1)
            .replace(m_pt_ul1, "for s, k in b do\n\t\t\t_G.__PT_VISITS = (_G.__PT_VISITS or 0) + 1\n\t\t\tif a[s] == nil then", 1)
            .replace(m_pt_ul2, "for s, bc in b do\n\t\t\t_G.__PT_VISITS = (_G.__PT_VISITS or 0) + 1\n\t\t\tlocal mc, grew = ptUnionLvl(a[s], bc, lvl + 1, memo)", 1)
            .replace(m_r7_leaf, "for _, pid in node do\n\t\t\t_G.__R7_VISITS = (_G.__R7_VISITS or 0) + 1\n\t\t\tif pid == -2 then", 1)
            .replace(m_ref_scc, "for sid = 1, #sccs do\n\t\t_G.__REF_SCC = (_G.__REF_SCC or 0) + 1", 1)
            .replace(m_cw_fold, "for i = n, 1, -1 do\n\t\t_G.__CW_FOLD = (_G.__CW_FOLD or 0) + 1\n\t\tlocal sameSeg = i < n and closeAt[i] == closeAt[i + 1]", 1)
            .replace(m_dyn_probe, "for _, entry in dtl do\n\t\t\t\t\t\t_G.__DYN_PROBES = (_G.__DYN_PROBES or 0) + 1\n\t\t\t\t\t\tif ptHas(entry.dt, callee.id)", 1)
            .replace(m_dyn_hits, "for _, dt in hits do\n\t\t\t\t\t\t_G.__DYN_HITS = (_G.__DYN_HITS or 0) + 1\n\t\t\t\t\t\tif checkOwnerList(", 1)
            .replace(m_prov_leaf, "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\t_G.__PROV_LEAVES = (_G.__PROV_LEAVES or 0) + 1\n\t\t\tlocal sp = spanAt(spans, k)\n\t\t\tif sp then\n\t\t\t\tlocal c = sp.cpc or -1", 1)
            .replace(m_prov_memo_w, "row[spans] = best\n\t\t_G.__S62_MEM = (_G.__S62_MEM or 0) + 1", 1)
            .replace(m_s57_lazy_cap, "if j.a == 1 then\n\t\t\t\t\t_G.__S57_REFCAP = (_G.__S57_REFCAP or 0) + 1\n\t\t\t\t\tlocal w = duRun.readWeb(j, j.b, find)", 1)
            .replace(m_s57_lazy_cr, "if j.capRefs then\n\t\t\t\t\tfor cr in j.capRefs do\n\t\t\t\t\t\t_G.__S57_REFCAP = (_G.__S57_REFCAP or 0) + 1", 1)
            .replace(m_s57_eager_cap, "if (jop == OP.CAPTURE and j.a == 1 and r == j.b) or (j.capRefs and j.capRefs[r]) then\n\t\t\t\t_G.__S57_REFCAP = (_G.__S57_REFCAP or 0) + 1", 1)
            .replace(m_n1_bigstep, "for _, op in ix.presentOps do\n\t\t_G.__N1_BIGSTEP = (_G.__N1_BIGSTEP or 0) + 1\n\t\tif not bodyOps[op] then", 1)
            .replace(m_s55_ix_leaf, "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\t_G.__S55_WORK = (_G.__S55_WORK or 0) + 1\n\t\t\tlocal l = keyLeaves[k]", 1)
            .replace(m_s55_ix_ch, "local nxt = byLvl[lvl + 1]\n\tfor _, ch in node do\n\t\t_G.__S55_WORK = (_G.__S55_WORK or 0) + 1", 1)
            .replace(m_s55_ix_rc, "for _, pn in par[n] do\n\t\t\t\t_G.__S55_WORK = (_G.__S55_WORK or 0) + 1\n\t\t\t\tc += rc[pn]", 1)
            .replace(m_s55_up, "for _, pn in par[n] do\n\t\t\t\t_G.__S55_WORK = (_G.__S55_WORK or 0) + 1\n\t\t\t\tif not seen[pn] then", 1)
            .replace(m_s60_walk, "while #stack > 0 do\n\t\t\t_G.__S60_WALK = (_G.__S60_WALK or 0) + 1\n\t\t\tlocal n = table.remove(stack)\n\t\t\tlocal i = rootPos[n]", 1)
            .replace(m_s65_dense, "for _, tr in tl do\n\t\t\t_G.__S65_DENSE = (_G.__S65_DENSE or 0) + 1\n\t\t\tif ptHas(tr, k) then\n\t\t\t\tpos[#pos + 1] = tr", 1)
            .replace(m_s69_hits, "hm[k] = pos\n\t_G.__S69_HITS = (_G.__S69_HITS or 0) + #pos\n\treturn pos", 1)
            .replace(m_s62_leaf, "for _, lf in leaves do\n\t\t_G.__S62_WORK = (_G.__S62_WORK or 0) + 1\n\t\tm += rc[lf]", 1)
            .replace(m_s67_pv, "if lvl == 3 then\n\t\tfor _, k in node do\n\t\t\t_G.__S67_PV = (_G.__S67_PV or 0) + 1\n\t\t\t_G.__S62_WORK = (_G.__S62_WORK or 0) + 1\n\t\t\tlocal c = trieSegMinCpcAtLine(tsi, calleeId, k, unionMemo)", 1)
            .replace(m_s68_seg, "_G.__S68_SEG = (_G.__S68_SEG or 0) + 1\n\t\t\t\t_G.__S62_SGL = (_G.__S62_SGL or 0) + 1\n\t\t\t\tlocal c = trieNodeMinCpc(tree[nodeIdx], calleeId, memo)\n\t\t\t\tif c < best then best = c end", 1)
            .replace(m_s58_sgl, "local function getSingleProdSpans(lprod, calleeId)\n\t_G.__S58_SGL = (_G.__S58_SGL or 0) + 1", 1)
            .replace(m_s58_tpm, "local function trieProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)\n\t_G.__S58_TPM = (_G.__S58_TPM or 0) + 1", 1)
            .replace(m_s58_tli, "local function getTrieSegIndex(lprod)\n\t_G.__S58_TLI = (_G.__S58_TLI or 0) + 1", 1)
            .replace(m_s59_he_small, "for _, e in lprod.paramEntries do\n\t\t\t\t\t_G.__S56_HE = (_G.__S56_HE or 0) + 1\n\t\t\t\t\tif e.pid ~= calleeId and e.pid ~= qId", 1)
            .replace(m_s63_he_node, "local function addHeEntryToNode(node, e)\n\t_G.__S56_HE = (_G.__S56_HE or 0) + 1\n\t_G.__S63_HE = (_G.__S63_HE or 0) + 1", 1)
            .replace(m_s63_he_query, "_G.__S63_HE = (_G.__S63_HE or 0) + 1\n\t\t\t\t\t\t\tif heNodeMatches(tree[nodeIdx], calleeId, qId, elevOp) then", 1)
            .replace(m_s56_pe_build, "_G.__S56_PE = (_G.__S56_PE or 0) + 1\n\t\t\t\t_G.__S56_MPCS = (_G.__S56_MPCS or 0) + 1\n\t\t\t\tlocal cpc1, id1 = hCpc[1], hId[1]", 1)
            .replace(m_s56_pe_entry, "local function localProdMatches(idx, lprod, calleeId, hasLines, pv, dpc)\n\t_G.__S56_MATCH = (_G.__S56_MATCH or 0) + 1\n\t_G.__S56_PE = (_G.__S56_PE or 0) + 1", 1)
            .replace(m_s56_pe_exc, "_G.__S56_PE = (_G.__S56_PE or 0) + 1\n\t\t\t\t_G.__S61_EX = (_G.__S61_EX or 0) + 1\n\t\t\t\tlocal c = (sp.pid1 == calleeId) and (sp.cpc2 or math.huge) or (sp.cpc or -1)\n\t\t\t\tif c < best then best = c end", 1)
            .replace(m_s66_rw, "local function readsWrites(i)\n\t_G.__S66_RW = (_G.__S66_RW or 0) + 1", 1)
            .replace(m_s71_mlp, "_G.__S71_MLP = (_G.__S71_MLP or 0) + 1\n\tlocal b = ix.byOp[pop]\n\tlocal allowPo = (ins.op ~= OP.GETUPVAL)", 1)
            .replace(m_s71_b40, "_G.__S71_B40 = (_G.__S71_B40 or 0) + 1\n\t\t\tlocal cix = getCloCalleeIndex(lprod, calleeId)", 1)
        )
        vm = pluau.Lua()
        # Retain loaded module and compare `lastErrorCount == 0` directly (no `or 0`, Astra T1!).
        inst_mod = vm.load_chunk(inst_src + "\n", name="=scale_dec")()[0]
        vm.globals().set("__INST_MOD", inst_mod)
        inst_check = vm.load_chunk(
            "return function(raw) local ok, text = pcall(__INST_MOD.decompile, raw) "
            "return ok and type(text) == 'string' and #text > 0 and __INST_MOD.lastErrorCount == 0, text end",
            name="=inst_check",
        )()[0]
        def run_inst(bc_bytes):
            ok, text = inst_check(vm.create_string(bc_bytes))
            self.assertTrue(ok, "inst_dec failed or reported lastErrorCount ~= 0")
            return text.as_bytes().decode() if hasattr(text, "as_bytes") else str(text)
        for kind, tmpl in (
            ("straight", "local function k(x) local y = print; {} end k(1) k(2)"),
            ("loop", "local function k(x) local y = print; for i = 1, x do {} end end k(1) k(2)"),
        ):
            visits = []
            for n in (8, 16, 32, 64):
                stmt = "y(i);" if kind == "loop" else "y(x);"
                bc = H.compile_src(tmpl.format(" ".join([stmt] * n)), 1, 1)
                vm.globals().set("__S5_VISITS", 0)
                run_inst(bc)
                visits.append(vm.globals().get("__S5_VISITS"))
            self.assertGreater(visits[-1], 0, f"S5 {kind} zero witness count")
            for i in range(1, len(visits)):
                self.assertLessEqual(
                    visits[i] / visits[i - 1], 2.1,
                    f"S5 {kind} non-linear visit growth: {visits}",
                )
        for kind, fn_expr, expect in (
            ("param_keyed", "function(x) note(x) end", [0, 0, 0, 0]),
            ("param_calls_x", "function(x) note() x() end", [3 * n for n in (8, 16, 32, 64)]),
            ("zero_arg", "function() note() end", [0, 0, 0, 0]),
        ):
            visits = []
            for n in (8, 16, 32, 64):
                s = "local n = 0\nlocal function note(x) n += 1 end\nlocal mt = {" + ",".join(f"k{i}={fn_expr}" for i in range(n)) + "}\nreturn mt"
                bc = H.compile_src(s, 1, 1)
                vm.globals().set("__S9_VISITS", 0)
                run_inst(bc)
                visits.append(vm.globals().get("__S9_VISITS"))
            self.assertEqual(visits, expect, f"S9 {kind} visits: {visits}")
        # Astra S22: untagged same-line helpers (not inside a table literal) must skip direct calls in O(1).
        s22_visits = []
        for n in (8, 16, 32, 64, 128):
            s = "local n = 0 local function note() n += 1 end " + "do local function a() note() end print(a) end " * n + "return n"
            bc = H.compile_src(s, 1, 1)
            vm.globals().set("__S9_VISITS", 0)
            run_inst(bc)
            s22_visits.append(vm.globals().get("__S9_VISITS"))
        self.assertEqual(s22_visits, [0, 0, 0, 0, 0], f"S22 untagged same-line visits: {s22_visits}")
        for n in (8, 16, 32, 64):
            s = (
                "local function big(n) for i = 1, n do " + " ".join(["print(i)"] * n)
                + " end return n end\nlocal function small(x) return x + 1 end\n"
                + "local function user(y) return small(y) * 2 end\nprint(user(2))\n"
                + "print(big(1))\n" * n
            )
            bc = H.compile_src(s, 2, 1)
            vm.globals().set("__S10_VISITS", 0)
            run_inst(bc)
            self.assertLessEqual(vm.globals().get("__S10_VISITS"), 4, f"S10 n={n} rescanned")
        s17_visits = []
        for n in (8, 16, 32, 64):
            s = "local function f() return true end\nlocal t={" + ",".join("function() end" for _ in range(n)) + "}\n" + "f()\n" * n + "return t\n"
            bc = H.compile_src(s, 0, 1)
            vm.globals().set("__S17_VISITS", 0)
            run_inst(bc)
            s17_visits.append(vm.globals().get("__S17_VISITS"))
        self.assertEqual(s17_visits, [n + 1 for n in (8, 16, 32, 64)], f"S17 O0 visits: {s17_visits}")
        # Astra S20: O2 zero-opt-witness parent with N multiline inlined children must scan linearly (not 4N^2).
        s20_prefix = (
            'debug = debug\npcall = pcall\nlocal level = #{true}\nlocal flag\n'
            'local function f() flag = nil return debug.info(level, "f") end\n'
            'local function use() local r '
        )
        s20_outer, s20_inner = [], []
        for n in (4, 8, 16, 32, 64):
            s = (
                s20_prefix
                + "".join(
                    f"local function apply{i}(k)\nflag = true\nlocal v = k()\nreturn v\nend\nr = apply{i}(f) == f\n"
                    for i in range(n)
                )
                + "\nreturn r\nend\nreturn pcall(use)\n"
            )
            bc = H.compile_src(s, 2, 1)
            vm.globals().set("__S17_VISITS", 0)
            vm.globals().set("__S20_VISITS", 0)
            run_inst(bc)
            s20_outer.append(vm.globals().get("__S17_VISITS"))
            s20_inner.append(vm.globals().get("__S20_VISITS"))
        self.assertEqual(s20_outer, [4, 8, 16, 32, 64], f"S20 outer visits: {s20_outer}")
        self.assertEqual(s20_inner, [4, 8, 16, 32, 64], f"S20 inner visits: {s20_inner}")
        # Deterministic linear inner-work checks across ALL v8–v11 scaling families (asserting
        # decompile success AND nonzero witness counts on every positive family, Astra v10 NIT 2):
        # S29/S30/SV8_S1 (line-seq/KMP/AC), S33/R1/R5/R7 (trie/REF/dyn-ret), S43 (mirrored R1m/mxn
        # suffix fold), S44b/R5m (branching REF max-PC heap), S45a/b (pair-memoized trie union),
        # and S46 (zero per-capturer trie flattening).
        s45_pre = "local function note() return 1 end local function run(c) local a,b,h,x "
        s45_def = "if c then local function f() end a=f b=f end "
        s45_pa = "if c then h = function() return a end end x=h() "
        s45_pb = "if c then h = function() return b end end x=h() "
        for label, gen, opt, key in (
            ("S29_cand", lambda n: "local function note() return 1 end\nlocal function f()\n" + "do local function g() return 2 end print(g) end\n" * n + "end print(note()) return f", 1, "__S29_VISITS"),
            ("S29_foreign", lambda n: "local function note() return 1 end\n" + "do local function g()\nreturn 2 end print(g) end\n" * n + "print(note())", 0, "__S29_VISITS"),
            ("S30_kmp", lambda n: "local function note() return 1 end\nlocal function f()\nlocal function g() " + "print(1) " * n + " print(2) end " + "print(1) " * (2 * n) + " print(g)\nend print(note()) return f", 1, "__S30_VISITS"),
            ("SV8_S1_ac", lambda n: "local function note() return 1 end local function setup(M)\n" + " ".join(f"M.f{i} = function(t) t.a = {{{i}}} end" for i in range(n)) + " return M end print(note()) return setup\n", 1, "__AC_VISITS"),
            ("S33_elseif_trie", lambda n: "local function note() return 1 end local function run(c) local h " + "".join(("if" if not i else "elseif") + f" c=={i} then h=function() return {i} end " for i in range(n)) + "end return h() end return note(),run(1)", 1, "__PT_VISITS"),
            ("S33_seq_if_call", lambda n: "local function note() return 1 end local function run(c) local h " + "if c then h = function() end end " * n + "return h() end return note(), run(true)\n", 1, "__PT_VISITS"),
            ("SV9_R5_branch_ref", lambda n: "local function note() return 1 end local function run(c) local h " + "if c then h = function() end end " * n + "local t = {} " + " ".join(f"t[{j}] = function() return h() end" for j in range(1, n + 1)) + " return t end local function use() return note() end return use, run\n", 1, "__PT_VISITS"),
            ("SV9_R7_dyn_calls", lambda n: "local function note() return 1 end local function run(c) local h " + "if c then h = function() return function() end end end " * n + "local x " + "x = h() " * n + "return x end local function use() return note() end return use, run\n", 1, "__R7_VISITS"),
            ("S43_R1m_mirrored_cw", lambda n: "local function note() return 1 end local function run() local h local t = {} " + " ".join(f"t[{j}] = function() return h() end" for j in range(1, n + 1)) + " " + "h = function() end " * n + " return t end local function use() return note() end return use, run\n", 1, "__CW_FOLD"),
            ("S43_mxn_staggered_cw", lambda n: "local function note() return 1 end local function run() local h local t = {} " + " ".join(f"t[{j}] = function() return h() end h = function() end" for j in range(1, n + 1)) + " return t end local function use() return note() end return use, run\n", 1, "__CW_FOLD"),
            ("S44b_branch_ref_scc", lambda n: "local function note() return 1 end local function run(c) local h local t = {} " + " ".join(f"t[{j}] = function() return h() end if c then h = function() end end" for j in range(1, n + 1)) + " return t end local function use() return note() end return use, run\n", 1, "__REF_SCC"),
            ("SV10_R5m_branch_scc", lambda n: "local function note() return 1 end local function run(c) local h local t = {} " + " ".join(f"t[{j}] = function() return h() end" for j in range(1, n + 1)) + " " + "if c then h = function() end end " * n + " return t end local function use() return note() end return use, run\n", 1, "__REF_SCC"),
            # Astra v11 S47 (cyclic + deep REF SCC), S48 (deep straight/branch symbolic suffix),
            # S49 (canonicalized dynTrieList root probes), and S51 (memoized provenance subtrees).
            ("S47_cyclic_scc", lambda n: "local function note() return 1 end local function run(c) local h local function use() return h() end " + "while c do h=function() end " * n + "end " * n + "return use end return note(),run", 1, "__REF_SCC"),
            ("S47_deep_cyclic_scc", lambda n: "local function note() return 1 end local function run(x) " + "return function() " * 9 + "local h local t={} " + "t[#t+1]=function() return h() end " * n + "h=x " + "while x do h=function() end " * n + "end " * n + "return t end " + "end " * 9 + "local function use() return note() end return use,run", 1, "__REF_SCC"),
            ("S48_deep_straight_cw", lambda n: "local function note() return 1 end local function run(x) " + "return function() " * 9 + "local h local t={} " + "t[#t+1]=function() return h() end " * n + "h=x " * n + "return t end " + "end " * 9 + "local function use() return note() end return use,run", 1, "__CW_FOLD"),
            ("S49_dyntrie_probes", lambda n: "local function note() return 1 end local function a() end local function b() end " + "do local function run(c) local h if c then h=a else h=b end return h() end print(run) end " * n + "print(note()) " * n, 1, "__DYN_PROBES"),
            ("S51_prov_leaves", lambda n: "local function note() for i=1,100 do end end\nlocal function other() return 2 end\nlocal function run(c)\nlocal h0=note\n" + "".join("do local function p() return note end end\ndo local function p(x,c) if c then return other end return x end end " + f"local h{j+1}=if true then h{j} else other\n" for j in range(n)) + "do local function p(x,c) if c then return other end return x end end " + f"h{n}() " * (4 * n) + "\nend return run", 1, "__PROV_LEAVES"),
            ("S45a_indep_or_tries", lambda n: s45_pre + s45_def * n + "h=a or b x=h() " * n + " return x end return note(),run", 1, "__PT_VISITS"),
            ("S45b_indep_ret_tries", lambda n: s45_pre + s45_def * n + (s45_pa + s45_pb) * (n // 2) + " return x end return note(),run", 1, "__PT_VISITS"),
            # Opus v11 forward-dataflow provenance scaling: N residual alias calls sharing one `local h=note`
            # beside a dead multi-line `pick` must scan linearly (never an O(N^2) per-call backward walk).
            ("OV11_opus_alias_walk", lambda n: ov11_big + "\nlocal function g()\n local function pick() return note end\n local h=note\n" + " h()\n" * n + "end\nreturn g\n", 1, "__S5_VISITS"),
            # Opus v12b/v13 linear scaling pins: per-capture `p.refCapWebs` attribution in `buildWebs`
            # (Astra S57: O(1) per capture, never materializing `j.useDefs` under `duLazy`) and
            # exact memoized `bigBodyRunLen` (O(|code|) total across M elevated big-producer candidates).
            ("S57_lazy_refcap", lambda n: "local c = ... local r = print r=1\n" + "".join(f"if c then r={j} end\n" for j in range(2, n + 2)) + "local t={}\n" + "".join(f"t[{j}]=function() return r end\n" for j in range(1, n + 1)) + "return t\n", 1, "__S57_REFCAP"),
            ("OV12_N1_memo_bigstep", lambda n: "local function note() return 1 end local x = {} local function g(c) local function p() " + " ".join(f"x.a{i % 20} = {i}" for i in range(40)) + " return note end print(p) " + " ".join("if c then local a = x.w local b = x.y x.a0 = b x.a1 = b end local h = note if h then print(h()) end" for _ in range(n)) + " end return g\n", 1, "__N1_BIGSTEP"),
            # Opus v12d/v13 S55/S56/S58/S59/S60 linear-work scaling pins (every pin asserts exact
            # inner-loop work, positive witness, `lastErrorCount == 0`, and growth <= 2.3):
            ("S55_a_pick_trie", lambda n: "local out = 0 " + " ".join(f"do local a, b = function() return {i} end, function() return -{i} end local function pick(c) if c then return a end return b end local h = pick(true) out = out + h() end" for i in range(n)) + " print(out)\n", 2, "__S55_WORK"),
            ("S55_a_pick_trie_ml", lambda n: "local out = 0\n" + "".join(f"do\nlocal a, b = function() return {i} end, function() return -{i} end\nlocal function pick(c)\nif c then return a end\nreturn b\nend\nlocal h = pick(true)\nout = out + h()\nend\n" for i in range(n)) + "print(out)\n", 2, "__S55_WORK"),
            ("S58_shared_ref_trie", lambda n: "local h\nlocal out = 0\n" + "do local function pick() return h end print(pick) end\n" * n + "do local function fn() return 1 end h=fn local function get() return fn end local k=get() out+=k() end\n" * n + "return out\n", 2, "__S58_SGL"),
            ("S58b_staggered_trie", lambda n: "local h\nlocal out = 0\n" + ("do local function pick() return h end print(pick) end\n" + "do local function fn() return 1 end h=fn local function get() return fn end local k=get() out+=k() end\n") * n + "return out\n", 2, "__S58_SGL"),
            # Astra v13 S61-S65 + T2 separate inner-loop positive witnesses:
            ("S61_excl_memo", lambda n: "local function note(x) print(x) return x end\nlocal function other() return 2 end\nlocal h0=if true then note else print\n" + ("do local function p(x) print(x) return x end end do local function q(x,c) if c then return other end return x end end do local v=if true then h0 else print h0=if true then v else print end\n") * n + "h0(1)\n" * (4 * n), 1, "__S61_EX"),
            ("SV13_excl_chain", lambda n: "local function main(c)\nlocal function pa(x) print(1) return x end local h = pa\n" + "".join(f"do local function pb(x) print({i}) return x end h = pb(h) end\n" for i in range(n)) + "h(0)\n" * n + "end main()\n", 2, "__S61_EX"),
            ("S62_multi_trie", lambda n: "local function note() return 1 end\n" + "do local function b() end local function pick(c) if c then return note else return b end end print(pick) end\n" * n + "local function q(y) print(y) return y end\nlocal h=q(note)\nlocal function q2(y) print(y) return y end\nlocal k=q2(h)\n" + "print(k())\n" * n, 2, "__S62_WORK"),
            ("S62_sgl_multi_iv", lambda n: "local function note() return 1 end\nlocal x={}\nlocal function pre() x.a=1 end\nlocal function q(y) print(y) return y end\nlocal h=q(note)\n" + "do local function b() end local function pick(c) pre() if c then return note else return b end end print(pick) end\n" * n + "print(h())\n" * n, 2, "__S62_SGL"),
            ("S62_mem_linear", lambda n: "local h\nlocal out=0\n" + ("do local function pick() return h end print(pick) end\n" + "do local function fn() return 1 end h=fn local function q(y) print(y) return y end local k=q(fn)\nlocal function g(y) print(y) return y end local kk=g(k) out+=kk() end\n") * n + "return out\n", 2, "__S62_MEM"),
            ("S63_segtree_he", lambda n: "local function outer()\nlocal x={}\nlocal function note() return debug.info(1,'f') end\nlocal function q(y) x.a=1 return y end\n" + "do local function p(y)\nprint(y)\nreturn y\nend print(p) end\n" * n + "local function inner()\n" + "print(q(note)()==note)\n" * n + "end return inner end print(outer()())\n", 2, "__S63_HE"),
            ("S64_big_footprint_share", lambda n: "local function note() return 1 end\nlocal x={}\n" + "".join(f"local function p{i}(y) print(y) x.a=1 x.b=2 x.c=3 x.d=4 x.e=5 x.f=6 x.g=7 x.h=8 return y end\n" for i in range(n)) + "x.a=1\n" * (32 * n) + "".join(f"print(p{i}(note)())\n" for i in range(n)), 2, "__N1_BIGSTEP"),
            ("S65_dense_cluster", lambda n: "local function note() return 1 end local function a() end " + "do local function b() end local function run(c) local h if c then h=a else h=b end return h() end print(run) end " * (n // 2) + "do local function b() end local function run(c) local h if c then h=note else h=b end return h() end print(run) end " * (n // 2) + "print(note()) " * n + "\n", 1, "__S65_DENSE"),
            ("S66_scan_idx_call", lambda n: 'local function note() return debug.info(1,"f") end local t={d=1} local function p(y) print(y) return y end ' + " ".join(f"local h{i}=p(note) t.c=t.d" for i in range(n)) + "\n" + "t.b=1\n" * (8 * n) + "print(" + ", ".join(f"h{i}()==note" for i in range(n)) + ")\n", 2, "__S66_RW"),
            ("S66_scan_idx_st", lambda n: 'local function note() return debug.info(1,"f") end local t={d=1} local function p(y) t.a=y return y end ' + " ".join(f"local h{i}=p(note) t.c=t.d" for i in range(n)) + "\n" + "t.b=1\n" * (8 * n) + "print(" + ", ".join(f"h{i}()==note" for i in range(n)) + ")\n", 2, "__S66_RW"),
            # Astra v14b S67/S68/S70 linear inner-loop pins:
            ("S67_inc_prov_trie", lambda n: "local function note() return 1 end\nlocal x={}\nlocal function pre() x.a=1 end\nlocal h=if true then note else print\n" + "do local function q(y) print(y) return y end h=q(h) print(h()) end\n" * n + "do local function b() end local function pick(c) pre() if c then return note else return b end end print(pick) end\n" * (4 * n), 2, "__S67_PV"),
            ("S68_sgl_overlap_seg", lambda n: "local function note() return 1 end\nlocal x={}\nlocal function pre() x.a=1 end\nlocal h=if true then note else print\n" + "do local function q(y) print(y) return y end local hh=q(note) print(hh()) end\n" * n + "do local function b() end local function pick(c) pre() if c then return note else return b end end print(pick) end\n" * n, 2, "__S68_SEG"),
            ("S70_distinct_footprints", lambda n: "local function note() return 1 end\nlocal x={}\n" + "".join(f"local function p{i}(y,c) if c then {' '.join('x.z=' + op for j, op in enumerate(['-y','not y','#y','y+1','y-1','y*2','y/2']) if (i >> j) & 1)} end print(y) x.a=1 x.b=2 x.c=3 x.d=4 x.e=5 x.f=6 x.g=7 x.h=8 return y end\n" for i in range(n)) + "x.a=1\n" * (32 * n) + "".join(f"print(p{i}(note,false)())\n" for i in range(n)), 2, "__N1_BIGSTEP"),
            # v15 self-audit O(1) per-line witness index pins (closes smallByLine / cloByCallee N^2):
            ("S71_mlp_line_idx", lambda n: "local function note() for i=1,100 do end end local x={} local m=0 " + " ".join("do local function p(y) m+=1 return y end print(p) end" for _ in range(n)) + " " + " ".join("do x.a=1 local h = if true then note else print h() end" for _ in range(n)) + "\n", 2, "__S71_MLP"),
            ("S71_b40_clo_idx", lambda n: "local function note() for i=1,100 do end end local x={} local m=0 " + " ".join("do local function p() x.a=1 return note end print(p) end" for _ in range(n)) + " local function g() local s=0 " + " ".join("m+=1 s+=note() or 0" for _ in range(n)) + " return s end return pcall(g)\n", 2, "__S71_B40"),
            ("S59b_late_he_O2", lambda n: "local function outer() local x={} " + "do local function p(x) print(x) return x end print(p) end " * n + 'local function q(y) x.a=1 return y end local function note() return debug.info(1,"f") end local function inner() ' + "print(q(note)()==note) " * n + "end return inner end print(outer()())\n", 2, "__S56_HE"),
            ("S60_dyn_neg_miss", lambda n: "local function note() return 1 end local function a() end local function b() end " + "do local function b() end local function run(c) local h if c then h=a else h=b end return h() end print(run) end " * n + "print(note()) " * n + "\n", 1, "__S55_WORK"),
            ("S60_quarter_hit", lambda n: "local function note() return 1 end local function a() end " + "".join("do local function b() end local function run(c) local h if c then h=note else h=b end return h() end print(run) end " if i % 5 == 4 else "do local function b() end local function run(c) local h if c then h=a else h=b end return h() end print(run) end " for i in range(n)) + "print(note()) " * n + "\n", 1, "__S60_WALK"),
            ("S56c_ap_param_O2", lambda n: "local out = 0 " + " ".join(f"do local function p(x) print(x) return x end local function k() return {i} end local h = p(k) out = out + h() end" for i in range(n)) + " print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_param_ml_O2", lambda n: "local out = 0\n" + "".join(f"do\nlocal function p(x)\nprint(x)\nreturn x\nend\nlocal function k() return {i} end\nlocal h = p(k)\nout = out + h()\nend\n" for i in range(n)) + "print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_self_dyn_O1", lambda n: "local out = 0 " + " ".join(f"do local function p(x) print(x) return x end local h = nil h = p out = out + h({i}) end" for i in range(n)) + " print(out)\n", 1, "__S56_PE"),
            ("S56c_ap_self_dyn_O2", lambda n: "local out = 0 " + " ".join(f"do local function p(x) print(x) return x end local h = nil h = p out = out + h({i}) end" for i in range(n)) + " print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_self_dyn_ml_O2", lambda n: "local out = 0\n" + "".join(f"do\nlocal function p(x)\nprint(x)\nreturn x\nend\nlocal h = nil\nh = p\nout = out + h({i})\nend\n" for i in range(n)) + "print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_mixed_O2", lambda n: "local out = 0 " + " ".join(f"do local function p(x) print(x) return x end local function note() return {i} end local function pick() return note end local h = pick() out = out + h() + p(1) end" for i in range(n)) + " print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_mixed_ml_O2", lambda n: "local out = 0\n" + "".join(f"do\nlocal function p(x)\nprint(x)\nreturn x\nend\nlocal function note() return {i} end\nlocal function pick()\nreturn note\nend\nlocal h = pick()\nout = out + h() + p(1)\nend\n" for i in range(n)) + "print(out)\n", 2, "__S56_PE"),
            ("S56c_ap_chain_O2", lambda n: "local out = 0\n" + "".join(f"do local function p(x) print(x)\nreturn x end local function q(x) print(x)\nreturn x end local h = q(p) out = out + h({i}) end " for i in range(n)) + "\nprint(out)\n", 2, "__S56_PE"),
        ):
            ns = (16, 32, 64, 128, 256) if label == "S57_lazy_refcap" else ((48, 96, 192) if label == "S67_inc_prov_trie" else ((64, 128, 256) if label == "S68_sgl_overlap_seg" else ((15, 30, 60, 120) if label.startswith("S66_") else ((32, 64, 128, 256) if label == "S63_segtree_he" else ((16, 32, 64) if label in ("S64_big_footprint_share", "S70_distinct_footprints") else ((16, 32, 64, 128) if (label.startswith("S45") or label.startswith("S55_") or label.startswith("S56") or label.startswith("S58") or label.startswith("S59") or label.startswith("S60") or label.startswith("S61") or label.startswith("S62") or label.startswith("S65") or label.startswith("S71_") or label == "SV13_excl_chain") else ((4, 8, 16, 32) if label in ("S47_deep_cyclic_scc", "S51_prov_leaves") else (8, 16, 32, 64))))))))
            visits = []
            for n in ns:
                bc = H.compile_src(gen(n), opt, 1)
                vm.globals().set(key, 0)
                txt = run_inst(bc)
                visits.append(vm.globals().get(key))
                # Semantic/guard checks on S58/S59/S60/S61-S70/S56c (Astra T1/T2/T3 + Opus C28/C30):
                if label in ("S58_shared_ref_trie", "S58b_staggered_trie", "S59b_late_he_O2", "S56c_ap_chain_O2", "S60_quarter_hit", "S64_big_footprint_share", "S65_dense_cluster", "SV13_excl_chain", "S66_scan_idx_call", "S66_scan_idx_st", "S67_inc_prov_trie", "S68_sgl_overlap_seg", "S70_distinct_footprints"):
                    self.assertEqual(txt.count("(nil or "), n, f"{label} n={n} guard count mismatch")
                elif label in ("S59_late_he_O1", "S60_dyn_neg_miss", "S71_mlp_line_idx", "S71_b40_clo_idx"):
                    self.assertEqual(txt.count("(nil or "), 0, f"{label} n={n} unexpected guards")
                elif label == "S63_segtree_he":
                    self.assertEqual(txt.count("(nil or "), n + 1, f"{label} n={n} guard count mismatch")
            self.assertGreater(visits[-1], 0, f"{label} zero witness count: {visits}")
            for i in range(1, len(visits)):
                self.assertLessEqual(
                    visits[i] / max(visits[i - 1], 1), 2.3,
                    f"{label} non-linear visit growth: {visits}",
                )
        # Astra T1/T2/T3 per-path positive & negative witness verification:
        # - Verify `trieProdMatches` and `getTrieSegIndex` are ACTUALLY entered with positive witnesses
        #   on trie-only shapes (`S62_sgl_multi_iv` enters BOTH, NOT bypassed via `getSingleProdSpans`!).
        # - Verify S69 retained hit-list elements (`__S69_HITS`) on `S62_mem_linear` is 0 (down from
        #   525,823 on v14b / 32,639 on v13!) because `trieProdMatches` queries the segment tree directly.
        # - Verify S65 dense clustered hits execute the dense scan ONLY ONCE (`n` iterations total, not n^2).
        for n in (16, 32):
            ap_ch = "local out = 0\n" + "".join(f"do local function p(x) print(x)\nreturn x end local function q(x) print(x)\nreturn x end local h = q(p) out = out + h({i}) end " for i in range(n)) + "\nprint(out)\n"
            vm.globals().set("__S56_MATCH", 0)
            vm.globals().set("__S56_MPCS", 0)
            txt = run_inst(H.compile_src(ap_ch, 2, 1))
            self.assertEqual(txt.count("(nil or "), n)
            self.assertEqual(vm.globals().get("__S56_MATCH"), n)
            self.assertGreater(vm.globals().get("__S56_MPCS"), 0)
            s62_sgl = "local function note() return 1 end\nlocal x={}\nlocal function pre() x.a=1 end\nlocal function q(y) print(y) return y end\nlocal h=q(note)\n" + "do local function b() end local function pick(c) pre() if c then return note else return b end end print(pick) end\n" * n + "print(h())\n" * n
            vm.globals().set("__S58_TPM", 0)
            vm.globals().set("__S58_TLI", 0)
            run_inst(H.compile_src(s62_sgl, 2, 1))
            self.assertGreater(vm.globals().get("__S58_TPM"), 0, f"T2 S62_sgl did not enter trieProdMatches at n={n}")
            self.assertGreater(vm.globals().get("__S58_TLI"), 0, f"T2 S62_sgl did not enter getTrieSegIndex at n={n}")
            s69_mem = "local h\nlocal out=0\n" + ("do local function pick() return h end print(pick) end\n" + "do local function fn() return 1 end h=fn local function q(y) print(y) return y end local k=q(fn)\nlocal function g(y) print(y) return y end local kk=g(k) out+=kk() end\n") * n + "return out\n"
            vm.globals().set("__S69_HITS", 0)
            run_inst(H.compile_src(s69_mem, 2, 1))
            self.assertEqual(vm.globals().get("__S69_HITS"), 0, f"S69/T3 retained trieHitsFor hit-list elements on S62_mem_linear at n={n}")
            s60_src = "local function note() return 1 end local function a() end local function b() end " + "do local function b() end local function run(c) local h if c then h=a else h=b end return h() end print(run) end " * n + "print(note()) " * n + "\n"
            vm.globals().set("__DYN_HITS", 0)
            vm.globals().set("__DYN_PROBES", 0)
            run_inst(H.compile_src(s60_src, 1, 1))
            self.assertEqual(vm.globals().get("__DYN_HITS"), 0, f"S60 unexpected dyn hit at n={n}")
            self.assertEqual(vm.globals().get("__DYN_PROBES"), 0, f"S60 fell back to linear scan at n={n}")
            s65_src = "local function note() return 1 end local function a() end " + "do local function b() end local function run(c) local h if c then h=a else h=b end return h() end print(run) end " * (n // 2) + "do local function b() end local function run(c) local h if c then h=note else h=b end return h() end print(run) end " * (n // 2) + "print(note()) " * n + "\n"
            vm.globals().set("__S65_DENSE", 0)
            vm.globals().set("__DYN_HITS", 0)
            run_inst(H.compile_src(s65_src, 1, 1))
            self.assertEqual(vm.globals().get("__S65_DENSE"), n, f"S65 dense collect ran more than once at n={n}")
            self.assertEqual(vm.globals().get("__DYN_HITS"), n, f"S65 dense hits did not hit first owner in O(1) per call at n={n}")
        # Sonnet SF1 unit test: `bigBodyRunLen` must be exact and query-order-independent (`[7]` -> 8,
        # `[9, 7]` -> `10,8`, never cap-truncated to `3`).
        sf1_a = bundle_src.index("local bigIdxCache = setmetatable(")
        sf1_b = bundle_src.index("\nend\n", bundle_src.index("local function bigBodyRunLen(")) + 5
        sf1_fn = bundle_src[sf1_a:sf1_b]
        sf1_run = vm.load_chunk(
            "local OP = {CAPTURE=70, NEWCLOSURE=64, DUPCLOSURE=65}\n"
            "local function jumpTarget(j) return nil end\n"
            + sf1_fn
            + "\nreturn function(order)\n"
            "  local code = {} for i = 0, 9 do code[i] = {op = 1} end\n"
            "  local sp = {bodyOps = {[1] = true}, nbody = 10}\n"
            "  local memo, out = {}, {}\n"
            "  for _, pc in order do table.insert(out, bigBodyRunLen(code, pc, sp, memo)) end\n"
            "  return table.concat(out, ',')\n"
            "end\n",
            name="=sf1_unit",
        )()[0]
        self.assertEqual(sf1_run(vm.load_chunk("return {7}")()[0])[0].as_bytes().decode(), "8")
        self.assertEqual(sf1_run(vm.load_chunk("return {9, 7}")()[0])[0].as_bytes().decode(), "10,8")
        # Explicit zero-work & real shared-capturer pins (Astra S32, Sonnet R1, Astra v11 S46 fix):
        # - S32: branching creator with NO REF captures does 0 persistent-trie union ops.
        # - SV9_R1: writes precede captures -> single reaching write, 0 suffix-fold & 0 trie ops.
        # - S46: N real REF capturers sharing one immutable dynamic trie on line 1 produce EXACTLY 1
        #   canonical `dynTrieList` probe per queried call (positive nonzero witness, O(N) total!).
        s46_probes = []
        for n in (16, 32, 64):
            s32_src = "if ... then print(1) end local function note() return 1 end " + "".join(f"do local function z() return {i} end print(z) end " for i in range(n)) + "local function a() return note() end return note(),a"
            vm.globals().set("__PT_VISITS", 0)
            run_inst(H.compile_src(s32_src, 1, 1))
            self.assertEqual(vm.globals().get("__PT_VISITS"), 0, f"S32 non-zero trie ops at n={n}")
            r1_src = "local function note() return 1 end local function run() local h " + "h = function() end " * n + "local t = {} " + " ".join(f"t[{j}] = function() return h() end" for j in range(1, n + 1)) + " return t end local function use() return note() end return use, run\n"
            vm.globals().set("__PT_VISITS", 0)
            vm.globals().set("__CW_FOLD", 0)
            run_inst(H.compile_src(r1_src, 1, 1))
            self.assertEqual(vm.globals().get("__PT_VISITS"), 0, f"SV9_R1 non-zero trie ops at n={n}")
            self.assertEqual(vm.globals().get("__CW_FOLD"), 0, f"SV9_R1 non-zero cw fold at n={n}")
            s46_src = "local function note() return 1 end local function run(c) local h local t={} " + "if c then h = function() end end " * n + " ".join(f"t[{j}] = function() return h() end" for j in range(1, n + 1)) + " return t end " + "print(note()) " * n + "return run\n"
            vm.globals().set("__DYN_PROBES", 0)
            run_inst(H.compile_src(s46_src, 1, 1))
            s46_probes.append(vm.globals().get("__DYN_PROBES"))
            # S56a & S56b zero-work checks: direct calls (`p1`/`p1b`) do 0 `localProdMatches` lookups,
            # and multi-line enclosing non-overlapping calls (`p2`) do 0 `paramEntries` scans in `HE`.
            p1_src = "local out = 0 " + " ".join(f"do local function p(x) print(x) return x end local function k() return {i} end out = out + k() + (p and 1 or 0) end" for i in range(n)) + " print(out)\n"
            vm.globals().set("__S56_MATCH", 0)
            run_inst(H.compile_src(p1_src, 1, 1))
            self.assertEqual(vm.globals().get("__S56_MATCH"), 0, f"S56a p1 non-zero alias match at n={n}")
            p2_src = "local function outer()\n" + "".join("do local function p(x)\nprint(x) return x end print(p) end\n" for _ in range(n)) + "local function k()\nfor j = 1, 3 do print(j) end return 1 end\nlocal function inner()\nlocal o = 0\n" + "".join("o = o + k()\n" for _ in range(n)) + "return o end\nreturn inner end\nprint(outer()())\n"
            vm.globals().set("__S56_HE", 0)
            run_inst(H.compile_src(p2_src, 1, 1))
            self.assertEqual(vm.globals().get("__S56_HE"), 0, f"S56b p2 non-zero HE scan at n={n}")
            s59_src = "local function outer()\n" + "do local function p(x) print(x) return x end print(p) end\n" * n + "local function k() for j=1,3 do print(j) end return 1 end\nlocal function q(y) print(y) return y end local function inner() local o=0 " + "o += k() " * n + "return o end return inner end print(outer()())\n"
            vm.globals().set("__S56_HE", 0)
            s59_txt = run_inst(H.compile_src(s59_src, 1, 1))
            self.assertEqual(s59_txt.count("(nil or "), 0, f"S59_late_he_O1 unexpected guards at n={n}")
            self.assertEqual(vm.globals().get("__S56_HE"), 0, f"S59_late_he_O1 non-zero HE scan at n={n}")
            p2b_src = "local function outer() " + " ".join("do local function p(x) print(x) return x end print(p) end" for _ in range(n)) + " local function k() for j = 1, 3 do print(j) end return 1 end local function inner() local o = 0 " + " ".join("o = o + k()" for _ in range(n)) + " return o end return inner end print(outer()())\n"
            vm.globals().set("__S56_HE", 0)
            p2b_txt = run_inst(H.compile_src(p2b_src, 1, 1))
            self.assertEqual(p2b_txt.count("(nil or "), 0, f"S56b_p2b_he unexpected guards at n={n}")
            self.assertEqual(vm.globals().get("__S56_HE"), 0, f"S56b_p2b_he non-zero HE scan at n={n}")
        self.assertEqual(s46_probes, [16, 32, 64], f"S46 shared-capturer probes not 1/call: {s46_probes}")
        # Astra S12 & S31: ref-captured local initialized from GETIMPORT must not be treated as
        # definitely-global, AND CALL transfer must stay monotone (`-3`) across >= 17 protos.
        s12_prog = (
            "local function f(x, k)\n\tlocal a = print\n\tlocal function change() a = k end\n"
            "\tpcall(change)\n\treturn a(x)\nend\nlocal function k(x) return x * 2 end\nreturn f(2, k)\n"
        )
        repo_root = TESTS.parent
        p_txt = (repo_root / "src/printer.luau").read_text()
        fn_src = p_txt[p_txt.index("local function sortOwnerIntervals("):p_txt.index("-- Check along all control-flow paths")]
        s12_s31_mod = vm.load_chunk(
            (repo_root / "src/header.luau").read_text() + "\n"
            + (repo_root / "src/bytecode.luau").read_text() + "\n"
            + (repo_root / "src/analysis.luau").read_text() + "\n"
            + fn_src
            + "\nreturn {\n"
            + "\ts12 = function(raw)\n\t\tlocal c = parseChunk(raw, {})\n\t\tlocal f = c.protos[1]\n"
            + "\t\tlocal idx = { chunk = c, upvalTargetCache = {}, upvalInProg = {}, ptUnionMemo = {}, ptAddMemo = {}, protoRegWrites = {}, protoRetSummary = {}, localInlinedProd = {} }\n"
            + "\t\tlocal r = computeCallTargets(idx, f, f.code, f.lines, f.linedefined)\n"
            + "\t\treturn r and r.param and r.param[5] == true or false\n\tend,\n"
            + "\ts31 = function(raw)\n\t\tlocal c = parseChunk(raw, {})\n\t\tlocal idx = { chunk = c, upvalTargetCache = {}, upvalInProg = {}, ptUnionMemo = {}, ptAddMemo = {}, protoRegWrites = {}, protoRetSummary = {}, localInlinedProd = {} }\n"
            + "\t\tlocal ins = { op = OP.CALL, a = 0, b = 2, c = 2, pc = 0 }\n"
            + "\t\tlocal fnv = ptSingleton(0)\n"
            + "\t\tfor k = 1, 20 do\n\t\t\tlocal cur = { [0] = fnv, [1] = -3 }\n"
            + "\t\t\t            stepCallTarget(idx, c.main, c.main.code, nil, cur, nil, nil, nil, nil, nil, nil, nil, nil, ins, nil)\n"
            + "\t\t\tif cur[0] ~= -3 then return false end\n"
            + "\t\t\tfnv = joinCallVal(fnv, k, idx.ptUnionMemo)\n\t\tend\n\t\treturn true\n\tend,\n"
            + "}\n",
            name="=s12s31probe",
        )()[0]
        s12_probe = s12_s31_mod.get("s12")
        s31_probe = s12_s31_mod.get("s31")
        for opt in (1, 2):
            bc = H.compile_src(s12_prog, opt, 1)
            self.assertTrue(s12_probe(vm.create_string(bc))[0], f"S12 O{opt}g1 treated ref-captured local as global")
        self.assertTrue(
            s31_probe(vm.create_string(H.compile_src("local function id(x) return x end return id\n", 1, 1)))[0],
            "S31 CALL transfer dropped -3 provenance above 16 protos",
        )
        # Sonnet SF4: lexically nested callback inside a recursive function must not wrap calls to its ancestor.
        sf4_walk = """local function each(t, f)
	for i = 1, #t do f(t[i]) end
end
local function walk(node, out)
	out[#out + 1] = node.v
	each(node.kids, function(c)
		walk(c, out)
	end)
	return out
end
return walk
"""
        for g in (1, 2):
            with self.subTest(case="SF4_lexical_ancestor", config=f"O2g{g}"):
                ok0, exp, bc = H.run_program(sf4_walk, 2, g)
                self.assertTrue(ok0, exp)
                okd, text, errs = dec_plain.decompile(bc)
                self.assertTrue(okd and errs == 0, text)
                self.assertNotIn("(nil or walk)", text)
                ok1, got, _ = H.run_program(text, 2, g)
                self.assertTrue(ok1 and got == exp, got)

    def test_frames_f0b_gate_contract(self):
        import frames_f0b_gate as F0B
        cases = [name for name, _ in H.load_cases(TESTS / "frames_f0b.luau")]
        self.assertEqual(len(cases), 10)
        self.assertEqual(len(set(cases)), 10)
        # 1) Live run against checked-in bundle: all 250 gated cells pass, all 20 O2g0 cells mismatch.
        rc, errors, _ = F0B.run_gate(BUILD, TESTS / "frames_f0b.luau")
        self.assertEqual(rc, 0, errors)
        self.assertEqual(errors, [])

        # 2) Unit tests for the strict O2g0 contract (non-mismatch failure, unexpected pass,
        # duplicate case names, subset count, short pass counts, duplicate summaries/mismatches).
        sample_cases = ["CASE_A", "CASE_B"]
        ok_out = "\n".join([
            "FAIL [normal] CASE_A O2g0 mismatch: expected 'f' got 'use'",
            "FAIL [normal] CASE_B O2g0 mismatch: expected 'f' got 'use'",
            "SUMMARY [normal] pass 16/18 {'mismatch': 2, 'pass': 16}",
            "SUMMARY [forced] pass 18/18 {'pass': 18}",
            "FAIL [roblox] CASE_A O2g0 mismatch: expected 'f' got 'use'",
            "FAIL [roblox] CASE_B O2g0 mismatch: expected 'f' got 'use'",
            "SUMMARY [roblox] pass 16/18 {'mismatch': 2, 'pass': 16}",
            "# COMPLETE",
        ])
        self.assertEqual(F0B.evaluate_harness_output(ok_out, sample_cases), [])
        self.assertEqual(F0B.evaluate_harness_output(ok_out, sample_cases, expected_cases=2), [])

        # Wrong distinct case count (e.g. a 2-case subset when 10 are required) MUST fail.
        errs_count = F0B.evaluate_harness_output(ok_out, sample_cases, expected_cases=10)
        self.assertTrue(any("expected 10 distinct cases" in e for e in errs_count), errs_count)

        # Duplicate case names MUST fail even when every mode summary matches totals (Astra B4).
        dup_out = "\n".join([
            "FAIL [normal] CASE_A O2g0 mismatch: expected 'f' got 'use'",
            "SUMMARY [normal] pass 17/18 {'mismatch': 1, 'pass': 17}",
            "SUMMARY [forced] pass 18/18 {'pass': 18}",
            "FAIL [roblox] CASE_A O2g0 mismatch: expected 'f' got 'use'",
            "SUMMARY [roblox] pass 17/18 {'mismatch': 1, 'pass': 17}",
            "# COMPLETE",
        ])
        errs_dup = F0B.evaluate_harness_output(dup_out, ["CASE_A", "CASE_A"])
        self.assertTrue(any("duplicate case names" in e for e in errs_dup), errs_dup)
        self.assertTrue(any("expected 16/18 pass, got 17/18" in e for e in errs_dup), errs_dup)

        # Short normal/roblox pass count (missing FAIL line) MUST fail (Astra B4).
        short_pass = ok_out.replace(
            "SUMMARY [normal] pass 16/18 {'mismatch': 2, 'pass': 16}",
            "SUMMARY [normal] pass 15/18 {'mismatch': 3, 'pass': 15}",
        )
        errs_short = F0B.evaluate_harness_output(short_pass, sample_cases)
        self.assertTrue(any("mode normal: expected 16/18 pass, got 15/18" in e for e in errs_short), errs_short)

        # Duplicate SUMMARY line or duplicate O2g0 mismatch line MUST fail (Astra B4).
        dup_sum = ok_out + "\nSUMMARY [normal] pass 16/18 {'mismatch': 2, 'pass': 16}"
        errs_dsum = F0B.evaluate_harness_output(dup_sum, sample_cases)
        self.assertTrue(any("duplicate SUMMARY line for mode normal" in e for e in errs_dsum), errs_dsum)
        dup_mm = "FAIL [normal] CASE_A O2g0 mismatch: dup\n" + ok_out
        errs_dmm = F0B.evaluate_harness_output(dup_mm, sample_cases)
        self.assertTrue(any("duplicate O2g0 mismatch [normal] CASE_A" in e for e in errs_dmm), errs_dmm)

        # Any O2g0 non-mismatch (decomp_error, recompile, timeout, roblox_diff, ...) MUST fail.
        bad_status = ok_out.replace(
            "FAIL [normal] CASE_A O2g0 mismatch: expected 'f' got 'use'",
            "FAIL [normal] CASE_A O2g0 decomp_error: crash",
        )
        errs_status = F0B.evaluate_harness_output(bad_status, sample_cases)
        self.assertTrue(any("non-mismatch (decomp_error)" in e for e in errs_status), errs_status)

        # Any O2g0 cell that passes MUST fail with 'promote to regress.d'.
        o2g0_passed = ok_out.replace(
            "FAIL [roblox] CASE_B O2g0 mismatch: expected 'f' got 'use'\n", ""
        ).replace(
            "SUMMARY [roblox] pass 16/18 {'mismatch': 2, 'pass': 16}",
            "SUMMARY [roblox] pass 17/18 {'mismatch': 1, 'pass': 17}",
        )
        errs_promote = F0B.evaluate_harness_output(o2g0_passed, sample_cases)
        self.assertTrue(any("promote to regress.d" in e for e in errs_promote), errs_promote)

        # Any non-O2g0 failure (e.g. O2g1 or forced O2g0) MUST fail.
        o2g1_fail = ok_out.replace(
            "SUMMARY [normal] pass 16/18 {'mismatch': 2, 'pass': 16}",
            "FAIL [normal] CASE_A O2g1 mismatch: bad\nSUMMARY [normal] pass 15/18 {'mismatch': 3, 'pass': 15}",
        )
        errs_g1 = F0B.evaluate_harness_output(o2g1_fail, sample_cases)
        self.assertTrue(any("CASE_A O2g1 mismatch" in e for e in errs_g1), errs_g1)

        # 3) Distributed gate_r1.py --summarize must reject stale frames_f0b.luau results (Astra S1).
        with TemporaryDirectory(dir=TESTS, prefix="gate_f0b_") as tmp:
            root = Path(tmp)
            tag = root.name.removeprefix("gate_")
            self.addCleanup((TESTS / f"log_gate_{tag}.txt").unlink, missing_ok=True)
            (root / "hand_r1.luau").write_text("--== small\nreturn 1\n")
            (root / "hand_r2.luau").write_text("")
            (root / "regress.luau").write_text("")
            f0b_copy = root / "frames_f0b.luau"
            f0b_copy.write_text((TESTS / "frames_f0b.luau").read_text())
            cmd = [
                sys.executable, TESTS / "gate_r1.py", BUILD, tag, "--frozen", root,
                "--fuzz1", "0", "--fuzz2", "0", "--no-robust",
                "--skip", "suite,seeds,stress,fbcount",
            ]
            subprocess.run([*cmd, "--only", "frames_f0b", "--fixed", "--jobs", "1"], check=True)
            ok_sum = subprocess.run([*cmd, "--summarize"], text=True, stdout=subprocess.PIPE)
            self.assertEqual(ok_sum.returncode, 0, ok_sum.stdout)
            self.assertIn("VERDICT PASS", ok_sum.stdout)
            f0b_copy.write_text("--== tampered\nreturn 1\n")
            stale_sum = subprocess.run([*cmd, "--summarize"], text=True, stdout=subprocess.PIPE)
            self.assertEqual(stale_sum.returncode, 1, stale_sum.stdout)
            self.assertIn("FAIL stale frames_f0b", stale_sum.stdout)

    def test_class2_source_identities(self):
        h6 = "local function h6(x) return x * 2 + 1 end\nprint(h6(1))\n"
        h7 = h6.replace("h6", "h7")
        self.assertEqual(classify(h6 + h7, h6, h7)[2:], (1, ["h6"]))
        anon = h6.replace("h6", "fn1")
        self.assertEqual(classify(h7, anon, h7.replace("+", "-"))[2:], (1, ["fn1"]))
        self.assertEqual(classify(h7, anon, h7.replace("x", "y"))[0], "recovered")
        # A unique g1 body identifies the g0 function; duplicate g1 bodies are ambiguous.
        self.assertEqual(classify(h6 + h7, anon, h7, (h6, h7))[2:], (1, ["fn1"]))
        self.assertEqual(classify(h6 + h7, anon, h7, (h6 + h7, h7))[0], "recovered")

    def test_class2_called_twins_take_priority(self):
        unused = "local function fn1(x) return x * 2 + 1 end\n"
        called = unused.replace("fn1", "fn2") + "print(fn2(1))\n"
        for cand in (called, called.replace("+", "-")):
            with self.subTest(cand=cand):
                self.assertEqual(classify("", unused + called, cand)[0], "recovered")
                twin = cand.splitlines()[0].replace("fn2", "fn3") + "\n"
                self.assertEqual(classify("", called, twin + cand)[0], "recovered")

    def test_class2_duplicate_definition_budgets(self):
        inc = "local function inc(k)\n\tif k <= 0 then return 1 end\n\treturn inc(k - 1)\nend\nprint(inc(1))\n"
        twice = inc + inc
        self.assertEqual([f.calls for f in functions(twice)], [2, 2])
        self.assertEqual(source_functions(twice), {"inc": [2, 2]})
        self.assertEqual(classify(twice, twice, inc)[2:], (2, ["inc"]))
        self.assertEqual(classify(inc, twice, inc)[0], "recovered")
        self.assertEqual(classify(inc, twice, "")[2], 2)
        self.assertEqual(classify(twice, twice, inc + inc.replace("inc", "fn4"))[0], "recovered")
        h = "local function h() return 1 end\n"
        src = (h + "h()\n") * 2
        ref = h + "h() h() h()\n" + h + "h()\n"
        self.assertEqual(classify(src, ref, ref.removesuffix("h()\n"))[2:], (1, ["h"]))
        self.assertEqual(classify(h + h + "h()\n", ref, "")[2:], (1, ["h"]))

    def test_class2_varargs_and_operators(self):
        text = ("local function P(t, flag) return t end\nlocal a, b = ...\nP(b, false)\n"
                "local a, b = ...\nlocal function nextCall() return P(a, true) end\nnextCall()")
        self.assertEqual(source_functions(text), {"P": [2], "nextCall": [1]})
        assigned = "local f\nlocal a, b = ...\nf = function() return b end\nf()"
        self.assertEqual(source_functions(assigned), {"f": [1]})
        ops = ("local function f(cb: (number) -> number, ...)\n"
               "local x = ...; x += 1; x -= 1; x *= 2; x /= 2; x //= 2; x %= 2; x ^= 2\n"
               "local s = ''; s ..= 'x'; return x ~= 1 and x <= 2 and x >= cb(x // 2) :: number end")
        body = functions(ops)[0].body
        for op in ("...", "~=", "<=", ">=", "+=", "-=", "*=", "/=", "//=", "%=", "^=", "..=", "//", "::", "->"):
            self.assertIn(op, body)

    def test_class2_scopes_and_forward_declarations(self):
        text = ("local function f(x) return x end\nif ok then\n\tlocal function f(x) return x + 1 end\n"
                "\tf(1)\nelseif other then\n\tlocal f = other\n\tf(2)\nelse\n\tf(3)\nend\n"
                "do\n\tlocal f\n\tfunction f(x)\n\t\treturn f(x - 1)\n\tend\n\tf(4)\nend\n"
                "f(5)\nlocal f = other\nf(6)\n")
        self.assertEqual([f.calls for f in functions(text)], [2, 1, 2])
        self.assertEqual(classify(text, text, text.replace("f(1)", "2"))[2:], (1, ["f"]))
        self.assertEqual(source_functions("local f; f = function(x) return x end; f(1)"), {"f": [1]})
        self.assertEqual(source_functions("local f; function f(x) return x end; f(1)"), {"f": [1]})
        self.assertEqual(source_functions("local f; do f = function() end end; f()"), {"f": [1]})
        self.assertEqual(source_functions("do local f end; function f() end; f()"), {})
        loop = "local function f() end\nfor f = 1, 3 do f() end\nfor _, f in pairs(t) do f() end\nf()"
        self.assertEqual(source_functions(loop), {"f": [1]})

    def test_class2_forward_calls_and_mutual_recursion(self):
        for decl, definition in (("local helper", "function helper()"), ("local helper = nil", "helper = function()")):
            with self.subTest(decl=decl):
                ref = f"{decl}; local function run() return helper() end; {definition} return 1 end; run()"
                cand = ref.replace("return helper()", "return 1")
                self.assertEqual(source_functions(ref), {"run": [1], "helper": [1]})
                self.assertEqual(classify(ref, ref, cand)[2:], (1, ["helper"]))
                alias = ref.replace("return helper()", "local b = helper; return b()")
                self.assertEqual(source_functions(alias)["helper"], [1])
        mutual = "local a, b; function a() b() end; function b() a() end"
        self.assertEqual(source_functions(mutual), {"a": [1], "b": [1]})
        self.assertEqual(source_functions("local f; f(); f = print; function f() end; f()"), {"f": [1]})
        self.assertEqual(source_functions("local f; f(); function f() end; f = function() end; f(); f()"),
                         {"f": [1, 2]})

    def test_class2_repeat_bindings_cover_condition_only(self):
        for cond in ("f()", "helper()", "(helper() and\n f())"):
            with self.subTest(cond=cond):
                src = ("local function f() return false end\nrepeat\n\tlocal function f() return true end\n"
                       f"\tlocal helper = f\nuntil {cond}\nf()\nhelper()")
                self.assertEqual(source_functions(src), {"f": [1, cond.count("()")]})

    def test_class2_typed_parameters(self):
        src = ("local function x() end\nlocal function number() end\n"
               "local function applyOnce(fn: (number) -> number, x: number): number\n"
               "\tx()\n\treturn number()\nend")
        self.assertEqual(source_functions(src), {"x": [0], "number": [1], "applyOnce": [0]})

    def test_class2_type_boundaries(self):
        for alias in ("type L = Array<number>", "export type L<T> = { [string]: Array<T> }"):
            self.assertEqual(source_functions(alias + "\nlocal cb = function() end\ncb()"), {"cb": [1]})
        src = "local f\nlocal t = x :: Foo<T>\nf = function() end\nf()"
        self.assertEqual(source_functions(src), {"f": [1]})
        fn = "local function f() end\n"
        self.assertEqual(source_functions(fn + "local y = x :: Foo<T>\nlocal y = f\ny()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f = x :: Foo<T>\nf()"), {"f": [0]})
        self.assertEqual(source_functions(fn + "repeat local function f() return true end until x :: Foo<T>\nf()"),
                         {"f": [1, 0]})

    def test_class2_typed_locals(self):
        fn = "local function f() end\n"
        self.assertEqual(source_functions(fn + "local g: Fn = f; g()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f: number = f(1); f()"), {"f": [1]})
        self.assertEqual(source_functions("local f: any = function() end; f()"), {"f": [1]})
        typed = "local g: (number, string) -> Map<K, V>?, t: {[string]: Foo<T>} = f, {}; g()"
        self.assertEqual(source_functions(fn + typed), {"f": [1]})

    def test_class2_recursive_reassignment(self):
        assign = "f = function(n) if n > 0 then f(n - 1) end end\nf(2)"
        self.assertEqual(source_functions("local f = print\n" + assign), {"f": [2]})
        self.assertEqual(source_functions("local function f() end\n" + assign), {"f": [0, 2]})
        arms = "local f\nif x then f = function() f() end else f = function() f() end end\nf()"
        self.assertEqual(source_functions(arms), {"f": [1, 2]})
        for decl in ("local f", "local f: Fn"):
            src = f"local function f() end\n{decl} = function() return f() end"
            self.assertEqual(source_functions(src), {"f": [1, 0]})

    def test_class2_table_fields_and_assignment_boundaries(self):
        fn = "local function f() return 1 end\n"
        for value in ("function() end", "g"):
            self.assertEqual(source_functions(fn + "local t = { a = 1; f = " + value + " }\nf()"), {"f": [1]})
        nested = fn + "local t = { a = 1; f = function() local g = f return g() end }\nf()"
        self.assertEqual(source_functions(nested), {"f": [2]})
        self.assertEqual(source_functions(fn + "local helper = f return helper(1)"), {"f": [1]})
        self.assertEqual(source_functions(fn + "b = f b(1)"), {"f": [1]})
        for suffix in ("+ 1", "and g", ":: any", ".field", "[1]", "// 2"):
            with self.subTest(suffix=suffix):
                self.assertEqual(source_functions(fn + f"local b = f\n{suffix}\nb(1)"), {"f": [0]})

    def test_class2_simultaneous_bindings(self):
        fn = "local function f() return 1 end\n"
        self.assertEqual(source_functions(fn + "local f = f(1)\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local f, b = f(), 1\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local a, f = 1, f()\nf()"), {"f": [1]})
        self.assertEqual(source_functions(fn + "local g = f; local x = f; g, x = print, 1; g(); x()"), {"f": [0]})
        for targets in ("g, t.x", "g, t[key]", "t.x, g", "t.a[b].c, g"):
            with self.subTest(targets=targets):
                self.assertEqual(source_functions(fn + f"local g = f; {targets} = print, 1; g()"), {"f": [0]})
        self.assertEqual(source_functions(fn + "local g = f; g, t[g()] = print, 1; g()"), {"f": [1]})

    def test_class2_alias_calls(self):
        fn = "local function self(v) return {v, v + 1} end\n"
        alias = fn + "local helper = self\nfunction obj:Get(y)\n\treturn helper(y)\nend\n"
        direct = fn + "self(1)\n"
        self.assertEqual(source_functions(alias), {"self": [1]})
        self.assertEqual(classify(alias, direct, "")[2:], (1, ["self"]))
        self.assertEqual(classify(direct, alias, "")[2:], (1, ["self"]))
        self.assertEqual(classify(alias, direct, alias)[0], "recovered")
        self.assertIn("-\treturn helper(y)", gap_diff(alias, alias.replace("helper(y)", "{y, y + 1}")))
        chain = fn + ("local b; b = self; local c = b\nb = other\nb(1)\n"
                      "do local c = other; c(2) end\nc(3)\nc = self.x\nc(4)\n")
        self.assertEqual(source_functions(chain), {"self": [1]})
        self.assertEqual(source_functions(fn + "local b = self(1)\nb(2)\nlocal c = self.x\nc(3)"), {"self": [1]})
        value = fn + "local t = {self}\nconsume(self)\n"
        self.assertEqual(source_functions(value), {"self": [0]})
        self.assertEqual(classify(value, direct, "")[0], "recovered")

    def test_class2_main_error_does_not_hide_unlisted_gap(self):
        src = "local function f() return 1 end\nprint(f())"
        cases = [("suite", "a", src, ["normal"], [])]
        with (TemporaryDirectory() as tmp, chdir(tmp), redirect_stdout(StringIO()),
              patch("coverage_r1.corpora", return_value=cases), patch.object(H, "CONFIGS", [(2, 1)]),
              patch.object(H, "compile_src", return_value=b"bc"), patch.object(H, "Decompiler") as ref,
              patch("class2_remeasure.counted", side_effect=[Mock(return_value=(False, "error", None)),
                                                            Mock(return_value=(True, "print(1)", None))])):
            ref.return_value.decompile.return_value = (True, src, 0)
            Path("a.tsv").write_text("header\n")
            Path("b.tsv").write_text("header\nsuite\ta\tO2g1\t1\n")
            cmd_measure(["ref", "main", "cand", "--rows", "a.tsv", "b.tsv", "--out", "data.json"])
            for label in ("a", "b"):
                cmd_report(["data.json", "--rows", f"{label}.tsv", "--out", f"{label}.md", "--tsv", "rows.tsv"])
            self.assertIn("1 program-configs, 1 programs, of 1 measured. Unlisted decompile errors: 0.",
                          Path("a.md").read_text())
            self.assertIn("1 with a MAIN-only decompile error", Path("b.md").read_text())
            self.assertIn("MAIN reproduces the listed missing calls in 0 of 1", Path("b.md").read_text())
            self.assertIn("\treal gap\t", Path("rows.tsv").read_text())

    def test_class2_report_per_list_and_unknown_probes(self):
        with TemporaryDirectory() as tmp, chdir(tmp), redirect_stdout(StringIO()):
            Path("list.tsv").write_text("header\nsuite\ta\tO2g1\t1\n")
            hit = [2, 1, "", 0]
            rows = [["suite", name, "O2g1", "real gap", "fewer calls", 1, ["f"], main, None, hit]
                    for name, main in (("a", 1), ("b", 1), ("c", None))]
            shard = {"rows": rows, "stats": {}, "seen": [r[:3] for r in rows[:2]], "details": [],
                     "attempts": {"O2g1 main unknown": 3}, "retries": [["suite", "a", "O2g1", None, hit]]}
            Path("data.json").write_text(json.dumps(shard))
            cmd_report(["data.json", "--rows", "list.tsv", "--out", "report.md", "--tsv", "rows.tsv"])
            report = Path("report.md").read_text()
            self.assertIn("2 program-configs, 2 programs, of 2 measured", report)
            self.assertIn("0 where main has none, 1 where main is unknown", report)
            self.assertIn("main 0 known (3 unknown)", report)


class RobustLaneVerdict(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=TESTS, prefix="gate_")
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        tag = root.name.removeprefix("gate_")
        self.addCleanup((TESTS / f"log_gate_{tag}.txt").unlink, missing_ok=True)
        (root / "hand_r1.luau").write_text("--== small\nreturn 1\n")
        (root / "hand_r2.luau").write_text("")
        (root / "regress.luau").write_text("")
        known = root / "known.txt"
        known.write_text("robust small O0g0 trunc 99999 # example\n")
        self.cmd = [sys.executable, TESTS / "gate_r1.py", BUILD, tag, "--frozen", root, "--known", known,
                    "--fuzz1", "0", "--fuzz2", "0", "--skip", "suite,seeds,stress,fbcount",
                    "--robust-shards", "1", "--robust-lanes", "2"]
        subprocess.run([*self.cmd, "--only", "robust_0_lane_0,robust_0_lane_1", "--fixed", "--jobs", "4"], check=True)
        self.log = root / "robust_0_lane_1.txt"
        self.meta = root / "robust_0_lane_1.meta.json"

    def verdict(self, success=False):
        proc = subprocess.run([*self.cmd, "--summarize"], text=True, stdout=subprocess.PIPE)
        self.assertEqual(proc.returncode, 0 if success else 1, proc.stdout)
        self.assertIn("VERDICT PASS" if success else "VERDICT FAIL", proc.stdout)
        self.assertIn("1 xpass" if success else "0 xpass", proc.stdout)
        return proc.stdout

    def test_complete_lanes(self):
        for lane in range(2):
            name = f"robust_0_lane_{lane}"
            cmd = json.loads((self.log.parent / f"{name}.meta.json").read_text())["cmd"]
            self.assertEqual(cmd[1:3], ["memwatch_r1.py", "2500"])
            self.assertEqual(cmd[-4:], ["--shard", "0/1", "--lane", f"{lane}/2"])
            samples = (self.log.parent / f"{name}.rss.tsv").read_text()
            self.assertRegex(samples, r"^\d+\t\d+\n")
        out = self.verdict(success=True)
        rollup = next(line for line in out.splitlines() if line.startswith("OK  robust_0 lanes=2 "))
        original = subprocess.check_output([sys.executable, TESTS / "robust_r2.py", BUILD,
                                            self.log.parent / "all.luau"], text=True)
        counters = re.findall(r"(\w+)=(\d+)", original)
        self.assertEqual(len(counters), 8)
        self.assertEqual(re.findall(r"(\w+)=(\d+)", rollup.partition("lanes=2 ")[2]), counters)

    def test_missing_lane(self):
        self.log.unlink()
        self.assertIn("BAD robust_0 failed or incomplete lanes: robust_0_lane_1", self.verdict())

    def test_failed_lane(self):
        meta = json.loads(self.meta.read_text())
        meta["rc"] = 1
        self.meta.write_text(json.dumps(meta))
        self.assertIn("BAD robust_0_lane_1", self.verdict())

    def test_stale_lane(self):
        meta = json.loads((self.log.parent / "robust_0_lane_0.meta.json").read_text())
        self.meta.write_text(json.dumps(meta))
        self.assertIn("FAIL stale robust_0_lane_1", self.verdict())

    def test_mismatched_lane(self):
        text = self.log.read_text()
        for field in ("chunks", "truncations", "corruptions", "decompiled", "nonstring_errors"):
            with self.subTest(field=field):
                self.log.write_text(re.sub(rf"\b{field}=\d+", f"{field}=99999", text))
                self.assertIn("BAD robust_0_lane_1", self.verdict())

    def test_lane_failure_attribution(self):
        text = self.log.read_text().replace("accepted_truncations=0", "accepted_truncations=1")
        self.log.write_text("TRUNC ACCEPTED small O0g0 2 / 40\n" + text)
        out = self.verdict()
        self.assertRegex(out, r"BAD robust_0_lane_1 .*\n +TRUNC ACCEPTED small O0g0 2 / 40")
        (self.log.parent / "known.txt").write_text("robust small O0g0 trunc 2 # tracked\n"
                                                 "robust small O0g0 trunc 99999 # example\n")
        self.assertIn("XFAIL robust_0_lane_1: robust small O0g0 trunc 2", self.verdict(success=True))


if __name__ == "__main__":
    unittest.main()
