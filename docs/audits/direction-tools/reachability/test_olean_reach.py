#!/usr/bin/env python3
"""olean_reach.py on two compiled fixture modules, and what OleanExport.lean reads off one expression (needs lean; no project build).
Run: python3 -B docs/audits/direction-tools/reachability/test_olean_reach.py
"""
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('olean_reach', HERE / 'olean_reach.py')
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)

# One declaration per line: a line is a node.
LIB = '''import Lean
namespace Fix
structure Pair where (left right : Nat)
def viaTerm : Nat := 1
def viaUnfold : Nat := 2
@[simp] theorem viaSimpArg (n : Nat) : n + viaTerm = n + 1 := rfl
def trigger : Nat := 3
@[simp] theorem firesOnTrigger : trigger = 3 := rfl
def noTrigger : Nat := 4
@[simp] theorem firesOnNoTrigger : noTrigger = 4 := rfl
class Tagged (α : Type) where tag : Nat
instance taggedPair : Tagged Pair := ⟨5⟩
structure Other where (only : Nat)
instance taggedOther : Tagged Other := ⟨6⟩
def viaMacro : Nat := 7
macro "fix_macro!" : term => `(viaMacro)
notation "⟪unused⟫" => noTrigger
def viaQuotedName : Nat := 8
def quoted : Lean.Name := ``viaQuotedName
def unused : Nat := viaUnfold
theorem viaRw (n : Nat) (h : n = 0) : n + 0 = 0 := by rw [h]
def viaInit : Nat := 9
initialize started : IO.Ref Nat ←
  IO.mkRef viaInit
def matched : Nat → Nat | 0 => 1 | _ => 0
end Fix
'''
USE = '''import Fix.Lib
namespace Fix
theorem root₁ : trigger = 3 := by simp
def root₂ (p : Pair) : Nat := p.1 + fix_macro!
def root₃ := quoted
example : viaUnfold = 2 := by unfold viaUnfold; rfl
theorem root₄ : (0 : Nat) + viaTerm = 0 + 1 := by simp only [viaSimpArg]
def root₅ : Nat := Tagged.tag Pair
end Fix
'''
EXPORT_CHECKS = '''import OleanExport

/-! What the exporter reads off an expression: projections, quoted names, triggers and tokens. -/

namespace OleanGraph.Checks

open Lean

structure Box where
  item : Nat

def quoted : Name := ``Box.item
def viaProjection : Box → Nat | ⟨n⟩ => n
private def hidden : Nat := 0
def quotedPrivate : Name := ``hidden
open Lean in
def viaQuote : MacroM Term := `(hidden)
theorem rewrites (b : Box) : b.item + 0 = b.item := rfl
instance boxInhabited : Inhabited Box := ⟨⟨0⟩⟩
syntax "box_control " (" from " term)? term : term

unsafe def value (n : Name) : MetaM Expr := do
  let some v := (← getConstInfo n).value? | throwError "no value: {n}"
  return v

unsafe def check : MetaM Unit := do
  let expect (what : String) (ok : Bool) := unless ok do throwError "olean graph control failed: {what}"
  expect "quoted name" (nameLit? (← value ``quoted) == some ``Box.item)
  expect "quoted private name" ((usesOf (← getConstInfo ``quotedPrivate)).contains ``hidden)
  expect "name preresolved in a quotation" ((usesOf (← getConstInfo ``viaQuote)).contains ``hidden)
  expect "quoted name is a use" ((usesOf (← getConstInfo ``quoted)).contains ``Box.item)
  let proj := Expr.lam `b (.const ``Nat []) (.proj ``Box 0 (.bvar 0)) .default
  expect "projection uses its structure" (((visit proj).run {}).2.names.contains ``Box)
  expect "a definition uses its type" ((usesOf (← getConstInfo ``viaProjection)).contains ``Box)
  expect "an equation fires on its left side" ((triggerOf {} (← getConstInfo ``rewrites).type).contains ``Box.item)
  expect "an instance fires on its class and type"
    ([``Inhabited, ``Box].all (triggerOf {} (← getConstInfo ``boxInhabited).type).contains)
  expect "a reversed rule fires on its right side"
    (!(triggerOf {} (← getConstInfo ``Nat.add_zero).type (inv := true)).contains ``HAdd.hAdd)
  let boxOut := (triggerOf (({} : OutParams).insert ``HAdd #[2]) (mkApp3 (.const ``HAdd []) (.const ``Nat []) (.const ``Nat []) (.const ``Box [])))
  expect "an output parameter is not demanded" (boxOut.contains ``HAdd && !boxOut.contains ``Box)
  expect "optional tokens are not mandatory" (atoms (← value `OleanGraph.Checks.termBox_controlFrom__) == #["box_control"])
  expect "an unknown extension is not guessed" (registrations {} {} `unknownExt #[] |>.isNone)
  expect "usage error" ((← run []) == 2)

#guard_msgs (drop info) in
#eval check

end OleanGraph.Checks
'''


def nodes_of(module, text):
    out = []
    for k, line in enumerate(text.splitlines(), 1):
        words = line.replace('@[simp] ', '').split()
        if not words or words[0] in ('import', 'namespace', 'end', 'initialize', 'IO.mkRef'): continue
        named = words[0] not in ('example', 'macro', 'notation')
        out.append(dict(module=module, name=words[1] if named else '@command%d' % k,
                        kind=words[0] if named else 'command', start=k, lines=1))
    return out


class Export(unittest.TestCase):
    def test_expression_reads(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'Checks.lean'; path.write_text(EXPORT_CHECKS)
            subprocess.run(['lean', path], cwd=o.ROOT, check=True, env=dict(os.environ, LEAN_PATH=str(o.exporter().parent)))


class ScriptRead(unittest.TestCase):
    def test_directories_the_test_suite_script_reads(self):
        modules = {m: dict(path=m.replace('.', '/') + '.lean') for m in
                   ('Solidity.Taclets.Calls.Report', 'Solidity.Taclets.Calls.Derived1', 'Solidity.TacletsX', 'Solidity.Yul.A')}
        script = (o.ROOT / 'scripts/check-testsuite.sh').read_text()
        self.assertEqual(o.script_read(script, modules), ['Solidity.Taclets.Calls.Report', 'Solidity.Taclets.Calls.Derived1'])
        with self.assertRaises(SystemExit): o.script_read('', modules)


class Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(); d = Path(cls.tmp.name)
        texts = {'Fix/Lib.lean': LIB, 'Fix/Use.lean': USE}
        (d / 'Fix').mkdir()
        for p, t in texts.items():
            (d / p).write_text(t); stem = d / p[:-5]
            subprocess.run(['lean', '-R', d, '-o', f'{stem}.olean', '-i', f'{stem}.ilean', d / p], cwd=o.ROOT,
                           env=dict(os.environ, LEAN_PATH=str(d)), check=True)
        modules = {'Fix.Lib': dict(path='Fix/Lib.lean', imports=['Lean']), 'Fix.Use': dict(path='Fix/Use.lean', imports=['Fix.Lib'])}
        nodes = nodes_of('Fix.Lib', LIB) + nodes_of('Fix.Use', USE)
        saved, o.LIB = o.LIB, d
        try:
            rows = o.finish_export(o.start_export(1, texts.values()), modules)
            cls.graph = o.Graph(nodes, modules, texts, {}, rows)
        finally: o.LIB = saved
        cls.nodes, cls.rows = nodes, rows

    @classmethod
    def tearDownClass(cls): cls.tmp.cleanup()

    def reached(self, *roots, **kw):
        ids = [i for i, n in enumerate(self.nodes) if n['module'] == 'Fix.Use' and (n['name'] in roots or n['kind'] in roots)]
        self.assertEqual(len(ids), len(roots))
        return {self.nodes[i]['name'] for i in self.graph.only_nodes(self.graph.close(ids, **kw))}

    def test_registrations_fire_on_their_trigger_only(self):
        seen = self.reached('root₁')
        self.assertIn('firesOnTrigger', seen)
        self.assertNotIn('firesOnNoTrigger', seen); self.assertNotIn('noTrigger', seen)
        # The trigger is in the statement; without the rules the rfl lemma leaves no trace.
        self.assertNotIn('firesOnTrigger', self.reached('root₁', registrations=False))

    def test_macro_text_and_projection(self):
        seen = self.reached('root₂', registrations=False)
        self.assertLessEqual({'viaMacro', 'Pair'}, seen)
        self.assertNotIn('unused', seen)

    def test_quoted_name(self): self.assertIn('viaQuotedName', self.reached('root₃', registrations=False))
    def test_example_source_reference(self): self.assertIn('viaUnfold', self.reached('command', registrations=False))
    def test_simp_argument(self): self.assertIn('viaSimpArg', self.reached('root₄', registrations=False))

    def test_initializer_body(self): self.assertIn('viaInit', self.reached('root₁'))

    def test_instances(self):
        seen = self.reached('root₅')
        self.assertIn('taggedPair', seen); self.assertNotIn('taggedOther', seen)

    def test_unused_stays_unreachable(self):
        seen = self.reached('root₁', 'root₂', 'root₃', 'command', 'root₄', 'root₅')
        for name in ('unused', 'noTrigger', 'viaRw', 'matched', 'firesOnNoTrigger'): self.assertNotIn(name, seen)

    def test_whole_modules(self):
        self.assertIn('unused', self.reached('root₁', whole_modules=True))

    def test_uses_among_unreachable_modules(self):
        live = self.graph.close([])
        self.assertEqual(self.graph.uses(['Fix.Use', 'Fix.Lib'], {'Fix.Lib', 'Fix.Use'}, live), {'Fix.Use': ['Fix.Lib']})
        live = self.graph.close([self.graph.context['Fix.Lib']], whole_modules=True)
        self.assertEqual(self.graph.uses(['Fix.Use'], {'Fix.Lib'}, live), {})

    def test_every_extension_is_decoded(self):
        self.assertEqual(dict(self.graph.undecoded), {})
        self.assertEqual(self.graph.stats['declarations_without_constant'], 0)


if __name__ == '__main__': unittest.main()
