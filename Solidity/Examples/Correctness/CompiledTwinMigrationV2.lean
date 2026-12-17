import Solidity.TrustSurface.CompiledTwinMigrationV2
import Lean.Elab.Command

/-! Protocol controls. The baseline comparison is a regression test of the
published keys. It does not establish a kernel equation or test native code. -/
namespace Solidity.Examples.Correctness.CompiledTwinMigrationV2

open Solidity.TrustSurface.CompiledTwinMigrationV2

-- Pin the assignment independently of the unordered baseline comparison.
example : Route.quoteRead.key = ⟨`Solidity.QMemo.find, `Solidity.QMemo.findImpl⟩ := rfl
example : Route.quoteWrite.key = ⟨`Solidity.QMemo.add, `Solidity.QMemo.addImpl⟩ := rfl
example : Route.bodyRead.key = ⟨`Solidity.CallMemo.body?, `Solidity.CallMemo.bodyImpl?⟩ := rfl
example : Route.bodyWrite.key = ⟨`Solidity.CallMemo.setBody, `Solidity.CallMemo.setBodyImpl⟩ := rfl
example : Route.frame.key = ⟨`Solidity.RecThunk.get,
    .str (.str (.str (.num `_private.Solidity.Syntax.Elab.Context 0) "Solidity") "RecThunk") "getImpl"⟩ := rfl
example : Route.typedLoop.key = ⟨`Solidity.TLoop.run, `Solidity.TLoop.runImpl'⟩ := rfl
example : Route.machineLoop.key = ⟨`Solidity.Evm.loopRun, `Solidity.Evm.loopImpl⟩ := rfl

example (q : Nat → Lean.Expr) k m :
    (QMemoV2.Certified.quoteWith q k m).1 = q k :=
  (consume_sound (p := ⟨`Solidity.QMemo.find, `Solidity.QMemo.findImpl⟩)
    (c := .migration .quoteRead) (e := replacement .quoteRead) (by decide)).2 q k m

example (r : Route) : consume r.key (.migration r) (replacement r) = true := by
  simp [consume, replacement]

example : consume Route.quoteWrite.key (.migration .quoteRead) (replacement .quoteRead) =
    false := by decide

example : consume Route.quoteRead.key (.migration .quoteWrite) (replacement .quoteRead) =
    false := by decide

example : consume ⟨Route.quoteRead.key.logical, Route.quoteWrite.key.compiled⟩
    (.migration .quoteRead) (replacement .quoteRead) = false := by decide

example : consume ⟨Route.quoteWrite.key.logical, Route.quoteRead.key.compiled⟩
    (.migration .quoteRead) (replacement .quoteRead) = false := by decide

example : consume Route.typedLoop.key .original (replacement .typedLoop) = false := by decide

example : ¬ Original Route.quoteRead.key := by
  intro h
  generalize he : Route.quoteRead.key = p at h
  cases h <;> revert he <;> decide

/-- A downstream caller obtains the full enclosing execution equation. -/
example (e : Evidence) (h : consume Route.machineLoop.key (.migration .machineLoop) e = true)
    (code : List Evm.Instr) (pc : Nat) (m : Evm.Machine) :
    Evm.V2.execFix code pc m = Evm.exec code pc m :=
  (consume_sound h).2.2 code pc m

/-- The published partition and the original audit travel together. -/
example : interpreterOpen.length = 21 ∧ memoFrame.length = 5 ∧ loops.length = 2 ∧
    inventory.length = 28 := by decide

/-- No published entry can satisfy a request for original equality. -/
example (p : Pair) (e : Evidence) (h : (p, some e) ∈ inventory) :
    consume p .original e = false := by
  simp only [inventory, List.mem_append, List.mem_map, Prod.mk.injEq,
    reduceCtorEq, and_false, exists_false, false_or, Option.some.injEq] at h
  obtain ⟨r, _, _, rfl⟩ := h
  exact no_upgrade p r

open Lean in
run_cmd do
  let baseline ← ofExcept (Json.parse (← IO.FS.readFile
    "scripts/trust/trust-implemented-by-baseline.json"))
  let rows ← ofExcept (baseline.getObjValAs? (Array Json) "rows")
  let mut missing := #[]
  for row in rows do
    if (← ofExcept (row.getObjValAs? Bool "extern")) ||
        (← ofExcept (row.getObjValAs? (Array Json) "links")).isEmpty then
      let a ← ofExcept (row.getObjValAs? String "declaration")
      let b ← ofExcept (row.getObjValAs? String "implementation")
      missing := missing.push (a, b)
  unless interpreterOpen.length == 21 && memoFrame.length == 5 && loops.length == 2 &&
      missing.size == 28 && inventory.length == 28 do
    throwError "compiled twin inventory counts changed"
  for (p, entry) in inventory do
    let pair := (p.logical.toString, p.compiled.toString)
    unless missing.contains pair do throwError "unexpected or repeated pair {pair}"
    missing := missing.erase pair
    match entry with
    | none => unless interpreterOpen.contains p do throwError "missing producer {pair}"
    | some e =>
      unless consume p e.claim e && !consume p .original e do
        throwError "incorrect evidence for {pair}"
  unless missing.isEmpty do throwError "unaccounted pairs {missing}"

end Solidity.Examples.Correctness.CompiledTwinMigrationV2
