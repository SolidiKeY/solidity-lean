import Solidity.Tools.RefuteFirst.Statement
import Solidity.Goals.DocLintClean
import Solidity.Goals.DocHistoryPurged
import Solidity.Goals.EndCleanup

/-!
# Refute-first: goals about committed data

Some goals are decided by data the repository commits, and their own step changes that
data. They are false until it lands, and that is no fault of the statement: the report says
`false-until-data` and names what is missing.
-/

namespace Solidity.Tools.RefuteFirst

open Solidity.EndCleanup

instance : DataGoal Solidity.Goals.docLintClean := { data := "the linted document corpus must be clean" }
instance : DataGoal Solidity.Goals.docHistoryPurged := { data := "the document corpus must be free of history identifiers" }
instance : DataGoal Solidity.Goals.masterIsHeadlineCone :=
  ⟨"`committedTree` and `cleanupPins` must be committed", committedTree.isNone || cleanupPins.isNone⟩
instance : DataGoal Solidity.Goals.endCleanupPreserves :=
  ⟨"`committedTree` and `cleanupPins` must be committed", committedTree.isNone || cleanupPins.isNone⟩
instance : DataGoal Solidity.Goals.sizeRatchetGated :=
  ⟨"`sizeGate` must be committed", sizeGate.isNone⟩

/-- A goal `∃ t p, o₁ = some t ∧ o₂ = some p ∧ …` is false while the data is missing. -/
def missing {α β : Type} (o₁ : Option α) (o₂ : Option β) (r : α → β → Prop) :
    Tester (∃ t p, o₁ = some t ∧ o₂ = some p ∧ r t p) := fun _ => pure <|
  match o₁, o₂ with
  | none, _ => .refuted (fun ⟨_, _, h, _⟩ => nomatch h) ["the snapshot is `none`"]
  | _, none => .refuted (fun ⟨_, _, _, h, _⟩ => nomatch h) ["the pins are `none`"]
  | some _, some _ => .discarded

instance : Probe Solidity.Goals.masterIsHeadlineCone where
  test := missing committedTree cleanupPins Tree.HeadlineCone
  gaps := ["the cone of a committed snapshot is not searched"]
instance : Probe Solidity.Goals.endCleanupPreserves where
  test := missing committedTree cleanupPins Tree.Preserves
  gaps := ["the preservation of a committed snapshot is not checked"]

instance (c : Change) : Decidable c.SizeAdmitted := by unfold Change.SizeAdmitted; infer_instance

/-- A tree of up to three modules in two areas, with one goal open or not. -/
def genTree : Gen Tree := do
  let modules ← times (← randBelow 4) do
    let name ← pickD "Solidity.Tools.A" ["Solidity.Tools.A", "Solidity.Docs.B", "Solidity.Docs"]
    return { name, imports := [], lines := ← randBelow 5 }
  let openGoals ← pickD [] [[], ["Solidity.Goals.g"], ["Solidity.Goals.sizeRatchetGated"]]
  return { modules, openGoals, goalProofs := [], statements := [] }

instance : Arb Change where
  gen _ := do
    let advances ← pickD [] [[], ["Solidity.Goals.g"], ["Solidity.Goals.sizeRatchetGated"]]
    return some { base := ← genTree, head := ← genTree, advances }
  text c := s!"areas {c.base.modules.map fun m => (m.name, m.lines)} → " ++
    s!"{c.head.modules.map fun m => (m.name, m.lines)}, open {c.base.openGoals}, advances {c.advances}"

/-- A goal `∃ gate, o = some gate ∧ …` over a size gate: false while the gate is missing, then
tested on drawn changes. -/
def gated (o : Option (Change → Bool)) :
    Tester (∃ gate, o = some gate ∧ ∀ c, gate c = true ↔ c.SizeAdmitted) := fun n => match o with
  | none => pure (.refuted (fun ⟨_, e, _⟩ => nomatch e) ["`sizeGate` is `none`"])
  | some gate => do
    return (← Tester.all (fun c => Tester.leaf (gate c = true ↔ c.SizeAdmitted)) n).lift
      fun no ⟨_, e, all⟩ => no (by cases e; exact all)

instance : Probe Solidity.Goals.sizeRatchetGated := ⟨gated sizeGate, []⟩

end Solidity.Tools.RefuteFirst
