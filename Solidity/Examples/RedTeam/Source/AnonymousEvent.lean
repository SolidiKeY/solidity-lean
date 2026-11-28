import Solidity.Source.Eval

/-!
# Anonymous empty event carries a spurious selector

Claim: for `event Empty() anonymous; emit Empty();`, the source evaluator
records four data bytes, whereas the EVM LOG0 reference has empty data and
no topics. Culprit: Solidity/Source/Eval.lean:1422–1426 unconditionally uses
`Glob.selector`, ignoring the anonymous flag (and indexed parameters).
Suggested fix: represent topics separately and encode event metadata at emit.
Logs are explicitly excluded by Source.Semantics observations; this is NOT a
refutation of an endpoint theorem. The reference claim is checked separately
by `anonymous-event.test.mjs`; the Lean theorem checks the source run only.
The zero hash is an explicit model parameter, not an assertion about Keccak.
-/
namespace Solidity.Examples.RedTeam.Source.AnonymousEvent
open Solidity.Source

private def E : Env := ⟨[]⟩
private def event : Decl := ⟨.event, "Empty", some "C", false,
  .event "Empty" .nil true⟩
private def program : Program E where
  body _ := none
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := []
private def fixed : Solidity.Roadmap.Fixed where
  evm := { keccak := fun _ => 0, keccak_lt := fun _ => by decide,
    precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun bal _ a => bal a
  regionLen := 1
  rootSlots := 1
private def glob (p : Solidity.Roadmap.Pipeline) : Glob E :=
  ⟨program, p, fixed, fun _ => ⟨0, by decide⟩, fun _ _ => false,
    fun _ => .answer (.success []), ⟨0, by decide⟩⟩
private def frame : Fr := { this := ⟨1, by decide⟩, sender := ⟨2, by decide⟩,
  value := ⟨0, by decide⟩, static := false, contract := "C" }
private def statement : RStmt E [] false .body [] [] := .emit event rfl .nil
private def emitted (p : Solidity.Roadmap.Pipeline) (s : St E) :=
  (execS (glob p) frame 3 0 none statement .nil).run (.nil, s)

/-- `emit Empty()` succeeds and records four zero data bytes with the stated hash. -/
theorem source_run (p : Solidity.Roadmap.Pipeline) (s : St E) :
    emitted p s = (.ok (.normal .nil), (.nil,
      {s with logs := (frame.this, [0, 0, 0, 0]) :: s.logs})) := by
  cases p <;> rfl

/-- The successful `emit Empty()` run disagrees with LOG0 empty data. -/
theorem differs_from_empty_data (p : Solidity.Roadmap.Pipeline) (s : St E) :
    (emitted p s).2.2.logs.head?.map (fun log => log.2) ≠ some [] := by
  rw [source_run]
  decide

end Solidity.Examples.RedTeam.Source.AnonymousEvent
