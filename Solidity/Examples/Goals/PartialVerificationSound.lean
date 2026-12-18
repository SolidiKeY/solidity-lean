import Solidity.Frontend.SolcJson.HavocSound

/-- info: proved Solidity.Goals.partialVerificationSound ← Solidity.Frontend.Havoc.partialVerificationSound_proof plan ag5-partial-verification -/
#guard_msgs in
#roadmap_goal Solidity.Goals.partialVerificationSound

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.Frontend.Havoc.partialVerificationSound_proof
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"

namespace Solidity.Frontend.Havoc.Checks

open Solidity Solidity.Frontend.Havoc

theorem partialVerificationSound_checked : Solidity.Goals.partialVerificationSound :=
  partialVerificationSound_proof

/-- A row on a body holding an assembly hole lists `havoc=assembly`, and
`--deny havoc=assembly` refuses it while `--deny havoc=external` keeps it. -/
example {C : Contract} : (HProg.hole (C := C) (Γ := []) .assembly {}).kinds = [.assembly] := rfl
example : HavocKind.allows [.assembly] [.assembly] = false ∧
    HavocKind.allows [.external] [.assembly] = true := ⟨rfl, rfl⟩

/-- Doing nothing is a run of every hole: the abstraction never excludes a
construct that turns out to be a no-op. -/
example {C : Contract} (σ : State C []) (fp : Footprint []) :
    (HProg.hole .assembly fp).Runs havoc σ (.ok ⟨σ, List.prefix_refl _⟩) :=
  .hole (fp.leaves_self σ)

/-- Any halt is a run of a hole: a reverting construct is covered. -/
example {C : Contract} (σ : State C []) (fp : Footprint []) (h : THalt) :
    (HProg.hole .external fp).Runs havoc σ (.error h) := .hole trivial

/-- A hole without storage in its footprint cannot change storage. -/
example {C : Contract} (σ : State C []) (o : Out C σ.H [])
    (h : (HProg.hole (C := C) .assembly ({} : Footprint [])).Runs havoc σ (.ok o)) :
    o.st.storage = σ.storage := by
  cases h with
  | hole hl => exact hl.2.1 rfl

end Solidity.Frontend.Havoc.Checks
