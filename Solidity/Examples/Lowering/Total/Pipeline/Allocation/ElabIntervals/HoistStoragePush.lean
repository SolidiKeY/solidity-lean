import Solidity.Correctness.Lowering.Total.Production
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Executable controls of the production storage-push early return of
`hoistWith` with instrumented receiver and generated-statement callbacks, and
kernel instances of the exported floor. These check routing and sequencing, not
whole-run induction for the partial knot. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistStoragePush

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

private def pushC : Contract := { vars := [] }
-- A non-empty receiver shape, so the controls discriminate the placed shape.
private def owned : LocalTy := .alias (.array (.ref (.array (.prim .uint)))) [("[][]", 8)]
private def pushCtx : ECtx :=
  [("refArray", owned), ("array", .alias (.array (.prim .uint)))]
private def receiverStep : SStmt pushC :=
  .of pushCtx.toNCtx (.declLocal .uint (.fresh "se" 3) none)
private def generatedStep (Γ : ECtx) : SStmt pushC :=
  .of Γ.toNCtx (.declLocal .bool (.fresh "se" 4) none)
private def shape : List (String × Nat) := placeShape pushC pushCtx (.index (.name "refArray") (.num 0))
#guard shape == [("[]", 8)]

/-- The receiver moves locals, counter and memo; the generated statement must
see exactly those, one counter later, and name the `sp` capture. -/
private def callbacks (receiver : RawExpr) (declares : Bool) (refuseRecv refuseGen : Bool) :
    ElabRec pushC :=
  { (default : ElabRec pushC) with
    hoist := fun e => do
      unless (match e with | .name "receiver" => true | _ => false) do throw "wrong receiver"
      if refuseRecv then throw "receiver refused"
      set (pushCtx, 11)
      modifyThe CallMemo fun _ => { starts := [("recv", 11)] }
      pure ([receiverStep], receiver)
    elabStmtsP := fun ss => do
      let st ← get
      let mm ← getThe CallMemo
      unless (match ss with
          | [.declStoragePush T "sp11" (.name "refArray")] =>
            reprStr T == reprStr (rawTyW shape (.ref (.array (.prim .uint))) "")
          | _ => false) && st.2 == 12 && decide (st.1 = pushCtx) &&
          mm.starts == [("recv", 11)] do throw "wrong generated statement"
      if refuseGen then throw "generated refused"
      let Γ := if declares then ("sp11", owned) :: pushCtx else pushCtx
      set (Γ, 17)
      modifyThe CallMemo fun _ => { starts := [("gen", 17)] }
      pure [generatedStep Γ]
    elabCall := fun _ _ _ _ _ => throw "fallthrough" }

private def observed (receiver : RawExpr := .name "refArray") (declares : Bool := true)
    (refuseRecv refuseGen : Bool := false) : String :=
  match run (hoistWith pushC (callbacks receiver declares refuseRecv refuseGen)
      (.call callValueName [.field (.name "receiver") "push"])) { funs := [] } ([], 4) {} with
  | .error msg => msg
  | .ok (((P, result), (Γ, k)), mm) =>
    let Γ1 : ECtx := ("sp11", owned) :: pushCtx
    let prefixOk := match P with
      | [a, b] => decide (a.Γ = pushCtx.toNCtx) && decide (b.Γ = Γ1.toNCtx) &&
        (match a.Γ', a.s with | _, .declLocal .uint (.fresh "se" 3) none => true | _, _ => false) &&
        (match b.Γ', b.s with | _, .declLocal .bool (.fresh "se" 4) none => true | _, _ => false)
      | _ => false
    if prefixOk && (match result with | .name "sp11" => true | _ => false) && k == 17 &&
        (match Γ1.setShape "sp11" shape with | .ok Γ2 => decide (Γ = Γ2) | .error _ => false) && mm.starts == [("gen", 17)] &&
        mm.bodies.isEmpty then "ok" else "wrong final state"

#guard observed == "ok"
#guard observed (refuseRecv := true) == "receiver refused"
#guard observed (refuseGen := true) == "generated refused"
#guard observed (declares := false) == "cannot attach metadata to undeclared local sp11"
-- Boundary: a non-owning receiver leaves the early return for the continuation.
#guard observed (receiver := .name "array") == "receiver.push(…): the callee is not a function value"

/-- Kernel controls instantiate the exported floor and run lemmas. -/
private def floorCallbacks : ElabRec pushC :=
  { (default : ElabRec pushC) with
    hoist := fun _ => pure ([], .name "refArray")
    elabStmtsP := fun _ => pure [] }

private theorem hstruct (sc : ElabScope) : (sc.funs.all (·.1 != callValueName) &&
    !(pushC.structFields callValueName).isEmpty) = false := by
  have hs : pushC.structFields callValueName = [] := rfl
  simp only [hs, List.isEmpty_nil, Bool.not_true, Bool.and_false]

private theorem owned_synth :
    ∃ p, synth pushC pushCtx.toNCtx (.name "refArray") =
      .ok (.path (.ref (.array (.ref (.array (.prim .uint))))) p) := by
  rw [synth]; exact ⟨_, rfl⟩

example (n k : Nat) (sc : ElabScope) (m : CallMemo) (hn : n ≤ k) :
    ∀ out st' m', run (hoistWith pushC floorCallbacks
      (.call callValueName [.field (.name "receiver") "push"])) sc (pushCtx, k) m =
      .ok ((out, st'), m') → n ≤ st'.2 :=
  hoistWith_callValue_storagePush_floor _ _ _ _ (above_pure _ _)
    (fun _ _ _ => above_pure _ _) rfl sc (pushCtx, k) m (hstruct sc) hn rfl owned_synth.choose_spec

example [FreshNames] (sc : ElabScope) (k : Nat) (m : CallMemo) :
    run (hoistWith pushC { floorCallbacks with hoist := fun _ => throw "r" }
      (.call callValueName [.field (.name "receiver") "push"])) sc (pushCtx, k) m = .error "r" :=
  hoistWith_callValue_storagePush_receiver_error _ _ _ rfl sc _ m (hstruct sc) rfl

example (sc : ElabScope) (k : Nat) (m : CallMemo) :
    run (hoistWith pushC { floorCallbacks with elabStmtsP := fun _ => throw "g" }
      (.call callValueName [.field (.name "receiver") "push"])) sc (pushCtx, k) m = .error "g" :=
  hoistWith_callValue_storagePush_generated_error _ _ _ rfl sc _ m (hstruct sc) rfl
    owned_synth.choose_spec rfl

/-- The exact early return refuses at `declareShape` when the generated
statement does not declare the capture. -/
example (sc : ElabScope) (m : CallMemo) :
    run (hoistWith pushC floorCallbacks
      (.call callValueName [.field (.name "receiver") "push"])) sc (pushCtx, 11) m =
      .error "cannot attach metadata to undeclared local sp11" :=
  (hoistWith_callValue_storagePush_result _ _ _ rfl sc _ m (hstruct sc) rfl
    owned_synth.choose_spec rfl).trans rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistStoragePush
