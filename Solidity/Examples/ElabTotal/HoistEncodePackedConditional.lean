import Solidity.Correctness.Elab.KnotStable.HoistEncodePackedConditional

/-! Concrete producer checks and consumers of actual-request cut agreement.
The marker knot is a test callback, not the public elaborator or an EVM. -/
namespace Solidity.Examples.ElabTotal.HoistEncodePackedConditional
open Solidity Semantics ElabAgree Packed

private def C : Contract := { vars := [], enums := [("Color", ["red", "green"])] }
private def sc : ElabScope := { funs := [], top := false }

/-- A statement callback with observable fresh-state effects; other entries fail. -/
private def marker : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => do
    modify fun (Γ, n) => (Γ, n + 7)
    modifyThe CallMemo fun memo => { memo with starts := ("stmt", 1) :: memo.starts }
    pure []
  | _ => throw "unexpected recursive entry"

private theorem below_one {β : Type} (p : Plan C β) (scope : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    Below (fun _ _ => (0 : Nat)) 1 marker p scope st memo := by
  induction p generalizing st memo with
  | pure _ => trivial
  | effect x next ih => intro a st' memo' _; exact ih a st' memo'
  | stmt s next ih => exact ⟨Nat.zero_lt_succ 0, fun a st' memo' _ => ih a st' memo'⟩

/-- Packed scalar and dynamic literals retain complete state, not just output bytes. -/
example [FreshNames] (st : ECtx × Nat) (memo : CallMemo) :
    abiEncodeWith C (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 marker))
        false false [.num 7, .call "#bytes" [.num 65]] [some (.uint 8), some .dyn] none sc st memo =
      abiEncodeWith C (callBodyRec C marker) false false
        [.num 7, .call "#bytes" [.num 65]] [some (.uint 8), some .dyn] none sc st memo :=
  abiEncodePacked_cut_run C _ _ _ _ _ _ _ _ _ _ (below_one _ _ _ _)

/-- A string-kind refusal reaches no callback: even a zero cut suffices. -/
example [FreshNames] (st : ECtx × Nat) (memo : CallMemo) :
    Below (fun _ _ => (0 : Nat)) 0 marker
      (encode C true [.num 7] [some (.uint 8)] none) sc st memo := by
  change ∀ a st' memo', (Except.error "string.concat takes `string`s" :
    Except String ((Unit × (ECtx × Nat)) × CallMemo)) = .ok ((a, st'), memo') → _
  intro a st' memo' h
  cases h

/-- Observe concrete runs while retaining a nonempty incoming memo. -/
private def observe (level : Nat) (strs : Bool) (args : List RawExpr)
    (marks : List (Option AbiKind)) (sel : Option RawExpr := none) : Except String (String × Nat × Nat) := do
  let ((out, st), memo) ← abiEncodeWith C
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) level marker)) false strs args marks sel
    sc ([], 5) { starts := [("seed", 4)] }
  pure (out.2.toStr, st.2, memo.starts.length)

private def observationEq (x y : Except String (String × Nat × Nat)) : Bool :=
  match x, y with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

-- Literal packed and string success, preserving generated name and callback effects.
#guard observationEq (observe 1 false [.num 7, .bytesLit [65]] [some (.uint 8), some .dyn]) (.ok ("mv5", 57, 8))
#guard observationEq (observe 1 true [.bytesLit [65, 0]] [some .dyn]) (.ok ("mv5", 43, 6))
-- Refusals happen before any callback, so a zero-level cut cannot mask them.
#guard observationEq (observe 0 true [.num 7] [some (.uint 8)]) (.error "string.concat takes `string`s")
#guard observationEq (observe 0 false [.name "s"] [some (.tuple "S")])
  (.error "s: abi.encodePacked of a struct (solc refuses it)")
-- A reached generated-body request fails under a zero cut.
#guard observationEq (observe 0 false [.num 7] [some (.uint 8)]) (.error "")

private def succeeds (x : Except String (String × Nat × Nat)) : Bool :=
  match x with | .ok (_, n, m) => n > 5 && m > 1 | .error _ => false

-- Explicit arrays, nonliteral byte materialization, and optional selectors.
#guard succeeds (observe 1 false [.name "a"] [some (.arr (.uint 8))])
#guard succeeds (observe 1 false [.name "a"] [some (.fixed (.uint 8) 2)])
#guard succeeds (observe 1 true [.name "d"] [some .dyn] (some (.name "selector")))
-- Kind inference and enum literal positions use unchanged production effects.
#guard succeeds (observe 1 false [.field (.name "Color") "green"] [none] (some (.num 3)))

/-- The second capture fails after the selector callback changed the fresh counter. -/
private def failCapture : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => do
    let (_, n) ← get
    if n ≥ 14 then throw "intermediate capture"
    modify fun (Γ, n) => (Γ, n + 7)
    pure []
  | _ => throw "unexpected recursive entry"

#guard match abiEncodeWith C
    (callBodyRec C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 failCapture))
    false false [.name "d"] [some .dyn] (some (.name "selector")) sc ([], 5) {} with
  | .error e => e == "intermediate capture"
  | .ok _ => false

end Solidity.Examples.ElabTotal.HoistEncodePackedConditional
