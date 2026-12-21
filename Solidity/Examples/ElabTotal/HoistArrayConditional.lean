import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! Consumers and concrete controls of the conditional `#array` and byte-literal
cut helpers. The marker knots are test callbacks, not the public elaborator. -/
namespace Solidity.Examples.ElabTotal.HoistArrayConditional
open Solidity Semantics ElabAgree

private def C : Contract := { vars := [] }
private def sc : ElabScope := { funs := [], top := false }
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- A statement callback with observable counter and memo effects. -/
private def marker : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => do
    modify fun (Γ, n) => (Γ, n + 7)
    modifyThe CallMemo fun memo => { memo with starts := ("stmt", 1) :: memo.starts }
    pure []
  | _ => throw "unexpected recursive entry"

/-- A statement callback that refuses its first request. -/
private def refuseFirst : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => throw "first statement"
  | _ => throw "unexpected recursive entry"

/-- `[7, 8]` agrees under a measure that decreases at every request. -/
example (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 marker)
        (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo =
      knotF C marker (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo :=
  hoistArray_cut_run C _ _ _ _ sc Γ q memo fun _ _ _ _ _ _ => Nat.zero_lt_one

/-- `bytes` literals, e.g. `hex"00ff"`, agree from decreases at reached statements. -/
example (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 marker)
        (.hoist (.call "#bytes" [.num 0, .num 255])) sc (Γ, q) memo =
      knotF C marker (.hoist (.call "#bytes" [.num 0, .num 255])) sc (Γ, q) memo :=
  hoistBytesLiteral_cut_run C _ _ _ _ _ [0, 255] rfl sc Γ q memo
    fun _ _ _ _ => Nat.zero_lt_one

/-- Only the allocation is reached when it fails, so the measure may refuse
every later write: no decrease is asked at unreached callbacks. -/
private def allocOnly : ElabV2.Call → ElabScope → Nat
  | .stmt (.declMemory ..), _ => 0
  | _, _ => 5

example (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut allocOnly 1 refuseFirst)
        (.hoist (.call "#bytes" [.num 0, .num 255])) sc (Γ, q) memo =
      knotF C refuseFirst (.hoist (.call "#bytes" [.num 0, .num 255])) sc (Γ, q) memo := by
  apply hoistBytesLiteral_cut_run C _ _ _ _ _ [0, 255] rfl
  intro s st' memo' h
  rcases h with ⟨rfl, -, -⟩ | ⟨_, _, _, he, -⟩
  · exact Nat.zero_lt_one
  · cases he

/-- A consumer may discharge the reached-callback premise by a decrease at every
generated statement of `[7, 8]`, since each reached statement is a generated one. -/
example (μ : ElabV2.Call → ElabScope → Nat) (level : Nat) (Γ : ECtx) (q : Nat) (memo : CallMemo)
    (generated_lt : ∀ T, ∀ s ∈ inlineArrayBody T [.num 7, .num 8] (toString (Var.fresh "mv" q)),
      μ (.stmt s) sc < level) :
    knotF C (ElabV2.cut μ level marker) (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo =
      knotF C marker (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo :=
  hoistArray_cut_run C _ _ _ _ sc Γ q memo fun T _ s _ _ h =>
    generated_lt T s (hoistArrayStmtReached_mem C _ _ _ _ _ _ _ _ h)

/-- `[7, 8]` with a failing allocation: only the allocation must decrease. -/
example (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    knotF C (ElabV2.cut allocOnly 1 refuseFirst)
        (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo =
      knotF C refuseFirst (.hoist (.call "#array" [.num 7, .num 8])) sc (Γ, q) memo := by
  apply hoistArray_cut_run
  intro T _ s st' memo' h
  rcases h with ⟨rfl, -, -⟩ | ⟨_, _, _, he, -⟩
  · exact Nat.zero_lt_one
  · cases he

/-- A refused inline type check is kept by every cut, even one that admits no request. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (Γ : ECtx) (q : Nat)
    (memo : CallMemo) (args : List RawExpr) (err : String)
    (hT : inlineArrayTy C Γ args = .error err) :
    knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k) (.hoist (.call "#array" args)) sc (Γ, q) memo =
      knotF C k (.hoist (.call "#array" args)) sc (Γ, q) memo := by
  rw [hoistArray_refusal C _ args sc Γ q memo err hT, hoistArray_refusal C _ args sc Γ q memo err hT]

/-- Observe a concrete run: returned name, counter and memo depth. -/
private def observe (level : Nat) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) : Except String (String × Nat × Nat) := do
  let ((out, st), memo) ← knotF C (ElabV2.cut (fun _ _ => (0 : Nat)) level k) (.hoist e)
    sc ([], 5) { starts := [("seed", 4)] }
  pure (out.2.toStr, st.2, memo.starts.length)

private def observationEq (x y : Except String (String × Nat × Nat)) : Bool :=
  match x, y with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

-- Success: capture `mv5`, then allocation and two writes, each +7 and one memo entry.
#guard observationEq (observe 1 marker (.call "#array" [.num 7, .num 8])) (.ok ("mv5", 27, 4))
#guard observationEq (observe 1 marker (.call "#bytes" [.num 0, .num 255])) (.ok ("mv5", 27, 4))
-- The type-check refusal is exact even under a zero cut.
#guard observationEq (observe 0 marker (.call "#array" [])) (.error "an inline array is nonempty")
-- A reached generated statement fails under a zero cut.
#guard observationEq (observe 0 marker (.call "#array" [.num 7])) (.error "")
#guard observationEq (observe 0 marker (.call "#bytes" [.num 1])) (.error "")
-- A failing first callback's own error is kept by a passing cut.
#guard observationEq (observe 1 refuseFirst (.call "#bytes" [.num 1])) (.error "first statement")

/-- A statement callback recording each literal indexed write in memo order. -/
private def recorder : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt (.assign (.index _ (.num i)) (.num v)) => do
    modifyThe CallMemo fun memo => { memo with starts := (toString v, i) :: memo.starts }
    pure []
  | .stmt _ => pure []
  | _ => throw "unexpected recursive entry"

/-- The recorded writes of the cut run and of the uncut knot. -/
private def writes (level : Nat) (e : RawExpr) : Except String (List (String × Nat)) × Except String (List (String × Nat)) :=
  let go (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :=
    (knotF C k (.hoist e) sc ([], 5) {}).map fun (_, memo) => memo.starts
  (go (ElabV2.cut (fun _ _ => (0 : Nat)) level recorder), go recorder)

private def sameWrites (x : Except String (List (String × Nat)) × Except String (List (String × Nat)))
    (expected : List (String × Nat)) : Bool :=
  match x with
  | (.ok a, .ok b) => a == expected && b == expected
  | _ => false

-- Elements are written in order at their indices, alike for the cut and uncut knot.
#guard sameWrites (writes 1 (.call "#array" [.num 7, .num 8, .num 9])) [("9", 2), ("8", 1), ("7", 0)]
#guard sameWrites (writes 1 (.call "#bytes" [.num 0, .num 255])) [("255", 1), ("0", 0)]
-- A zero cut fails at the first reached request where the uncut knot succeeds.
#guard match writes 0 (.call "#array" [.num 7]) with
  | (.error e, .ok _) => e == ""
  | _ => false
-- A mixed-type refusal is the same for the cut and uncut knot.
#guard match writes 0 (.call "#array" [.num 7, .bool true]) with
  | (.error a, .error b) => a == b && a != ""
  | _ => false

end Solidity.Examples.ElabTotal.HoistArrayConditional
