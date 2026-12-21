import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Controls run the two function-value arms of the production Hoist through
callbacks with observable context, counter and memo changes. They make no
claim about execution of the generated program. -/
namespace Solidity.Examples.ElabTotal.HoistFunctionValueConditional
open Solidity Semantics ElabAgree ElabAgree.HoistFunctionValue

private def C0 : Contract := { vars := [] }
private def g : FunDecl := { params := [("x", .prim .uint)], body := [] }
/-- A local `function() returns (uint) f`, and the next fresh index. -/
private def typed : ECtx × Nat := ([("f", .val .uint 256 [("#function()returns(uint)", 0)])], 3)
private def full : DecodeKnot C0 := fun i => match i with
  | .callRet _ _ (some (x, .uint)) 256 false false true false => do
    if x != .fresh "se" 3 || (← get).2 != 4 then throw "wrong capture state"
    modify fun (Γ, n) => (("kept", .val .uint) :: Γ, n + 7)
    modifyThe CallMemo fun m => {m with starts := ("called", 19) :: m.starts}
    pure ([], none, [])
  | .hoist (.call "g" [.num 1]) => do
    modify fun (Γ, n) => (Γ, n + 5)
    pure ([], .name "redirected")
  | _ => throw "unreached callback"
private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .callRet .. | .hoist (.call "g" _) => 0
  | _ => 1
private def below (a : Nat) := knotF C0 (ElabV2.cut rank a full)
private def scalar (r : Except String (((SProg C0 × RawExpr) × ECtx × Nat) × CallMemo)) : Bool :=
  match r with
  | .ok (((P, .name x), (Γ, 11)), memo) => P.length == 1 && x == toString (Var.fresh "se" 3) &&
    (lookupBy x Γ).isSome && (lookupBy "kept" Γ).isSome && memo.starts == [("called", 19)]
  | _ => false
private def error? {β : Type} (r : Except String β) : Option String :=
  match r with | .error e => some e | .ok _ => none

/- `f()` on a function-typed local: the scalar call sees the fresh `se` at the
advanced counter, and its context, counter and memo survive the cut. -/
#guard scalar (knotF C0 full (.hoist (.call "f" [])) {funs := []} typed {})
#guard scalar (below 1 (.hoist (.call "f" [])) {funs := []} typed {})
/- The same callee through `#callValue(f)`. -/
#guard scalar (below 1 (.hoist (.call callValueName [.name "f"])) {funs := []} typed {})
/- Removing the one reached decrease changes the result: the premise is used. -/
#guard error? (below 0 (.hoist (.call "f" [])) {funs := []} typed {}) == some ""
#guard error? (below 0 (.hoist (.call callValueName [.name "f"])) {funs := []} typed {}) == some ""
/- A declared head redirects to the ordinary call entry, keeping its state. -/
#guard match below 1 (.hoist (.call callValueName [.name "g", .num 1])) {funs := [("g", g)]} typed {} with
  | .ok ((([], .name "redirected"), (Γ, 8)), memo) => Γ.length == 1 && memo.starts.isEmpty
  | _ => false
/- The refusals reach no callback: exact errors survive an empty cut. -/
#guard error? (below 0 (.hoist (.call callValueName [])) {funs := []} typed {}) ==
  error? (knotF C0 full (.hoist (.call callValueName [])) {funs := []} typed {})
#guard error? (below 0 (.hoist (.call callValueName [.num 7])) {funs := []} typed {}) ==
  error? (knotF C0 full (.hoist (.call callValueName [.num 7])) {funs := []} typed {})
#guard (error? (below 0 (.hoist (.call callValueName [.num 7])) {funs := []} typed {})).any (· != "")

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (a : α) (k : DecodeKnot C0)
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)

private theorem entry (args : List RawExpr) : Entry C0 sc callValueName args :=
  Entry.callValue C0 sc args rfl (Bool.and_false _)

/-- `#callValue()` has no callee: agreement needs no decrease at all. -/
example : knotF C0 k (.hoist (.call callValueName [])) sc st memo =
    knotF C0 (ElabV2.cut μ a k) (.hoist (.call callValueName [])) sc st memo :=
  callValue_cut_run C0 μ a k sc st memo [] (entry sc [])
    (fun _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)

/-- `#callValue(g, 1)` with `g` declared: only the redirected call decreases;
the storage, memory and scalar callbacks are unreached. -/
example (declared : sc.funs.any (·.1 == "g") = true)
    (lt : WellFoundedRelation.rel (μ (.hoist (.call "g" [.num 1])) sc) a) :
    knotF C0 k (.hoist (.call callValueName [.name "g", .num 1])) sc st memo =
      knotF C0 (ElabV2.cut μ a k) (.hoist (.call callValueName [.name "g", .num 1])) sc st memo :=
  callValue_cut_run C0 μ a k sc st memo _ (entry sc _)
    (fun _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ h _ => by cases h; exact lt)
    (fun _ _ _ _ _ _ _ _ h reached => by
      cases h; exact absurd declared (by rw [reached.2 _ rfl]; decide))
    (fun _ _ _ _ _ _ _ _ _ _ h reached => by
      cases h; exact absurd declared (by rw [reached.2 _ rfl]; decide))

/-- A named function value whose type does not parse is refused before either
callback: neither the memory premise nor a decrease is asked. -/
example (f ty : String) (args : List RawExpr) (reaches : Entry C0 sc f args)
    (other : (f == callValueName) = false) (undeclared : sc.funs.all (·.1 != f) = true)
    (local_ : fnTyOf? C0 st.1 f = some ty) (unparsed : fnParts? ty = none) :
    knotF C0 k (.hoist (.call f args)) sc st memo =
      knotF C0 (ElabV2.cut μ a k) (.hoist (.call f args)) sc st memo :=
  named_cut_run C0 μ a k sc st memo f args ty reaches other undeclared local_
    (fun _ _ _ h => by rw [unparsed] at h; cases h)
    (fun _ _ _ _ _ h => by rw [unparsed] at h; cases h)

end Solidity.Examples.ElabTotal.HoistFunctionValueConditional
