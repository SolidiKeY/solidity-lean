import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

/-! Controls for the conditional Call arm. The agreement statements are
theorems; the `#guard` lines evaluate the actual `knotF` Call arm with
effectful synthetic callbacks and compare the final counter and memo of the
full and the cut knot. They test elaboration only, no EVM execution. The
parent scope has `top = false`, so no dispatch site decreases through the
scope rank: those decreases come from the potential alone (body entry still
decreases through the scope rank, with no clause). -/
namespace Solidity.Examples.ElabTotal.CallArmConditional
open Solidity Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
open ElabKnotLaws.CallArm

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def sample : Contract :=
  { vars := [], funs := [("g", { params := [], body := [.eval []] }),
      ("t", { params := [], body := [.call (.name "g") []] }),
      ("u", { params := [("x", .prim .uint)], body := [] })] }

/-- Callbacks that leave a counter increment and a marker in the memo. -/
private def hooks : Knot Call (Call.Res sample) := fun i => match i with
  | .stmt _ => do
      modify fun (Γ, n) => (Γ, n + 3)
      modifyThe CallMemo fun m => { m with starts := ("stmt", 1) :: m.starts }
      pure []
  | .hoist e => pure ([], e)
  | .callRet _ _ _ _ _ _ _ _ => do
      modifyThe CallMemo fun m => { m with starts := ("call", 1) :: m.starts }
      pure ([], none, [])

private def scope : ElabScope := { funs := sample.funs, top := false }

/-- A potential that fails to decrease exactly at the entries marked `bad`. -/
private def pot (bad : Call → Bool) (i : Call) (_ : ElabScope) : Nat :=
  if bad i then 100 else match i with
    | .callRet _ args _ _ _ _ _ _ => args.length + 1
    | _ => 0

private def good : Call → Bool := fun _ => false
private def parent (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) : Call :=
  .callRet f args res 256 false false false false

/-- The knot cut at the parent's own weighted rank, as in `stableOfArms`. -/
private def clip (bad : Call → Bool) (i : Call) : Knot Call (Call.Res sample) :=
  cut (ElabV3.weightedRank sample (pot bad)) (ElabV3.weightedRank sample (pot bad) i scope) hooks

/-- The refusal, or the final counter and memo keys of a run. -/
private def run (k : Knot Call (Call.Res sample)) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (Γ : ECtx) (m : CallMemo := {}) :
    String ⊕ (Nat × List (String × Nat)) :=
  match knotF sample k (parent f args res) scope (Γ, 7) m with
  | .ok ((_, (_, n)), m) => .inr (n, m.starts)
  | .error e => .inl e

/-- The full and the cut arm give the same refusal or counter and memo keys. -/
private def same (bad : Call → Bool) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (Γ : ECtx) (m : CallMemo := {}) : Bool :=
  run hooks f args res Γ m == run (clip bad (parent f args res)) f args res Γ m

/-- The full arm returns and the cut arm refuses. -/
private def cutRefuses (bad : Call → Bool) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (Γ : ECtx) : Bool :=
  (run hooks f args res Γ).isRight && (run (clip bad (parent f args res)) f args res Γ).isLeft

private def fnVar (ty : String) : ECtx := [("h", .val .uint 256 [("#" ++ ty, 0)])]
private def pointer : RawExpr := .ternary (.bool true) (.name "h") (.name "h")
private def memoKey : String := calleeKey "t" false scope

/-! ## Kernel-checked discharge at the good potential -/

private theorem stmt_lt (k : Knot Call (Call.Res sample)) (sc : ElabScope)
    (hs : sc.callRank sample = scope.callRank sample) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (ss : List RawStmt) (st : ECtx × Nat) (m : CallMemo) :
    StatementsDecrease sample (ElabV3.weightedRank sample (pot good))
      (ElabV3.weightedRank sample (pot good) (parent f args res) scope) k sc ss st m := by
  induction ss generalizing st m with
  | nil => trivial
  | cons s ss ih =>
    refine ⟨?_, fun _ st' m' _ => ih st' m'⟩
    show WellFoundedRelation.rel (sc.callRank sample, 0) (scope.callRank sample, args.length + 1)
    rw [hs]
    exact Prod.Lex.right _ (Nat.succ_pos _)

private theorem candidates_lt (Γ : NCtx) (tag : RawExpr) (as : List RawExpr)
    (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (cs : List (String × Nat)) (arms : List (DispatchArm sample Γ.ctx))
    (st : ECtx × Nat) (m : CallMemo) :
    LoopGuard (candidateStep sample hooks Γ tag as res)
      (fun cand _ => CandidateDecrease sample (ElabV3.weightedRank sample (pot good))
        (ElabV3.weightedRank sample (pot good) (parent f args res) scope)
        { scope with top := false } Γ tag as res cand)
      { scope with top := false } cs arms st m := by
  induction cs generalizing arms st m with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨fun _ _ _ _ => Prod.Lex.right _ (Nat.succ_pos _), fun arms' st' m' _ => ih arms' st' m'⟩

/-- Every clause of the premise at the good potential, for the synthetic knot
and every parent `parent f args res` at `scope`. -/
private theorem reached (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) :
    ReachedDecreases sample (pot good) hooks scope f args res 256 false false false false where
  memoryAlloc _ _ _ _ _ _ _ st m _ :=
    stmt_lt hooks scope rfl f args res _ st m
  memoryDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ := Prod.Lex.right _ (Nat.succ_pos _)
  valueNamed h as he _ _ _ _ _ _ := by
    subst he
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  valueBranch _ _ _ _ _ ss _ st m _ :=
    stmt_lt hooks _ rfl f args res ss st m
  internalCaptures _ _ _ _ _ _ _ pre _ _ _ st m _ :=
    stmt_lt hooks _ rfl f args res pre st m
  internalCandidates _ _ _ _ _ _ cands _ tag as _ _ _ _ _ _ _ _ Γ st m _ :=
    candidates_lt Γ tag as f args res cands [] st m
  external _ _ _ _ _ _ pre disp _ st m _ :=
    stmt_lt hooks _ rfl f args res (pre ++ disp) st m

/-- The per-parent export at those parents, on every initial context, counter
and memo: cold memo and memo hit alike, and whatever the dispatch refuses. -/
private theorem agree (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) :
    Agree scope (knotF sample hooks (parent f args res))
      (knotF sample (clip good (parent f args res)) (parent f args res)) :=
  call_cut_agree sample (pot good) hooks scope f args res 256 false false false false
    (reached f args res)

-- Cut-to-full orientation, through `runFrom`.
example (st : ECtx × Nat) :
    (knotF sample (clip good (parent "t" [] none)) (parent "t" [] none)).runFrom scope st =
      (knotF sample hooks (parent "t" [] none)).runFrom scope st :=
  ((agree "t" [] none).runFrom st).symm

/-! ## The five controls, evaluated on both knots -/

-- Internal call, cold memo: the body statement runs and the key is recorded at 7.
#guard run hooks "t" [] none [] == .inr (10, [("stmt", 1), (memoKey, 7)])
#guard same good "t" [] none []
-- Memo hit: the call leaves at the caller's 7 (cold: 10) and adds no key.
#guard run hooks "t" [] none [] { starts := [(memoKey, 2)] } ==
  .inr (7, [("stmt", 1), (memoKey, 2)])
#guard same good "t" [] none [] { starts := [(memoKey, 2)] }
-- Memory dispatch: capture, destination declaration, generated dispatch.
#guard run hooks "h" [] none (fnVar "function()returns(bytesmemory)") ==
  .inr (18, [("stmt", 1), ("stmt", 1), ("stmt", 1)])
#guard same good "h" [] none (fnVar "function()returns(bytesmemory)")
-- Function-value call resolved to a name: the nested call entry.
#guard run hooks callValueName [.name "g", .num 7] none [] == .inr (7, [("call", 1)])
#guard same good callValueName [.name "g", .num 7] none []
-- Refusal in the dispatch prefix: no site is reached, so even a potential
-- that decreases nowhere leaves the cut arm equal to the full one.
#guard run hooks "h" [.num 1] none (fnVar "function()") == .inl "h takes 0 arguments, not 1"
#guard same (fun _ => true) "h" [.num 1] none (fnVar "function()")

/-! ## Each clause is used
For each clause, a potential that fails only at that clause's site makes the
cut arm refuse where the full arm returns (`cutRefuses`); at the good
potential the same run agrees. The memory and branch clauses are probed at
one of their statements. -/

-- memoryAlloc: the destination declaration.
#guard cutRefuses (fun | .stmt (.declMemory ..) => true | _ => false)
  "h" [] none (fnVar "function()returns(bytesmemory)")
-- memoryDispatch: the generated dispatch statement (no candidate: `revert`).
#guard cutRefuses (fun | .stmt .revert => true | _ => false)
  "h" [] none (fnVar "function()returns(bytesmemory)")
-- valueNamed: the nested call entry.
#guard cutRefuses (fun | .callRet "g" .. => true | _ => false) callValueName [.name "g", .num 7] none []
-- valueBranch: the generated assignment through the captured value.
#guard run hooks callValueName [pointer, .num 7] (some (.user "out", .uint))
  (fnVar "function(uint)returns(uint)") == .inr (14, [("stmt", 1), ("stmt", 1)])
#guard same good callValueName [pointer, .num 7] (some (.user "out", .uint))
  (fnVar "function(uint)returns(uint)")
#guard cutRefuses (fun | .stmt (.assign ..) => true | _ => false)
  callValueName [pointer, .num 7] (some (.user "out", .uint)) (fnVar "function(uint)returns(uint)")
-- internalCaptures and internalCandidates: one capture, then the candidate `u`.
#guard run hooks "h" [.num 1] none (fnVar "function(uint)") == .inr (14, [("stmt", 1), ("stmt", 1)])
#guard same good "h" [.num 1] none (fnVar "function(uint)")
#guard cutRefuses (fun | .stmt (.decl ..) => true | _ => false) "h" [.num 1] none (fnVar "function(uint)")
#guard cutRefuses (fun | .stmt (.call ..) => true | _ => false) "h" [.num 1] none (fnVar "function(uint)")
-- external: the address and selector captures and the selector chain.
#guard run hooks "h" [] none (fnVar "function()external") ==
  .inr (18, [("stmt", 1), ("stmt", 1), ("stmt", 1)])
#guard same good "h" [] none (fnVar "function()external")
#guard cutRefuses (fun | .stmt (.ite ..) => true | _ => false) "h" [] none (fnVar "function()external")

end Solidity.Examples.ElabTotal.CallArmConditional

#print axioms Solidity.ElabKnotLaws.CallArm.ReachedDecreases.dispatch
#print axioms Solidity.ElabKnotLaws.CallArm.call_cut_agree
#print axioms Solidity.ElabKnotLaws.CallArm.callArm
#print axioms Solidity.ElabKnotLaws.CallArm.stable
