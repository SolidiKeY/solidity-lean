import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

namespace Solidity.ElabAgree.CallDispatchConditional.Examples
open Semantics ElabV2
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

-- Consumer of the exact memory premise with every parent flag retained.
example (μ : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew) :
    ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
      Agree sc ((rec C k).fnMemoryDispatch h ty as)
        ((rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)).fnMemoryDispatch h ty as) :=
  (dispatch_premises_cut C μ k sc f args res w targets ctor resNew selfFrame decreases).1

-- A refused first statement requires no bound at all for the later statement.
omit [FreshNames] in
example (μ : Call → ElabScope → α) (a : α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (s later : RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (firstDecrease : WellFoundedRelation.rel (μ (.stmt s) sc) a)
    (refused : ∀ P st' memo', ¬ Returned (k (.stmt s)) sc st memo P st' memo') :
    elabStmtsPWith C (fun s => k (.stmt s)) [s, later] sc st memo =
      elabStmtsPWith C (fun s => cut μ a k (.stmt s)) [s, later] sc st memo :=
  statements_cut C μ a k sc [s, later] st memo
    ⟨firstDecrease, fun P st' memo' success => (refused P st' memo' success).elim⟩

-- Both remaining premises retain the complete parent and all state layers.
example (μ : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew) :
    let truncated := rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)
    (∀ h as, args = h :: as →
      Agree sc ((rec C k).callValue h as res w resNew)
        (truncated.callValue h as res w resNew)) ∧
    (∀ ty, Agree sc ((rec C k).fnDispatch f ty args res w resNew)
      (truncated.fnDispatch f ty args res w resNew)) :=
  (dispatch_premises_cut C μ k sc f args res w targets ctor resNew selfFrame decreases).2

-- A failed candidate condition reaches no recursive statement callback.
example (μ : Call → ElabScope → α) (a : α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (Γ : NCtx) (tag : RawExpr) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (cand : String × Nat)
    (arms : List (DispatchArm C Γ.ctx)) (st : ECtx × Nat) (memo : CallMemo)
    (refused : ∀ c st' memo', ¬ Returned
      (checkIn C Γ .bool (.binop .eqB tag (.num cand.2))) sc st memo c st' memo') :
    candidateStep C k Γ tag args res cand arms sc st memo =
      candidateStep C (cut μ a k) Γ tag args res cand arms sc st memo :=
  candidate_cut C μ a k sc Γ tag args res cand arms st memo
    (fun c st' memo' success => (refused c st' memo' success).elim)


/- Concrete executions use effectful synthetic callbacks; they test elaboration
   and the cut interface, not external EVM execution. -/
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def unitFun : FunDecl := { params := [], body := [] }
private def sample : Contract := { vars := [], funs := [("g", unitFun)] }
private def rank0 : Call → ElabScope → Nat
  | .hoist _, _ => 2
  | _, _ => 0
private def hooks : Knot Call (Call.Res sample) := fun i => match i with
  | .stmt _ => do
      modifyThe CallMemo fun m => { m with starts := ("stmt", 1) :: m.starts }
      pure []
  | .hoist e => pure ([], e)
  | .callRet _ _ _ _ _ _ _ _ => do
      modifyThe CallMemo fun m => { m with starts := ("call", 1) :: m.starts }
      pure ([], none, [])
private def clipped : Knot Call (Call.Res sample) := cut rank0 1 hooks
private def scope : ElabScope := { funs := sample.funs, top := true }
private def ctx : ECtx × Nat := ([("h", .val .uint)], 7)

-- The cut really rejects an entry outside the rank, while the full knot returns.
#guard match hooks (.hoist (.num 1)) scope ctx {} with
  | .ok _ => true
  | _ => false
#guard match clipped (.hoist (.num 1)) scope ctx {} with
  | .error _ => true
  | _ => false

-- A malformed memory signature refuses before any callback can be reached.
#guard match (rec sample hooks).fnMemoryDispatch (.num 0) "uint" [] scope ctx {} with
  | .error "memory dispatch needs an internal signature with one memory return" => true
  | _ => false

-- Internal dispatch selects the actual candidate and records its callback.
#guard match (rec sample hooks).fnDispatch "h" "function()" [] none 256 false
    scope ctx {} with
  | .ok ((_, (_, 7)), m) => m.starts == [("stmt", 1)]
  | _ => false
#guard match (rec sample clipped).fnDispatch "h" "function()" [] none 256 false
    scope ctx {} with
  | .ok ((_, (_, 7)), m) => m.starts == [("stmt", 1)]
  | _ => false

-- The named function-value path reaches callRet with a nonempty argument.
#guard match (rec sample hooks).callValue (.name "g") [.num 7] none 17 true
    scope ctx {} with
  | .ok ((_, _), m) => m.starts == [("call", 1)]
  | _ => false
#guard match (rec sample clipped).callValue (.name "g") [.num 7] none 17 true
    scope ctx {} with
  | .ok ((_, _), m) => m.starts == [("call", 1)]
  | _ => false

-- An indirect function value takes the generated capture-and-assignment branch.
private def pointerCtx : ECtx × Nat :=
  ([("fp", .val .uint 256 [("#function(uint)returns(uint)", 0)])], 3)
private def pointerExpr : RawExpr := .ternary (.bool true) (.name "fp") (.name "fp")
#guard match (rec sample hooks).callValue pointerExpr [.num 7]
    (some (.user "out", .uint)) 17 true scope pointerCtx {} with
  | .ok ((_, (_, 4)), m) => m.starts == [("stmt", 1), ("stmt", 1)]
  | _ => false
#guard match (rec sample clipped).callValue pointerExpr [.num 7]
    (some (.user "out", .uint)) 17 true scope pointerCtx {} with
  | .ok ((_, (_, 4)), m) => m.starts == [("stmt", 1), ("stmt", 1)]
  | _ => false

-- External dispatch runs its generated capture and selector statements.
#guard match (rec sample hooks).fnDispatch "h" "function()external" [] none 256 false
    scope ctx {} with
  | .ok ((_, (_, 9)), m) => m.starts == [("stmt", 1), ("stmt", 1), ("stmt", 1)]
  | _ => false
#guard match (rec sample clipped).fnDispatch "h" "function()external" [] none 256 false
    scope ctx {} with
  | .ok ((_, (_, 9)), m) => m.starts == [("stmt", 1), ("stmt", 1), ("stmt", 1)]
  | _ => false

-- Memory dispatch reaches allocation and its generated dispatch statement.
#guard match (rec sample hooks).fnMemoryDispatch (.num 0) "function()returns(bytesmemory)" []
    scope ctx {} with
  | .ok ((_, (_, 9)), m) => m.starts == [("stmt", 1), ("stmt", 1), ("stmt", 1)]
  | _ => false
#guard match (rec sample clipped).fnMemoryDispatch (.num 0) "function()returns(bytesmemory)" []
    scope ctx {} with
  | .ok ((_, (_, 9)), m) => m.starts == [("stmt", 1), ("stmt", 1), ("stmt", 1)]
  | _ => false


-- Each callback reached in these runs has rank 0 below the cutoff 1.
omit [FreshNames] in
private theorem allStatements (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (m : CallMemo) :
    StatementsDecrease sample rank0 1 hooks sc ss st m := by
  induction ss generalizing st m with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨by change 0 < 1; decide, fun _ st' m' _ => ih st' m'⟩

private theorem allCandidates (sc : ElabScope) (Γ : NCtx) (tag : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy))
    (cs : List (String × Nat)) (arms : List (DispatchArm sample Γ.ctx))
    (st : ECtx × Nat) (m : CallMemo) :
    LoopGuard (candidateStep sample hooks Γ tag args res)
      (fun cand _ => CandidateDecrease sample rank0 1 sc Γ tag args res cand)
      sc cs arms st m := by
  induction cs generalizing arms st m with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, fun arms' st' m' _ => ih arms' st' m'⟩
    intro _ _ _ _
    change 0 < 1
    decide

example : (rec sample hooks).fnMemoryDispatch (.num 0) "function()returns(bytesmemory)" []
      scope ctx {} =
    (rec sample clipped).fnMemoryDispatch (.num 0) "function()returns(bytesmemory)" []
      scope ctx {} := by
  apply memory_cut
  intro d st m _
  exact ⟨allStatements scope _ st m, fun _ st' m' _ => allStatements scope _ st' m'⟩

example : (rec sample hooks).callValue (.name "g") [.num 7] none 17 true scope ctx {} =
    (rec sample clipped).callValue (.name "g") [.num 7] none 17 true scope ctx {} := by
  apply value_cut
  intro out st m _
  cases out with
  | inl g => change 0 < 1; decide
  | inr out =>
    rcases out with ⟨ss, Γ⟩
    exact allStatements {scope with top := false} ss st m

example : (rec sample hooks).callValue pointerExpr [.num 7]
      (some (.user "out", .uint)) 17 true scope pointerCtx {} =
    (rec sample clipped).callValue pointerExpr [.num 7]
      (some (.user "out", .uint)) 17 true scope pointerCtx {} := by
  apply value_cut
  intro out st m _
  cases out with
  | inl g => change 0 < 1; decide
  | inr out =>
    rcases out with ⟨ss, Γ⟩
    exact allStatements {scope with top := false} ss st m

example : (rec sample hooks).fnDispatch "h" "function()external" [] none 256 false scope ctx {} =
    (rec sample clipped).fnDispatch "h" "function()external" [] none 256 false scope ctx {} := by
  apply external_cut sample rank0 1 hooks scope "h" "function()external" [] [] [] none 256 false ctx {}
  · rw [Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_mk]; decide
  · intro pre disp Γ st m _
    exact allStatements {scope with top := false} (pre ++ disp) st m

example : (rec sample hooks).fnDispatch "h" "function()" [] none 256 false scope ctx {} =
    (rec sample clipped).fnDispatch "h" "function()" [] none 256 false scope ctx {} := by
  apply internal_cut sample rank0 1 hooks scope "h" "function()" [] [] [] none 256 false ctx {}
  · rw [Correctness.Lowering.Total.FunctionTypeParserLaws.fnParts?_mk]; decide
  · intro cs pre tag args Γ st m _
    refine ⟨allStatements {scope with top := false} pre st m, ?_⟩
    intro _ st' m' _ Γ' st'' m'' _
    exact allCandidates {scope with top := false} Γ' tag args none cs [] st'' m''


-- At cutoff zero no callback decreases, but this refused prefix reaches none.
example : (rec sample hooks).fnMemoryDispatch (.num 0) "uint" [] scope ctx {} =
    (rec sample (cut rank0 0 hooks)).fnMemoryDispatch (.num 0) "uint" [] scope ctx {} := by
  apply memory_cut
  intro d st m success
  change (Except.error "memory dispatch needs an internal signature with one memory return") =
    Except.ok ((d, st), m) at success
  cases success


-- This second measure gives the actual parent call rank 1 and statements rank 0.
private def parentRank : Call → ElabScope → Nat
  | .stmt _, _ => 0
  | _, _ => 1

omit [FreshNames] in
private theorem parentStatements (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (m : CallMemo) :
    StatementsDecrease sample parentRank 1 hooks sc ss st m := by
  induction ss generalizing st m with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨by change 0 < 1; decide, fun _ st' m' _ => ih st' m'⟩

private theorem parentCandidates (sc : ElabScope) (Γ : NCtx) (tag : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy))
    (cs : List (String × Nat)) (arms : List (DispatchArm sample Γ.ctx))
    (st : ECtx × Nat) (m : CallMemo) :
    LoopGuard (candidateStep sample hooks Γ tag args res)
      (fun cand _ => CandidateDecrease sample parentRank 1 sc Γ tag args res cand)
      sc cs arms st m := by
  induction cs generalizing arms st m with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, fun arms' st' m' _ => ih arms' st' m'⟩
    intro _ _ _ _
    change 0 < 1
    decide

private theorem parentDecreases : DispatchDecreases sample parentRank
    (parentRank (.callRet "h" [] none 256 false false false false) scope)
    hooks scope "h" [] none 256 false := by
  constructor
  · intro h ty args _ st m d st' m' _
    exact ⟨parentStatements scope _ st' m',
      fun _ st'' m'' _ => parentStatements scope _ st'' m''⟩
  · intro h args impossible
    cases impossible
  · intro ty ps rs _ st m cs pre tag args Γ st' m' _
    refine ⟨parentStatements {scope with top := false} pre st' m', ?_⟩
    intro _ st'' m'' _ Γ' st''' m''' _
    exact parentCandidates {scope with top := false} Γ' tag args none cs [] st''' m'''
  · intro ty ps rs _ st m pre disp Γ st' m' _
    exact parentStatements {scope with top := false} (pre ++ disp) st' m'

-- The aggregate export is instantiated at that parent call's actual measure.
example := dispatch_premises_cut sample parentRank hooks scope "h" [] none 256
  false false false false parentDecreases

end Solidity.ElabAgree.CallDispatchConditional.Examples

#print axioms Solidity.ElabAgree.CallDispatchConditional.dispatch_premises_cut

#print axioms Solidity.ElabAgree.CallDispatchConditional.memory_cut
#print axioms Solidity.ElabAgree.CallDispatchConditional.value_cut
#print axioms Solidity.ElabAgree.CallDispatchConditional.internal_cut
#print axioms Solidity.ElabAgree.CallDispatchConditional.external_cut
#print axioms Solidity.ElabAgree.CallDispatchConditional.candidate_cut
