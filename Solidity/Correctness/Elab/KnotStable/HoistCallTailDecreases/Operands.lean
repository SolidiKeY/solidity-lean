import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Traces

/-! Parts of the hoisting arms: what a capture of a hoisted operand holds, and
that argument lists, operand pairs and conditional probes request only what
their operands and generated blocks request. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof ElabHoist
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}

/-- Capturing a hoisted value keeps it or names its capture. -/
theorem captureExpr_output {a b : RawExpr} (h : R a b) :
    Obs (captureExpr C b) (fun out => Output R a out.2) := fun sc st m out st' m' run =>
  (ElabCallArgsGood.captureExpr_shape C b sc st m out st' m' run).elim (fun e => .inr (e ▸ h)) .inl

/-- Forcing an argument keeps it or names its capture. -/
theorem forceArg_output {a b : RawExpr} (h : R a b) (expected : Option PrimTy) :
    Obs (forceArg C b expected) (fun out => Output R a out.2) := by
  unfold forceArg
  extract_lets tail
  have ht (u : PUnit) : Obs (tail u) (fun out => Output R a out.2) := by
    dsimp only [tail]
    apply obs_any
    intro ⟨Γ, t⟩
    cases t <;> try (rename_i T _; cases T)
    all_goals repeat' first
      | exact captureExpr_output h
      | (with_reducible apply obs_pure; exact Or.inl ⟨_, rfl⟩)
      | (with_reducible apply obs_any; intro value)
      | split
  simp only [pure_bind]
  split <;> split
  all_goals first
    | exact ht PUnit.unit
    | exact obs_pure (Or.inr h)

/-- Forced argument pairs keep their positions, in either evaluation order. -/
theorem eagerPair_output (H : RawExpr → ElabM (SProg C × RawExpr)) (a b : RawExpr) (l : Bool)
    (expected : List (Option PrimTy)) (ha : Obs (H a) (fun out => R a out.2))
    (hb : Obs (H b) (fun out => R b out.2)) :
    Obs (eagerArgsWith C H (if l then [a, b] else [b, a]) false expected)
      (fun out => ∃ x y, out.2 = [x, y] ∧ Output R a (if l then x else y) ∧
        Output R b (if l then y else x)) := by
  cases l
  all_goals
    simp only [eagerArgsWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
      Bool.false_and, bind_assoc, pure_bind, Bool.false_eq_true, if_false, if_true]
    refine obs_bind (by assumption) fun u hu => obs_any fun _ =>
      obs_bind (forceArg_output hu _) fun u' hu' => ?_
    refine obs_bind (by assumption) fun v hv => obs_any fun _ =>
      obs_bind (forceArg_output hv _) fun v' hv' => ?_
    exact obs_pure ⟨_, _, rfl, by assumption, by assumption⟩

section Step
variable {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}

/-- Walk a producer whose requests are the listed facts. -/
scoped syntax "walk_requests " term,+ : tactic
scoped macro_rules
  | `(tactic| walk_requests $hs,*) => `(tactic| repeat' first
    | with_reducible exact Covered.const _
    | (first $[| with_reducible exact $(hs.getElems)]*)
    | (with_reducible refine Covered.bind ?_ fun v next nextMemo run => ?_)
    | split
    | dsimp only)

theorem args_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ args, ∀ st memo, Covered C k (fun K => H K a) sc st memo P) :
    Covered C k (fun K => hoistArgsWith C (H K) args) sc st memo P := by
  induction args generalizing st memo with
  | nil => exact .const (pure ([], []))
  | cons a args ih =>
    have ha := child a List.mem_cons_self
    have hs := fun st memo => ih st memo fun b hb => child b (List.mem_cons_of_mem _ hb)
    unfold hoistArgsWith
    walk_requests ha _ _, hs _ _

theorem eagerPair_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (a b : RawExpr) (l : Bool) (expected : List (Option PrimTy)) (st : ECtx × Nat) (memo : CallMemo)
    (ha : ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (hb : ∀ st memo, Covered C k (fun K => H K b) sc st memo P) :
    Covered C k (fun K => eagerArgsWith C (H K) (if l then [a, b] else [b, a]) false expected)
      sc st memo P := by
  cases l
  all_goals
    simp only [eagerArgsWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
      Bool.false_and, bind_assoc, pure_bind, Bool.false_eq_true, if_false, if_true]
    walk_requests ha _ _, hb _ _

theorem binop_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (op : BinOp) (a b : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (ha : ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (hb : ∀ st memo, Covered C k (fun K => H K b) sc st memo P) :
    Covered C k (fun K => hoistBinopWith C (H K) op a b) sc st memo P := by
  unfold hoistBinopWith hoistPairWith
  walk_requests ha _ _, hb _ _

theorem probe_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (he : ∀ st memo, Covered C k (fun K => H K e) sc st memo P) :
    Covered C k (fun K => do
      let saved ← get
      let savedMemo ← getThe CallMemo
      let (_, e') ← H K e
      let ⟨_, t⟩ ← synthM C e'
      let loc := match t with | .mpath .. => true | _ => false
      let ty := t.ty
      set saved
      modifyThe CallMemo fun _ => savedMemo
      pure (ty, loc)) sc st memo P := by
  refine .bind (.const _) fun _ _ _ _ => .bind (.const _) fun _ _ _ _ => ?_
  exact .bind (he _ _) fun _ _ _ _ => .const _

theorem typed_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C)) (Q : SProg C) (c a b : RawExpr)
    (st : ECtx × Nat) (memo : CallMemo)
    (ha : ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (hb : ∀ st memo, Covered C k (fun K => H K b) sc st memo P)
    (hd : ∀ T x st memo, Covered C k (fun K => S K [.decl T x none,
      .ite c [.assign (.name x) a] [.assign (.name x) b]]) sc st memo P)
    (hs : ∀ T x st memo, Covered C k (fun K => S K [.declMemory T x none]) sc st memo P)
    (hi : ∀ x st memo, Covered C k (fun K => S K
      [.ite c [.assign (.name x) a] [.assign (.name x) b]]) sc st memo P) :
    Covered C k (fun K => decodeTernaryTyped C (H K) (S K) Q c a b) sc st memo P := by
  have ht (st memo) : Covered C k (fun K => H K (if a.isLit then b else a)) sc st memo P := by
    split
    · exact hb _ _
    · exact ha _ _
  unfold decodeTernaryTyped
  iterate 2 refine .bind (.const _) fun _ _ _ _ => ?_
  refine .bind (ht _ _) fun _ _ _ _ => ?_
  iterate 4 refine .bind (.const _) fun _ _ _ _ => ?_
  dsimp only
  split
  · refine .bind (probe_covered H a _ _ ha) fun _ _ _ _ => ?_
    refine .bind (probe_covered H b _ _ hb) fun _ _ _ _ => ?_
    dsimp only
    refine .ite (fun _ => ?_) fun _ => .bind (.const _) fun _ _ _ run => nomatch run
    walk_requests hs _ _ _ _, hi _ _ _
  · split
    · walk_requests hd _ _ _ _
    · exact .const _
end Step
end Solidity.ElabAgree.HoistCallTailDecreases
