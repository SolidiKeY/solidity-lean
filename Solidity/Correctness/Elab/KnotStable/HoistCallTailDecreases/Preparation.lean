import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Hoisting

/-! What a declared call prepares before its result: the requests of argument
preparation, and the prepared arguments. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}

section Arguments
variable {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}

omit [FreshNames] in
private theorem forIn_covered {δ β : Type} (xs : List δ) (b : β)
    (F : DecodeKnot C → δ → β → ElabM (ForInStep β)) (st : ECtx × Nat) (memo : CallMemo)
    (body : ∀ x ∈ xs, ∀ b st memo, Covered C k (fun K => F K x b) sc st memo P) :
    Covered C k (fun K => forIn xs b (F K)) sc st memo P := by
  induction xs generalizing b st memo with
  | nil => exact .const (pure b)
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine .bind (body x List.mem_cons_self b st memo) fun step next nextMemo _ => ?_
    cases step with
    | done b => exact .const (pure b)
    | yield b => exact ih b next nextMemo fun y hy => body y (List.mem_cons_of_mem _ hy)

/-- Preparing the arguments requests what hoisting each requests, and the late
copies, each of a captured alias. -/
theorem arguments_covered (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ args, ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (late : ∀ T y x st memo, P ⟨.stmt (.declMemory T y (some (.name x))), sc, st, memo⟩) :
    Covered C k (fun K => hoistCallArgsWith C (H K) (fun s => K (.stmt s)) f args) sc st memo P := by
  have all (st memo) : Covered C k (fun K => do pure (← hoistArgsWith C (H K) args)) sc st memo P :=
    .bind (args_covered H args st memo child) fun _ _ _ _ => .const _
  unfold hoistCallArgsWith
  refine .bind (.const _) fun _ _ _ _ => .bind (.const _) fun _ _ _ _ => ?_
  refine .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => ?_
  refine .bind (.const _) fun _ _ _ _ => .ite (fun _ => .const _) fun _ => ?_
  refine .bind (.const _) fun _ _ _ _ => ?_
  dsimp only
  generalize (if (f == "constructor") = true then C.ctor else _) = d
  cases d with
  | none =>
    dsimp only
    exact all _ _
  | some d =>
    dsimp only
    refine .ite (fun _ => ?_) fun _ => all _ _
    refine .bind (.const _) fun _ _ _ _ => .ite (fun _ => ?_) fun _ => ?_
    · refine .bind (.const _) fun _ _ _ _ => ?_
      refine .bind (forIn_covered _ _ _ _ _ fun x hx b st memo => ?_) fun r _ _ _ => ?_
      · have ha := child x.2 (List.of_mem_zip hx).2
        repeat' first
          | with_reducible exact .bind (ha _ _) fun _ _ _ _ => .const _
          | with_reducible refine .ite (fun _ => ?_) fun _ => ?_
          | with_reducible refine .bind (.const _) fun _ _ _ _ => ?_
      · refine .bind (forIn_covered _ _ _ _ _ fun x _ b st memo => ?_) fun _ _ _ _ => .const _
        refine .bind (.bind ⟨_, .call _ sc _ _, fun _ hs => List.mem_singleton.mp hs ▸ late _ _ _ _ _⟩
          fun _ _ _ _ => .bind (.const (pure [])) fun _ _ _ _ => .const _) fun _ _ _ _ => .const _
    · refine .bind (.const _) fun _ _ _ run => ?_
      cases run
end Arguments

/-- Prepared arguments are source arguments or captures of them. -/
theorem prepared_of_outputs {H : RawExpr → ElabM (SProg C × RawExpr)}
    (outputs : ∀ e, Obs (H e) (fun out => R e out.2)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) (fun out => Prepared R args out.2) := by
  intro sc st m out st' m' run
  cases args with
  | nil => rw [ElabCallArgsGood.hoistCallArgsWith_nil C H stmt f sc st st' m m' out run]; nofun
  | cons a args =>
    exact ElabCallArgsGood.hoistCallArgsWith_preserves C
      (fun b => b ∈ a :: args ∨ ∃ s ∈ a :: args, Output R s b)
      (fun x => .inr ⟨a, List.mem_cons_self, .inl ⟨x, rfl⟩⟩) H stmt f _ (fun _ h => .inl h)
      (fun s hs sc st m out st' m' run => .inr ⟨s, hs, .inr (outputs s sc st m out st' m' run)⟩)
      sc st m out st' m' run
end Solidity.ElabAgree.HoistCallTailDecreases
