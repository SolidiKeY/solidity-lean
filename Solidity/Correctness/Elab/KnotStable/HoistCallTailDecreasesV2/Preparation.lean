import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes
import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases

/-! Preparing the arguments of a call returns at most as many as it was given
(`prepared_length`), and runs late copies only under the source-order schedule, for a
declared function or the constructor (`arguments_coveredV2`). -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof ElabKnotLaws.CallArm
variable {C : Contract} [FreshNames] {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}

/-- **Preparation returns no more arguments than it was given**, for every hoister. -/
theorem prepared_length (H : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) (fun out => out.2.length ≤ args.length) :=
  fun _ _ _ _ _ _ run => Nat.le_of_eq (ReceiverPushDecreases.callArgs_count H stmt f args _ _ _ _ _ _ run)

omit [FreshNames] in
/-- The sites of a loop whose rounds keep `I`, then of a continuation that may use `I`. -/
private theorem loop_covered {δ β γ : Type} (I : β → Prop) (xs : List δ) (b : β) (hb : I b)
    {F : DecodeKnot C → δ → β → ElabM (ForInStep β)} {G : DecodeKnot C → β → ElabM γ}
    {st : ECtx × Nat} {memo : CallMemo}
    (body : ∀ x ∈ xs, ∀ b st memo, Covered C k (fun K => F K x b) sc st memo P)
    (keep : ∀ x b, I b → Obs (F k x b) fun s => ∃ b', s = .yield b' ∧ I b')
    (rest : ∀ r, I r → ∀ st memo, Covered C k (fun K => G K r) sc st memo P) :
    Covered C k (fun K => forIn xs b (F K) >>= G K) sc st memo P := by
  refine .bind ?_ fun r st' m' run => rest r (out_forIn_prefix (P := fun _ => I) (seen := [])
    (fun _ a b _ _ h ⟨_, _, _, _, r⟩ => keep a b h _ _ _ _ _ _ r) hb ⟨st, memo, st', m', run⟩) _ _
  clear hb
  induction xs generalizing b st memo with
  | nil => exact .const (pure b)
  | cons x xs ih =>
    simp only [List.forIn_cons]
    refine .bind (body x List.mem_cons_self b st memo) fun step _ _ _ => ?_
    cases step with
    | done b => exact .const (pure b)
    | yield b => exact ih b fun y hy => body y (List.mem_cons_of_mem _ hy)

/-- The sites of argument preparation (`arguments_covered`), with the late copies asked
only under the source-order schedule, for a declared function or the constructor. -/
theorem arguments_coveredV2 (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ args, ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (late : C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      ∀ T y x st memo, P ⟨.stmt (.declMemory T y (some (.name x))), sc, st, memo⟩) :
    Covered C k (fun K => hoistCallArgsWith C (H K) (fun s => K (.stmt s)) f args) sc st memo P := by
  by_cases known : C.evalOrder.binaryLeftToRight = true ∧
      (f = "constructor" ∨ sc.funs.any (·.1 == f) = true)
  · exact arguments_covered H f args st memo child (late known.1 known.2)
  have all (st memo) : Covered C k (fun K => do pure (← hoistArgsWith C (H K) args)) sc st memo P :=
    .bind (args_covered H args st memo child) fun _ _ _ _ => .const _
  unfold hoistCallArgsWith
  refine .bind (.const _) fun v _ _ read => .bind (.const _) fun _ _ _ _ => ?_
  cases read
  refine .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => .bind (.const _)
    fun _ _ _ _ => .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => ?_
  dsimp only
  generalize found : (if (f == "constructor") = true then C.ctor else _) = d
  rcases d with _ | d
  · exact all _ _
  have off : C.evalOrder.binaryLeftToRight = false := Bool.eq_false_iff.mpr fun on => known ⟨on, by
    split at found
    · exact .inl (eq_of_beq ‹_›)
    · exact .inr (List.any_eq_true.mpr ⟨_, lookupBy_eq_some_mem found, beq_self_eq_true f⟩)⟩
  simp only [off, Bool.false_and, Bool.false_eq_true, if_false]
  refine .ite (fun _ => ?_) fun _ => all _ _
  refine .bind (.const _) fun _ _ _ _ => .ite (fun _ => ?_) fun _ => .bind (.const _) fun _ _ _ h => nomatch h
  refine .bind (.const _) fun _ _ _ _ => ?_
  refine loop_covered (·.2.1 = []) _ _ rfl (fun x hx b st memo => ?_) (fun x b h => ?_) fun r h _ _ => ?_
  · have ha := child x.2 (List.of_mem_zip hx).2
    repeat' first
      | with_reducible exact .bind (ha _ _) fun _ _ _ _ => .const _
      | with_reducible refine .ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine .bind (.const _) fun _ _ _ _ => ?_
  · repeat' first
      | (with_reducible apply obs_pure; exact ⟨_, rfl, h⟩)
      | with_reducible exact obs_throw
      | with_reducible refine iteInduction (motive := (Obs · _)) (fun _ => ?_) fun _ => ?_
      | (with_reducible apply obs_any; intro _)
      | split
  · dsimp only at h; rw [h]; exact .bind (.const (pure _)) fun _ _ _ _ => .const _
end Solidity.ElabAgree.HoistCallTailDecreases
