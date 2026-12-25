import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes

/-! Preparing the arguments of a call returns at most as many as it was given
(`prepared_length`), and runs late copies only for a declared function or the constructor
(`arguments_coveredV2`). -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof ElabKnotLaws.CallArm
variable {C : Contract}

private theorem obs_ite {β : Type} {c : Prop} [Decidable c] {x y : ElabM β} {Q : β → Prop}
    (hx : Obs x Q) (hy : Obs y Q) : Obs (if c then x else y) Q := by
  split <;> assumption

/-- A loop that appends one element to its last component per round. -/
private theorem loop_length {β γ δ ε : Type} (xs : List β) (init : MProd γ (MProd δ (List ε)))
    (F : β → MProd γ (MProd δ (List ε)) → ElabM (ForInStep (MProd γ (MProd δ (List ε)))))
    (step : ∀ x r, Obs (F x r) fun s => ∃ P Q a, s = .yield ⟨P, Q, r.2.2 ++ [a]⟩) :
    Obs (forIn xs init F) fun r => r.2.2.length = init.2.2.length + xs.length := by
  intro sc st m out st' m' run
  simpa using out_forIn_prefix (P := fun seen r => r.2.2.length = init.2.2.length + seen.length)
    (fun seen a b r _ hb ⟨st, m, st', m', h⟩ => by
      obtain ⟨P, Q, a, rfl⟩ := step _ _ _ _ _ _ _ _ h
      exact ⟨_, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩)
    (seen := []) rfl ⟨st, m, st', m', run⟩

variable [FreshNames]

private theorem hoistArgs_length (H : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr) :
    Obs (hoistArgsWith C H args) (fun out => out.2.length ≤ args.length) := by
  induction args with
  | nil => exact obs_pure (Nat.le_refl _)
  | cons a args ih =>
    unfold hoistArgsWith
    refine obs_any fun _ => ?_
    dsimp only
    repeat' split
    all_goals exact obs_any fun _ => obs_bind ih fun out h => obs_pure (by exact Nat.succ_le_succ h)

/-- **Preparation returns no more arguments than it was given**, for every hoister. -/
theorem prepared_length (H : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) (fun out => out.2.length ≤ args.length) := by
  have same : Obs (pure ([], args)) fun out : SProg C × List RawExpr => out.2.length ≤ args.length :=
    obs_pure (Nat.le_refl _)
  have all := hoistArgs_length H args
  simp only [hoistCallArgsWith, bind_pure, pure_bind]
  refine obs_any fun _ => obs_any fun _ => obs_ite same (obs_any fun _ => obs_ite same ?_)
  generalize (if (f == "constructor") = true then C.ctor else _) = d
  rcases d with _ | d
  · exact all
  refine obs_ite (obs_ite ?_ fun _ _ _ _ _ _ h => nomatch h) all
  refine obs_bind (loop_length _ _ _ fun x r => ?_) fun r len => obs_any fun _ => obs_pure ?_
  · repeat' first
      | (with_reducible apply obs_pure; exact ⟨_, _, _, rfl⟩)
      | with_reducible exact obs_throw
      | with_reducible apply obs_ite
      | (with_reducible apply obs_any; intro _)
      | split
  · rw [List.length_zip, List.length_nil, Nat.zero_add] at len
    exact Nat.le_trans (Nat.le_of_eq len) (Nat.min_le_right ..)

/-- The sites of argument preparation (`arguments_covered`), with the late copies asked
only for a declared function or the constructor: nothing else has parameters. -/
theorem arguments_coveredV2 {k : DecodeKnot C} {sc : ElabScope} {P : DecodeSite → Prop}
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (f : String) (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a ∈ args, ∀ st memo, Covered C k (fun K => H K a) sc st memo P)
    (late : f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      ∀ T y x st memo, P ⟨.stmt (.declMemory T y (some (.name x))), sc, st, memo⟩) :
    Covered C k (fun K => hoistCallArgsWith C (H K) (fun s => K (.stmt s)) f args) sc st memo P := by
  by_cases known : f = "constructor" ∨ sc.funs.any (·.1 == f) = true
  · exact arguments_covered H f args st memo child (late known)
  obtain ⟨other, unknown⟩ := not_or.mp known
  have none : lookupBy f sc.funs = none := Option.eq_none_iff_forall_ne_some.mpr fun d h =>
    unknown (List.any_eq_true.mpr ⟨_, lookupBy_eq_some_mem h, beq_self_eq_true f⟩)
  unfold hoistCallArgsWith
  refine .bind (.const _) fun v _ _ read => .bind (.const _) fun _ _ _ _ => ?_
  cases read
  refine .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => .bind (.const _)
    fun _ _ _ _ => .ite (fun _ => .const _) fun _ => .bind (.const _) fun _ _ _ _ => ?_
  simp only [beq_iff_eq, other, if_false, none]
  exact .bind (args_covered H args _ _ child) fun _ _ _ _ => .const _

end Solidity.ElabAgree.HoistCallTailDecreases
