import Solidity.Syntax.Elab.Measure
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation

/-! Preparing a call's arguments returns no more arguments than it was given. -/
namespace Solidity.ElabAgree.StmtDecreases
open ElabControlProof

variable {C : Contract} [FreshNames]

omit [FreshNames] in
theorem obs_weaken {α : Type} {x : ElabM α} {P Q : α → Prop} (h : Obs x P) (all : ∀ a, P a → Q a) : Obs x Q :=
  fun sc st m a st' m' run => all a (h sc st m a st' m' run)

omit [FreshNames] in
theorem obs_refused {α β : Type} {e : String} {f : α → ElabM β} {Q : β → Prop} :
    Obs ((throw e : ElabM α) >>= f) Q := fun _ _ _ _ _ _ run => by cases run

omit [FreshNames] in
/-- A loop whose steps each add at most one adds at most the length of its list. -/
theorem obs_count {α β : Type} (size : β → Nat) (f : α → β → ElabM (ForInStep β)) (xs : List α)
    (step : ∀ a b, Obs (f a b) fun r => size r.value ≤ size b + 1) (b : β) :
    Obs (forIn xs b f) fun r => size r ≤ size b + xs.length := by
  induction xs generalizing b with
  | nil => exact obs_pure (Nat.le_refl _)
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine obs_bind (step a b) fun r here => ?_
    cases r with
    | done => exact obs_pure (by simp only [ForInStep.value, List.length_cons] at *; omega)
    | yield b => exact obs_weaken (ih b) fun _ h => by simp only [ForInStep.value, List.length_cons] at *; omega

theorem ordinary_count (H : RawExpr → ElabM (SProg C × RawExpr)) (args : List RawExpr) :
    Obs (hoistArgsWith C H args) fun out => out.2.length ≤ args.length := by
  induction args with
  | nil => exact obs_pure (Nat.le_refl _)
  | cons a args ih =>
    have finish (P : SProg C) (act : ElabM (SProg C × RawExpr)) :
        Obs (do let cap ← act; let tail ← hoistArgsWith C H args; pure (P ++ cap.1 ++ tail.1, cap.2 :: tail.2))
          (fun out => out.2.length ≤ (a :: args).length) :=
      obs_any fun _ => obs_bind ih fun _ h => obs_pure (Nat.succ_le_succ h)
    simp only [hoistArgsWith]
    refine obs_any fun _ => ?_
    repeat' first | exact finish _ _ | split

theorem prepared_count (H : RawExpr → ElabM (SProg C × RawExpr)) (stmt : RawStmt → ElabM (SProg C))
    (f : String) (args : List RawExpr) :
    Obs (hoistCallArgsWith C H stmt f args) fun out => out.2.length ≤ args.length := by
  have ordinary := ordinary_count (C := C) H args
  unfold hoistCallArgsWith
  extract_lets P0 prepared0 late copies0 finish
  have hf : ∀ P copies prepared (out : SProg C × RawExpr),
      Obs (finish P copies prepared out) fun r => r.value.snd.snd.length ≤ prepared.length + 1 := by
    intro P copies prepared out
    simp only [finish, pure_bind]
    exact obs_pure (by simp [ForInStep.value])
  clear_value finish
  refine obs_any fun sc => ?_
  extract_lets funs d body next
  have hb (u : PUnit) : Obs (body u) fun out => out.2.length ≤ args.length := by
    dsimp -zeta -zetaHave only [body]
    cases d with
    | none => simpa only [bind_pure] using ordinary
    | some d =>
      dsimp -zeta -zetaHave only
      extract_lets loop checked
      have hl (u : PUnit) : Obs (loop u) fun out => out.2.length ≤ args.length := by
        dsimp -zeta -zetaHave only [loop]
        refine obs_bind (obs_count (fun r => r.snd.snd.length) _ _ ?_ _) ?_
        · intro ⟨⟨n, T⟩, a⟩ ⟨P, ⟨copies, prepared⟩⟩
          dsimp -zeta -zetaHave only
          extract_lets P1 r1 copies1 prepared1 step
          have hs : ∀ P copies prepared u,
              Obs (step P copies prepared u) fun r => r.value.snd.snd.length ≤ prepared.length + 1 := by
            intro P copies prepared u
            dsimp -zeta -zetaHave only [step]
            refine obs_any fun ⟨Q, b⟩ => ?_
            dsimp -zeta -zetaHave only
            extract_lets P2 post
            have hpost : ∀ P copies prepared u,
                Obs (post P copies prepared u) fun r => r.value.snd.snd.length ≤ prepared.length + 1 := by
              intro P copies prepared u
              dsimp -zeta -zetaHave only [post]
              refine obs_any fun Γ => ?_
              cases T with
              | prim p =>
                dsimp -zeta -zetaHave only
                repeat' first
                  | with_reducible exact hf _ _ _ _
                  | with_reducible exact obs_refused
                  | (with_reducible refine obs_any fun _ => ?_)
                  | split
                  | extract_lets
              | ref R =>
                dsimp -zeta -zetaHave only
                extract_lets memory
                have hm (copies) (stable : Bool) : Obs (memory copies stable)
                    fun r => r.value.snd.snd.length ≤ prepared.length + 1 := by
                  dsimp -zeta -zetaHave only [memory]
                  simp only [pure_bind]
                  repeat' first
                    | with_reducible exact hf _ _ _ _
                    | with_reducible exact obs_refused
                    | (with_reducible refine obs_any fun _ => ?_)
                    | split
                    | extract_lets
                clear_value memory
                repeat' first
                  | with_reducible exact hm _ _
                  | (with_reducible refine obs_any fun _ => ?_)
                  | split
            clear_value post
            repeat' first
              | with_reducible exact hpost _ _ _ _
              | (with_reducible refine obs_any fun _ => ?_)
              | split
          clear_value step
          repeat' first
            | with_reducible exact hs _ _ _ _
            | (with_reducible refine obs_any fun _ => ?_)
            | split
        · intro r count
          have bound : r.snd.snd.length ≤ args.length := by
            refine Nat.le_trans count ?_
            simp only [prepared0, List.length_nil, List.length_zip]
            omega
          repeat' first
            | with_reducible exact obs_pure bound
            | (with_reducible refine obs_any fun _ => ?_)
      clear_value loop
      have hc (u : PUnit) : Obs (checked u) fun out => out.2.length ≤ args.length := by
        dsimp -zeta -zetaHave only [checked]
        repeat' first
          | with_reducible exact hl _
          | with_reducible exact obs_refused
          | (with_reducible refine obs_any fun _ => ?_)
          | split
      clear_value checked
      simp only [bind_pure, pure_bind]
      split
      · exact hc _
      · exact ordinary
  clear_value body
  have ht (u : PUnit) : Obs (next u) fun out => out.2.length ≤ args.length := by
    dsimp -zeta -zetaHave only [next]
    repeat' first
      | with_reducible exact hb _
      | with_reducible exact obs_pure (Nat.le_refl _)
      | (with_reducible refine obs_any fun _ => ?_)
      | split
  clear_value next
  repeat' first
    | with_reducible exact ht _
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_any fun _ => ?_)
    | split

end Solidity.ElabAgree.StmtDecreases
