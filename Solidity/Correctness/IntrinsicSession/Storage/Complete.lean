import Solidity.Correctness.IntrinsicSession.Storage.Program

/-! Completing finite observations of actual typed call and constructor frames. -/
namespace Solidity.Semantics.IntrinsicSession.StorageFuel

open Solidity.ContractWorld
open IntrinsicStorage (Audit)

variable {K : Type} [DecidableEq K] {contracts : K → Contract}

/-- A terminating callee frame has an eventually exact finite observation. -/
theorem callFrame_converges (w : World contracts) {k : K} {α : Type}
    (r : Handle k) (entry : Entry (contracts k) α) (ctx : Context) :
    Converges (fun n => (IntrinsicStorage.Frame.callFrame n w r entry ctx).result)
      (w.callFrame r entry ctx) := by
  unfold IntrinsicStorage.Frame.callFrame World.callFrame
  split
  · exact .refl _
  · simp only [Audit.result_bind, Audit.result_lift, Audit.result_pure]
    exact .bind (.refl _) fun _ => .bind (.refl _) fun σ =>
      .bind (observe_converges entry.body σ) fun _ => .refl _

/-- The observer leaves the opaque result decoder unchanged. -/
theorem call_converges (w : World contracts) {k : K} {α : Type}
    (r : Handle k) (entry : Entry (contracts k) α) (ctx : Context) :
    Converges (fun n => (IntrinsicStorage.Frame.call n w r entry ctx).result)
      (w.call r entry ctx) := by
  simp only [IntrinsicStorage.Frame.call, World.call, Audit.result_bind,
    Audit.result_lift, Audit.result_pure]
  exact Converges.bind (callFrame_converges w r entry ctx) (fun _ => .refl _)

/-- A constructor observation completes before transaction rollback is applied. -/
theorem create_converges (w : World contracts) (k : K) (self : Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context) :
    Converges (fun n => (IntrinsicStorage.Frame.create n w k self ctor ctx).result)
      (w.create k self ctor ctx) := by
  unfold IntrinsicStorage.Frame.create World.create
  split
  · exact .refl _
  · change Converges _ (ite _ _ _)
    split
    · exact .refl _
    · simp only [Audit.result_bind, Audit.result_lift, Audit.result_pure]
      exact .bind (.refl _) fun σ => .bind (observe_converges ctor σ) fun _ => .refl _

/-- Eventual equality provides a completing fuel, without choosing the observer's
canonical fuel in advance. -/
theorem Converges.completes {α : Type} {f : Nat → TRes α} {r : TRes α}
    (h : Converges f r) (done : r ≠ .error .diverge) :
    ∃ n, f n ≠ .error .diverge := by
  obtain ⟨n, hn⟩ := h done
  exact ⟨n, by rw [hn n (Nat.le_refl n)]; exact done⟩

end Solidity.Semantics.IntrinsicSession.StorageFuel
