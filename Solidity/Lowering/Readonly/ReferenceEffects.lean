import Solidity.Lowering.Readonly.CollectionEffects
import Solidity.Source.ConvRVLaws

/-! Journal-only effects of existing Source reference/conversion helpers.
No ABI value correctness, new accepted type or native provenance is asserted. -/
namespace Solidity.Lowering.Readonly.SourceHistory

theorem bytesOfRV_effect : ∀ {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} {τ : Solidity.Source.STy} (mode : Bool) (F : Solidity.Source.Fr) (n : Nat) (v : Solidity.Source.RVal E.layout τ),
 Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.bytesOfRV (Γ := Γ) F n v) := by
  intro E Γ τ mode F n v
  unfold Solidity.Source.bytesOfRV
  split
  · exact Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _
  · exact Solidity.Lowering.Readonly.SourceHistory.heapBytes_effect mode _
  · apply Solidity.Lowering.Readonly.SourceHistory.Effect.bind
    · exact (Solidity.Lowering.Readonly.SourceHistory.load_histories mode F n).1 _ _
    · intro data
      cases data <;> first
      | exact Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _
      | exact Solidity.Lowering.Readonly.SourceHistory.Effect.halt mode _
  · exact Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _
  · exact Solidity.Lowering.Readonly.SourceHistory.Effect.halt mode _

theorem cdElems_effect {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} {σ : Solidity.Source.STy} (mode : Bool)
    {go : Nat → Solidity.Source.EM E Γ (Solidity.Source.Val E.layout σ)} (hgo : ∀ off, Solidity.Lowering.Readonly.SourceHistory.Effect mode (go off))
    (stride : Nat) : ∀ (off m : Nat), Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.cdElems go stride off m)
  | _, 0 => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _
  | off, m + 1 => Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (hgo off) fun _ =>
      Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (cdElems_effect mode hgo stride (off + stride) m) fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _

theorem cdStaticToMem_effect {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} (mode : Bool) (F : Solidity.Source.Fr)
    (σ : Solidity.Source.STy) (off : Nat) :
    Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.cdStaticToMem (E := E) (Γ := Γ) F σ off) := by
  unfold Solidity.Source.cdStaticToMem
  split
  · split
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (cdElems_effect mode (fun o => cdStaticToMem_effect mode F _ o) _ _ _) fun _ =>
        Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.halt mode _
  · exact Solidity.Lowering.Readonly.SourceHistory.Effect.lift mode _

theorem cdToMem_effect : ∀ {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} (mode : Bool) (F : Solidity.Source.Fr) (τ : Solidity.Source.STy) (off len : Nat),
 Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.cdToMem (E := E) (Γ := Γ) F τ off len) := by
  intro E Γ mode F τ off len
  unfold Solidity.Source.cdToMem
  split
  · exact Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _
  · split
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _) (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _)
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _) (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _)
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (cdElems_effect mode (cdStaticToMem_effect mode F _) _ _ _) (fun _ =>
        Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _) (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _))
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.Effect.mapM mode _ (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.lift mode _) _) (fun _ =>
        Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _) (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _))
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (cdElems_effect mode (cdStaticToMem_effect mode F _) _ _ _) (fun _ =>
        Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ (Solidity.Lowering.Readonly.SourceHistory.allocRef_effect mode _) (fun _ => Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _))
    · exact Solidity.Lowering.Readonly.SourceHistory.Effect.halt mode _

theorem convRV_effect : ∀ {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} {σ : Solidity.Source.STy} (mode : Bool) (F : Solidity.Source.Fr) (n : Nat) (τ : Solidity.Source.STy) (v : Solidity.Source.RVal E.layout σ),
 Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.convRV (Γ := Γ) F n τ v) := by
  intro E Γ σ mode F n τ v
  have lifted (r : Solidity.Source.R (Solidity.Source.Val E.layout τ)) :
      Effect mode (do return Solidity.Source.RVal.val (← Solidity.Source.EM.lift r) :
        Solidity.Source.EM E Γ (Solidity.Source.RVal E.layout τ)) :=
    Effect.bind _ _ _ (Effect.lift mode _) fun _ => Effect.pure mode _
  exact Solidity.Source.ConvRVLaws.cases (Effect mode) F n v (fun _ => Effect.pure mode _)
    (fun _ _ _ => lifted _) (fun _ _ _ _ _ => lifted _) (fun _ _ _ => lifted _)
    (fun _ _ => Effect.bind _ _ _ (allocRef_effect mode _) fun _ => Effect.pure mode _)
    (fun _ _ => Effect.bind _ _ _ ((load_histories mode F n).1 _ _) fun _ =>
      Effect.bind _ _ _ (allocRef_effect mode _) fun _ => Effect.pure mode _)
    (fun _ _ => Effect.bind _ _ _ (storRef_effect mode _ _) fun _ => Effect.pure mode _)
    (fun _ _ _ => cdToMem_effect mode F _ _ _) (fun _ _ => Effect.halt mode _)

theorem convExplicitRV_effect : ∀ {E : Solidity.Source.Env} {Γ : Solidity.Source.RCtx} {σ : Solidity.Source.STy} (mode : Bool) (F : Solidity.Source.Fr) (n : Nat) (τ : Solidity.Source.STy) (v : Solidity.Source.RVal E.layout σ), Solidity.Lowering.Readonly.SourceHistory.Effect mode (Solidity.Source.convExplicitRV (Γ := Γ) F n τ v) := by
  intro E Γ σ mode F n τ v
  unfold Solidity.Source.convExplicitRV
  repeat' first
   | (with_reducible exact Solidity.Lowering.Readonly.SourceHistory.Effect.pure mode _)
   | (with_reducible exact Solidity.Lowering.Readonly.SourceHistory.Effect.lift mode _)
   | (with_reducible exact Solidity.Lowering.Readonly.SourceHistory.heapBytes_effect mode _)
   | (with_reducible exact Solidity.Lowering.Readonly.SourceHistory.bytesOfRV_effect mode F n _)
   | (with_reducible exact Solidity.Lowering.Readonly.SourceHistory.convRV_effect mode F n _ _)
   | refine Solidity.Lowering.Readonly.SourceHistory.Effect.bind _ _ _ ?_ (fun value => ?_)
   | split
   | dsimp only

end Solidity.Lowering.Readonly.SourceHistory
