import Solidity.Correctness.Elab.KnotStable.HoistSliceConditional
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Bounds

/-! Which recursive entries a hoist reaches, for an arbitrary knot.

`DecodeReached` quantifies over every trace of a computation. All traces of
one computation from one state visit the same sites (`DecodeTrace.reached_mem`),
so exhibiting one covered trace bounds every reached site. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 HoistSlice ElabControlProof
variable {C : Contract}

open Classical in
/-- `k`, refusing with `err` at the sites in `S`. -/
private noncomputable def refuse (k : DecodeKnot C) (S : DecodeSite → Prop) (err : String) :
    DecodeKnot C := fun i sc st memo =>
  if S ⟨i, sc, st, memo⟩ then .error err else k i sc st memo

/-- Refusing at some traced site makes the computation refuse; refusing only
elsewhere leaves its run unchanged. -/
private theorem refuse_run {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc st memo sites} (trace : DecodeTrace C k F sc st memo sites)
    (S : DecodeSite → Prop) (err : String) :
    ((∀ s ∈ sites, ¬S s) → F (refuse k S err) sc st memo = F k sc st memo) ∧
      ((∃ s ∈ sites, S s) → F (refuse k S err) sc st memo = .error err) := by
  induction trace with
  | constant => exact ⟨fun _ => rfl, fun ⟨_, h, _⟩ => nomatch h⟩
  | call i sc st memo =>
    simp only [List.mem_singleton, forall_eq, exists_eq_left, refuse]
    exact ⟨fun h => if_neg h, fun h => if_pos h⟩
  | @bindError β γ F G sc st memo es e prior failed ih =>
    change (_ → (do let ((v, s), m) ← F _ sc st memo; G _ v sc s m) =
      (do let ((v, s), m) ← F k sc st memo; G k v sc s m)) ∧
      (_ → (do let ((v, s), m) ← F _ sc st memo; G _ v sc s m) = _)
    exact ⟨fun h => by rw [ih.1 h, failed]; rfl, fun h => by rw [ih.2 h]; rfl⟩
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihp ihs =>
    change (_ → (do let ((v, s), m) ← F _ sc st memo; G _ v sc s m) =
      (do let ((v, s), m) ← F k sc st memo; G k v sc s m)) ∧
      (_ → (do let ((v, s), m) ← F _ sc st memo; G _ v sc s m) = _)
    simp only [List.mem_append]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ihp.1 fun s hs => h s (.inl hs), returned]
      exact ihs.1 fun s hs => h s (.inr hs)
    · by_cases first : ∃ s ∈ es, S s
      · rw [ihp.2 first]; rfl
      · rw [ihp.1 fun s hs hS => first ⟨s, hs, hS⟩, returned]
        obtain ⟨s, hs | hs, hS⟩ := h
        · exact (first ⟨s, hs, hS⟩).elim
        · exact ihs.2 ⟨s, hs, hS⟩
  | reader f inner ih => exact ih

/-- **All traces visit the same sites**: a site reached by any trace is on
every trace of the same computation from the same state. -/
theorem reached_mem {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc st memo sites} (trace : DecodeTrace C k F sc st memo sites) {site : DecodeSite}
    (reached : DecodeReached k F sc st memo site) : site ∈ sites := by
  obtain ⟨others, other, member⟩ := reached
  refine Classical.byContradiction fun absent => ?_
  have same (err : String) : F k sc st memo = .error err :=
    ((refuse_run trace (· = site) err).1 fun s hs e => absent (e ▸ hs)).symm.trans
      ((refuse_run other (· = site) err).2 ⟨site, member, rfl⟩)
  have := (same "a").symm.trans (same "b")
  exact absurd (Except.error.inj this) (by decide)

/-- One covered trace bounds every reached site. -/
theorem covered_reached {k : DecodeKnot C} {β : Type} {F : DecodeKnot C → ElabM β}
    {sc st memo P} (h : Covered C k F sc st memo P) (site : DecodeSite)
    (reached : DecodeReached k F sc st memo site) : P site :=
  let ⟨_, trace, all⟩ := h
  all site (reached_mem trace reached)

end Solidity.ElabAgree.HoistCallTailDecreases
