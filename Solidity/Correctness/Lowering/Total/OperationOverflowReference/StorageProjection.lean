import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageUpdates

/-! Project effective typed storage cells, retaining explicit clearing. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env}

/-- The outer option reports projection failure. Inner absence is a cleared cell. -/
def projectCell : Option (SVal D τ) → Option (Option (Source.Val D τ))
  | none => some none
  | some value => (project value).map some

theorem projectCell_embed (value : Option (Source.Val D τ)) :
    projectCell (value.map embed) = some value := by
  cases value <;> simp only [projectCell, Option.map_none, Option.map_some, project_embed]

private abbrev OrdinaryStorage (E : Source.Env) := Source.Storage E.layout E.cellTy

private theorem storage_ext {a b : OrdinaryStorage E}
    (equal : ∀ p, a.cell p = b.cell p) : a = b := by
  cases a
  cases b
  exact congrArg Source.Storage.mk (funext equal)

/-- Read the effective staged cell at each listed path. Older shadowed patches
are still in the raw state. They do not determine the current cell. -/
private def projectPaths (staged : StoreView E) :
    List Source.SPath → OrdinaryStorage E → Option (OrdinaryStorage E)
  | [], current => some current
  | p :: paths, current => do
    let cell ← projectCell (staged.cell p)
    projectPaths staged paths (current.set p cell)

private theorem projectPaths_exact (staged : StoreView E) (paths : List Source.SPath)
    (initial ordinary : OrdinaryStorage E) : projectPaths staged paths initial = some ordinary ↔
    (∀ p ∈ paths, projectCell (staged.cell p) = some (ordinary.cell p)) ∧
      (∀ p ∉ paths, ordinary.cell p = initial.cell p) := by
  induction paths generalizing initial with
  | nil =>
    constructor
    · intro result
      have equal : initial = ordinary := Option.some.inj result
      subst ordinary
      simp
    · rintro ⟨_, outside⟩
      apply congrArg some
      apply storage_ext
      intro p
      exact (outside p (by simp)).symm
  | cons p paths ih =>
    constructor
    · intro result
      cases hCell : projectCell (staged.cell p) with
      | none => simp [projectPaths, hCell] at result
      | some current =>
        have next : projectPaths staged paths (initial.set p current) = some ordinary := by
          simpa only [projectPaths, hCell, Option.bind_some, bind, Option.bind] using result
        obtain ⟨inside, outside⟩ := (ih (initial.set p current)).mp next
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with same | tail
          · subst q
            by_cases repeated : p ∈ paths
            · exact inside p repeated
            · rw [outside p repeated]
              simpa [Source.Storage.set] using hCell
          · exact inside q tail
        · intro q hq
          have other : q ≠ p := fun equal => hq (List.mem_cons.mpr (.inl equal))
          simpa only [Source.Storage.set, dif_neg other] using
            outside q (fun tail => hq (List.mem_cons.mpr (.inr tail)))
    · rintro ⟨inside, outside⟩
      have head := inside p (List.mem_cons.mpr (.inl rfl))
      simp only [projectPaths, head, bind, Option.bind]
      apply (ih (initial.set p (ordinary.cell p))).mpr
      refine ⟨fun q hq => inside q (List.mem_cons.mpr (.inr hq)), ?_⟩
      intro q hq
      by_cases other : q = p
      · subst q
        simp [Source.Storage.set]
      · simpa only [Source.Storage.set, dif_neg other] using
          outside q (fun present => (List.mem_cons.mp present).elim other hq)

private theorem patchAbsent (p : Source.SPath) (patches : List (CellPatch E))
    (missing : p ∉ patches.map Sigma.fst) : lookupPatch p patches = none := by
  induction patches with
  | nil => rfl
  | cons patch rest ih =>
    obtain ⟨q, value⟩ := patch
    have other : q ≠ p := by
      intro equal
      subst q
      exact missing (by simp)
    rw [lookupPatch_other p q other]
    exact ih (fun inTail => missing (by simp [inTail]))

def projectStorage (staged : StoreView E) : Option (Source.Storage E.layout E.cellTy) :=
  projectPaths staged (staged.patches.map Sigma.fst) staged.base

def StorageRep (staged : StoreView E) (ordinary : Source.Storage E.layout E.cellTy) : Prop :=
  ∀ p, projectCell (staged.cell p) = some (ordinary.cell p)

theorem projectStorage_embed (ordinary : Source.Storage E.layout E.cellTy) :
    projectStorage (StoreView.ofStorage ordinary) = some ordinary := rfl

theorem projectStorage_exact (staged : StoreView E) (ordinary : Source.Storage E.layout E.cellTy) :
    projectStorage staged = some ordinary ↔ StorageRep staged ordinary := by
  rw [projectStorage, projectPaths_exact]
  have fallback (p : Source.SPath) (missing : p ∉ staged.patches.map Sigma.fst) :
      projectCell (staged.cell p) = some (staged.base.cell p) := by
    change projectCell (match lookupPatch p staged.patches with
      | some cell => cell
      | none => (staged.base.cell p).map embed) = some (staged.base.cell p)
    rw [patchAbsent p staged.patches missing]
    exact projectCell_embed _
  constructor
  · rintro ⟨inside, outside⟩ p
    by_cases present : p ∈ staged.patches.map Sigma.fst
    · exact inside p present
    · rw [outside p present]
      exact fallback p present
  · intro representable
    refine ⟨fun p _ => representable p, ?_⟩
    intro p missing
    exact Option.some.inj ((representable p).symm.trans (fallback p missing))

theorem projectStorage_missing (staged : StoreView E) (p : Source.SPath)
    (missing : projectCell (staged.cell p) = none) : projectStorage staged = none := by
  cases hp : projectStorage staged with
  | none => rfl
  | some ordinary =>
    have cell := (projectStorage_exact staged ordinary).mp hp p
    rw [missing] at cell
    cases cell

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
