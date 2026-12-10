import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

/-! Read correspondence for ordinary related heaps, including heaps reached by writes. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

theorem dataListRep_nth {xs : SDataList D σs} {ys : Source.DataList D σs}
    (h : DataListRep D xs ys) (i : Nat) (τ : Source.STy) :
    Unchecked.ResultRel (DataRep D) (xs.nth i τ) (ys.nth i τ) := by
  induction i generalizing σs with
  | zero =>
    cases h with
    | nil => rfl
    | cons x y xs ys hx hs =>
      simp only [SDataList.nth, Source.DataList.nth]
      split <;> rename_i ht
      · cases ht; exact hx
      · rfl
  | succ i ih =>
    cases h with
    | nil => rfl
    | cons x y xs ys hx hs => exact ih hs

/-- Compare scalar projections only under the local ordinary data relation. -/
theorem dataRep_element {x : SData D σ} {y : Source.Data D σ}
    (h : DataRep D x y) (i : Nat) (τ : Source.STy) :
    (x.element i τ).map project = ((embedData y).element i τ).map project := by
  cases h with
  | original => rfl
  | value v w hv => cases σ <;> rfl
  | bytes bs => rfl
  | string bs => rfl
  | array len hl xs ys hxy =>
    rename_i l ρ n
    simp only [SData.element, SData.outer, embedData]
    by_cases hi : i < len
    · simp only [dif_pos hi]
      by_cases ht : ρ = τ
      · cases ht
        simp only [dite_true]
        exact (dataRep_asVal (hxy ⟨i, hi⟩)).trans (dataRep_asVal (dataRep_embed _)).symm
      · simp only [dif_neg ht]
    · simp only [dif_neg hi]
  | struct xs ys hxy =>
    have hr := dataListRep_nth hxy i τ
    simp only [SData.element, SData.outer, embedData, nth_embedDataList]
    cases hx : xs.nth i τ with
    | error e =>
      cases hy : ys.nth i τ with
      | error f =>
        have he : e = f := by simpa only [hx, hy, Unchecked.ResultRel] using hr
        subst f; rfl
      | ok y => simp only [hx, hy, Unchecked.ResultRel] at hr
    | ok x =>
      cases hy : ys.nth i τ with
      | error e => simp only [hx, hy, Unchecked.ResultRel] at hr
      | ok y =>
        have h : DataRep D x y := by simpa only [hx, hy, Unchecked.ResultRel] using hr
        exact (dataRep_asVal h).trans (dataRep_asVal (dataRep_embed y)).symm

theorem heapRep_element {heap : HeapView E} {original : Source.Heap E.layout}
    (hh : HeapRep heap original) (a i : Nat) (τ : Source.STy) :
    (heap.element a i τ).map project =
      ((HeapView.ofHeap original).element a i τ).map project := by
  have hg := hh.get a
  have ho : (HeapView.ofHeap original).get a =
      (original.get a).map (fun ⟨σ, d⟩ => ⟨σ, embedData d⟩) := rfl
  simp only [HeapView.element, ho]
  generalize hs : heap.get a = ox at hg ⊢
  generalize ht : original.get a = oy at hg ⊢
  cases hg with
  | none => rfl
  | some h => exact dataRep_element h i τ

/-- Actual Source reads return the complete unchanged state. Exact errors and
projected successful values agree on ordinary related heaps; this is not a
projectability premise for the parent reference domain. -/
theorem element_related_run (s : Source.EMState E Γ) (heap : HeapView E)
    (hh : HeapRep heap s.2.heap) (a i : Nat) (τ : Source.STy) :
    let r := (Source.memElem a i τ : Source.EM E Γ _).run s
    ((heap.element a i τ).map project, s) = (r.1.map some, r.2) := by
  have ho := element_original_run s a i τ
  have hp : (((Source.memElem a i τ : Source.EM E Γ _).run s).1.map embed).map project =
      ((Source.memElem a i τ : Source.EM E Γ _).run s).1.map some := by
    cases ((Source.memElem a i τ : Source.EM E Γ _).run s).1 with
    | error e => rfl
    | ok v => exact congrArg Except.ok (project_embed v)
  exact Prod.ext ((heapRep_element hh a i τ).trans
    ((congrArg (fun r => r.map project) (congrArg Prod.fst ho)).symm.trans hp))
    (congrArg Prod.snd ho).symm

/-- Actual write-then-read composition, including aliasing and either operation's
failure, with the read performed on the reached heap. -/
theorem setElement_then_element_run (s : Source.EMState E Γ) (heap : HeapView E)
    (hh : HeapRep heap s.2.heap) (a i b j : Nat)
    (v : SVal E.layout τ) (w : Source.Val E.layout τ) (hv : project v = some w)
    (ρ : Source.STy) :
    let first := heap.setElement a i v
    let out : Source.R (SVal E.layout ρ) := match first.1 with
      | .error e => .error e
      | .ok _ => first.2.element b j ρ
    let reached := ((Source.memSet a i w : Source.EM E Γ Unit) >>=
      fun _ => Source.memElem b j ρ).run s
    out.map project = reached.1.map some ∧ HeapRep first.2 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) := by
  have hfirst := setElement_related_run s heap hh a i v w hv
  rw [Source.Hoare.run_bind]
  generalize hs : (Source.memSet a i w).run s = sr at hfirst ⊢
  generalize ht : heap.setElement a i v = hr at hfirst ⊢
  rcases sr with ⟨r, reached⟩
  rcases hr with ⟨out, next⟩
  rcases hfirst with ⟨he, hheap, hframe⟩
  dsimp only at he hheap hframe ⊢
  rw [← he]
  cases out with
  | error e => exact ⟨rfl, hheap, hframe⟩
  | ok u =>
    have hread := element_related_run reached next hheap b j ρ
    have hs := congrArg Prod.snd hread
    refine ⟨congrArg Prod.fst hread, ?_, ?_⟩
    · rw [← hs]; exact hheap
    · rw [← hs]; exact hframe

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
