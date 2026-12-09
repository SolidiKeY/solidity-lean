import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

/-! Ordinary related-heap write correspondence after prior updates. The Source-typed
pure update below is a proved normal form, not a reference-evaluator fallback. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

/-- Pure data portion of Source.memSet; connected to actual execution below. -/
def sourceElementData (d : Source.Data D σ) (i : Nat) (w : Source.Val D τ) :
    Source.R (Source.Data D σ) :=
  match d with
  | .array (τ := ρ) len hl ys =>
    if i < len then
      if e : τ = ρ then .ok (.array len hl (fun j => if j.val = i then .val (e ▸ w) else ys j))
      else Source.stuck "element type"
    else Source.panic .index
  | .struct fs => do pure (.struct (← fs.setNth i (.val w)))
  | _ => Source.stuck "not an aggregate"

theorem dataRep_array_setElement {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (ys : Fin len → Source.Data D ρ)
    (hxy : ∀ j, DataRep D (xs j) (ys j)) (i : Nat)
    (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    Unchecked.ResultRel (DataRep D) ((SData.array (l := l) len hl xs).setElement i v)
      (sourceElementData (.array len hl ys) i w) := by
  by_cases hi : i < len
  · by_cases ht : τ = ρ
    · cases ht
      simp only [sourceElementData, if_pos hi, dite_true]
      exact dataRep_array_write len hl xs ys hxy i hi v w hv
    · simp only [SData.setElement, SData.outer, sourceElementData, if_pos hi, dif_neg ht]
      rfl
  · simp only [SData.setElement, SData.outer, sourceElementData, if_neg hi]
    rfl

theorem dataRep_struct_setElement {l d} (xs : SDataList D (D.fields d))
    (ys : Source.DataList D (D.fields d)) (hxy : DataListRep D xs ys) (i : Nat)
    (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    Unchecked.ResultRel (DataRep D) ((SData.struct (l := l) xs).setElement i v)
      (sourceElementData (.struct ys) i w) := by
  simp only [SData.setElement, SData.outer, sourceElementData]
  apply Unchecked.resultRel_bind _ _ _ _ (dataListRep_setNth hxy i v w hv)
  intro xs' ys' h
  exact .struct _ _ h

/-- Ordinary compatibility is local; unprojectable pending values remain in the
reference domain and are not given this ordinary relation by assumption. -/
theorem dataRep_setElement {x : SData D σ} {y : Source.Data D σ}
    (h : DataRep D x y) (i : Nat) (v : SVal D τ) (w : Source.Val D τ)
    (hv : project v = some w) :
    Unchecked.ResultRel (DataRep D) (x.setElement i v) (sourceElementData y i w) := by
  cases h with
  | original =>
    cases y with
    | val w' => cases σ <;> rfl
    | bytes bs => rfl
    | string bs => rfl
    | mapping m => rfl
    | array len hl ys =>
      exact dataRep_array_setElement len hl _ ys (fun j => dataRep_embed (ys j)) i v w hv
    | struct ys => exact dataRep_struct_setElement _ ys (dataListRep_embed ys) i v w hv
  | value v' w' h => cases σ <;> rfl
  | bytes bs => rfl
  | string bs => rfl
  | array len hl xs ys h => exact dataRep_array_setElement len hl xs ys h i v w hv
  | struct xs ys h => exact dataRep_struct_setElement xs ys h i v w hv

/-- The pure normal form is connected to actual Source execution and its reached state. -/
theorem source_memSet_run (s : Source.EMState E Γ) (a i : Nat) (w : Source.Val E.layout τ) :
    (Source.memSet a i w).run s =
      match s.2.heap.get a with
      | none => (.error (.stuck "dangling memory reference"), s)
      | some ⟨σ, d⟩ =>
        match sourceElementData d i w with
        | .error e => (.error e, s)
        | .ok y => (Source.heapPut a ⟨σ, y⟩).run s := by
  simp only [Source.memSet, Source.Hoare.run_bind, source_heapObj_run]
  cases hg : s.2.heap.get a with
  | none => rfl
  | some obj =>
    rcases obj with ⟨σ, d⟩
    cases d with
    | val v => cases σ <;> rfl
    | bytes bs => rfl
    | string bs => rfl
    | mapping m => rfl
    | array len hl xs =>
      rename_i l ρ n
      by_cases hi : i < len
      · by_cases ht : τ = ρ
        · cases ht
          simp only [sourceElementData, if_pos hi, dif_pos hi, dite_true]
        · simp only [sourceElementData, if_pos hi, dif_pos hi, dif_neg ht]
          rfl
      · simp only [sourceElementData, if_neg hi, dif_neg hi]
        rfl
    | struct fs =>
      simp only [sourceElementData]
      rw [Source.Hoare.run_bind]
      cases fs.setNth i (.val w) <;> rfl

/-- General ordinary incoming heaps, including previous successful writes. No
new parent premise or restriction on the full reference input domain is introduced. -/
theorem setElement_related_run (s : Source.EMState E Γ) (heap : HeapView E)
    (hh : HeapRep heap s.2.heap) (a i : Nat)
    (v : SVal E.layout τ) (w : Source.Val E.layout τ) (hv : project v = some w) :
    HeapStepRep s (heap.setElement a i v) ((Source.memSet a i w).run s) := by
  have hg := hh.get a
  rw [source_memSet_run]
  unfold HeapView.setElement
  generalize hs : heap.get a = ox at hg ⊢
  generalize ht : s.2.heap.get a = oy at hg ⊢
  cases hg with
  | none => exact ⟨rfl, hh, rfl⟩
  | some hxy =>
    dsimp only
    have hr := dataRep_setElement hxy i v w hv
    rename_i σ x y
    cases hx : x.setElement i v with
    | error e =>
      cases hy : sourceElementData y i w with
      | error f =>
        have he : e = f := by simpa only [hx, hy, Unchecked.ResultRel] using hr
        subst f
        exact ⟨rfl, hh, rfl⟩
      | ok z => simp only [hx, hy, Unchecked.ResultRel] at hr
    | ok z =>
      cases hy : sourceElementData y i w with
      | error e => simp only [hx, hy, Unchecked.ResultRel] at hr
      | ok z' =>
        have hz : DataRep E.layout z z' := by simpa only [hx, hy, Unchecked.ResultRel] using hr
        exact heapRep_heapPut_run s heap hh a z z' hz

/-- Two actual writes compose through the reached heap, short-circuiting on the
first error. The second write is not run against a reset original heap. -/
theorem setElement_then_related_run (s : Source.EMState E Γ) (heap : HeapView E)
    (hh : HeapRep heap s.2.heap) (a i b j : Nat)
    (v : SVal E.layout τ) (w : Source.Val E.layout τ) (hv : project v = some w)
    (v' : SVal E.layout ρ) (w' : Source.Val E.layout ρ) (hv' : project v' = some w') :
    HeapStepRep s
      (let first := heap.setElement a i v
       match first.1 with
       | .error e => (.error e, first.2)
       | .ok _ => first.2.setElement b j v')
      (((Source.memSet a i w : Source.EM E Γ Unit) >>= fun _ => Source.memSet b j w').run s) := by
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
    have hsecond := setElement_related_run reached next hheap b j v' w' hv'
    refine ⟨hsecond.1, hsecond.2.1, hsecond.2.2.trans ?_⟩
    exact congrArg (fun q : Source.EMState E Γ =>
      (q.1, { q.2 with heap := ((Source.memSet b j w').run reached).2.2.heap })) hframe

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
