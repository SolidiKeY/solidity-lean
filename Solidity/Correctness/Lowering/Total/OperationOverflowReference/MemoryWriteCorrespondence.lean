import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

/-! Actual original aggregate write correspondence, without equating heap representations. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

/-- Compare exact outcomes, all effective heap objects, and every nonheap state field. -/
def HeapStepRep (s : Source.EMState E Γ) (r : Source.R Unit × HeapView E)
    (t : Source.R Unit × Source.EMState E Γ) : Prop :=
  r.1 = t.1 ∧ HeapRep r.2 t.2.2.heap ∧
    t.2 = (s.1, { s.2 with heap := t.2.2.heap })

theorem heapStepRep_halt (s : Source.EMState E Γ) (e : Source.Halt) :
    HeapStepRep s (.error e, HeapView.ofHeap s.2.heap) (.error e, s) :=
  ⟨rfl, heapRep_original _, rfl⟩

theorem source_heapObj_run (s : Source.EMState E Γ) (a : Nat) :
    (Source.heapObj a : Source.EM E Γ _).run s =
      (match s.2.heap.get a with
       | some x => .ok x
       | none => .error (.stuck "dangling memory reference"), s) := by
  simp only [Source.heapObj, Source.Hoare.run_bind]
  change (match s.2.heap.get a with
    | some x => (pure x : Source.EM E Γ _)
    | none => Source.EM.halt (.stuck "dangling memory reference")).run s = _
  cases s.2.heap.get a <;> rfl

/-- Universal original-input law for the actual Source aggregate write. It covers
success and every failure without a successful-producer or projectability premise. -/
theorem setElement_original_run (s : Source.EMState E Γ) (a i : Nat)
    (v : Source.Val E.layout τ) :
    HeapStepRep s ((HeapView.ofHeap s.2.heap).setElement a i (embed v))
      ((Source.memSet a i v : Source.EM E Γ Unit).run s) := by
  have ho : (HeapView.ofHeap s.2.heap).get a =
      (s.2.heap.get a).map (fun ⟨σ, d⟩ => ⟨σ, embedData d⟩) := rfl
  simp only [HeapView.setElement, ho, Source.memSet, Source.Hoare.run_bind,
    source_heapObj_run]
  cases hg : s.2.heap.get a with
  | none => exact heapStepRep_halt s _
  | some obj =>
    rcases obj with ⟨σ, d⟩
    dsimp only
    cases d with
    | val w =>
      cases σ <;> exact heapStepRep_halt s _
    | bytes bs => exact heapStepRep_halt s _
    | string bs => exact heapStepRep_halt s _
    | mapping m => exact heapStepRep_halt s _
    | array len hl xs =>
      rename_i l ρ n
      simp only [Option.map_some, embedData, SData.setElement, SData.outer]
      by_cases hb : i < len
      · simp only [if_pos hb, dif_pos hb]
        by_cases ht : τ = ρ
        · cases ht
          simp only
          exact heapRep_heapPut_run s _ (heapRep_original _) a _ _
            (.array _ _ _ _ (fun j => by
              by_cases hj : j.val = i
              · simp only [if_pos hj]
                exact .value _ _ (project_embed v)
              · simp only [if_neg hj]
                exact dataRep_embed _))
        · simp only [dif_neg ht]
          exact heapStepRep_halt s _
      · simp only [if_neg hb, dif_neg hb]
        exact heapStepRep_halt s _
    | struct fs =>
      have hr := dataListRep_setNth (dataListRep_embed fs) i (embed v) v (project_embed v)
      simp only [Option.map_some, embedData, SData.setElement, SData.outer]
      cases hs : (embedDataList fs).setNth i (.val (embed v)) with
      | error e =>
        cases ht : fs.setNth i (.val v) with
        | error f =>
          have he : e = f := by simpa only [hs, ht, Unchecked.ResultRel] using hr
          subst f
          rw [Source.Hoare.run_bind]
          exact heapStepRep_halt s _
        | ok ys => simp only [hs, ht, Unchecked.ResultRel] at hr
      | ok xs =>
        cases ht : fs.setNth i (.val v) with
        | error e => simp only [hs, ht, Unchecked.ResultRel] at hr
        | ok ys =>
          have hxy : DataListRep E.layout xs ys := by
            simpa only [hs, ht, Unchecked.ResultRel] using hr
          rw [Source.Hoare.run_bind]
          exact heapRep_heapPut_run s _ (heapRep_original _) a _ _ (.struct _ _ hxy)

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
