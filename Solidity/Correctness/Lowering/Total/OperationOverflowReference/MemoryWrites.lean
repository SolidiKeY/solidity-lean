import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryElements

/-! Heap-local writes of an already evaluated scalar; no recursive copy or active-space policy. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- Source.memSet ordering, with the original aggregate index retained in the result. -/
def SData.setElement (x : SData D σ) (i : Nat) (v : SVal D τ) : Source.R (SData D σ) :=
  match x.outer with
  | .array (τ := ρ) len hl xs =>
    if i < len then
      if e : τ = ρ then .ok (.array len hl (fun j => if j.val = i then .val (e ▸ v) else xs j))
      else Source.stuck "element type"
    else Source.panic .index
  | .struct fs => do pure (.struct (← fs.setNth i (.val v)))
  | _ => Source.stuck "not an aggregate"

def HeapView.setElement (s : HeapView E) (a i : Nat) (v : SVal E.layout τ) :
    Source.R Unit × HeapView E :=
  match s.get a with
  | none => (.error (.stuck "dangling memory reference"), s)
  | some ⟨σ, x⟩ =>
    match x.setElement i v with
    | .error e => (.error e, s)
    | .ok y => s.put a ⟨σ, y⟩

theorem setElement_missing (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (h : s.get a = none) :
    s.setElement a i v = (.error (.stuck "dangling memory reference"), s) := by
  simp only [HeapView.setElement, h]

theorem setElement_failure (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (x : SData E.layout σ) (h : s.get a = some ⟨σ, x⟩)
    (he : x.setElement i v = .error e) : s.setElement a i v = (.error e, s) := by
  simp only [HeapView.setElement, h, he]

/-- The selected object's index makes a later heap type failure impossible. -/
theorem setElement_success (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (x y : SData E.layout σ) (h : s.get a = some ⟨σ, x⟩)
    (hy : x.setElement i v = .ok y) :
    s.setElement a i v = (.ok (), { s with objects := (a, ⟨σ, y⟩) :: s.objects }) := by
  simp only [HeapView.setElement, h, hy]
  apply put_success
  simp only [HeapView.ty, h, Option.map_some]

theorem setElement_next (s : HeapView E) (a i : Nat) (v : SVal E.layout τ) :
    (s.setElement a i v).2.next = s.next := by
  unfold HeapView.setElement
  split
  · rfl
  · split
    · rfl
    · exact put_next _ _ _

theorem setElement_other (s : HeapView E) (a i b : Nat) (v : SVal E.layout τ)
    (hb : b ≠ a) : (s.setElement a i v).2.get b = s.get b := by
  unfold HeapView.setElement
  split
  · rfl
  · split
    · rfl
    · exact put_other _ _ _ _ hb

theorem setElement_reachable (s : HeapView E) (hs : HeapReachable s)
    (a i : Nat) (v : SVal E.layout τ) : HeapReachable (s.setElement a i v).2 := by
  unfold HeapView.setElement
  split
  · exact hs
  · split
    · exact hs
    · exact .put hs _ _

theorem setElement_array_bounds {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (v : SVal D τ) (h : ¬ i < len) :
    (SData.array (l := l) len hl xs).setElement i v = Source.panic .index := by
  simp only [SData.setElement, SData.outer, if_neg h]

theorem setElement_array_type {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (v : SVal D τ) (h : i < len) (ht : τ ≠ ρ) :
    (SData.array (l := l) len hl xs).setElement i v = .error (.stuck "element type") := by
  simp only [SData.setElement, SData.outer, if_pos h, dif_neg ht, Source.stuck]

/-- Pending replacement values remain verbatim; every other child is retained. -/
theorem setElement_array_value {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (v : SVal D ρ) (h : i < len) :
    (SData.array (l := l) len hl xs).setElement i v =
      .ok (.array len hl (fun j => if j.val = i then .val v else xs j)) := by
  simp only [SData.setElement, SData.outer, if_pos h, dite_true]

/-- Reading the replaced array element does not project the stored value. -/
theorem setElement_array_readback {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (v : SVal D ρ) (h : i < len) :
    ((SData.array (l := l) len hl xs).setElement i v >>= fun y => y.element i ρ) = .ok v := by
  rw [setElement_array_value _ _ _ _ _ h]
  change (SData.array (l := l) len hl (fun j => if j.val = i then .val v else xs j)).element i ρ = _
  rw [element_array_value _ _ _ _ h]
  simp only [ite_true, SData.asVal]

/-- Field update failure depends on the index/types, not the replacement representation. -/
theorem setNth_original_error (fs : Source.DataList D σs) (i : Nat)
    (v : SVal D τ) (w : Source.Data D τ) (e : Source.Halt) :
    (embedDataList fs).setNth i (.val v) = .error e ↔ fs.setNth i w = .error e := by
  induction i generalizing σs with
  | zero =>
    cases fs with
    | nil => simp only [embedDataList, SDataList.setNth, Source.DataList.setNth,
        Source.stuck, Except.error.injEq]
    | cons x xs =>
      simp only [embedDataList, SDataList.setNth, Source.DataList.setNth]
      split <;> simp only [Source.stuck, pure, Except.pure, reduceCtorEq, Except.error.injEq]
  | succ i ih =>
    cases fs with
    | nil => simp only [embedDataList, SDataList.setNth, Source.DataList.setNth,
        Source.stuck, Except.error.injEq]
    | cons x xs =>
      simp only [embedDataList, SDataList.setNth, Source.DataList.setNth]
      have hi := ih xs
      cases hs : (embedDataList xs).setNth i (.val v) <;>
        cases ht : xs.setNth i w <;>
        simpa only [hs, ht, bind, pure, Except.bind, Except.pure, Except.error.injEq, reduceCtorEq] using hi

/-- Failed preparation on an original selected object is the actual Source failure,
with the complete Source state unchanged. This is a helper law, not a parent premise. -/
theorem setElement_original_failure {E : Source.Env} {Γ : Source.RCtx}
    (s : Source.EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ)
    (d : Source.Data E.layout σ) (e : Source.Halt)
    (hg : s.2.heap.get a = some ⟨σ, d⟩)
    (he : (embedData d).setElement i (embed v) = .error e) :
    (Source.memSet a i v : Source.EM E Γ Unit).run s = (.error e, s) := by
  have hh : (Source.heapObj a : Source.EM E Γ _).run s = (.ok ⟨σ, d⟩, s) := by
    simp only [Source.heapObj, Source.Hoare.run_bind]
    change (match s.2.heap.get a with
      | some x => (pure x : Source.EM E Γ _)
      | none => Source.EM.halt (.stuck "dangling memory reference")).run s = _
    rw [hg]
    rfl
  simp only [Source.memSet, Source.Hoare.run_bind, hh]
  cases d with
  | val w =>
    cases w <;> simp only [embedData, SData.setElement, SData.outer,
      Source.stuck, Except.error.injEq] at he <;> subst e <;> rfl
  | bytes bs =>
    simp only [embedData, SData.setElement, SData.outer, Source.stuck, Except.error.injEq] at he
    subst e; rfl
  | string bs =>
    simp only [embedData, SData.setElement, SData.outer, Source.stuck, Except.error.injEq] at he
    subst e; rfl
  | mapping m =>
    simp only [embedData, SData.setElement, SData.outer, Source.stuck, Except.error.injEq] at he
    subst e; rfl
  | array len hl xs =>
    simp only [embedData, SData.setElement, SData.outer] at he
    dsimp only
    split <;> rename_i hb
    · simp only [if_pos hb] at he
      split <;> rename_i ht
      · simp only [dif_pos ht, reduceCtorEq] at he
      · simp only [dif_neg ht, Source.stuck, Except.error.injEq] at he
        subst e; rfl
    · simp only [if_neg hb, Source.panic, Except.error.injEq] at he
      subst e; rfl
  | struct fs =>
    simp only [embedData, SData.setElement, SData.outer] at he
    have hf : (embedDataList fs).setNth i (.val (embed v)) = .error e := by
      cases h : (embedDataList fs).setNth i (.val (embed v)) <;>
        simp only [h, bind, pure, Except.bind, Except.pure, Except.error.injEq, reduceCtorEq] at he ⊢
      exact he
    have ho := (setNth_original_error fs i (embed v) (.val v) e).mp hf
    dsimp only
    rw [Source.Hoare.run_bind]
    simp only [ho]
    rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
