import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyDispatch
import Solidity.Correctness.Lowering.Total.OperationOverflowCopyElementEntry
import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyState

/-! The staged storage-copy operations, defined together at each Source fuel level. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The four mutually recursive Source operations at a common fuel bound. -/
structure StorageCopyAt (E : Source.Env) (Γ : Source.RCtx) where
  data : (τ : Source.STy) → Source.SPath → SM E Γ (Option (SData E.layout τ))
  element : (τ : Source.STy) → Source.SPath → SM E Γ (Option (SVal E.layout τ))
  elements : (τ : Source.STy) → Source.SPath → Nat →
    (len : Nat) → SM E Γ (Option (Fin len → SData E.layout τ))
  fields : (types : List Source.STy) → Source.SPath → Nat → SM E Γ (Option (SDataList E.layout types))

private def SM.bindCopy (read : SM E Γ (Option α))
    (next : α → SM E Γ (Option β)) : SM E Γ (Option β) := do
  match ← read with
  | none => pure none
  | some value => next value

private def copyElementsNext (previous : StorageCopyAt E Γ) (τ : Source.STy)
    (p : Source.SPath) (start : Nat) : (len : Nat) → SM E Γ (Option (Fin len → SData E.layout τ))
  | 0 => pure (some Fin.elim0)
  | len + 1 =>
    (previous.element τ (p.go (.index start))).bindCopy fun value =>
      (previous.elements τ p (start + 1) len).bindCopy fun values =>
        pure (some (Source.finCons (.val value) values))

private def copyFieldsNext (previous : StorageCopyAt E Γ) :
    (types : List Source.STy) → Source.SPath → Nat → SM E Γ (Option (SDataList E.layout types))
  | [], _, _ => pure (some .nil)
  | τ :: rest, p, start =>
    (previous.element τ (p.go (.field start))).bindCopy fun value =>
      (previous.fields rest p (start + 1)).bindCopy fun values =>
        pure (some (.cons (.val value) values))

/-- The selected child and the remainder both use predecessor fuel. An unavailable
child stops the walk in its reached state, distinct from an actual halt. -/
def storageCopyAt (F : Source.Fr) : Nat → StorageCopyAt E Γ
  | 0 =>
    { data := fun _ _ => SM.halt (.source .timeout)
      element := fun _ _ => SM.halt (.source .timeout)
      elements := fun _ _ _ _ => SM.halt (.source .timeout)
      fields := fun _ _ _ => SM.halt (.source .timeout) }
  | fuel + 1 =>
    let previous : StorageCopyAt E Γ := storageCopyAt F fuel
    let walk : StorageCopyWalkers E Γ :=
      { elements := fun _ _ τ p i len => previous.elements τ p i len
        fields := fun _ _ types p i => previous.fields types p i }
    { data := fun τ p => SM.loadStorageData walk F (fuel + 1) τ p
      element := fun τ p => SM.loadStorageElement (fun _ => previous.data τ p) F p (fuel + 1)
      elements := copyElementsNext previous
      fields := copyFieldsNext previous }

/-- Related terminating Source runs preserve the storage and active heap
relation on both success and failure. -/
def StorageCopyRuns (rel : α → β → Prop) (left : SM E Γ (Option α)) (right : Source.EM E Γ β) : Prop :=
  ∀ s t, StorageCopyStateRep s t →
    CopyResult E rel (left.run s).1 (right.run t).1 ∧ StorageCopyStateRep (left.run s).2 (right.run t).2

private theorem storageCopyRuns_pure {rel : α → β → Prop} {x : α} {y : β}
    (h : rel x y) : StorageCopyRuns (E := E) (Γ := Γ) rel (pure (some x)) (pure y) :=
  fun _ _ related => ⟨.ok h, related⟩

private theorem storageCopyRuns_bind {rel : α → β → Prop} {after : γ → δ → Prop}
    {left : SM E Γ (Option α)} {right : Source.EM E Γ β}
    {next : α → SM E Γ (Option γ)} {sourceNext : β → Source.EM E Γ δ}
    (first : StorageCopyRuns rel left right)
    (rest : ∀ x y, rel x y → StorageCopyRuns after (next x) (sourceNext y)) :
    StorageCopyRuns after (left.bindCopy next) (right >>= sourceNext) := by
  intro s t related
  obtain ⟨result, reached⟩ := first s t related
  simp only [SM.bindCopy, sm_bind_run, Source.Hoare.run_bind]
  generalize leftEq : left.run s = l at result reached ⊢
  generalize rightEq : right.run t = r at result reached ⊢
  rcases l with ⟨l, s'⟩
  rcases r with ⟨r, t'⟩
  cases result with
  | error reason => exact ⟨.error reason, reached⟩
  | ok h => exact rest _ _ h _ _ reached

theorem storageCopyElements_succ_source (F : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (p : Source.SPath) (i len : Nat)
    (element : StorageCopyRuns (fun x y => project x = some y)
      ((storageCopyAt (E := E) (Γ := Γ) F fuel).element τ (p.go (.index i)))
      (Source.loadElem F fuel τ (p.go (.index i))))
    (tail : StorageCopyRuns (Γ := Γ) (fun xs ys => ∀ j, DataRep E.layout (xs j) (ys j))
      ((storageCopyAt F fuel).elements τ p (i + 1) len) (Source.loadElems F fuel τ p (i + 1) len)) :
    StorageCopyRuns (Γ := Γ) (fun xs ys => ∀ j, DataRep E.layout (xs j) (ys j))
      ((storageCopyAt F (fuel + 1)).elements τ p i (len + 1))
      (Source.loadElems F (fuel + 1) τ p i (len + 1)) := by
  simp only [storageCopyAt, copyElementsNext, Source.loadElems]
  apply storageCopyRuns_bind element
  intro x y value
  apply storageCopyRuns_bind tail
  intro xs ys contents
  apply storageCopyRuns_pure
  intro j
  unfold Source.finCons
  split
  · exact .value _ _ value
  · exact contents _

theorem storageCopyFields_succ_source (F : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (types : List Source.STy) (p : Source.SPath) (i : Nat)
    (element : StorageCopyRuns (fun x y => project x = some y)
      ((storageCopyAt (E := E) (Γ := Γ) F fuel).element τ (p.go (.field i)))
      (Source.loadElem F fuel τ (p.go (.field i))))
    (tail : StorageCopyRuns (Γ := Γ) (DataListRep E.layout)
      ((storageCopyAt F fuel).fields types p (i + 1)) (Source.loadFields F fuel types p (i + 1))) :
    StorageCopyRuns (Γ := Γ) (DataListRep E.layout)
      ((storageCopyAt F (fuel + 1)).fields (τ :: types) p i)
      (Source.loadFields F (fuel + 1) (τ :: types) p i) := by
  simp only [storageCopyAt, copyFieldsNext, Source.loadFields]
  apply storageCopyRuns_bind element
  intro x y value
  apply storageCopyRuns_bind tail
  intro xs ys contents
  exact storageCopyRuns_pure (.cons (.val x) (.val y) xs ys (.value x y value) contents)

theorem storageCopyElement_succ_source (F : Source.Fr) (fuel : Nat) (τ : Source.STy) (p : Source.SPath)
    (data : StorageCopyRuns (Γ := Γ) (DataRep E.layout)
      ((storageCopyAt F fuel).data τ p) (Source.loadMem F fuel τ p)) :
    StorageCopyRuns (E := E) (Γ := Γ) (fun x y => project x = some y)
      ((storageCopyAt F (fuel + 1)).element τ p) (Source.loadElem F (fuel + 1) τ p) := by
  intro s t related
  by_cases reference : τ.byRef = true
  · simp only [storageCopyAt, Source.loadElem, reference, if_true, Source.Hoare.run_bind]
    rw [loadStorageElement_reference_run _ F p fuel reference s]
    obtain ⟨result, reached⟩ := data s t related
    generalize stagedChild : ((storageCopyAt F fuel).data τ p).run s = child at result reached ⊢
    generalize sourceChild : (Source.loadMem F fuel τ p).run t = childSource at result reached ⊢
    rcases child with ⟨child, s'⟩
    rcases childSource with ⟨childSource, t'⟩
    cases result with
    | error reason => exact ⟨.error reason, reached⟩
    | ok dataRelated =>
      obtain ⟨allocated, same, after⟩ := storageCopyState_allocRef reached _ _ dataRelated
      dsimp only at same after ⊢
      rw [same]
      cases ((Source.allocRef _).run t').1 with
      | error reason => exact ⟨.error reason, after⟩
      | ok v => exact ⟨.ok (project_embed v), after⟩
  · simp only [storageCopyAt, SM.loadStorageElement, Source.loadElem, if_neg reference, sm_bind_run]
    obtain ⟨result, stayed⟩ := storageCopyState_readAt related F p τ
    generalize stageRead : (SM.readAt F p τ).run s = read at result stayed ⊢
    generalize sourceRead : (Source.readAt F p τ).run t = readSource at result stayed ⊢
    rcases read with ⟨read, reached⟩
    rcases readSource with ⟨readSource, reachedSource⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj stayed
    cases read <;> cases readSource <;> simp only [Except.map, Except.mapError, Except.ok.injEq,
      Except.error.injEq, reduceCtorEq] at result
    · subst result
      exact ⟨.error _, related⟩
    · exact ⟨.ok result, related⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
