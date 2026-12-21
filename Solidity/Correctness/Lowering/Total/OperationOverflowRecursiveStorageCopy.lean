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

private def SM.markCopy (read : SM E Γ α) : SM E Γ (Option α) := do
  let value ← read
  pure (some value)

private theorem SM.markCopy_bindCopy (read : SM E Γ α) (next : α → SM E Γ (Option β)) :
    (SM.markCopy read).bindCopy next = read >>= next := by
  simp only [SM.markCopy, SM.bindCopy, bind_assoc, pure_bind]

private theorem SM.markCopy_bind (read : SM E Γ α) (next : α → SM E Γ β) :
    SM.markCopy (read >>= next) = (SM.markCopy read).bindCopy (fun v => SM.markCopy (next v)) := by
  rw [SM.markCopy_bindCopy]
  simp only [SM.markCopy, bind_assoc]

private theorem storageCopyReadAt_source (F : Source.Fr) (p : Source.SPath) (τ : Source.STy) :
    StorageCopyRuns (E := E) (Γ := Γ) (fun x y => project x = some y)
      (SM.markCopy (SM.readAt F p τ)) (Source.readAt F p τ) := by
  intro s t related
  have ⟨result, stayed⟩ := storageCopyState_readAt related F p τ
  simp only [SM.markCopy, sm_bind_run]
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

/-- The storage length read agrees with Source's `readLen`. -/
theorem storageCopyLength_source (F : Source.Fr) (p : Source.SPath) :
    StorageCopyRuns (E := E) (Γ := Γ) Eq (SM.observeStorageLength F p) (Source.readLen F p) := by
  rw [SM.observeStorageLength, Source.readLen, ← SM.markCopy_bindCopy]
  apply storageCopyRuns_bind (storageCopyReadAt_source F p (.int .u256))
  intro value sourceValue same
  cases sourceValue with
  | int n bounded =>
    intro s t related
    simp only [same]
    exact ⟨.ok rfl, related⟩
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

private theorem sourceRun_ext {a b : Source.EM E Γ α}
    (same : ∀ s, a.run s = b.run s) : a = b := by
  exact funext same

private theorem storageCopyBytes_source (F : Source.Fr) (p : Source.SPath) :
    ∀ fuel i count, StorageCopyRuns (E := E) (Γ := Γ) Eq
      (SM.markCopy (SM.loadStorageBytes F fuel p i count)) (Source.loadBytes F fuel p i count) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i count s t related
    cases count <;> exact ⟨.error .timeout, related⟩
  | succ fuel ih =>
    intro i count
    cases count with
    | zero =>
      intro s t related
      exact ⟨.ok rfl, related⟩
    | succ count =>
      let path := p.go (.index i)
      let readByte : Source.EM E Γ (Source.Val E.layout (.fixedBytes 1 (by decide))) :=
        Source.readAt F path _
      let tail : Source.Val E.layout (.fixedBytes 1 (by decide)) → Source.EM E Γ (List UInt8) :=
        fun value => match value with
        | .fixedBytes bytes _ => do
          let rest ← Source.loadBytes F fuel p (i + 1) count
          pure (bytes.headD 0 :: rest)
      have sourceStep : Source.loadBytes F (fuel + 1) p i (count + 1) = readByte >>= tail := by
        apply sourceRun_ext
        intro s
        conv => lhs; delta Source.loadBytes
        dsimp only [readByte, path, tail, Nat.brecOn]
        rw [Source.Hoare.run_bind, Source.Hoare.run_bind]
        cases (Source.readAt F (p.go (.index i)) (.fixedBytes 1 (by decide)) :
            Source.EM E Γ _).run s with
        | mk result reached =>
          cases result with
          | error _ => rfl
          | ok value =>
            cases value with
            | fixedBytes bytes valid => conv => rhs; delta Source.loadBytes
            | memRef impossible _ => cases impossible
            | storRef impossible _ => cases impossible
            | cdRef impossible _ _ => cases impossible
      rw [sourceStep]
      simp only [SM.loadStorageBytes, SM.markCopy_bind, readByte, path]
      apply storageCopyRuns_bind (storageCopyReadAt_source F (p.go (.index i)) (.fixedBytes 1 (by decide)))
      intro x y same
      cases x with
      | original v =>
        have same : v = y := Option.some.inj (by simpa only [project_embed] using same)
        subst y
        cases v with
        | fixedBytes bytes valid =>
          rw [SM.markCopy_bind]
          apply storageCopyRuns_bind (ih (i + 1) count)
          intro xs ys equal
          subst ys
          exact storageCopyRuns_pure rfl
        | memRef impossible _ => cases impossible
        | storRef impossible _ => cases impossible
        | cdRef impossible _ _ => cases impossible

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
  · simpa only [storageCopyAt, SM.loadStorageElement, Source.loadElem, if_neg reference, SM.markCopy] using
      (storageCopyReadAt_source F p τ s t related)

private theorem storageCopyByteData_source (pack : List UInt8 → Source.Data E.layout τ)
    (F : Source.Fr) (p : Source.SPath) (fuel : Nat) :
    StorageCopyRuns (Γ := Γ) (DataRep E.layout) (SM.loadStorageByteData pack F p (fuel + 1))
      (do
        let len ← Source.readLen F p
        let bytes ← Source.loadBytes F fuel p 0 len
        pure (pack bytes)) := by
  let copy : Nat → SM E Γ (Option (SData E.layout τ)) := fun len => do
    let bytes ← SM.loadStorageBytes F fuel p 0 len
    pure (some (embedData (pack bytes)))
  have exactRun (s : StageState E Γ) : (SM.loadStorageByteData pack F p (fuel + 1)).run s =
      ((SM.observeStorageLength F p).bindCopy copy).run s := by
    simp only [SM.loadStorageByteData, SM.bindCopy, sm_bind_run, copy]
    rcases (SM.observeStorageLength F p).run s with ⟨result, reached⟩
    cases result with
    | error _ => rfl
    | ok len => cases len <;> rfl
  have agrees : StorageCopyRuns (DataRep E.layout) ((SM.observeStorageLength F p).bindCopy copy)
      (do
        let len ← Source.readLen F p
        let bytes ← Source.loadBytes F fuel p 0 len
        pure (pack bytes)) := by
    apply storageCopyRuns_bind (storageCopyLength_source F p)
    intro len sourceLen same
    subst sourceLen
    dsimp only [copy]
    rw [← SM.markCopy_bindCopy]
    apply storageCopyRuns_bind (storageCopyBytes_source F p fuel 0 len)
    intro bytes sourceBytes same
    subst sourceBytes
    exact storageCopyRuns_pure (.original _)
  intro s t related
  rw [exactRun]
  exact agrees s t related

private theorem storageCopyData_succ_source (F : Source.Fr) (p : Source.SPath)
    (fuel : Nat) (τ : Source.STy)
    (arrays : ∀ σ i len, StorageCopyRuns (Γ := Γ) (fun xs ys => ∀ j, DataRep E.layout (xs j) (ys j))
      ((storageCopyAt F fuel).elements σ p i len) (Source.loadElems F fuel σ p i len))
    (fields : ∀ types i, StorageCopyRuns (Γ := Γ) (DataListRep E.layout)
      ((storageCopyAt F fuel).fields types p i) (Source.loadFields F fuel types p i)) :
    StorageCopyRuns (Γ := Γ) (DataRep E.layout)
      ((storageCopyAt F (fuel + 1)).data τ p) (Source.loadMem F (fuel + 1) τ p) := by
  cases τ
  case bytes loc => exact storageCopyByteData_source Source.Data.bytes F p fuel
  case string loc => exact storageCopyByteData_source Source.Data.string F p fuel
  case array loc σ size =>
    cases size with
    | none =>
      intro s t related
      have read := storageCopyLength_source F p s t related
      have ⟨result, reached⟩ := loadStorageDynamicArray_source loc F p fuel
        (fun _ i len => (storageCopyAt F fuel).elements σ p i len) s t read.1
        (fun len _ => (arrays σ 0 len _ _ read.2).1)
      refine ⟨result, ?_⟩
      let frame : StageState E Γ × Source.EMState E Γ → Prop :=
        fun states => StorageCopyStateRep states.1 states.2
      change frame (((SM.loadStorageDynamicArray loc F p
        (fun _ i len => (storageCopyAt F fuel).elements σ p i len) (fuel + 1)).run s).2,
        ((Source.loadMem F (fuel + 1) (.array loc σ none) p).run t).2)
      rw [reached]
      cases ((Source.readLen F p : Source.EM E Γ Nat).run t).1 with
      | error _ => exact read.2
      | ok len => exact (arrays σ 0 len _ _ read.2).2
    | some len =>
      intro s t related
      have child := arrays σ 0 len s t related
      have ⟨result, left, right⟩ := loadStorageFixedArray_source loc F p len fuel
        (fun _ i => (storageCopyAt F fuel).elements σ p i len) s t child.1
      refine ⟨result, ?_⟩
      simp only [storageCopyAt, SM.loadStorageData]
      rw [left, right]
      exact child.2
  case struct loc d =>
    intro s t related
    have child := fields (E.layout.fields d) 0 s t related
    have ⟨result, left, right⟩ := loadStorageStruct_source loc F p d fuel
      (fun _ i => (storageCopyAt F fuel).fields (E.layout.fields d) p i) s t child.1
    refine ⟨result, ?_⟩
    simp only [storageCopyAt, SM.loadStorageData]
    rw [left, right]
    exact child.2
  case mapping =>
    intro s t related
    exact ⟨.error (.stuck "a mapping is not copied"), related⟩
  all_goals
    simp only [storageCopyAt, SM.loadStorageData, Source.loadMem]
    change StorageCopyRuns (DataRep E.layout)
      (SM.readAt F p _ >>= fun value => pure (some (.val value))) _
    rw [← SM.markCopy_bindCopy]
    apply storageCopyRuns_bind (storageCopyReadAt_source F p _)
    intro x y matched
    exact storageCopyRuns_pure (.value x y matched)

/-- The four staged operations agree with the corresponding Source recursion at
the same fuel, with the storage and active heap related at each reached state. -/
structure StorageCopyAtSource (E : Source.Env) (Γ : Source.RCtx) (F : Source.Fr) (fuel : Nat) : Prop where
  data : ∀ τ p, StorageCopyRuns (Γ := Γ) (DataRep E.layout)
    ((storageCopyAt F fuel).data τ p) (Source.loadMem F fuel τ p)
  element : ∀ τ p, StorageCopyRuns (E := E) (Γ := Γ) (fun x y => project x = some y)
    ((storageCopyAt F fuel).element τ p) (Source.loadElem F fuel τ p)
  elements : ∀ τ p i len, StorageCopyRuns (Γ := Γ) (fun xs ys => ∀ j, DataRep E.layout (xs j) (ys j))
    ((storageCopyAt F fuel).elements τ p i len) (Source.loadElems F fuel τ p i len)
  fields : ∀ types p i, StorageCopyRuns (Γ := Γ) (DataListRep E.layout)
    ((storageCopyAt F fuel).fields types p i) (Source.loadFields F fuel types p i)

theorem storageCopyAt_source (F : Source.Fr) : ∀ fuel, StorageCopyAtSource E Γ F fuel := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro τ p s t related
      exact ⟨.error .timeout, related⟩
    · intro τ p s t related
      exact ⟨.error .timeout, related⟩
    · intro τ p i len s t related
      cases len <;> exact ⟨.error .timeout, related⟩
    · intro types p i s t related
      cases types <;> exact ⟨.error .timeout, related⟩
  | succ fuel ih =>
    constructor
    · intro τ p
      exact storageCopyData_succ_source F p fuel τ
        (fun σ i len => ih.elements σ p i len) (fun types i => ih.fields types p i)
    · intro τ p
      exact storageCopyElement_succ_source F fuel τ p (ih.data τ p)
    · intro τ p i len
      cases len with
      | zero =>
        intro s t related
        exact ⟨.ok (fun j => Fin.elim0 j), related⟩
      | succ len =>
        exact storageCopyElements_succ_source F fuel τ p i len
          (ih.element τ (p.go (.index i))) (ih.elements τ p (i + 1) len)
    · intro types p i
      cases types with
      | nil =>
        intro s t related
        exact ⟨.ok .nil, related⟩
      | cons τ types =>
        exact storageCopyFields_succ_source F fuel τ types p i
          (ih.element τ (p.go (.field i))) (ih.fields types p (i + 1))

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
