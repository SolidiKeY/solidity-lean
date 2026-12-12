import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyStores

/-! Source correspondence for the mutual storage-store operations. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private abbrev storeByteType : Source.STy := .fixedBytes 1 (by decide)

structure StorageStoreAtSource (E : Source.Env) (Γ : Source.RCtx) (F : Source.Fr) (fuel : Nat) : Prop where
  data : ∀ τ p {σ} {x : SData E.layout σ} {y : Source.Data E.layout σ}, DataRep E.layout x y →
    StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F fuel).data τ p x) (Source.storeData F fuel τ p y)
  val : ∀ τ p {σ} {x : SVal E.layout σ} {y : Source.Val E.layout σ}, project x = some y →
    StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F fuel).val τ p x) (Source.storeVal F fuel τ p y)
  elements : ∀ τ p i len {σ} {xs : Fin len → SData E.layout σ} {ys : Fin len → Source.Data E.layout σ},
    (∀ j, DataRep E.layout (xs j) (ys j)) →
      StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F fuel).elements τ p i len xs)
        (Source.storeElems F fuel τ p i len ys)
  fields : ∀ types p i {σs} {xs : SDataList E.layout σs} {ys : Source.DataList E.layout σs},
    DataListRep E.layout xs ys →
      StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F fuel).fields types p i xs)
        (Source.storeFields F fuel types p i ys)

private inductive StoredDataRep (D : Source.Layout) : StoredData D → {σ : Source.STy} → Source.Data D σ → Prop where
  | bytes (l : Source.DataLoc) (bs : List UInt8) :
      StoredDataRep D (.bytes bs) (.bytes (l := l) bs)
  | string (l : Source.DataLoc) (bs : List UInt8) :
      StoredDataRep D (.bytes bs) (.string (l := l) bs)
  | array (l : Source.DataLoc) (len : Nat) (hl : ∀ m, n = some m → m = len)
      (xs : Fin len → SData D σ) (ys : Fin len → Source.Data D σ)
      (related : ∀ j, DataRep D (xs j) (ys j)) :
      StoredDataRep D (.array len xs) (.array (l := l) len hl ys)
  | struct (l : Source.DataLoc) (xs : SDataList D (D.fields d)) (ys : Source.DataList D (D.fields d))
      (related : DataListRep D xs ys) : StoredDataRep D (.struct xs) (.struct (l := l) ys)
  | val {x : SVal D σ} {y : Source.Val D σ} :
      project x = some y → StoredDataRep D (.val x) (.val y)
  | mapping {k v} (entries : Source.KeyOf D k → Source.Data D v) :
      StoredDataRep D .unsupported (.mapping entries)

private theorem storedData_related {x : SData E.layout σ} {y : Source.Data E.layout σ}
    (related : DataRep E.layout x y) : StoredDataRep E.layout (storedData x) y := by
  cases related with
  | original y =>
    cases y with
    | bytes bs => exact .bytes _ bs
    | string bs => exact .string _ bs
    | array len hl ys => exact .array _ len hl _ ys (fun j => .original (ys j))
    | struct ys => exact .struct _ _ ys (dataListRep_embed ys)
    | val y => simpa only [storedData] using (StoredDataRep.val (project_embed y))
    | mapping entries => exact .mapping entries
  | bytes bs => exact .bytes _ bs
  | string bs => exact .string _ bs
  | array len hl xs ys hs => exact .array _ len hl xs ys hs
  | struct xs ys hs => exact .struct _ xs ys hs
  | value x y hs => exact .val hs

private theorem storeData_succ_source (F : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (p : Source.SPath) (laws : StorageStoreAtSource E Γ F fuel)
    {x : SData E.layout σ} {y : Source.Data E.layout σ} (related : DataRep E.layout x y) :
    StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F (fuel + 1)).data τ p x)
      (Source.storeData F (fuel + 1) τ p y) := by
  have shape := storedData_related related
  simp only [storageStoreAt, storeCopyDataNext]
  generalize input : storedData x = shaped at shape ⊢
  cases shape with
  | bytes l bs =>
    cases τ <;> try first
      | exact storeCopyDynamic_source F p fuel storeByteType bs.length _ _ (storeCopyBytes_source F fuel p 0 bs)
      | exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
    case array loc elem size =>
      cases size <;> exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
  | string l bs =>
    cases τ <;> try first
      | exact storeCopyDynamic_source F p fuel storeByteType bs.length _ _ (storeCopyBytes_source F fuel p 0 bs)
      | exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
    case array loc elem size =>
      cases size <;> exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
  | array l len hl xs ys parts =>
    cases τ <;> try exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
    case array loc elem size =>
      cases size with
      | none => exact storeCopyDynamic_source F p fuel elem len _ _ (laws.elements elem p 0 len parts)
      | some m => exact laws.elements elem p 0 len parts
  | struct l xs ys parts =>
    cases τ <;> try exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
    case struct loc d => exact laws.fields (((E.structFields d .storage).getD []).map Prod.snd) p 0 parts
    case array loc elem size =>
      cases size <;> exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
  | val h =>
    cases τ <;> try exact laws.val _ p h
    case array loc elem size => cases size <;> exact laws.val _ p h
  | mapping values =>
    cases τ <;> try exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩
    case array loc elem size =>
      cases size <;> exact fun _ _ related => ⟨.error (.stuck "copy into storage"), related⟩

private theorem storeWrite_source (F : Source.Fr) (p : Source.SPath)
    (x : SVal E.layout σ) (y : Source.Val E.layout σ) (same : project x = some y) :
    StoreCopyRuns (Γ := Γ) Eq (OptionT.lift (SM.writeAt F p x)) (Source.writeAt F p y) :=
  storeUpdate_source fun _ _ r => storageCopyState_writeAt r F p x y same

private theorem sourceMemoryStore_run (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (fuel addr : Nat) {σ : Source.STy} (memory : σ.loc? = some .memory) (s : Source.EMState E Γ) :
    (Source.storeVal F (fuel + 1) τ p (.memRef memory addr)).run s = match s.2.heap.get addr with
      | none => (.error (.stuck "dangling memory reference"), s)
      | some ⟨_, value⟩ => (Source.storeData F fuel τ p value).run s := by
  rw [Source.storeVal, Source.Hoare.run_bind, Source.heapObj, Source.Hoare.run_bind]
  have sourceState : (Source.EM.st : Source.EM E Γ (Source.St E)).run s = (.ok s.2, s) := rfl
  rw [sourceState]
  dsimp only
  cases s.2.heap.get addr with
  | none => rfl
  | some value => cases value; rfl

private theorem storeMemoryVal_succ_source (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (fuel addr : Nat) {σ : Source.STy} (memory : σ.loc? = some .memory) (laws : StorageStoreAtSource E Γ F fuel) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq
      ((storageStoreAt F (fuel + 1)).val τ p (embed (.memRef memory addr)))
      (Source.storeVal F (fuel + 1) τ p (.memRef memory addr)) := by
  intro s t related
  obtain ⟨heap, present, heapRelated⟩ := related.active
  have heapCell := heapRelated.get addr
  have stageRun :
      ((storageStoreAt F (fuel + 1)).val τ p (embed (.memRef memory addr))).run.run s =
        match heap.get addr with
        | none => (.error (.source (.stuck "dangling memory reference")), s)
        | some ⟨_, value⟩ => ((storageStoreAt F fuel).data τ p value).run.run s := by
    let readState : SM E Γ (StageState E Γ) := getThe (StageState E Γ)
    let continueStore (current : StageState E Γ) : StoreCopyM E Γ Unit :=
      match current.core.spaces.get current.core.spaces.active with
      | none => OptionT.fail
      | some h =>
        match h.get addr with
        | none => OptionT.lift (SM.halt (.source (.stuck "dangling memory reference")))
        | some ⟨_, value⟩ => (storageStoreAt F fuel).data τ p value
    change (OptionT.lift readState >>= continueStore).run.run s = _
    change ((readState >>= (fun current => pure (some current))) >>= fun value =>
      match value with
      | none => pure none
      | some current => (continueStore current).run).run s = _
    have readStateRun : readState.run s = (.ok s, s) := rfl
    simp only [sm_bind_run, readStateRun]
    change (continueStore s).run.run s = _
    dsimp only [continueStore]
    rw [present]
    dsimp only
    cases heap.get addr with
    | none => rfl
    | some value => cases value; rfl
  rw [stageRun, sourceMemoryStore_run]
  generalize stagedFetch : heap.get addr = x at heapCell ⊢
  generalize sourceFetch : t.2.heap.get addr = y at heapCell ⊢
  cases heapCell with
  | none => exact ⟨.error (.stuck "dangling memory reference"), related⟩
  | some data => exact laws.data τ p data s t related

private theorem storeStorageVal_succ_source (F : Source.Fr) (p q : Source.SPath) (τ : Source.STy)
    (fuel : Nat) {σ : Source.STy} (storage : σ.loc? = some .storage) (laws : StorageStoreAtSource E Γ F fuel) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq
      ((storageStoreAt F (fuel + 1)).val τ p (embed (.storRef storage q)))
      (Source.storeVal F (fuel + 1) τ p (.storRef storage q)) := by
  by_cases alias : q = p
  · intro s t related
    simp only [storageStoreAt, storeCopyValNext, embed, Source.storeVal, if_pos alias]
    exact ⟨.ok rfl, related⟩
  · simp only [storageStoreAt, storeCopyValNext, embed, Source.storeVal, if_neg alias]
    apply storeCopyBind_source ((storageCopyAt_source (E := E) (Γ := Γ) F fuel).data (τ.withLoc .memory) q)
    intro x y data
    exact laws.data τ p data

private theorem storeVal_succ_source (F : Source.Fr) (fuel : Nat) (τ : Source.STy)
    (p : Source.SPath) (laws : StorageStoreAtSource E Γ F fuel)
    {x : SVal E.layout σ} {y : Source.Val E.layout σ} (related : project x = some y) :
    StoreCopyRuns (Γ := Γ) Eq ((storageStoreAt F (fuel + 1)).val τ p x)
      (Source.storeVal F (fuel + 1) τ p y) := by
  cases x with
  | original value =>
    rw [show SVal.original value = embed value from rfl, project_embed] at related
    obtain rfl := Option.some.inj related
    cases value
    case memRef => apply storeMemoryVal_succ_source <;> assumption
    case storRef => apply storeStorageVal_succ_source <;> assumption
    all_goals exact storeWrite_source F p _ _ (project_embed _)
  | wideInt signed value =>
    cases y with
    | int n bounded => exact storeWrite_source F p _ _ related
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible
  | udvt value =>
    cases y with
    | udvt v => exact storeWrite_source F p _ _ related
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

theorem storageStoreAt_source (F : Source.Fr) : ∀ fuel, StorageStoreAtSource E Γ F fuel := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro τ p σ x y value s t related
      exact ⟨.error .timeout, related⟩
    · intro τ p σ x y value s t related
      exact ⟨.error .timeout, related⟩
    · intro τ p i len σ xs ys parts s t related
      cases len <;> exact ⟨.error .timeout, related⟩
    · intro types p i σs xs ys parts s t related
      cases types <;> cases parts <;> exact ⟨.error .timeout, related⟩
  | succ fuel ih =>
    constructor
    · intro τ p σ x y parts
      exact storeData_succ_source F fuel τ p ih parts
    · intro τ p σ x y value
      exact storeVal_succ_source F fuel τ p ih value
    · intro τ p i len σ xs ys parts
      cases len with
      | zero => exact fun _ _ related => ⟨.ok rfl, related⟩
      | succ len =>
        simp only [storageStoreAt, storeCopyElementsNext, Source.storeElems]
        apply storeCopyBind_source (ih.data τ (p.go (.index i)) (parts ⟨0, by omega⟩))
        intro _ _ _
        exact ih.elements τ p (i + 1) len (fun j => parts ⟨j.val + 1, by omega⟩)
    · intro types p i σs xs ys parts
      cases types with
      | nil =>
        cases parts <;> exact fun _ _ related => ⟨.ok rfl, related⟩
      | cons τ types =>
        cases parts with
        | nil => exact fun _ _ related => ⟨.ok rfl, related⟩
        | cons x y xs ys value rest =>
          simp only [storageStoreAt, storeCopyFieldsNext, Source.storeFields]
          apply storeCopyBind_source (ih.data τ (p.go (.field i)) value)
          intro _ _ _
          exact ih.fields types p (i + 1) rest

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
