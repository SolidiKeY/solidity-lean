import Solidity.Correctness.Lowering.Total.OperationOverflowRecursiveStorageCopy
import Solidity.Correctness.Lowering.Total.OperationOverflowStorageCopyWrites

/-! Storage copy writes, including the recursive cleanup of an old destination. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

abbrev StoreCopyM (E : Source.Env) (Γ : Source.RCtx) := OptionT (SM E Γ)

private abbrev byteType : Source.STy := .fixedBytes 1 (by decide)

private def copyStoreHalt (reason : Source.Halt) : StoreCopyM E Γ α :=
  OptionT.lift (SM.halt (.source reason))

private def copyWriteLength (F : Source.Fr) (p : Source.SPath) (len : Nat) : StoreCopyM E Γ Unit :=
  OptionT.lift (SM.writeAt F p (embed (Source.intWrap (D := E.layout) .u256 len)))

structure StorageClearAt (E : Source.Env) (Γ : Source.RCtx) where
  cell : Source.STy → Source.SPath → StoreCopyM E Γ Unit
  range : Source.STy → Source.SPath → Nat → Nat → StoreCopyM E Γ Unit
  fields : List Source.STy → Source.SPath → Nat → StoreCopyM E Γ Unit

private def copyClearDynamic (previous : StorageClearAt E Γ) (F : Source.Fr)
    (elem : Source.STy) (p : Source.SPath) : StoreCopyM E Γ Unit := do
  let len ← OptionT.mk (SM.observeStorageLength F p)
  previous.range elem p 0 len
  OptionT.lift (SM.setCell F p none)

def storageClearAt (F : Source.Fr) : Nat → StorageClearAt E Γ
  | 0 =>
    { cell := fun _ _ => copyStoreHalt .timeout
      range := fun _ _ _ _ => copyStoreHalt .timeout
      fields := fun _ _ _ => copyStoreHalt .timeout }
  | fuel + 1 =>
    let previous : StorageClearAt E Γ := storageClearAt F fuel
    { cell := fun τ p => match τ with
        | .bytes _ | .string _ => copyClearDynamic previous F byteType p
        | .array _ elem none => copyClearDynamic previous F elem p
        | .array _ elem (some len) => previous.range elem p 0 len
        | .struct _ d => previous.fields (((E.structFields d .storage).getD []).map Prod.snd) p 0
        | .mapping _ _ => pure ()
        | _ => OptionT.lift (SM.setCell F p none)
      range := fun elem p i count => match count with
        | 0 => pure ()
        | count + 1 => do
          previous.cell elem (p.go (.index i))
          previous.range elem p (i + 1) count
      fields := fun types p i => match types with
        | [] => pure ()
        | τ :: rest => do
          previous.cell τ (p.go (.field i))
          previous.fields rest p (i + 1) }

def storeCopyBytes (F : Source.Fr) : Nat → Source.SPath → Nat → List UInt8 → StoreCopyM E Γ Unit
  | 0, _, _, _ => copyStoreHalt .timeout
  | _ + 1, _, _, [] => pure ()
  | fuel + 1, p, i, b :: bs => do
    let byte : Source.Val E.layout byteType := .fixedBytes [b] rfl
    OptionT.lift (SM.writeAt F (p.go (.index i)) (embed byte))
    storeCopyBytes F fuel p (i + 1) bs

private inductive StoredData (D : Source.Layout) where
  | bytes (payload : List UInt8)
  | array {σ : Source.STy} (len : Nat) (values : Fin len → SData D σ)
  | struct {σs : List Source.STy} (values : SDataList D σs)
  | val {σ : Source.STy} (value : SVal D σ)
  | unsupported

private def storedData : SData D σ → StoredData D
  | .original (.bytes bytes) | .original (.string bytes)
  | .bytes bytes | .string bytes => .bytes bytes
  | .original (.array len _ values) => .array len (fun i => embedData (values i))
  | .original (.struct values) => .struct (embedDataList values)
  | .original (.val value) => .val (embed value)
  | .original (.mapping _) => .unsupported
  | .array len _ values => .array len values
  | .struct values => .struct values
  | .val value => .val value

structure StorageStoreAt (E : Source.Env) (Γ : Source.RCtx) where
  data : Source.STy → Source.SPath → {σ : Source.STy} → SData E.layout σ → StoreCopyM E Γ Unit
  val : Source.STy → Source.SPath → {σ : Source.STy} → SVal E.layout σ → StoreCopyM E Γ Unit
  elements : Source.STy → Source.SPath → Nat → (len : Nat) → {σ : Source.STy} →
    (Fin len → SData E.layout σ) → StoreCopyM E Γ Unit
  fields : List Source.STy → Source.SPath → Nat → {σs : List Source.STy} →
    SDataList E.layout σs → StoreCopyM E Γ Unit

private def storeCopyDynamic (clear : StorageClearAt E Γ) (F : Source.Fr) (p : Source.SPath)
    (elem : Source.STy) (newLength : Nat) (write : StoreCopyM E Γ Unit) : StoreCopyM E Γ Unit := do
  let old ← OptionT.mk (SM.observeStorageLength F p)
  write
  clear.range elem p newLength (old - newLength)
  copyWriteLength F p newLength

private def storeCopyDataNext (previous : StorageStoreAt E Γ) (F : Source.Fr) (fuel : Nat)
    (τ : Source.STy) (p : Source.SPath) (x : SData E.layout σ) : StoreCopyM E Γ Unit :=
  let clear : StorageClearAt E Γ := storageClearAt F fuel
  match τ, storedData x with
  | .bytes _, .bytes bytes | .string _, .bytes bytes =>
    storeCopyDynamic clear F p byteType bytes.length (storeCopyBytes F fuel p 0 bytes)
  | .array _ elem none, .array len values =>
    storeCopyDynamic clear F p elem len (previous.elements elem p 0 len values)
  | .array _ elem (some _), .array len values => previous.elements elem p 0 len values
  | .struct _ d, .struct values =>
    previous.fields (((E.structFields d .storage).getD []).map Prod.snd) p 0 values
  | _, .val value => previous.val τ p value
  | _, _ => copyStoreHalt (.stuck "copy into storage")

private def storeCopyValNext (previous : StorageStoreAt E Γ) (F : Source.Fr) (fuel : Nat)
    (τ : Source.STy) (p : Source.SPath) (v : SVal E.layout σ) : StoreCopyM E Γ Unit := do
  match v with
  | .original (.memRef _ addr) =>
    let s ← OptionT.lift (getThe (StageState E Γ) : SM E Γ _)
    match s.core.spaces.get s.core.spaces.active with
    | none => OptionT.fail
    | some heap =>
      match heap.get addr with
      | none => copyStoreHalt (.stuck "dangling memory reference")
      | some ⟨_, value⟩ => previous.data τ p value
  | .original (.storRef _ fromPath) =>
    if fromPath = p then pure ()
    else
      let value ← OptionT.mk ((storageCopyAt F fuel).data (τ.withLoc .memory) fromPath)
      previous.data τ p value
  | value => OptionT.lift (SM.writeAt F p value)

private def storeCopyElementsNext (previous : StorageStoreAt E Γ) (τ : Source.STy)
    (p : Source.SPath) (i : Nat) :
    (len : Nat) → (Fin len → SData E.layout σ) → StoreCopyM E Γ Unit
  | 0, _ => pure ()
  | len + 1, values => do
    previous.data τ (p.go (.index i)) (values ⟨0, by omega⟩)
    previous.elements τ p (i + 1) len (fun j => values ⟨j.val + 1, by omega⟩)

private def storeCopyFieldsNext (previous : StorageStoreAt E Γ) :
    List Source.STy → Source.SPath → Nat → {σs : List Source.STy} →
    SDataList E.layout σs → StoreCopyM E Γ Unit
  | [], _, _, _, _ => pure ()
  | _ :: _, _, _, _, .nil => pure ()
  | τ :: rest, p, i, _, .cons value values => do
    previous.data τ (p.go (.field i)) value
    previous.fields rest p (i + 1) values

/-- Writes precede suffix deletion, and only a successful cleanup permits the
final length write. Original-value reference copies keep Source's alias check. -/
def storageStoreAt (F : Source.Fr) : Nat → StorageStoreAt E Γ
  | 0 =>
    { data := fun _ _ {_} _ => copyStoreHalt .timeout
      val := fun _ _ {_} _ => copyStoreHalt .timeout
      elements := fun _ _ _ _ {_} _ => copyStoreHalt .timeout
      fields := fun _ _ _ {_} _ => copyStoreHalt .timeout }
  | fuel + 1 =>
    let previous : StorageStoreAt E Γ := storageStoreAt F fuel
    { data := fun τ p {_} x => storeCopyDataNext previous F fuel τ p x
      val := fun τ p {_} v => storeCopyValNext previous F fuel τ p v
      elements := fun τ p i len {_} xs => storeCopyElementsNext previous τ p i len xs
      fields := storeCopyFieldsNext previous }

private def StoreCopyRuns (rel : α → β → Prop) (left : StoreCopyM E Γ α)
    (right : Source.EM E Γ β) : Prop :=
  StorageCopyRuns rel left.run right

private theorem storeCopyBind_source {rel : α → β → Prop} {after : γ → δ → Prop}
    {left : StoreCopyM E Γ α} {right : Source.EM E Γ β}
    {next : α → StoreCopyM E Γ γ} {sourceNext : β → Source.EM E Γ δ}
    (first : StoreCopyRuns rel left right)
    (rest : ∀ x y, rel x y → StoreCopyRuns after (next x) (sourceNext y)) :
    StoreCopyRuns after (left >>= next) (right >>= sourceNext) := by
  let rawLeft : SM E Γ (Option α) := left.run
  have rawFirst : StorageCopyRuns rel rawLeft right := first
  have rawRest : ∀ x y, rel x y → StorageCopyRuns after (next x).run (sourceNext y) := rest
  change StorageCopyRuns after (rawLeft >>= fun value => match value with
    | some x => (next x).run
    | none => pure none) (right >>= sourceNext)
  intro s t related
  obtain ⟨result, reached⟩ := rawFirst s t related
  simp only [sm_bind_run, Source.Hoare.run_bind]
  generalize leftRun : rawLeft.run s = l at result reached ⊢
  generalize rightRun : right.run t = r at result reached ⊢
  rcases l with ⟨l, s'⟩
  rcases r with ⟨r, t'⟩
  cases result with
  | error reason => exact ⟨.error reason, reached⟩
  | ok h => exact rawRest _ _ h _ _ reached

private theorem storeUpdate_source {left : SM E Γ Unit} {right : Source.EM E Γ Unit}
    (law : ∀ s t, StorageCopyStateRep s t →
      (left.run s).1 = (right.run t).1.mapError StageHalt.source ∧
        StorageCopyStateRep (left.run s).2 (right.run t).2) :
    StoreCopyRuns Eq (OptionT.lift left) right := by
  intro s t related
  obtain ⟨result, reached⟩ := law s t related
  simp only [OptionT.run, OptionT.lift, OptionT.mk, sm_bind_run]
  generalize leftEq : left.run s = l at result reached ⊢
  generalize rightEq : right.run t = r at result reached ⊢
  rcases l with ⟨l, s'⟩
  rcases r with ⟨r, t'⟩
  dsimp only at result reached
  subst l
  cases r with
  | error reason => exact ⟨.error reason, reached⟩
  | ok value => exact ⟨.ok rfl, reached⟩

private theorem clearCopyCell_source (F : Source.Fr) (p : Source.SPath) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.lift (SM.setCell F p none)) (Source.setCell F p none) :=
  storeUpdate_source fun _ _ related => storageCopyState_setCell related F p .empty

private theorem copyWriteAt_source (F : Source.Fr) (p : Source.SPath) (v : Source.Val E.layout τ) :
    StoreCopyRuns (Γ := Γ) Eq (OptionT.lift (SM.writeAt F p (embed v))) (Source.writeAt F p v) :=
  storeUpdate_source fun _ _ related => storageCopyState_writeAt related F p (embed v) v (project_embed v)

private theorem storeCopyLength_source (F : Source.Fr) (p : Source.SPath) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.mk (SM.observeStorageLength F p)) (Source.readLen F p) := by
  intro s t related
  obtain ⟨result, stayed⟩ := storageCopyState_readAt related F p (.int .u256)
  simp only [OptionT.run, OptionT.mk, SM.observeStorageLength, Source.readLen, sm_bind_run, Source.Hoare.run_bind]
  generalize stageRead : (SM.readAt F p (.int .u256)).run s = read at result stayed ⊢
  generalize sourceRead : (Source.readAt F p (.int .u256)).run t = readSource at result stayed ⊢
  rcases read with ⟨read, reached⟩
  rcases readSource with ⟨readSource, reachedSource⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stayed
  cases read <;> cases readSource <;> simp only [Except.map, Except.mapError, Except.ok.injEq,
    Except.error.injEq, reduceCtorEq] at result
  · subst result
    exact ⟨.error _, related⟩
  · rename_i value sourceValue
    cases sourceValue with
    | int n bounded =>
      simp only [result]
      exact ⟨.ok rfl, related⟩
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

private theorem clearCopyDynamic_source (F : Source.Fr) (p : Source.SPath) (fuel : Nat)
    (elem : Source.STy) (previous : StorageClearAt E Γ)
    (range : ∀ len, StoreCopyRuns Eq (previous.range elem p 0 len) (Source.deleteRange F fuel elem p 0 len)) :
    StoreCopyRuns Eq (copyClearDynamic previous F elem p) (do
      let len ← Source.readLen F p
      Source.deleteRange F fuel elem p 0 len
      Source.setCell F p none) := by
  unfold copyClearDynamic
  apply storeCopyBind_source (storeCopyLength_source F p)
  intro x y same
  subst y
  apply storeCopyBind_source (range x)
  intro _ _ _
  exact clearCopyCell_source F p

structure StorageClearAtSource (E : Source.Env) (Γ : Source.RCtx) (F : Source.Fr) (fuel : Nat) : Prop where
  cell : ∀ τ p, StoreCopyRuns (E := E) (Γ := Γ) Eq ((storageClearAt F fuel).cell τ p)
    (Source.deleteStor F fuel τ p)
  range : ∀ τ p i count, StoreCopyRuns (E := E) (Γ := Γ) Eq ((storageClearAt F fuel).range τ p i count)
    (Source.deleteRange F fuel τ p i count)
  fields : ∀ types p i, StoreCopyRuns (E := E) (Γ := Γ) Eq ((storageClearAt F fuel).fields types p i)
    (Source.deleteFields F fuel types p i)

theorem storageClearAt_source (F : Source.Fr) : ∀ fuel, StorageClearAtSource E Γ F fuel := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro τ p s t related
      exact ⟨.error .timeout, related⟩
    · intro τ p i count s t related
      cases count <;> exact ⟨.error .timeout, related⟩
    · intro types p i s t related
      cases types <;> exact ⟨.error .timeout, related⟩
  | succ fuel ih =>
    constructor
    · intro τ p
      cases τ
      case bytes =>
        exact clearCopyDynamic_source F p fuel byteType _ (fun len => ih.range byteType p 0 len)
      case string =>
        exact clearCopyDynamic_source F p fuel byteType _ (fun len => ih.range byteType p 0 len)
      case array loc elem size =>
        cases size with
        | none =>
          exact clearCopyDynamic_source F p fuel elem _ (fun len => ih.range elem p 0 len)
        | some len => exact ih.range elem p 0 len
      case struct loc d => exact ih.fields (((E.structFields d .storage).getD []).map Prod.snd) p 0
      case mapping =>
        intro s t related
        exact ⟨.ok rfl, related⟩
      all_goals exact clearCopyCell_source F p
    · intro τ p i count
      cases count with
      | zero =>
        intro s t related
        exact ⟨.ok rfl, related⟩
      | succ count =>
        simp only [storageClearAt, Source.deleteRange]
        apply storeCopyBind_source (ih.cell τ (p.go (.index i)))
        intro _ _ _
        exact ih.range τ p (i + 1) count
    · intro types p i
      cases types with
      | nil =>
        intro s t related
        exact ⟨.ok rfl, related⟩
      | cons τ types =>
        simp only [storageClearAt, Source.deleteFields]
        apply storeCopyBind_source (ih.cell τ (p.go (.field i)))
        intro _ _ _
        exact ih.fields types p (i + 1)

theorem storeCopyBytes_source (F : Source.Fr) :
    ∀ fuel p i bytes, StoreCopyRuns (E := E) (Γ := Γ) Eq (storeCopyBytes F fuel p i bytes)
      (Source.storeBytes F fuel p i bytes) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p i bytes s t related
    cases bytes <;> exact ⟨.error .timeout, related⟩
  | succ fuel ih =>
    intro p i bytes
    cases bytes with
    | nil =>
      intro s t related
      exact ⟨.ok rfl, related⟩
    | cons b bs =>
      simp only [storeCopyBytes, Source.storeBytes]
      apply storeCopyBind_source (copyWriteAt_source F (p.go (.index i))
        (.fixedBytes (n := 1) (h := by decide) [b] rfl))
      intro _ _ _
      exact ih p (i + 1) bs

private theorem storeCopyDynamic_source (F : Source.Fr) (p : Source.SPath) (fuel : Nat)
    (elem : Source.STy) (newLength : Nat)
    (stagedWrite : StoreCopyM E Γ Unit) (sourceWrite : Source.EM E Γ Unit)
    (write : StoreCopyRuns Eq stagedWrite sourceWrite) :
    StoreCopyRuns Eq (storeCopyDynamic (storageClearAt F fuel) F p elem newLength stagedWrite) (do
      let old ← Source.readLen F p
      sourceWrite
      Source.deleteRange F fuel elem p newLength (old - newLength)
      Source.writeLen F p newLength) := by
  unfold storeCopyDynamic
  apply storeCopyBind_source (storeCopyLength_source F p)
  intro n m same
  subst m
  apply storeCopyBind_source write
  intro _ _ _
  apply storeCopyBind_source ((storageClearAt_source F fuel).range elem p newLength (n - newLength))
  intro _ _ _
  exact copyWriteAt_source F p (Source.intWrap (D := E.layout) .u256 newLength)

theorem storeCopyBytesData_source (F : Source.Fr) (p : Source.SPath) (fuel : Nat) (bytes : List UInt8)
    (loc : Source.DataLoc) (τ : Source.STy)
    (destination : ∃ l, τ = .bytes l ∨ τ = .string l) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq
      ((storageStoreAt F (fuel + 1)).data τ p (.bytes (l := loc) bytes))
      (Source.storeData F (fuel + 1) τ p (.bytes (l := loc) bytes)) := by
  obtain ⟨l, rfl | rfl⟩ := destination <;>
    simpa only [storageStoreAt, storeCopyDataNext, storedData, Source.storeData] using
      (storeCopyDynamic_source F p fuel byteType bytes.length _ _ (storeCopyBytes_source F fuel p 0 bytes))

theorem storeCopyStringData_source (F : Source.Fr) (p : Source.SPath) (fuel : Nat) (bytes : List UInt8)
    (loc : Source.DataLoc) (τ : Source.STy)
    (destination : ∃ l, τ = .bytes l ∨ τ = .string l) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq
      ((storageStoreAt F (fuel + 1)).data τ p (.string (l := loc) bytes))
      (Source.storeData F (fuel + 1) τ p (.string (l := loc) bytes)) := by
  obtain ⟨l, rfl | rfl⟩ := destination <;>
    simpa only [storageStoreAt, storeCopyDataNext, storedData, Source.storeData] using
      (storeCopyDynamic_source F p fuel byteType bytes.length _ _ (storeCopyBytes_source F fuel p 0 bytes))

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
