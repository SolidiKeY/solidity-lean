import Solidity.Correctness.IntrinsicSession.Storage
import Solidity.Semantics.IntrinsicStorage.Preimages.Frames
import Solidity.Semantics.IntrinsicStorage.Preimages.Ops

/-! Storage and frame accounting checks, including finite nested control. -/
namespace Solidity.Examples.IntrinsicStorage.Accounting

open Solidity.Roadmap Solidity.Semantics.IntrinsicSession
open Solidity.Goals.IntrinsicSession (Code Good TypedWorld)
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)
open StorageFuel

/-- A branch followed by a loop needs only state-dependent fuel thresholds. -/
example {C : Contract} {Γ Δ : Ctx} (c : Val C Γ .bool) (ext : Ext Γ Δ)
    {f : Nat → TStep C Γ Δ} {g : TStep C Γ Δ} (h : StepConverges f g) :
    StepConverges
      (fun n => TRun.seq (TRun.ite c ext (f n) ext (f n)) (TRun.loopF n c ext (f n)))
      (TRun.seq (TRun.ite c ext g ext g) (TRun.loop c ext g)) :=
  StepConverges.seq (StepConverges.ite c ext ext h h) (StepConverges.loop c ext h)

/-- Resuming a concrete world accounts for every stored slot preimage. -/
example (F : Fixed) (t : TypedWorld) (e : SessionEnv) (r : Bound) (b : Bytes)
    (stored : b ∈ Solidity.Semantics.IntrinsicStorage.stored t.world) :
    b ∈ (spec F).hashed ((view F).resume t) e r := by
  have mem : b ∈ (view F).stored t := (view_stored F t).symm ▸ stored
  exact (storage_session_laws F).slotHashed_sub _ _ _ _
    ((storage_session_laws F).stored_hashed t e r b mem)

/-- Constructor inputs remain accounted for even if the deployment reverts. -/
example (F : Fixed) (code : Code) (e : SessionEnv) (r : Bound)
    (k : Fin code.contracts.length) (body : Prog (code.catalog k) [] [])
    (main : k.val = code.main) (resolved : code.ctor k e.deployArgs = some body)
    (b : Bytes) (mem : b ∈ (⟨(initial code.roles e).resetTransient,
      .create k (liftAddress (F.createAddress e.deployer e.deployNonce)) body,
      deployContext wire e⟩ : Frame (catalog code.contracts)).inputs.hashed) :
    b ∈ (spec F).hashed (Start.initial code) e r :=
  frame_hashed (create_frame_mem code e r k body main resolved) mem

/-- The inputs of a completed transaction's canonical frame are session inputs. -/
example {F : Fixed} {x : Start} {e : SessionEnv} {r : Bound}
    {h : List Event} {n : Nat} {w : ContractWorld.World x.code.catalog}
    (boundary : (view F).Boundary x e h n ⟨x.code, w⟩)
    {q : Request} {k : Fin x.code.contracts.length} {st : Storage (x.code.catalog k)}
    {entry : ContractWorld.Entry (x.code.catalog k) Bytes}
    (next : e.requests h n = some (.request q))
    (funded : Solidity.Goals.IntrinsicSession.Funded F e h q)
    (installed : w.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolved : x.code.entry k q.input = some entry) (good : Good (spec F) r)
    {out : Outcome} (pre : h ++ [Event.tx q.sender q.target q.value q.timestamp q.input out]
      <+: ((spec F).lang.sem x e r).events)
    (b : Bytes) (mem : b ∈ (⟨(w.atTime (liftWord q.timestamp)).resetTransient,
      .call ⟨liftAddress q.target⟩ entry, requestContext q []⟩ :
        Frame (catalog x.code.contracts)).inputs.slots) :
    b ∈ (spec F).slotHashed x e r :=
  frame_slotHashed (call_frame_mem boundary next funded installed resolved good pre) mem

/-- An insufficient loop prefix cannot stand in for a completed reverting run. -/
private def loopThenRevert {C : Contract} {Γ : Ctx} : Prog C Γ Γ :=
  .cons (.loop .auto (.simple (.bool false)) .nil) (.cons .revert .nil)

example {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    (Solidity.Semantics.IntrinsicStorage.Observe.program 0 loopThenRevert σ).result =
      .error .diverge ∧
    (Solidity.Semantics.IntrinsicStorage.Observe.program 1 loopThenRevert σ).result =
      .error .revert := by
  constructor <;> rfl

/-- The registered goal closes with its full, unchanged statement. -/
example : Solidity.Goals.intrinsicStorageAccounting := storage_accounting_correct

/--
info: proved Solidity.Goals.intrinsicStorageAccounting ← Solidity.Semantics.IntrinsicSession.storage_accounting_correct plan is0-intrinsic-session
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.intrinsicStorageAccounting

end Solidity.Examples.IntrinsicStorage.Accounting


/-! Structural coverage regressions. These proofs use actual dependent values
and arbitrary installed accounts; they never evaluate the preimage universe. -/
namespace Solidity.Examples.IntrinsicStorage.Preimages.Frames

open Solidity.Semantics Solidity.Semantics.IntrinsicStorage Solidity.Storage

/-- A `T[][]` with one live and one shadow empty array retains both data origins,
even though neither inner array contains an element. -/
example (E : Ty) (o : Nat) :
    let inner : SVal (.ref (.array E)) := .array .nil .nil (by decide)
    let outer := SVal.array (.cons inner .nil) (.cons inner .nil) (by decide)
    encoded (.data ((Storage.Loc.data (.root o) 0).word (2 ^ 256) keccakH)) ∈
      valueInputs outer (.root o) ∧
    encoded (.data ((Storage.Loc.data (.root o) (size (.ref (.array E)))).word (2 ^ 256) keccakH)) ∈
      valueInputs outer (.root o) := by
  dsimp only
  constructor
  · apply valueInputs_covers _ (.root o) True.intro
    apply ValueInput.child (Child.live _ _ _ (i := 0) (v := .array .nil .nil (by decide))
        (by simp only [SVec.toList_cons, List.getElem?_cons_zero]) (.root o))
    exact ⟨_, _, _, .refl _ _, .data _ _ _ _⟩
  · apply valueInputs_covers _ (.root o) True.intro
    apply ValueInput.child (Child.shadow _ _ _ (i := 0) (v := .array .nil .nil (by decide))
        (by simp only [SList.toList_cons, List.getElem?_cons_zero]) (.root o))
    exact ⟨_, _, _, .refl _ _, .data _ _ _ _⟩

/-- For `mapping(K => T[][])`, an overwritten entry containing an inner array
contributes an origin beyond the empty current array's own data origin. -/
example {K : PrimTy} {E : Ty} (k : K.Denote)
    (fallback : SVal (.ref (.array (.ref (.array E))))) {n : Nat}
    (vs : SVec E n) (sh : SList E) (hn : n < 2 ^ 256) (o : Nat) :
    let inner := SVal.array vs sh hn
    let old := SVal.array (.cons inner .nil) .nil (by decide)
    let current : SVal (.ref (.array (.ref (.array E)))) := .array .nil .nil (by decide)
    let entries := SMap.cons k current (.cons k old .nil)
    encoded (.data ((Storage.Loc.data (.hash (keyWord k) (.root o) 0) 0).word
      (2 ^ 256) keccakH)) ∈ valueInputs (.map entries fallback) (.root o) := by
  dsimp only
  apply valueInputs_covers _ (.root o) True.intro
  apply ValueInput.child (Child.entry _ _ (k := k)
    (v := .array (.cons (.array vs sh hn) .nil) .nil (by decide)) ?_ _)
  · apply ValueInput.child (Child.live _ _ _ (i := 0) (v := .array vs sh hn)
        (by simp only [SVec.toList_cons, List.getElem?_cons_zero]) _)
    exact ⟨_, _, _, .refl _ _, .data vs sh hn _⟩
  · rw [SMap.toList_cons, SMap.toList_cons, SMap.toList_nil]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)

/-- Every absent key in `mapping(K => T[])` contributes the arbitrary default
array's origin; there is no finite list of keys supplied to the coverage law. -/
example {K : PrimTy} {E : Ty} (k : K.Denote) {n : Nat}
    (vs : SVec E n) (sh : SList E) (hn : n < 2 ^ 256) (o : Nat) :
    encoded (.data ((Storage.Loc.hash (keyWord k) (.root o) 0).word (2 ^ 256) keccakH)) ∈
      valueInputs (.map (SMap.nil (K := K)) (.array vs sh hn)) (.root o) := by
  apply valueInputs_covers _ (.root o) True.intro
  apply ValueInput.child (Child.fallback _ _ k (by simp only [SMap.toList_nil, lookupBy]) (.root o))
  exact ⟨_, _, _, .refl _ _, .data vs sh hn _⟩

/-- An installed account's array field contributes its origin even at length
zero. The world, address, catalog, other accounts and funding stay arbitrary. -/
example {K : Type} {contracts : K → Contract} (w : ContractWorld.World contracts)
    (a : ContractWorld.Address) (k : K) (st : Solidity.Storage (contracts k))
    (ha : w.accounts a = some ⟨k, st⟩) {f : Name} {E : Ty}
    (hf : lookupBy f (contracts k).vars = some (.ref (.array E)))
    (sh : SList E) (hv : st.get hf = SVal.array .nil sh (by decide)) :
    encoded (.data ((Storage.Loc.root (offsetIn (contracts k).vars f)).word (2 ^ 256) keccakH)) ∈
      stored w := by
  apply (mem_stored w _).mpr
  refine ⟨_, ⟨a, k, st, ha, _, st.get hf, offsetIn _ f, fieldCell_get st hf, ?_⟩, rfl⟩
  rw [hv]
  exact ⟨_, _, _, .refl _ _, .data _ _ _ _⟩

end Solidity.Examples.IntrinsicStorage.Preimages.Frames


namespace Solidity.Examples.IntrinsicStorage.Preimages.Ops
open Solidity.Semantics Solidity.Semantics.IntrinsicStorage Solidity.Storage

-- A failed actual storage read skips its continuation without losing the audit.
example {C : Contract} {T : Ty} (st : Solidity.Storage C) (r : SRef C T)
    (e : THalt) (h : TRes.ofOpt (st.find r) = .error e) (f : SVal T → Audit Nat) :
    (Audit.read st r >>= f).result = .error e ∧
    (Audit.read st r >>= f).inputs = (Audit.read st r).inputs := by
  constructor
  · rw [Audit.result_bind, Audit.result_read, h]
    rfl
  · exact Audit.failed_bind _ f ((Audit.result_read st r).trans h)

example {C : Contract} {T : Ty} (st : Solidity.Storage C) (r : SRef C T)
    {v : SVal T} (hv : st.find r = some v) {p : Pre}
    (hp : ValueInput v (reference r) p) (e : THalt) :
    encoded p ∈ (Audit.follow (Audit.read st r)
      (fun _ => (Audit.lift (.error e) : Audit Nat))).inputs.hashed := by
  apply Inputs.slot_hashed
  exact Audit.follow_slots _ _ (Audit.read_value st r hv hp)

-- Both overwritten and replacement aggregate preimages survive a later operation.
example {C : Contract} {T : Ty} (st : Solidity.Storage C) (r : SRef C T)
    (v old : SVal T) (hv : st.find r = some old) {p q : Pre}
    (hp : ValueInput old (reference r) p) (hq : ValueInput v (reference r) q)
    (f : Solidity.Storage C → Audit Nat) :
    encoded p ∈ (Audit.write st r v >>= f).inputs.hashed ∧
    encoded q ∈ (Audit.write st r v >>= f).inputs.hashed := by
  constructor
  · exact Inputs.slot_hashed _ (Audit.bind_slots_left _ _ (Audit.write_old st r v hv hp))
  · exact Inputs.slot_hashed _ (Audit.bind_slots_left _ _ (Audit.write_value st r v hq))

-- A successful read followed by a write includes the write destination preimages.
example {C : Contract} {T : Ty} (st : Solidity.Storage C) (src dst : SRef C T)
    {v : SVal T} (hv : st.find src = some v) {p : Pre}
    (hp : ValueInput v (reference dst) p) :
    encoded p ∈ (Audit.read st src >>= fun x => Audit.write st dst x).inputs.hashed := by
  apply Inputs.slot_hashed
  apply Audit.bind_slots_right (x := v)
  · rw [Audit.result_read, hv]
    rfl
  · exact Audit.write_value st dst v hp

-- Memory evaluation and a destination write preserve the complete result, including errors.
example {C : Contract} {Γ : Ctx} (σ : State C Γ) {T : Ty}
    (s : MSrc C Γ T) (dst : SRef C T) :
    (Observe.memorySource σ s >>= fun v =>
      Audit.write σ.storage dst (MVal.copyMToSt σ.heap v)).result =
    (s.mvalT σ >>= fun v => TRes.ofOpt (σ.storage.write dst (MVal.copyMToSt σ.heap v))) := by
  simp only [Audit.result_bind, Observe.memorySource_result, Audit.result_write]

-- Alias-producing push may change storage; the following read uses that returned storage.
example {C : Contract} {Γ : Ctx} (σ : State C Γ) {R : RefTy} (r : ARhs C Γ R) :
    (Observe.aliasRhs σ r >>= fun pair => Audit.read pair.1 pair.2).result =
    (r.evalT σ >>= fun pair => TRes.ofOpt (pair.1.find pair.2)) := by
  simp only [Audit.result_bind, Observe.aliasRhs_result, Audit.result_read]

-- A memory RHS may grow the heap; hashing uses its returned state and reference together.
example {C : Contract} {Γ : Ctx} (σ : State C Γ) {R : RefTy} (r : MRhs C Γ R) :
    (Observe.memoryRhs σ r >>= fun g => Audit.hashing g.st .keccak g.val).result =
    (r.evalT σ >>= fun g => .ok (g.st.heap.hash .keccak g.val)) := by
  simp only [Audit.result_bind, Observe.memoryRhs_result, Audit.result_hashing]

-- Argument prefixes are evaluated before the final expression.
example {C : Contract} {Γ ps : Ctx} (σ : State C Γ) (as : Args C Γ ps)
    (p : PrimTy) (x : Var) (e : Val C Γ p) :
    (Observe.args σ (.snoc as p x e)).result =
    (as.evalT σ >>= fun env => e.evalT σ >>= fun v => .ok (v, env)) := by
  rw [Observe.args_result]
  rfl

-- A failing argument prefix propagates its error.
example {C : Contract} {Γ ps : Ctx} (σ : State C Γ) (as : Args C Γ ps)
    (p : PrimTy) (x : Var) (e : Val C Γ p) (err : THalt)
    (h : as.evalT σ = .error err) :
    (Observe.args σ (.snoc as p x e)).result = .error err := by
  rw [Observe.args_result]
  change (as.evalT σ >>= fun env => e.evalT σ >>= fun v => .ok (v, env)) = .error err
  rw [h]
  rfl

/-- The audited sequence for evaluating a RHS and applying an op-assignment (`l op= e`). -/
noncomputable def storeStep {C : Contract} {Γ : Ctx} {p : PrimTy}
    (op : BinOp) (l : OpLoc C Γ p) (e : Val C Γ p) : Observe.Step C Γ Γ := fun σ => do
  let v ← Observe.value σ e
  Observe.storeOp σ op l v

-- Compare the complete state-changing sequence, without assuming success.
example {C : Contract} {Γ : Ctx} {p : PrimTy} (σ : State C Γ)
    (op : BinOp) (l : OpLoc C Γ p) (e : Val C Γ p) :
    (storeStep op l e σ).result = (e.evalT σ >>= fun v => l.storeT σ op v) := by
  simp only [storeStep, Audit.result_bind, Observe.value_result, Observe.storeOp_result]

-- Increment/decrement preserves both the resulting storage and the expression value.
example {C : Contract} {Γ : Ctx} {p : PrimTy} (σ : State C Γ)
    (op : IncDec) (l : OpLoc C Γ p) :
    (Audit.map (fun out => (out.1.st.storage, out.2)) (Observe.bumpOp σ op l)).result =
    (l.bumpT σ op).map (fun out => (out.1.st.storage, out.2)) := by
  rw [Audit.result_map_direct, Observe.bumpOp_result]

-- A reverted source preserves its error and collected inputs when sequenced.
example {C : Contract} {Γ : Ctx} (σ : State C Γ) {T : Ty} (s : Src C Γ T)
    (e : THalt) (h : s.valueT σ = .error e) (f : SVal T → Audit Nat) :
    (Observe.source σ s >>= f).result = .error e ∧
    (Observe.source σ s >>= f).inputs = (Observe.source σ s).inputs := by
  constructor
  · rw [Audit.result_bind, Observe.source_result, h]
    rfl
  · exact Audit.failed_bind _ f ((Observe.source_result σ s).trans h)

end Solidity.Examples.IntrinsicStorage.Preimages.Ops
