import Solidity.Correctness.Panic.Preimages.Slots
import Solidity.Correctness.Panic.Preimages.Replay
import Solidity.Correctness.Panic.SessionLaw.Transaction

/-! On success, the replay of a statement or body lists every storage word it changes.
Overview and limits: `Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

variable {C : Contract} {Γ Δ : Ctx} {α β : Type}

/-- Whenever the panic-carrying step completes, its observer returns the same value and lists
every word that differs between the storage `s` before and `st x` after. -/
def Good (s : Storage C) (st : α → Storage C) (a : Audit α) (r : EvalResult α) : Prop :=
  ∀ x, r = .ok x → a.result = .ok x ∧ Listed s (st x) a.inputs.slots

theorem good_read {s : Storage C} {a : Audit α} {r : EvalResult α} (h : erase r = a.result) :
    Good s (fun _ => s) a r := fun x hx => ⟨by rw [← h, hx]; rfl, .refl _ _⟩

theorem good_pure {s : Storage C} {st : α → Storage C} {x : α} (h : s = st x := by rfl) :
    Good s st (pure x) (pure x) := fun y hy => by cases hy; exact ⟨rfl, h ▸ .refl _ _⟩

theorem good_error {s : Storage C} {st : α → Storage C} {a : Audit α} {e : Halt Raised} :
    Good s st a (.error e) := fun _ h => nomatch h

theorem good_bind {s : Storage C} {st : α → Storage C} {st' : β → Storage C} {a : Audit α}
    {r : EvalResult α} {f : α → Audit β} {g : α → EvalResult β} (h : Good s st a r)
    (next : ∀ x, r = .ok x → Good (st x) st' (f x) (g x)) : Good s st' (a >>= f) (r >>= g) := by
  intro y hy
  cases r with
  | error => cases hy
  | ok x =>
    obtain ⟨ha, la⟩ := h x rfl
    obtain ⟨hf, lf⟩ := next x rfl y hy
    refine ⟨by rw [Audit.result_bind, ha]; exact hf, ?_⟩
    exact (la.mono fun _ => Audit.bind_slots_left a f).trans
      (lf.mono fun _ => Audit.bind_slots_right a f ha)

theorem good_map {s : Storage C} {st : β → Storage C} {st' : α → Storage C} {a : Audit α}
    {r : EvalResult α} {f : α → β} (h : Good s st' a r)
    (e : ∀ x, st' x = st (f x) := by intro _; rfl) :
    Good s st (a.map f) (r.map f) := by
  intro y hy
  cases r with
  | error => cases hy
  | ok x =>
    cases hy
    obtain ⟨ha, la⟩ := h x rfl
    exact ⟨by rw [Audit.result_map_direct, ha]; rfl, e x ▸ la⟩

theorem good_ite {s : Storage C} {st : α → Storage C} {p : Prop} [Decidable p] {a b : Audit α}
    {r q : EvalResult α} (h : p → Good s st a r) (h' : ¬p → Good s st b q) :
    Good s st (if p then a else b) (if p then r else q) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- An observer that first lists more. -/
theorem good_after {s : Storage C} {st : β → Storage C} {a : Audit α} {x : α} {f : α → Audit β}
    {r : EvalResult β} (h : Good s st (f x) r) (ha : a.result = .ok x := by rfl) :
    Good s st (a >>= f) r := fun y hy =>
  ⟨by rw [Audit.result_bind, ha]; exact (h y hy).1,
    (h y hy).2.mono fun _ => Audit.bind_slots_right a f ha⟩

/-- An operation whose observer keeps its value and lists what it changes. -/
theorem good_op {s : Storage C} {st : α → Storage C} {a : Audit α} {o : Option α}
    {r : EvalResult α} (e : erase r = TRes.ofOpt o) (e' : a.result = TRes.ofOpt o)
    (h : ∀ x, o = some x → Listed s (st x) a.inputs.slots) : Good s st a r := by
  intro x hx
  rw [hx] at e
  cases o with
  | none => cases e
  | some y => cases e; exact ⟨e', h _ rfl⟩

/-- The last step of a statement that replaces the storage. -/
theorem good_saved {σ : State C Γ} {a : Audit (Storage C)} {r : EvalResult (Storage C)}
    (h : Good σ.storage id a r) : Good σ.storage (·.st.storage)
      (a >>= fun st => pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ))
      (r >>= fun st => pure ⟨σ.withStorage st, List.prefix_refl _⟩) :=
  good_bind h fun _ _ => good_pure

/-! ## Reads -/

section Reads

variable (σ : State C Γ) {s : Storage C}

theorem good_value {p : PrimTy} (v : Val C Γ p) :
    Good s (fun _ => s) (Observe.value σ v) (value σ v) :=
  good_read ((value_erase σ v).trans (Observe.value_result σ v).symm)
theorem good_loc {T : Ty} (l : Loc C Γ T) : Good s (fun _ => s) (Observe.loc σ l) (loc σ l) :=
  good_read ((loc_erase σ l).trans (Observe.loc_result σ l).symm)
theorem good_path {T : Ty} (l : SPath C Γ T) : Good s (fun _ => s) (Observe.path σ l) (path σ l) :=
  good_read ((path_erase σ l).trans (Observe.path_result σ l).symm)
theorem good_mloc {T : Ty} (l : MLoc C Γ T) :
    Good s (fun _ => s) (Observe.memoryLoc σ l) (mloc σ l) :=
  good_read ((mloc_erase σ l).trans (Observe.memoryLoc_result σ l).symm)
theorem good_mpath {T : Ty} (l : MPath C Γ T) :
    Good s (fun _ => s) (Observe.memoryPath σ l) (mpath σ l) :=
  good_read ((mpath_erase σ l).trans (Observe.memoryPath_result σ l).symm)
theorem good_source {T : Ty} (r : Src C Γ T) :
    Good s (fun _ => s) (Observe.source σ r) (source σ r) :=
  good_read ((source_erase σ r).trans (Observe.source_result σ r).symm)
theorem good_msource {T : Ty} (r : MSrc C Γ T) :
    Good s (fun _ => s) (Observe.memorySource σ r) (msource σ r) :=
  good_read ((msource_erase σ r).trans (Observe.memorySource_result σ r).symm)
theorem good_args {ps : Ctx} (a : Args C Γ ps) :
    Good s (fun _ => s) (Observe.args σ a) (args σ a) :=
  good_read ((args_erase σ a).trans (Observe.args_result σ a).symm)

end Reads

/-! ## Storage and memory operations -/

theorem good_write {T : Ty} {s : Storage C} {r : SRef C T} {v : SVal T} :
    Good s id (Audit.write s r v) (ofOpt (s.write r v)) :=
  good_op (erase_ofOpt _) rfl fun _ => listed_write

theorem good_push {E : Ty} {s : Storage C} {r : SRef C (.ref (.array E))}
    {v : SVal E → Option (SVal E)} : Good s id (Audit.push s r v) (ofOpt (s.push r v)) :=
  good_op (erase_ofOpt _) rfl fun _ => listed_push

theorem good_place {E : Ty} {s : Storage C} {r : SRef C (.ref (.array E))} :
    Good s Prod.fst (Audit.place s r) (ofOpt (s.pushPlace r)) :=
  good_op (erase_ofOpt _) rfl fun (_, _) h => listed_push (Storage.push_of_pushPlace h)

theorem ofOpt_ok {o : Option α} {x : α} (h : ofOpt o = .ok x) : o = some x := by
  cases o <;> cases h; rfl

theorem write_of_memoryWrite {H : HTy} {hp hp' : Heap H} {T : Ty} {a : MAddr H T} {v : MVal H T}
    (h : memoryWrite hp a v = .ok hp') : hp.writeAddr a v = some hp' := by
  obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
  exact ofOpt_ok h

theorem good_memoryWrite {H : HTy} {s : Storage C} {hp : Heap H} {T : Ty} {a : MAddr H T}
    {v : MVal H T} : Good s (fun _ => s) (Audit.lift (TRes.ofOpt (hp.writeAddr a v)))
      (memoryWrite hp a v) := fun x h =>
  ⟨by rw [Audit.result_lift, write_of_memoryWrite h]; rfl, .refl _ _⟩

/-- Read, compute, write back: the value agrees, and the write decides what is listed. -/
theorem good_modify {γ δ : Type} {s : Storage C} {st : δ → Storage C} {a : EvalResult α}
    {b : α → EvalResult β} {w : β → Option γ} {f : α → β → γ → δ} {o : Audit δ}
    (e : erase (a >>= fun x => b x >>= fun y => ofOpt (w y) >>= fun z => pure (f x y z)) = o.result)
    (l : ∀ x y z, w y = some z → Listed s (st (f x y z)) o.inputs.slots) :
    Good s st o (a >>= fun x => b x >>= fun y => ofOpt (w y) >>= fun z => pure (f x y z)) := by
  intro x h
  refine ⟨by rw [← e, h]; rfl, ?_⟩
  obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
  obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
  obtain ⟨_, hs, h⟩ := SessionLaw.bind_ok.1 h
  cases h
  exact l _ _ _ (ofOpt_ok hs)

theorem good_opStore {σ : State C Γ} {op : BinOp} {p : PrimTy} {hp : p.isNumeric = true}
    {r : SRef C (.prim p)} {v : p.Denote} : Good σ.storage (·.st.storage)
      (Audit.atRef r (opStoreT σ op r v)) (opStore σ op hp r v) :=
  good_modify (erase_bind_congr (erase_ofOpt _) fun _ => erase_bind_congr (compound_erase ..)
    fun _ => erase_bind_congr (erase_ofOpt _) fun _ => rfl)
    fun _ _ _ h => listed_word h fun _ => List.mem_map_of_mem

theorem good_bumpStore {σ : State C Γ} {op : IncDec} {p : PrimTy} {hp : p.isNumeric = true}
    {r : SRef C (.prim p)} : Good σ.storage (·.1.st.storage)
      (Audit.atRef r (bumpStoreT σ op r)) (bumpStore σ op hp r) :=
  good_modify (erase_bind_congr (erase_ofOpt _) fun _ => erase_bind_congr (bump_erase ..)
    fun _ => erase_bind_congr (erase_ofOpt _) fun _ => rfl)
    fun _ _ _ h => listed_word h fun _ => List.mem_map_of_mem

theorem good_opMem {σ : State C Γ} {op : BinOp} {p : PrimTy} {hp : p.isNumeric = true}
    {a : MAddr σ.H (.prim p)} {v : p.Denote} : Good σ.storage (·.st.storage)
      (Audit.lift (opMemT σ op a v)) (opMem σ op hp a v) :=
  good_modify (erase_bind_congr (memoryRead_erase ..) fun _ => erase_bind_congr (compound_erase ..)
    fun _ => erase_bind_congr (erase_ofOpt _) fun _ => rfl) fun _ _ _ _ => .refl _ _

theorem good_bumpMem {σ : State C Γ} {op : IncDec} {p : PrimTy} {hp : p.isNumeric = true}
    {a : MAddr σ.H (.prim p)} : Good σ.storage (·.1.st.storage)
      (Audit.lift (bumpMemT σ op a)) (bumpMem σ op hp a) :=
  good_modify (erase_bind_congr (memoryRead_erase ..) fun _ => erase_bind_congr (bump_erase ..)
    fun _ => erase_bind_congr (erase_ofOpt _) fun _ => rfl) fun _ _ _ _ => .refl _ _

theorem good_storeOp {σ : State C Γ} {op : BinOp} : {p : PrimTy} → (hp : p.isNumeric = true) →
    (l : OpLoc C Γ p) → (v : p.Denote) →
    Good σ.storage (·.st.storage) (Observe.storeOp σ op l v) (opLocStore σ op hp l v)
  | p, hp, .local i, v => by
    intro x h
    have e : erase (opLocStore σ op hp (.local i) v) = OpLoc.storeT σ op (.local i) v :=
      erase_bind_congr (compound_erase ..) fun _ => rfl
    refine ⟨by rw [Observe.storeOp_result, ← e, h]; rfl, ?_⟩
    obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
    cases h; exact .refl _ _
  | _, _, .root .., _ => good_opStore
  | _, _, .field .., _ => good_bind (good_loc _ _) fun _ _ => good_opStore
  | _, _, .index .., _ => good_bind (good_loc _ _) fun _ _ => good_opStore
  | _, _, .mfield .., _ => good_bind (good_mloc _ _) fun _ _ => good_opMem
  | _, _, .mindex .., _ => good_bind (good_mloc _ _) fun _ _ => good_opMem

theorem good_bumpOp {σ : State C Γ} {op : IncDec} : {p : PrimTy} → (hp : p.isNumeric = true) →
    (l : OpLoc C Γ p) →
    Good σ.storage (·.1.st.storage) (Observe.bumpOp σ op l) (opLocBump σ op hp l)
  | p, hp, .local i => by
    intro x h
    have e : erase (opLocBump σ op hp (.local i)) = OpLoc.bumpT σ op (.local i) :=
      erase_bind_congr (bump_erase ..) fun _ => rfl
    refine ⟨by rw [Observe.bumpOp_result, ← e, h]; rfl, ?_⟩
    obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
    cases h; exact .refl _ _
  | _, _, .root .. => good_bumpStore
  | _, _, .field .. => good_bind (good_loc _ _) fun _ _ => good_bumpStore
  | _, _, .index .. => good_bind (good_loc _ _) fun _ _ => good_bumpStore
  | _, _, .mfield .. => good_bind (good_mloc _ _) fun _ _ => good_bumpMem
  | _, _, .mindex .. => good_bind (good_mloc _ _) fun _ _ => good_bumpMem

theorem good_arhs {σ : State C Γ} {R : RefTy} : (r : ARhs C Γ R) →
    Good σ.storage Prod.fst (Observe.aliasRhs σ r) (arhs σ r)
  | .path p => good_bind (good_path _ _) fun _ _ => good_pure
  | .push _ _ => good_bind (good_path _ _) fun _ _ => good_after <| good_ite
      (fun _ => good_error) fun _ => good_bind (st := Prod.fst) good_place fun _ _ _ h => by
        cases h; exact ⟨rfl, .refl _ _⟩

theorem good_mrhs {σ : State C Γ} {R : RefTy} : (r : MRhs C Γ R) →
    Good σ.storage (·.st.storage) (Observe.memoryRhs σ r) (mrhs σ r)
  | .alias _ => good_bind (good_mpath _ _) fun _ _ => good_pure
  | .copy _ _ => good_bind (good_path _ _) fun _ _ =>
      good_bind (good_read (erase_ofOpt _)) fun _ _ => good_pure
  | .newArr _ _ => fun x h => by cases h; exact ⟨rfl, .refl _ _⟩

/-! ## Statements without parts -/

/-- A statement of its own accesses alone: no body, handler or callee. -/
def leaf : Stmt C Γ Δ → Bool
  | .ite .. | .call .. | .callRec .. | .callReceiver .. | .callReceiverPush .. | .loop ..
  | .block .. | .tryCall .. | .catchData .. => false
  | _ => true

theorem good_assignMem {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.assignMem l r σ) (Run.assignMem l r σ) :=
  good_bind (good_msource _ _) fun _ _ => good_bind (good_mloc _ _) fun _ _ =>
    good_bind good_memoryWrite fun _ _ => good_pure

theorem good_declMem {R : RefTy} (i : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true)
    (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.declMem R i hm σ) (Run.declMem R i hm σ) := by
  cases i with
  | none => exact good_pure
  | some r => exact good_bind (good_mrhs r) fun _ _ => good_pure

theorem good_pushStep {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.push b v σ) (Run.push b v σ) := by
  have rest (ref) (x : Option (SVal E)) : Good σ.storage (·.st.storage)
      (if σ.storage.full ref then Audit.atRef ref (.error .exhausted) else do
        let st ← Audit.push σ.storage ref (fun slot => some (x.getD slot))
        pure ⟨σ.withStorage st, List.prefix_refl _⟩ : Audit (Out C σ.H Γ))
      (if σ.storage.full ref then .error .exhausted else do
        let st ← ofOpt (σ.storage.push ref fun slot => some (x.getD slot))
        pure ⟨σ.withStorage st, List.prefix_refl _⟩) :=
    good_ite (fun _ => good_error) fun _ => good_saved good_push
  refine good_bind (good_path _ _) fun ref _ => ?_
  cases v with
  | none => exact rest ref none
  | some r => exact good_bind (good_source _ _) fun x _ => rest ref (some x.strip)

theorem good_popStep {E : Ty} (b : SPath C Γ (.array E)) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.pop b σ) (Run.pop b σ) :=
  good_bind (good_path _ _) fun _ _ => good_saved
    (good_op (pop_erase ..) rfl fun _ h => listed_pop h _)

theorem good_clear {σ : State C Γ} : {T : Ty} → (a : MAddr σ.H T) → (hm : T.mapFree = true) →
    Good σ.storage (·.st.storage) (Audit.lift (TRun.clearT σ a hm)) (Run.clear σ a hm)
  | .prim p, a, _ => fun x h => by
    obtain ⟨hp, hw, h⟩ := SessionLaw.bind_ok.1 h
    cases h
    exact ⟨by rw [Audit.result_lift, TRun.clearT, write_of_memoryWrite hw]; rfl, .refl _ _⟩
  | .ref R, a, hm => fun x h => by
    obtain ⟨hp, hw, h⟩ := SessionLaw.bind_ok.1 h
    cases h
    exact ⟨by simp only [Audit.result_lift, TRun.clearT, write_of_memoryWrite hw], .refl _ _⟩

theorem good_deleteMem {T : Ty} (p : MPath C Γ T) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.deleteMem p σ) (Run.deleteMem p σ) := by
  cases p with
  | var i hm => exact good_pure
  | loc l => exact good_bind (good_mloc _ _) fun _ _ => good_clear _ _

theorem good_assignNew {R : RefTy} (l : NewLhs C Γ R) (n : Simple C Γ .uint)
    (h : R.newArrOk = true) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.Run.assignNew l n h σ) (Run.assignNew l n h σ) := by
  cases l with
  | store l => exact good_bind (good_loc _ _) fun _ _ =>
      good_bind (st := id) good_write fun _ _ => good_pure
  | mem l => exact good_bind (good_mloc _ _) fun _ _ =>
      good_bind good_memoryWrite fun _ _ => good_pure

theorem good_leaf (s : Stmt C Γ Δ) (h : leaf s = true) (σ : State C Γ) :
    Good σ.storage (·.st.storage) (Observe.statement 0 s σ) (Run.stmt s σ) := by
  cases s <;> try cases h
  all_goals rw [Observe.statement, Run.stmt]
  case assign =>
    exact good_bind (good_source _ _) fun _ _ => good_bind (good_loc _ _) fun _ _ =>
      good_saved good_write
  case rebind => exact good_bind (good_arhs _) fun _ _ => good_pure
  case assignLocal => exact good_bind (good_value _ _) fun _ _ => good_pure
  case declLocal p _ i => cases i with
    | none => exact good_pure
    | some e => exact good_bind (good_value _ _) fun _ _ => good_pure
  case declStorage R _ i => cases i with
    | none => exact good_pure
    | some e => exact good_bind (good_arhs _) fun _ _ => good_pure
  case opAssign => exact good_bind (good_value _ _) fun _ _ => good_storeOp _ _ _
  case incDec => exact good_bind (good_bumpOp _ _) fun _ _ => good_pure
  case assignIncDec => exact good_bind (good_bumpOp _ _) fun _ _ => good_pure
  case pushOpAssign =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_path _ _)
      fun _ _ => good_ite (fun _ => good_error) fun _ => good_bind (st := Prod.fst) good_place
      fun (st, _) _ => good_opStore (σ := σ.withStorage st)
  case pushIncDec =>
    exact good_bind (good_path _ _) fun _ _ => good_ite (fun _ => good_error)
      fun _ => good_bind (st := Prod.fst) good_place
      fun (st, _) _ => good_bind (good_bumpStore (σ := σ.withStorage st)) fun _ _ => good_pure
  case assignLocalPush => exact good_bind (good_pushStep _ _ _) fun _ _ => good_pure
  case push => exact good_pushStep _ _ _
  case pop => exact good_popStep _ _
  case transfer =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_value _ _)
      fun _ _ => good_ite (fun _ => good_pure) fun _ => good_error
  case send =>
    exact good_bind (good_value _ _) fun _ _ => good_bind (good_value _ _)
      fun _ _ => good_pure
  case declMem => exact good_declMem _ _ _
  case rebindMem => exact good_bind (good_mrhs _) fun _ _ => good_pure
  case assignFromMem =>
    exact good_bind (good_mpath _ _) fun _ _ => good_bind (good_loc _ _)
      fun _ _ => good_saved good_write
  case assignMem => exact good_assignMem _ _ _
  case delete =>
    exact good_bind (good_loc _ _) fun _ _ => good_saved
      (good_op (erase_ofOpt _) rfl fun _ => listed_delete)
  case deleteMem => exact good_deleteMem _ _
  case assignNew => exact good_assignNew _ _ _ _
  case require =>
    exact good_bind (good_value _ _) fun _ _ => good_ite (fun _ => good_pure)
      fun _ => good_error
  case assert => exact good_bind (good_value _ _) fun v _ => by
                   cases v; exact good_error; exact good_pure
  case revert => exact good_error
  case assumeFalse => exact good_error
  case revertData d => intro x h; obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h; cases h

end Solidity.Correctness.Panic.Preimages
