import Solidity.WordLevel.Cert
import Solidity.Semantics.Run

/-!
# Word-level pilot: its programs run by the intrinsic semantics

The pilot's typed programs (`WordLevel/Typed.lean`) are a fragment of the
repository's typed syntax: this module embeds them into it and proves that
the intrinsic run (`Stmt.run`, `Prog.run` of `Semantics/Run.lean`) agrees with
the pilot's own run (`TStmt.run`) on every pilot program and every typed state.

* A position in a member list is the name of that member (`Pos.name`); since
  the contract's roots and a struct's members have distinct names
  (`Contract.vars_nodup`, `structDef_nodup`), `lookupBy` of that name finds the
  position again (`Pos.lookup`) and `SFields.get`/`set` there are
  `SFields.at`/`put` (`SFields.get_pos`, `SFields.set_pos`).
* A root path is `Loc.root`, a member path `Loc.field` of the root
  (`TPath.toLoc`); a literal is a `Simple` literal (`litVal`), a read a
  `Val.read` (`TExpr.toVal`).
* `skip` is the empty sequence, `seq` concatenation and a write one
  `Stmt.assign` (`TStmt.embed`, `TStmt.toProg`; a write alone is
  `TPath.assignStmt`).

**Correspondence** (`TStmt.toProg_run`): from any typed state, in any local
context, the embedded program runs successfully to the same state with its
storage replaced by the pilot's run of the old storage: the storage projection
is `TStmt.run`, and the heap typing, heap, locals, ledger, balance and
transaction are kept (`TStmt.toProg_run_frame`).

**Composition** with Pass A and Pass B (`TStmt.toProg_evm`, `TStmt.toProg_sem`):
the EVM code `pipeline_correct` certifies runs, from any machine related to the
state's storage, to a machine related to the intrinsic run's storage, and its
observation at `encode` is the intrinsic run's.

Nothing here changes the pilot, the typed syntax or the intrinsic run.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef lookupBy nodupKeysB)

variable {C : Contract}

/-! ## Positions as names -/

/-- The name of the member at a position. -/
def Pos.name : {fs : List (Name × Ty)} → {T : Ty} → Pos fs T → Name
  | (f, _) :: _, _, .here => f
  | _, _, .there p => p.name

/-- In a list with distinct names, a position's name looks up its type. -/
theorem Pos.lookup : {fs : List (Name × Ty)} → {T : Ty} → (p : Pos fs T) →
    nodupKeysB fs = true → lookupBy p.name fs = some T
  | (f, _) :: _, _, .here, _ => by simp [Pos.name, lookupBy]
  | (g, _) :: fs, _, .there p, h => by
    simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    have ih := Pos.lookup p h.2
    have hne : p.name ≠ g := fun e => by rw [e, h.1] at ih; cases ih
    simp only [Pos.name, lookupBy, if_neg hne, ih]

/-- The name of a later position is not the head's. -/
theorem Pos.name_ne {g : Name} {U T : Ty} {fs : List (Name × Ty)} (p : Pos fs T)
    (h : nodupKeysB ((g, U) :: fs) = true) : p.name ≠ g := by
  simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  intro e
  have := Pos.lookup p h.2
  rw [e, h.1] at this; cases this

/-- `SFields.get` at a position's name is the value at the position. -/
theorem SFields.get_pos : {fs : List (Name × Ty)} → {T : Ty} → (x : SFields fs) →
    (p : Pos fs T) → (hn : nodupKeysB fs = true) → (h : lookupBy p.name fs = some T) →
    x.get h = SFields.at x p
  | _, _, .cons _ _, .here, _, h => by
    rw [SFields.get_cons]; simp only [Pos.name, dite_true]; rfl
  | _, _, .cons _ rest, .there p, hn, h => by
    rw [SFields.get_cons]
    simp only [Pos.name, dif_neg (Pos.name_ne p hn), SFields.at]
    simp only [nodupKeysB, Bool.and_eq_true] at hn
    exact SFields.get_pos rest p hn.2 _

/-- `SFields.set` at a position's name replaces the value at the position. -/
theorem SFields.set_pos : {fs : List (Name × Ty)} → {T : Ty} → (x : SFields fs) →
    (p : Pos fs T) → (hn : nodupKeysB fs = true) → (h : lookupBy p.name fs = some T) →
    (y : SVal T) → x.set h y = SFields.put x p y
  | _, _, .cons _ _, .here, _, h, y => by
    rw [SFields.set_cons]; simp only [Pos.name, dite_true]; rfl
  | _, _, .cons _ rest, .there p, hn, h, y => by
    rw [SFields.set_cons]
    simp only [Pos.name, dif_neg (Pos.name_ne p hn)]
    simp only [nodupKeysB, Bool.and_eq_true] at hn
    simp only [SFields.put, SFields.set_pos rest p hn.2 _ y]

/-- A root position's name is a root of the contract at its type. -/
theorem Pos.rootType {T : Ty} (i : Pos C.vars T) : C.rootType i.name = some T :=
  Pos.lookup i C.vars_nodup

/-- A member position's name is a member of the struct at its type. -/
theorem Pos.fieldType {n : Name} {T : Ty} (j : Pos (structDef n) T) :
    C.fieldType n j.name = some T :=
  Pos.lookup j (structDef_nodup n)

/-! ## The embedding -/

/-- **A pilot path as a storage location**: a root as `Loc.root`, a member
as `Loc.field` of its root. -/
def TPath.toLoc {Γ : Ctx} {p : PrimTy} : TPath C p → Loc C Γ (.prim p)
  | .root i => .root i.name i.rootType
  | .member i j => .field (.loc (.root i.name i.rootType)) j.name j.fieldType

/-- A primitive value as a literal of its type. -/
def litVal {Γ : Ctx} : (p : PrimTy) → p.Denote → Val C Γ p
  | .uint, v => .simple (.lit v.1 v.2)
  | .int, v => .simple (.lit v.1 v.2)
  | .bool, b => .simple (.bool b)

/-- **A pilot expression as a value**: a literal, or a read of its path. -/
def TExpr.toVal {Γ : Ctx} {p : PrimTy} : TExpr C p → Val C Γ p
  | .lit v => litVal p v
  | .read q => .read q.toLoc

/-- **A pilot write as an assignment** `q = e;`. -/
def TPath.assignStmt {Γ : Ctx} {p : PrimTy} (q : TPath C p) (e : TExpr C p) : Stmt C Γ Γ :=
  .assign q.toLoc (.val e.toVal)

/-- **A pilot statement as a sequence**, in front of a continuation `k`:
`skip` adds nothing, `seq` concatenates, a write is one assignment. -/
def TStmt.embed {Γ Γ' : Ctx} : TStmt C → Prog C Γ Γ' → Prog C Γ Γ'
  | .skip, k => k
  | .seq a b, k => a.embed (b.embed k)
  | .write q e, k => .cons (q.assignStmt e) k

/-- **A pilot statement as an intrinsic program.** -/
def TStmt.toProg {Γ : Ctx} (s : TStmt C) : Prog C Γ Γ := s.embed .nil

/-! ## Evaluation -/

theorem SVal.view_prim_eq {p : PrimTy} : (x : SVal (.prim p)) → (SVal.view x : p.Denote) = SVal.prim! x
  | .prim _ => rfl

theorem SVal.view_struct_eq {n : Name} :
    (x : SVal (.ref (.struct n))) → (SVal.view x : SFields (structDef n)) = SVal.fields! x
  | .struct _ => rfl

/-- The reference a pilot path resolves to. -/
def TPath.ref {p : PrimTy} : TPath C p → SRef C (.prim p)
  | .root i => SRef.ofRoot i.name i.rootType
  | .member i j => (SRef.ofRoot i.name i.rootType).field j.fieldType

theorem TPath.resolve {Γ : Ctx} {p : PrimTy} (σ : State C Γ) (q : TPath C p) :
    (q.toLoc : Loc C Γ _).resolveT σ = .ok q.ref := by
  cases q <;> rfl

theorem TPath.find {p : PrimTy} (st : Storage C) (q : TPath C p) :
    st.find q.ref = some (.prim (q.get st)) := by
  cases q with
  | root i =>
    show some (st.get i.rootType) = _
    rw [SFields.get_pos st i C.vars_nodup]
    cases h : SFields.at st i with
    | prim v => simp only [TPath.get, h, SVal.prim!]
  | member i j =>
    simp only [TPath.ref, SRef.field, SRef.append, SRef.ofRoot, Storage.find, Path.append_nil]
    rw [SFields.get_pos st i C.vars_nodup]
    cases hx : SFields.at st i with
    | struct fs =>
      show some (fs.get (Pos.lookup j (structDef_nodup _))) = _
      rw [SFields.get_pos fs j (structDef_nodup _)]
      cases hy : SFields.at fs j with
      | prim v => simp only [TPath.get, hx, hy, SVal.fields!, SVal.prim!]

theorem TPath.write {p : PrimTy} (st : Storage C) (q : TPath C p) (v : p.Denote) :
    st.write q.ref (.prim v) = some (q.set v st) := by
  cases q with
  | root i =>
    show some (st.set i.rootType (.prim v)) = _
    rw [SFields.set_pos st i C.vars_nodup]; rfl
  | member i j =>
    simp only [TPath.ref, SRef.field, SRef.append, SRef.ofRoot, Storage.write, SVal.isPrim,
      Ty.isPrimitive, if_true, Storage.save, Path.append_nil]
    rw [SFields.get_pos st i C.vars_nodup]
    cases hx : SFields.at st i with
    | struct fs =>
      show (some (st.set _ (.struct (fs.set (Pos.lookup j (structDef_nodup _)) (.prim v))))) = _
      rw [SFields.set_pos fs j (structDef_nodup _), SFields.set_pos st i C.vars_nodup]
      simp only [TPath.set, hx, SVal.fields!]

theorem litVal_eval {Γ : Ctx} (σ : State C Γ) : (p : PrimTy) → (v : p.Denote) →
    (litVal p v : Val C Γ p).evalT σ = .ok v
  | .uint, _ => rfl
  | .int, _ => rfl
  | .bool, _ => rfl

/-- **An embedded expression evaluates to the pilot's value.** -/
theorem TExpr.toVal_eval {Γ : Ctx} {p : PrimTy} (σ : State C Γ) :
    (e : TExpr C p) → (e.toVal : Val C Γ p).evalT σ = .ok (e.eval σ.storage)
  | .lit v => litVal_eval σ p v
  | .read q => by
    show (do let r ← (q.toLoc : Loc C Γ _).resolveT σ
             let v ← TRes.ofOpt (σ.storage.find r)
             pure v.view) = _
    rw [TPath.resolve, ok_bind, TPath.find]; rfl

/-! ## Correspondence -/

/-- **An embedded write runs as the pilot's write**: successfully, to the
state with its storage replaced. -/
theorem TPath.assignStmt_run {Γ : Ctx} {p : PrimTy} (σ : State C Γ) (q : TPath C p)
    (e : TExpr C p) :
    Stmt.run σ (q.assignStmt e) =
      .ok ⟨σ.withStorage ((TStmt.write q e).run σ.storage), List.prefix_refl _⟩ := by
  show (do let sv ← Src.valueT σ (.val (e.toVal : Val C Γ p))
           let ref ← (q.toLoc : Loc C Γ _).resolveT σ
           let st ← TRes.ofOpt (σ.storage.write ref sv)
           pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) = _
  show (do let sv ← (do pure (SVal.prim (← (e.toVal : Val C Γ p).evalT σ)))
           let ref ← (q.toLoc : Loc C Γ _).resolveT σ
           let st ← TRes.ofOpt (σ.storage.write ref sv)
           pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out C σ.H Γ)) = _
  rw [TExpr.toVal_eval, ok_bind, TPath.resolve]
  simp only [pure, Except.pure, bind, Except.bind, TPath.write, TRes.ofOpt]
  rfl

theorem TStmt.withStorage_withStorage {Γ : Ctx} (σ : State C Γ) (a b : Storage C) :
    (σ.withStorage a).withStorage b = σ.withStorage b := rfl

theorem TStmt.withStorage_self {Γ : Ctx} (σ : State C Γ) : σ.withStorage σ.storage = σ := rfl

/-- **The embedding in front of a continuation**: the pilot statement's run,
then the continuation from the state with that storage. -/
theorem TStmt.embed_run {Γ Γ' : Ctx} :
    (s : TStmt C) → (k : Prog C Γ Γ') → (σ : State C Γ) →
      Prog.run σ (s.embed k) = Prog.run (σ.withStorage (s.run σ.storage)) k
  | .skip, _, _ => rfl
  | .seq a b, k, σ => by
    rw [TStmt.embed, TStmt.embed_run a, TStmt.embed_run b]; rfl
  | .write q e, k, σ => by
    rw [TStmt.embed, Prog.run_cons_ok (TPath.assignStmt_run σ q e)]
    cases Prog.run (σ.withStorage ((TStmt.write q e).run σ.storage)) k <;> rfl

/-- **Correspondence with `Prog.run`**: on every pilot program, from every
typed state in every local context, the intrinsic run succeeds, and leaves the
state with its storage replaced by the pilot's run. -/
theorem TStmt.toProg_run {Γ : Ctx} (s : TStmt C) (σ : State C Γ) :
    Prog.run σ (s.toProg : Prog C Γ Γ) = .ok ⟨σ.withStorage (s.run σ.storage), List.prefix_refl _⟩ :=
  TStmt.embed_run s .nil σ

/-- **Storage projection and frame**: the intrinsic run succeeds, its storage
is the pilot's run, and every other component is kept. -/
theorem TStmt.toProg_run_frame {Γ : Ctx} (s : TStmt C) (σ : State C Γ) :
    ∃ o, Prog.run σ (s.toProg : Prog C Γ Γ) = .ok o ∧
      o.st.storage = s.run σ.storage ∧ o.st.H = σ.H ∧ HEq o.st.heap σ.heap ∧
      HEq o.st.env σ.env ∧ o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance ∧
      o.st.tx = σ.tx :=
  ⟨_, TStmt.toProg_run s σ, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl⟩

/-- The intrinsic run from a storage alone (`State.ofStorage`), as the pilot's. -/
theorem TStmt.toProg_run_ofStorage (s : TStmt C) (st : Storage C) :
    (Prog.run (State.ofStorage st) (s.toProg : Prog C [] [])).map (·.st.storage) = .ok (s.run st) := by
  rw [TStmt.toProg_run]; rfl

/-! ## Composition with Pass A and Pass B -/

variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- **The intrinsic run and the EVM code**: from a state whose storage an
EVM machine represents through the view (zero memory cells), the embedded
program runs successfully, the code the certified pipeline emits for the
pilot program runs to completion with its stack kept, and the final machine
represents the intrinsic run's final storage. -/
theorem TStmt.toProg_evm {Γ : Ctx} (hf : Frag C) (s : TStmt C) (σ : State C Γ)
    (e : Evm.Machine) (hr : Rel V.geometry P C σ.storage (physOf e))
    (hm : ∀ x, e.mem x = .val ⟨0, Evm.W_pos⟩) :
    ∃ o e', Prog.run σ (s.toProg : Prog C Γ Γ) = .ok o ∧
      o.st = σ.withStorage (s.run σ.storage) ∧
      Evm.run ((passA V.geometry P C).comp (passB V.geometry P C)
        (fun p _ => TStmt.compile_words hg P hf p) |>.run s hf) e = .ok e' 0 ∧
      e'.stack = e.stack ∧ Rel V.geometry P C o.st.storage (physOf e') := by
  obtain ⟨e', hrun, hst, hrel⟩ := TStmt.compile_evm hg P hf s σ.storage e hr hm
  exact ⟨_, e', TStmt.toProg_run s σ, rfl, hrun, hst, hrel⟩

include hg in
/-- **The observations agree**: the pilot's typed observation, and the EVM
observation of the certified code from `encode`, are each the intrinsic run's
final storage trees. -/
theorem TStmt.toProg_sem {Γ : Ctx} (hf : Frag C) (s : TStmt C) (σ : State C Γ) (r : Nat) :
    ∃ o, Prog.run σ (s.toProg : Prog C Γ Γ) = .ok o ∧
      (typedLang C).sem s σ.storage r = constant (some (SFields.trees o.st.storage)) r ∧
      (evmLang V.geometry P C).sem (WStmt.toEvm (s.compile V.geometry P)) (encode σ.storage) r =
        constant (some (SFields.trees o.st.storage)) r := by
  refine ⟨_, TStmt.toProg_run s σ, rfl, ?_⟩
  have hrel := encode_rel hg P hf σ.storage
  have hw : (wordLang V.geometry P C).Allowed (physOf (encode σ.storage)) :=
    ⟨⟨σ.storage, hrel⟩, physOf_clean _⟩
  have he : (evmLang V.geometry P C).Allowed (encode σ.storage) := ⟨hw, rfl, fun _ => rfl⟩
  rw [← semB_eq hg P _ (TStmt.compile_words hg P hf s) _ he r r,
    ← semA_eq hg P hf s _ hw r r, decode_eq V.geometry P hf hrel]
  rfl

end Solidity.WordLevel
