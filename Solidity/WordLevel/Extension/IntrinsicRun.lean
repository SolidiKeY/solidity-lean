import Solidity.WordLevel.Cert
import Solidity.Semantics.Run

/-!
# Intrinsic execution of the word-level pilot

The positional source fragment embeds in the intrinsic syntax using the
unique names of contract roots and struct members. Its storage-only run is
exactly the intrinsic run with the other state components retained.
-/

namespace Solidity.WordLevel

open Semantics (structDef lookupBy nodupKeysB)

variable {C : Contract} {Γ : Ctx}

private def Pos.name : {fs : List (Name × Ty)} → {T : Ty} → Pos fs T → Name
  | _, _, @Pos.here f _ _ => f
  | _, _, .there i => i.name

private theorem Pos.lookup : {fs : List (Name × Ty)} → {T : Ty} →
    (i : Pos fs T) → nodupKeysB fs = true → lookupBy i.name fs = some T
  | _, _, .here, _ => by simp [Pos.name, lookupBy]
  | _, _, @Pos.there f _ _ _ i, hn => by
    have hd := hn
    simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
    have hi := i.lookup hd.2
    have hne : i.name ≠ f := by
      intro h
      rw [h, hd.1] at hi
      contradiction
    simp [Pos.name, lookupBy, hne, hi]

private theorem Pos.get_eq_at : {fs : List (Name × Ty)} → {T : Ty} →
    (i : Pos fs T) → (hn : nodupKeysB fs = true) → (st : SFields fs) →
    st.get (i.lookup hn) = SFields.at st i
  | _, _, .here, _, .cons v rest => by simp [SFields.get_cons, Pos.name, SFields.at]
  | _, _, @Pos.there f _ _ _ i, hn, .cons v rest => by
    have hd := hn
    simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
    have hi := i.lookup hd.2
    have hne : i.name ≠ f := by
      intro h
      rw [h, hd.1] at hi
      contradiction
    simp only [SFields.get_cons, Pos.name, hne, dite_false, SFields.at]
    exact i.get_eq_at hd.2 rest

private theorem Pos.set_eq_put : {fs : List (Name × Ty)} → {T : Ty} →
    (i : Pos fs T) → (hn : nodupKeysB fs = true) → (st : SFields fs) → (v : SVal T) →
    st.set (i.lookup hn) v = SFields.put st i v
  | _, _, .here, _, .cons _ rest, v => by simp [SFields.set_cons, Pos.name, SFields.put]
  | _, _, @Pos.there f _ _ _ i, hn, .cons w rest, v => by
    have hd := hn
    simp only [nodupKeysB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
    have hi := i.lookup hd.2
    have hne : i.name ≠ f := by
      intro h
      rw [h, hd.1] at hi
      contradiction
    simp only [SFields.set_cons, Pos.name, hne, dite_false, SFields.put]
    rw [i.set_eq_put hd.2 rest v]

/-- The intrinsic location named by a pilot position. -/
def TPath.intrinsic {p : PrimTy} : TPath C p → Loc C Γ (.prim p)
  | .root i => .root i.name (i.lookup C.vars_nodup)
  | @TPath.member _ n _ i j =>
    .field (.loc (.root i.name (i.lookup C.vars_nodup))) j.name (j.lookup (structDef_nodup n))

/-- The reference identified by a pilot path. -/
def TPath.ref {p : PrimTy} : TPath C p → SRef C (.prim p)
  | .root i => SRef.ofRoot i.name (i.lookup C.vars_nodup)
  | @TPath.member _ n _ i j =>
    (SRef.ofRoot i.name (i.lookup C.vars_nodup)).field (j.lookup (structDef_nodup n))

/-- Root and member locations resolve without failure in any intrinsic state. -/
theorem TPath.resolve_intrinsic {p : PrimTy} (q : TPath C p) (σ : State C Γ) :
    q.intrinsic.resolveT σ = .ok q.ref := by
  cases q <;> rfl

/-- The intrinsic reference reads exactly the pilot's positional value. -/
theorem TPath.find_intrinsic {p : PrimTy} (q : TPath C p) (st : Storage C) :
    st.find q.ref = some (.prim (q.get st)) := by
  cases q with
  | root i =>
    change some (st.get (i.lookup C.vars_nodup)) = _
    rw [i.get_eq_at C.vars_nodup st]
    simp only [TPath.get]
    cases SFields.at st i <;> rfl
  | member i j =>
    simp only [TPath.ref, Storage.find, SRef.ofRoot, SRef.field, SRef.append,
      Path.append_nil, TPath.get]
    rw [i.get_eq_at C.vars_nodup st]
    cases SFields.at st i with
    | struct fs =>
      rw [SVal.find_field, SVal.find_nil, j.get_eq_at (structDef_nodup _) fs]
      simp only [SVal.fields!]
      cases SFields.at fs j <;> rfl

/-- The intrinsic reference writes exactly the pilot's positional update. -/
theorem TPath.write_intrinsic {p : PrimTy} (q : TPath C p) (st : Storage C) (v : p.Denote) :
    st.write q.ref (.prim v) = some (q.set v st) := by
  cases q with
  | root i =>
    change some (st.set (i.lookup C.vars_nodup) (.prim v)) = _
    rw [i.set_eq_put C.vars_nodup st]
    rfl
  | member i j =>
    simp only [TPath.ref, Storage.write, SVal.isPrim, Ty.isPrimitive, ↓reduceIte,
      Storage.save, SRef.ofRoot, SRef.field, SRef.append, Path.append_nil, TPath.set]
    rw [i.get_eq_at C.vars_nodup st]
    cases SFields.at st i with
    | struct fs =>
      simp only [SVal.save, SVal.view_struct, SVal.fields!, bind, Option.bind]
      rw [j.set_eq_put (structDef_nodup _) fs, i.set_eq_put C.vars_nodup st]

/-- The intrinsic value expression for a pilot literal or read. -/
def TExpr.intrinsic : {p : PrimTy} → TExpr C p → Val C Γ p
  | .bool, .lit v => .simple (.bool v)
  | .uint, .lit v => .simple (.lit v.1 v.2)
  | .int, .lit v => .simple (.lit v.1 v.2)
  | _, .read q => .read q.intrinsic

/-- Intrinsic evaluation succeeds on every pilot expression. -/
theorem TExpr.eval_intrinsic {p : PrimTy} (e : TExpr C p) (σ : State C Γ) :
    e.intrinsic.evalT σ = .ok (e.eval σ.storage) := by
  cases e with
  | lit v => cases p <;> rfl
  | read q =>
    simp only [TExpr.intrinsic, TExpr.eval, Val.evalT, q.resolve_intrinsic, q.find_intrinsic,
      TRes.ofOpt, SVal.view_prim, bind, Except.bind, pure, Except.pure]

/-- Embed a pilot statement before an arbitrary intrinsic continuation. -/
def TStmt.intrinsicThen {Δ : Ctx} : TStmt C → Prog C Γ Δ → Prog C Γ Δ
  | .skip, k => k
  | .seq a b, k => a.intrinsicThen (b.intrinsicThen k)
  | .write q e, k => .cons (.assign q.intrinsic (.val e.intrinsic)) k

/-- The pilot program in an arbitrary local context, leaving that context intact. -/
def TStmt.intrinsic (s : TStmt C) : Prog C Γ Γ := s.intrinsicThen .nil

private theorem run_assign {p : PrimTy} (q : TPath C p) (e : TExpr C p) (σ : State C Γ) :
    Stmt.run σ (.assign q.intrinsic (.val e.intrinsic)) =
      .ok ⟨σ.withStorage (q.set (e.eval σ.storage) σ.storage), List.prefix_refl _⟩ := by
  change TRun.assign q.intrinsic (.val e.intrinsic) σ = _
  simp only [TRun.assign, Src.valueT, e.eval_intrinsic, q.resolve_intrinsic, q.write_intrinsic,
    TRes.ofOpt, bind, Except.bind, pure, Except.pure]

/-- Running an embedded pilot before a continuation amounts to running the
continuation with exactly the pilot's updated storage and original other state. -/
theorem TStmt.run_intrinsicThen {Δ : Ctx} (s : TStmt C) (k : Prog C Γ Δ) (σ : State C Γ) :
    Prog.run σ (s.intrinsicThen k) = Prog.run (σ.withStorage (s.run σ.storage)) k := by
  induction s generalizing σ k with
  | skip => cases σ; rfl
  | seq a b ha hb =>
    rw [TStmt.intrinsicThen, ha, hb]
    rfl
  | write q e =>
    rw [TStmt.intrinsicThen, Prog.run_cons_ok (run_assign q e σ)]
    change (Prog.run (σ.withStorage (q.set (e.eval σ.storage) σ.storage)) k).map _ =
      Prog.run (σ.withStorage (q.set (e.eval σ.storage) σ.storage)) k
    cases Prog.run (σ.withStorage (q.set (e.eval σ.storage) σ.storage)) k <;> rfl

/-- Every pilot program terminates successfully, with the exact storage
projection and with the heap, locals, ledger, balance and transaction intact. -/
theorem TStmt.run_intrinsic (s : TStmt C) (σ : State C Γ) :
    Prog.run σ s.intrinsic =
      .ok ⟨σ.withStorage (s.run σ.storage), List.prefix_refl _⟩ := by
  rw [TStmt.intrinsic, s.run_intrinsicThen, Prog.run_nil]

open Goals.Shrink

/-- The existing EVM simulation with the intrinsic run as its source state.
The layout and initial EVM representation premises are those of `compile_evm`. -/
theorem TStmt.compile_evm_intrinsic {V : LayoutView} (hg : V.Geometric) (P : Params)
    (hf : Frag C) (s : TStmt C) (σ : State C Γ) (e : Evm.Machine)
    (hr : Rel V.geometry P C σ.storage (physOf e))
    (hm : ∀ x, e.mem x = .val ⟨0, Evm.W_pos⟩) :
    ∃ (o : Out C σ.H Γ) (e' : Evm.Machine), Prog.run σ s.intrinsic = .ok o ∧
      Evm.run (WStmt.toEvm (s.compile V.geometry P)) e = .ok e' 0 ∧ e'.stack = e.stack ∧
      Rel V.geometry P C o.st.storage (physOf e') := by
  obtain ⟨e', he, hs, hr'⟩ := s.compile_evm hg P hf σ.storage e hr hm
  exact ⟨_, e', s.run_intrinsic σ, he, hs, hr'⟩

/-- The existing pipeline certificate and intrinsic correspondence hold together
at every contract and layout to which the certified pipeline applies. -/
theorem pipeline_correct_intrinsic {V : LayoutView} (hg : V.Geometric) (P : Params)
    (hf : Frag C) :
    (Nonempty (Roadmap.Cert (passA V.geometry P C)) ∧
      Nonempty (Roadmap.Cert (passB V.geometry P C)) ∧
      ∃ closed : ∀ p h, (passB V.geometry P C).Dom ((passA V.geometry P C).run p h),
        Nonempty (Roadmap.Cert ((passA V.geometry P C).comp (passB V.geometry P C) closed))) ∧
    (∀ (s : TStmt C) (σ : State C Γ), Prog.run σ s.intrinsic =
      .ok ⟨σ.withStorage (s.run σ.storage), List.prefix_refl _⟩) :=
  ⟨pipeline_correct V hg P C hf, fun s σ => s.run_intrinsic σ⟩

end Solidity.WordLevel
