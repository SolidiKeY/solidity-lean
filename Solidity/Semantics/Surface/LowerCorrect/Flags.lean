import Solidity.Semantics.DeferredSource
import Solidity.Semantics.Surface.Lower

/-!
# The flags of a lowered loop: values, guards, assignments

What the conditions, guards and flag assignments of `Surface/Lower.lean` do
when run; the flags' declarations (`XLower.declFlags`) and the relation to the
surface run are not here.

* Conditions: `XLower.vnot_eval`, `vand_eval` (a halt only from an operand),
  `clear_eval`, `goOn_eval` (never a halt).
* Sequencing: `Prog.join_run_ok`, `Prog.join_run_error`, over
  `DeferredSource.join_run`.
* Guards: `XLower.guard_run`, `join_guard_run`.
* Assignments: `XLower.set_run`, `assign_run`, `get_set_flag`, `up_set`,
  `up_set_ne`; flags kept apart past pushed locals and in an inner loop
  (`ext_ne`, `Flags.not_mem_ext`, `not_mem_inner`).
* Heap growth: `Out.cat_assoc`, `Out.map_cat_cat`, `Out.drop_cat`.
-/

namespace Solidity

variable {C : Contract}

/-! ## Heap growth of outcomes -/

section Growth

variable {H : HTy} {Γ Γ₁ Γ₂ Γ₃ : Ctx}

/-- **Heap growth composes**: three outcomes in a row, grouped either way. -/
theorem Out.cat_assoc (a : Out C H Γ₁) (b : Out C a.st.H Γ₂) (c : Out C b.st.H Γ₃) :
    (a.cat b).cat c = a.cat (b.cat c) := rfl

/-- The same for results that may halt. -/
theorem Out.map_cat_cat (a : Out C H Γ₁) (b : Out C a.st.H Γ₂) (r : TRes (Out C b.st.H Γ₃)) :
    (r.map (Out.cat b)).map (Out.cat a) = r.map (Out.cat (a.cat b)) := by
  cases r <;> rfl

/-- A scope's end commutes with the growth before it. -/
theorem Out.drop_cat (e : Ext Γ₂ Γ₃) (a : Out C H Γ₁) (b : Out C a.st.H Γ₃) :
    (a.cat b).drop e = a.cat (b.drop e) := rfl

/-- An outcome that left state and heap alone adds nothing. -/
theorem Out.map_cat_refl (σ : State C Γ) (r : TRes (Out C σ.H Γ₁)) :
    r.map (Out.cat ⟨σ, List.prefix_refl _⟩) = r := by
  cases r <;> rfl

end Growth

/-! ## Joined sequences -/

section Join

variable {Γ Γ₁ Γ₂ : Ctx}

/-- **Joined sequences run one after the other**: the second from where the
first ended, the heap's growth carried. -/
theorem Prog.join_run_ok {P : Prog C Γ Γ₁} (Q : Prog C Γ₁ Γ₂) {σ : State C Γ} {o : Out C σ.H Γ₁}
    (h : P.run σ = .ok o) : (P.join Q).run σ = (Q.run o.st).map (Out.cat o) := by
  rw [DeferredSource.join_run, TRun.seq]
  simp only [Prog.run] at h ⊢
  rw [h]
  rfl

/-- A halt of the first is the halt of both. -/
theorem Prog.join_run_error {P : Prog C Γ Γ₁} (Q : Prog C Γ₁ Γ₂) {σ : State C Γ} {e : THalt}
    (h : P.run σ = .error e) : (P.join Q).run σ = .error e := by
  rw [DeferredSource.join_run, TRun.seq]
  simp only [Prog.run] at h
  rw [h]

end Join

/-! ## Locals past a scope -/

/-- A thinning past pushed locals thins what is left when they are popped. -/
theorem State.thin_trans_ofExt {Γ Δ : Ctx} (h : Thin Γ Δ) : {Δ' : Ctx} → (e : Ext Δ Δ') →
    (σ : State C Δ') → σ.thin (h.trans (Thin.ofExt e)) = (σ.drop e).thin h
  | _, .refl, _ => by rw [Thin.ofExt, Thin.trans]; rfl
  | _, .push e, σ => by
    rw [Thin.ofExt, Thin.trans]
    exact thin_trans_ofExt h e (σ.withEnv σ.env.2)

/-- A local read past two scopes. -/
theorem Idx.ext_trans {Γ Δ : Ctx} {t : LTy} (i : Idx Γ t) (a : Ext Γ Δ) {Δ' : Ctx}
    (b : Ext Δ Δ') : i.ext (a.trans b) = (i.ext a).ext b := by
  induction b with
  | refl => rfl
  | push _ ih => exact congrArg Idx.there ih

namespace XLower

variable {Γ Δ : Ctx}

/-! ## Conditions -/

/-- Reading a flag gives its value. -/
theorem flag_eval (i : Idx Γ (.val .bool)) (σ : State C Γ) :
    (flag i).evalT σ = .ok (TEnv.get i σ.env) := rfl

/-- `¬v` halts as `v` halts, else negates it. -/
theorem vnot_eval (v : Val C Γ .bool) (σ : State C Γ) :
    (vnot v).evalT σ = (v.evalT σ).map fun x => !boolT x := by
  simp only [vnot, Val.evalT]
  cases v.evalT σ <;> rfl

/-- `a ∧ b` halts as `a` halts, or as `b` where `a` holds, else conjoins them. -/
theorem vand_eval (a b : Val C Γ .bool) (σ : State C Γ) :
    (vand a b).evalT σ = a.evalT σ >>= fun x => if boolT x then b.evalT σ else .ok false := by
  simp only [vand, Val.evalT]
  cases a.evalT σ with
  | error => rfl
  | ok x => cases x with
    | false => rfl
    | true => cases b.evalT σ <;> rfl

theorem vnot_ok {v : Val C Γ .bool} {σ : State C Γ} {x : Bool} (h : v.evalT σ = .ok x) :
    (vnot v).evalT σ = .ok (!x) := by
  rw [vnot_eval, h]
  rfl

theorem vand_ok {a b : Val C Γ .bool} {σ : State C Γ} {x y : Bool} (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) : (vand a b).evalT σ = .ok (x && y) := by
  rw [vand_eval, ha, hb]
  cases x <;> rfl

/-- The flags of `f`. -/
def Flags.all (f : Flags Γ) : List (Idx Γ (.val .bool)) :=
  f.ret :: match f.loop with
    | none => []
    | some (b, k) => [b, k]

theorem Flags.ret_mem (f : Flags Γ) : f.ret ∈ f.all := List.mem_cons_self ..

theorem Flags.loop_mem {f : Flags Γ} {b k : Idx Γ (.val .bool)} (h : f.loop = some (b, k)) :
    b ∈ f.all ∧ k ∈ f.all := by
  simp [Flags.all, h]

/-- Whether a flag of `f` is set. -/
def Flags.up {H : HTy} (f : Flags Γ) (e : TEnv C H Γ) : Bool :=
  f.all.any fun i => boolT (TEnv.get i e)

/-- **`clear f` never halts**: it holds exactly when no flag of `f` is set. -/
theorem clear_eval (f : Flags Γ) (σ : State C Γ) : (clear f).evalT σ = .ok (!f.up σ.env) := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f
  · simp only [clear, vnot_ok (flag_eval r σ), Flags.up, Flags.all, List.any, Bool.or_false]
  · simp only [clear, vand_ok (vnot_ok (flag_eval r σ))
      (vand_ok (vnot_ok (flag_eval b σ)) (vnot_ok (flag_eval k σ))),
      Flags.up, Flags.all, List.any, Bool.or_false, Bool.not_or]

/-- **`goOn r b` never halts**: it holds exactly when neither flag is set. -/
theorem goOn_eval (r b : Idx Γ (.val .bool)) (σ : State C Γ) :
    (goOn r b).evalT σ = .ok (!boolT (TEnv.get r σ.env) && !boolT (TEnv.get b σ.env)) :=
  vand_ok (vnot_ok (flag_eval r σ)) (vnot_ok (flag_eval b σ))

theorem Flags.all_ext (f : Flags Γ) (h : Ext Γ Δ) : (f.ext h).all = f.all.map (·.ext h) := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f <;> rfl

theorem Flags.ext_trans (f : Flags Γ) (a : Ext Γ Δ) {Δ' : Ctx} (b : Ext Δ Δ') :
    f.ext (a.trans b) = (f.ext a).ext b := by
  obtain ⟨r, _ | ⟨x, k⟩⟩ := f <;> simp only [Flags.ext, Option.map, Idx.ext_trans]

/-- Environments that agree on the flags of `f` agree on whether one is set. -/
theorem Flags.up_congr {H H' : HTy} {f : Flags Γ} {e : TEnv C H Γ} {e' : TEnv C H' Γ}
    (h : ∀ j ∈ f.all, TEnv.get j e' = TEnv.get j e) : f.up e' = f.up e := by
  rw [Bool.eq_iff_iff]
  simp only [Flags.up, List.any_eq_true]
  exact ⟨fun ⟨j, hj, hv⟩ => ⟨j, hj, h j hj ▸ hv⟩, fun ⟨j, hj, hv⟩ => ⟨j, hj, (h j hj).symm ▸ hv⟩⟩

/-- Past pushed locals the flags read as after they are popped. -/
theorem Flags.up_ext {H : HTy} (f : Flags Γ) (h : Ext Γ Δ) (e : TEnv C H Δ) :
    (f.ext h).up e = f.up (TEnv.drop h e) := by
  simp only [Flags.up, Flags.all_ext, List.any_map, Function.comp_def, TEnv.get_ext_drop]

/-! ## Guards -/

theorem one_run {Γ' : Ctx} (s : Stmt C Γ Γ') (σ : State C Γ) : (one s).run σ = s.run σ := by
  show TRun.seq s.runR TRun.nil σ = s.runR σ
  unfold TRun.seq
  cases s.runR σ <;> rfl

/-- **A guard skips exactly when a flag is set**, the state unchanged;
otherwise it runs its program and pops its locals. -/
theorem guard_run (f : Flags Γ) (P : Prog C Γ Δ) (σ : State C Γ) :
    (guard f P).run σ = if f.up σ.env then .ok ⟨σ, List.prefix_refl _⟩
      else (P.run σ).map (Out.drop P.ext) := by
  rw [guard, one_run]
  show TRun.ite (clear f) P.ext P.runR _ TRun.nil σ = _
  rw [TRun.ite_eval, clear_eval]
  cases f.up σ.env <;> rfl

/-- A guarded rest after a statement that ended in `o`, as `XProg.lower`
writes it: left there when a flag is set, else run from there. -/
theorem join_guard_run {P : Prog C Γ Δ} {Δ' : Ctx} (f : Flags Δ) (Q : Prog C Δ Δ') {σ : State C Γ}
    {o : Out C σ.H Δ} (h : P.run σ = .ok o) :
    (P.join (guard f Q)).run σ = if f.up o.st.env then .ok o
      else (Q.run o.st).map fun q => o.cat (q.drop Q.ext) := by
  rw [Prog.join_run_ok _ h, guard_run]
  split
  · rfl
  · cases Q.run o.st <;> rfl

/-! ## Assignments -/

/-- A flag assigned the value of a condition that does not halt. -/
theorem assign_run (i : Idx Γ (.val .bool)) {v : Val C Γ .bool} {σ : State C Γ} {x : Bool}
    (h : v.evalT σ = .ok x) : (Stmt.assignLocal i v).run σ =
      .ok ⟨σ.setLocal (t := .val .bool) i x, List.prefix_refl _⟩ := by
  show TRun.assignLocal i v σ = _
  rw [TRun.assignLocal, h]
  rfl

/-- Setting a flag never halts, and grows no heap. -/
theorem set_run (i : Idx Γ (.val .bool)) (b : Bool) (σ : State C Γ) :
    (set i b).run σ = .ok ⟨σ.setLocal (t := .val .bool) i b, List.prefix_refl _⟩ :=
  assign_run i rfl

/-- What follows a flag set runs from the state with it set. -/
theorem set_cons_run (i : Idx Γ (.val .bool)) (b : Bool) (P : Prog C Γ Δ) (σ : State C Γ) :
    (Prog.cons (set i b) P).run σ = P.run (σ.setLocal (t := .val .bool) i b) :=
  (Prog.run_cons_ok (set_run i b σ)).trans
    (Out.map_cat_refl (σ.setLocal (t := .val .bool) i b) _)

/-- **A flag set**: it reads as set, and every other flag as before. -/
theorem get_set_flag (i : Idx Γ (.val .bool)) (b : Bool) (σ : State C Γ) :
    TEnv.get i (σ.setLocal (t := .val .bool) i b).env = b ∧
      ∀ j : Idx Γ (.val .bool), j ≠ i →
        TEnv.get j (σ.setLocal (t := .val .bool) i b).env = TEnv.get j σ.env :=
  ⟨TEnv.get_set (t := .val .bool) i b σ.env, fun j hj =>
    TEnv.get_set_ne (t := .val .bool) i j b σ.env fun hn => hj (Idx.toNat_inj j i hn.symm)⟩

/-- Once a flag of `f` is set, `f`'s guards skip. -/
theorem up_set {f : Flags Γ} {i : Idx Γ (.val .bool)} (hi : i ∈ f.all) (σ : State C Γ) :
    f.up (σ.setLocal (t := .val .bool) i true).env = true :=
  List.any_eq_true.2 ⟨i, hi, (get_set_flag i true σ).1⟩

/-- A local that is no flag of `f` leaves `f`. -/
theorem up_set_ne {f : Flags Γ} {i : Idx Γ (.val .bool)} (hi : i ∉ f.all) (b : Bool)
    (σ : State C Γ) : f.up (σ.setLocal (t := .val .bool) i b).env = f.up σ.env :=
  Flags.up_congr fun j hj => (get_set_flag i b σ).2 j fun e => hi (e ▸ hj)

/-! ## Flags kept apart -/

theorem ext_ne {t : LTy} {i j : Idx Γ t} (hij : i ≠ j) (h : Ext Γ Δ) : i.ext h ≠ j.ext h := by
  induction h with
  | refl => exact hij
  | push _ ih => exact fun he => ih (Idx.there.inj he)

/-- A local that is no flag of `f` is none past pushed locals. -/
theorem Flags.not_mem_ext {f : Flags Γ} {i : Idx Γ (.val .bool)} (hi : i ∉ f.all) (h : Ext Γ Δ) :
    i.ext h ∉ (f.ext h).all := by
  rw [Flags.all_ext, List.mem_map]
  exact fun ⟨j, hj, he⟩ => ext_ne (fun e : i = j => hi (e.symm ▸ hj)) h he.symm

/-- An enclosing loop's flag, not the `return` one, is no flag of an inner loop. -/
theorem not_mem_inner {f : Flags Δ} {j : Idx Δ (.val .bool)} (hj : j ≠ f.ret) :
    j.there.there.there ∉ (inner f).all := by
  simp [XLower.inner, Flags.all, hj]

end XLower

end Solidity

/-- info: 'Solidity.Out.map_cat_cat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.map_cat_cat
/-- info: 'Solidity.Prog.join_run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.join_run_ok
/-- info: 'Solidity.Prog.join_run_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.join_run_error
/-- info: 'Solidity.State.thin_trans_ofExt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_trans_ofExt
/-- info: 'Solidity.XLower.vnot_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.vnot_eval
/-- info: 'Solidity.XLower.vand_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.vand_eval
/-- info: 'Solidity.XLower.clear_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.clear_eval
/-- info: 'Solidity.XLower.goOn_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.goOn_eval
/-- info: 'Solidity.XLower.guard_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.guard_run
/-- info: 'Solidity.XLower.join_guard_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.join_guard_run
/-- info: 'Solidity.XLower.assign_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.assign_run
/-- info: 'Solidity.XLower.set_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.set_run
/-- info: 'Solidity.XLower.set_cons_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.set_cons_run
/-- info: 'Solidity.XLower.up_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.up_set
/-- info: 'Solidity.XLower.up_set_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.up_set_ne
/-- info: 'Solidity.Idx.ext_trans' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Idx.ext_trans
/-- info: 'Solidity.XLower.Flags.not_mem_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.Flags.not_mem_ext
/-- info: 'Solidity.XLower.not_mem_inner' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.not_mem_inner
/-- info: 'Solidity.XLower.get_set_flag' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.get_set_flag
