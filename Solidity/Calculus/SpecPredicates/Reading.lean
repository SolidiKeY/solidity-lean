import Solidity.Calculus.SpecPredicates.Syntax

/-!
# What a specification with predicate calls means

`Form.toFml` unfolds every call.  Its meaning is computed here without
unfolding (`Form.sem`): a call reads its body at the call's binding.

A term is read twice, as `holds` reads it: by the interpreter (`Tm.eval`,
`none` where it reverts) and in the Theory (`Tm.denote`, total).  A reading
(`Reading`) gives both for every local, so an argument that reverts is read
as its unfolded occurrences are, and unfolding is exact for every argument.
Where the arguments return (`Binding.Binds`) the call is its body in the
state they give (`Form.holds_inst`).
-/

namespace Solidity.SpecPred

open Solidity
open _root_.Solidity.Semantics (lookupBy)

variable {C : Contract} {Γ Δ Θ : Ctx}

/-! ## Readings -/

/-- A term's two readings over the memory typing `H`. -/
abbrev Rd (C : Contract) (H : HTy) (s : Srt) : Type := Option (s.Den C H) × s.TDen C

/-- A local's reading: its term's, a ledger itself. -/
@[reducible] def RdV (C : Contract) (H : HTy) : LTy → Type
  | .val p => Rd C H (.val p)
  | .alias R => Rd C H (.path (.ref R))
  | .mem R => Rd C H (.ident R)
  | .old => Rd C H .st
  | .oldNet => Ledger
  | .kint => Rd C H .kint

def RdE (C : Contract) (H : HTy) : Ctx → Type
  | [] => Unit
  | t :: Γ => RdV C H t × RdE C H Γ

def RdE.get {H : HTy} : {Γ : Ctx} → {t : LTy} → RdE C H Γ → Idx Γ t → RdV C H t
  | _, _, e, .here => e.1
  | _, _, e, .there i => RdE.get e.2 i

/-- A state as a formula reads it: the storage, the ledger, the locals. -/
structure Reading (C : Contract) (H : HTy) (Γ : Ctx) where
  st : Rd C H .st
  net : Ledger
  env : RdE C H Γ

/-- The part of a state no binding changes: memory, balance, transaction. -/
def base (σ : State C Γ) : State C [] :=
  { storage := Storage.init C, H := σ.H, heap := σ.heap, env := (), net := [],
    selfBalance := σ.selfBalance, tx := σ.tx }

section Rd

variable (b : State C [])

/-- `net(a)` on the ledger `l`. -/
def rdNet {H : HTy} (l : Ledger) (r : Rd C H (.val .uint)) : Rd C H .kint :=
  (r.1.bind (Tm.netOfT l), r.2.map fun n => (lookupBy n l).getD 0)

noncomputable def rd0 (R : Reading C b.H Γ) {s : Srt} : Op0 C s → Rd C b.H s
  | .storage => R.st
  | o => (o.eval b, o.denote b)

noncomputable def rd1 (R : Reading C b.H Γ) {a s : Srt} : Op1 C a s → Rd C b.H a → Rd C b.H s
  | .net, x => rdNet R.net x
  | .next, x => (Op2.nextIn.eval b R.st.1 x.1, Op2.nextIn.denote b R.st.1 x.1 R.st.2 x.2)
  | o, x => (o.eval b x.1, o.denote b x.2)

noncomputable def rd2 (R : Reading C b.H Γ) {a b' s : Srt} :
    Op2 C a b' s → Rd C b.H a → Rd C b.H b' → Rd C b.H s
  | .at it, x, y =>
    ((Op3.atIn it).eval b R.st.1 x.1 y.1, (Op3.atIn it).denote R.st.2 x.2 y.2)
  | o, x, y => (o.eval b x.1 y.1, o.denote b x.1 y.1 x.2 y.2)

/-- A term in a reading. -/
noncomputable def rd (R : Reading C b.H Γ) : {s : Srt} → Tm C Γ s → Rd C b.H s
  | _, .pvV i => R.env.get i
  | _, .pvP i => R.env.get i
  | _, .pvS i => R.env.get i
  | _, .pvI i => R.env.get i
  | _, .netOf i a => rdNet (R.env.get i) (rd R a)
  | _, .app0 o => rd0 b R o
  | _, .app1 o x => rd1 b R o (rd R x)
  | _, .app2 o x y => rd2 b R o (rd R x) (rd R y)
  | _, .app3 o x y z =>
    let x := rd R x; let y := rd R y; let z := rd R z
    (o.eval b x.1 y.1 z.1, o.denote x.2 y.2 z.2)
  | _, .pvZ i => R.env.get i

/-- An argument in a reading. -/
noncomputable def rdArg (R : Reading C b.H Γ) : {t : LTy} → Arg C Γ t → RdV C b.H t
  | _, .val t => rd b R t
  | _, .path p => rd b R p
  | _, .mref i => rd b R i
  | _, .store s => rd b R s
  | _, .net => R.net
  | _, .oldNet i => R.env.get i
  | _, .int t => rd b R t

noncomputable def rdArgs (R : Reading C b.H Γ) : {ps : Ctx} → ArgList C Γ ps → RdE C b.H ps
  | _, .nil => ()
  | _, .cons a as => (rdArg b R a, rdArgs R as)

/-- The reading a call's body gets. -/
noncomputable def Binding.rd (R : Reading C b.H Γ) (θ : Binding C Γ Δ) : Reading C b.H Δ :=
  ⟨SpecPred.rd b R θ.st, rdArg b R θ.net, rdArgs b R θ.args⟩

/-- A quantified value on top. -/
def Reading.push {H : HTy} (R : Reading C H Γ) {p : PrimTy} (v : p.Denote) :
    Reading C H (.val p :: Γ) :=
  ⟨R.st, R.net, ((some v, some v), R.env)⟩

/-- **The meaning of a specification**: a call's is its body's at the call's
binding. -/
def Form.sem : {Γ : Ctx} → Reading C b.H Γ → Form C Γ → Prop
  | _, _, .tt => True
  | _, R, .eq x y => (SpecPred.rd b R x).2 = (SpecPred.rd b R y).2
  | _, R, .wellFormed s => ∃ st, (SpecPred.rd b R s).1 = some st ∧ st.wtB = true
  | _, R, .not φ => ¬ φ.sem R
  | _, R, .and φ ψ => φ.sem R ∧ ψ.sem R
  | _, R, .imp φ ψ => φ.sem R → ψ.sem R
  | _, R, .all _ p φ => ∀ v : p.Denote, φ.sem (R.push v)
  | _, R, .call _ body θ => body.sem (θ.rd b R)

/-! ## A binding read through -/

variable {b}

theorem rdArgs_get (R : Reading C b.H Γ) : {ps : Ctx} → {t : LTy} → (as : ArgList C Γ ps) →
    (i : Idx ps t) → (rdArgs b R as).get i = rdArg b R (as.get i)
  | _, _, .cons _ _, .here => rfl
  | _, _, .cons _ as, .there i => rdArgs_get R as i

theorem rd_netAt (R : Reading C b.H Γ) (n : Arg C Γ .oldNet) (a : Tm C Γ (.val .uint)) :
    rd b R (n.netAt a) = rdNet (rdArg b R n) (rd b R a) := by
  cases n <;> rfl

theorem rd_inst1 (R : Reading C b.H Γ) (θ : Binding C Γ Δ) {a s : Srt} (o : Op1 C a s)
    (x : Tm C Γ a) : rd b R (inst1 θ o x) = rd1 b (θ.rd b R) o (rd b R x) := by
  cases o with
  | net => exact rd_netAt R θ.net x
  | next =>
    show rd b R (nextAt θ.st x) = _
    unfold nextAt
    split
    · rename_i h; simp only [rd1, Binding.rd, h]; rfl
    · rfl
  | _ => rfl

theorem rd_inst2 (R : Reading C b.H Γ) (θ : Binding C Γ Δ) {a c s : Srt} (o : Op2 C a c s)
    (x : Tm C Γ a) (y : Tm C Γ c) :
    rd b R (inst2 θ o x y) = rd2 b (θ.rd b R) o (rd b R x) (rd b R y) := by
  cases o with
  | «at» it =>
    show rd b R (indexAt it θ.st x y) = _
    unfold indexAt
    split
    · rename_i h; simp only [rd2, Binding.rd, h]; rfl
    · rfl
  | _ => rfl

/-- **A term under a binding reads as the term where the binding leads.** -/
theorem rd_inst (R : Reading C b.H Γ) (θ : Binding C Γ Δ) : {s : Srt} → (t : Tm C Δ s) →
    rd b R (instTm θ t) = rd b (θ.rd b R) t
  | _, .pvV i => by
    show rd b R (θ.args.get i).tmV = (rdArgs b R θ.args).get i
    rw [rdArgs_get]; cases θ.args.get i; rfl
  | _, .pvP i => by
    show rd b R (θ.args.get i).tmP = (rdArgs b R θ.args).get i
    rw [rdArgs_get]; cases θ.args.get i; rfl
  | _, .pvS i => by
    show rd b R (θ.args.get i).tmS = (rdArgs b R θ.args).get i
    rw [rdArgs_get]; cases θ.args.get i; rfl
  | _, .pvI i => by
    show rd b R (θ.args.get i).tmI = (rdArgs b R θ.args).get i
    rw [rdArgs_get]; cases θ.args.get i; rfl
  | _, .pvZ i => by
    show rd b R (θ.args.get i).tmZ = (rdArgs b R θ.args).get i
    rw [rdArgs_get]; cases θ.args.get i; rfl
  | _, .netOf i a => by
    show rd b R ((θ.args.get i).netAt (instTm θ a)) =
      rdNet ((rdArgs b R θ.args).get i) (rd b (θ.rd b R) a)
    rw [rd_netAt, rdArgs_get, rd_inst R θ a]
  | _, .app0 o => by cases o <;> rfl
  | _, .app1 o x => by
    show rd b R (inst1 θ o (instTm θ x)) = rd1 b (θ.rd b R) o (rd b (θ.rd b R) x)
    rw [rd_inst1, rd_inst R θ x]
  | _, .app2 o x y => by
    show rd b R (inst2 θ o (instTm θ x) (instTm θ y)) =
      rd2 b (θ.rd b R) o (rd b (θ.rd b R) x) (rd b (θ.rd b R) y)
    rw [rd_inst2, rd_inst R θ x, rd_inst R θ y]
  | _, .app3 o x y z => by
    simp only [instTm, rd, rd_inst R θ x, rd_inst R θ y, rd_inst R θ z]

theorem rdArg_inst (R : Reading C b.H Γ) (θ : Binding C Γ Δ) {t : LTy} (a : Arg C Δ t) :
    rdArg b R (a.inst θ) = rdArg b (θ.rd b R) a := by
  cases a with
  | net => rfl
  | oldNet i => exact (rdArgs_get R θ.args i).symm
  | _ => exact rd_inst R θ _

theorem rdArgs_map (R : Reading C b.H Γ) (θ : Binding C Γ Δ) : {ps : Ctx} →
    (as : ArgList C Δ ps) → rdArgs b R (as.map (Arg.inst θ)) = rdArgs b (θ.rd b R) as
  | _, .nil => rfl
  | _, .cons a as => Prod.ext (rdArg_inst R θ a) (rdArgs_map R θ as)

/-- **Bindings compose.** -/
theorem rd_comp (R : Reading C b.H Γ) (κ : Binding C Δ Θ) (θ : Binding C Γ Δ) :
    (κ.comp θ).rd b R = κ.rd b (θ.rd b R) := by
  simp only [Binding.rd, Binding.comp, rdArgs_map, rdArg_inst, rd_inst]

/-! ## Past a binder -/

/-- What `R` reads past its top local. -/
theorem rd_wk {t : LTy} (st : Rd C b.H .st) (n : Ledger) (e : RdE C b.H Γ) (v : RdV C b.H t) :
    {s : Srt} → (u : Tm C Γ s) →
    rd b (⟨st, n, (v, e)⟩ : Reading C b.H (t :: Γ)) (u.wk (.drop .refl)) = rd b ⟨st, n, e⟩ u
  | _, .pvV i | _, .pvP i | _, .pvS i | _, .pvI i | _, .pvZ i => by
    show RdE.get e (i.wk .refl) = RdE.get e i
    rw [Idx.wk_refl]
  | _, .netOf i a => by
    show rdNet (RdE.get e (i.wk .refl)) _ = rdNet (RdE.get e i) _
    rw [Idx.wk_refl, rd_wk st n e v a]
  | _, .app0 o => by cases o <;> rfl
  | _, .app1 o x => by
    show rd1 b _ o (rd b _ (x.wk _)) = rd1 b _ o (rd b _ x)
    rw [rd_wk st n e v x]; cases o <;> rfl
  | _, .app2 o x y => by
    show rd2 b _ o (rd b _ (x.wk _)) (rd b _ (y.wk _)) = rd2 b _ o (rd b _ x) (rd b _ y)
    rw [rd_wk st n e v x, rd_wk st n e v y]; cases o <;> rfl
  | _, .app3 o x y z => by
    simp only [Tm.wk_app3, rd, rd_wk st n e v x, rd_wk st n e v y, rd_wk st n e v z]

theorem rdArg_wk {t u : LTy} (R : Reading C b.H Γ) (v : RdV C b.H t) (a : Arg C Γ u) :
    rdArg b (⟨R.st, R.net, (v, R.env)⟩ : Reading C b.H (t :: Γ)) (a.wk (.drop .refl)) =
      rdArg b R a := by
  cases a with
  | net => rfl
  | oldNet i => show RdE.get R.env (i.wk .refl) = _; rw [Idx.wk_refl]; rfl
  | _ => exact rd_wk R.st R.net R.env v _

theorem rdArgs_wk {t : LTy} (R : Reading C b.H Γ) (v : RdV C b.H t) : {ps : Ctx} →
    (as : ArgList C Γ ps) →
    rdArgs b (⟨R.st, R.net, (v, R.env)⟩ : Reading C b.H (t :: Γ))
      (as.map (Arg.wk (.drop .refl))) = rdArgs b R as
  | _, .nil => rfl
  | _, .cons a as => Prod.ext (rdArg_wk R v a) (rdArgs_wk R v as)

/-- **No capture**: a binding under a quantifier reads its arguments outside it. -/
theorem rd_lift (R : Reading C b.H Γ) (θ : Binding C Γ Δ) {p : PrimTy} (v : p.Denote) :
    (θ.lift (t := .val p)).rd b (R.push v) = (θ.rd b R).push v := by
  have e : ∀ {ps : Ctx} (as : ArgList C Γ ps), rdArgs b (R.push v) _ = rdArgs b R as :=
    fun as => rdArgs_wk R (t := .val p) (some v, some v) as
  have s : rd b (R.push v) (θ.st.wk (.drop .refl)) = rd b R θ.st :=
    rd_wk (t := .val p) R.st R.net R.env (some v, some v) θ.st
  have n : rdArg b (R.push v) (θ.net.wk (.drop .refl)) = rdArg b R θ.net :=
    rdArg_wk (t := .val p) R (some v, some v) θ.net
  simp only [Binding.rd, Binding.lift, rdArgs, e, s, n]
  rfl

theorem rdArgs_vars (R : Reading C b.H Γ) : rdArgs b R (.vars Γ) = R.env := by
  obtain ⟨st, n, e⟩ := R
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    obtain ⟨v, e⟩ := e
    refine Prod.ext ?_ ((rdArgs_wk ⟨st, n, e⟩ v (.vars Γ)).trans (ih e))
    cases t <;> rfl

theorem rd_id (R : Reading C b.H Γ) : (Binding.id Γ).rd b R = R := by
  unfold Binding.rd Binding.id
  rw [rdArgs_vars]
  rfl

end Rd

/-! ## Specifications under a binding -/

/-- **A specification under a binding means the specification where the
binding leads**, its calls closed. -/
theorem Form.sem_inst {b : State C []} : {Γ Δ : Ctx} → (θ : Binding C Γ Δ) → (φ : Form C Δ) →
    (R : Reading C b.H Γ) → ((φ.inst θ).sem b R ↔ φ.sem b (θ.rd b R))
  | _, _, _, .tt, _ => Iff.rfl
  | _, _, θ, .eq x y, R => by simp only [Form.inst, Form.sem, rd_inst]
  | _, _, θ, .wellFormed s, R => by simp only [Form.inst, Form.sem, rd_inst]
  | _, _, θ, .not φ, R => not_congr (φ.sem_inst θ R)
  | _, _, θ, .and φ ψ, R => and_congr (φ.sem_inst θ R) (ψ.sem_inst θ R)
  | _, _, θ, .imp φ ψ, R => imp_congr (φ.sem_inst θ R) (ψ.sem_inst θ R)
  | _, _, θ, .all x p φ, R => forall_congr' fun v => by
    rw [φ.sem_inst θ.lift (R.push v), rd_lift]
  | _, _, θ, .call n body κ, R => by simp only [Form.inst, Form.sem, rd_comp]

/-! ## A state's reading -/

/-- A local's value as its term reads it. -/
def rdLocal {H : HTy} : (t : LTy) → t.TDenote C H → RdV C H t
  | .val _, v => (some v, some v)
  | .alias _, a => (a, match a with | some r => .ref r | none => .dangling _ .nil)
  | .mem _, r => ((r : Option (HRef H _)).map (·.id), ())
  | .old, w => (some w, Storage.obs w)
  | .oldNet, l => l
  | .kint, n => (some n, some n)

def rdEnv {H : HTy} : (Γ : Ctx) → TEnv C H Γ → RdE C H Γ
  | [], _ => ()
  | t :: Γ, e => (rdLocal t e.1, rdEnv Γ e.2)

/-- The reading of a state. -/
def Reading.of (σ : State C Γ) : Reading C (base σ).H Γ :=
  ⟨(some σ.storage, σ.storage.obs), σ.net, rdEnv Γ σ.env⟩

theorem rdEnv_get {H : HTy} : {Γ : Ctx} → {t : LTy} → (e : TEnv C H Γ) → (i : Idx Γ t) →
    (rdEnv Γ e).get i = rdLocal t (TEnv.get i e)
  | _, _, _, .here => rfl
  | _ :: _, _, e, .there i => rdEnv_get e.2 i

/-- **A state's reading reads a term as `holds` does.** -/
theorem rd_of (σ : State C Γ) : {s : Srt} → (t : Tm C Γ s) →
    rd (base σ) (.of σ) t = (t.eval σ, t.denote σ)
  | _, .pvV i | _, .pvS i | _, .pvI i | _, .pvZ i => rdEnv_get σ.env i
  | _, .pvP i => by
    refine (rdEnv_get σ.env i).trans ?_
    show _ = ((TEnv.get i σ.env : Option (SRef C _)), _)
    unfold rdLocal Tm.denote
    cases (TEnv.get i σ.env : Option (SRef C _)) <;> rfl
  | _, .netOf i a => by
    show rdNet ((rdEnv Γ σ.env).get i) (rd (base σ) (.of σ) a) = _
    rw [rdEnv_get, rd_of σ a]; rfl
  | _, .app0 o => by cases o <;> rfl
  | _, .app1 o x => by
    show rd1 (base σ) (.of σ) o (rd (base σ) (.of σ) x) = _
    rw [rd_of σ x, Tm.eval_app1]
    cases o <;> first
      | rfl
      | (refine Prod.ext ?_ rfl; cases x.eval σ <;> rfl)
  | _, .app2 o x y => by
    show rd2 (base σ) (.of σ) o (rd (base σ) (.of σ) x) (rd (base σ) (.of σ) y) = _
    rw [rd_of σ x, rd_of σ y, Tm.eval_app2]
    cases o with
    | copyMem =>
      have e : Op2.eval (base σ) .copyMem (x.eval σ) (y.eval σ) =
          Op2.eval σ.glob .copyMem (x.eval σ) (y.eval σ) := rfl
      simp only [rd2, Tm.denote, Op2.denote, e]
      cases Op2.eval σ.glob .copyMem (x.eval σ) (y.eval σ) <;> rfl
    | _ => first
      | rfl
      | (cases hx : x.eval σ <;> cases hy : y.eval σ <;>
          simp only [Tm.denote, hx, hy] <;> rfl)
  | _, .app3 o x y z => by
    show ((o.eval (base σ) _ _ _, o.denote _ _ _) : Rd C _ _) = _
    rw [rd_of σ x, rd_of σ y, rd_of σ z, Tm.eval_app3]
    cases o <;> rfl

/-- **The core formula under a binding means the specification where the
binding leads.** -/
theorem Form.holds_expand : {Δ : Ctx} → (φ : Form C Δ) → {Γ : Ctx} → (θ : Binding C Γ Δ) →
    (σ : State C Γ) → (holds σ (φ.expand θ) ↔ φ.sem (base σ) (θ.rd (base σ) (.of σ)))
  | _, .tt, _, _, _ => Iff.rfl
  | _, .eq x y, _, θ, σ => by
    show (instTm θ x).denote σ = (instTm θ y).denote σ ↔ _
    simp only [Form.sem, ← rd_inst, rd_of]
  | _, .wellFormed s, _, θ, σ => by
    show (∃ st, (instTm θ s).eval σ = some st ∧ st.wtB = true) ↔ _
    simp only [Form.sem, ← rd_inst, rd_of]
  | _, .not φ, _, θ, σ => not_congr (φ.holds_expand θ σ)
  | _, .and φ ψ, _, θ, σ => and_congr (φ.holds_expand θ σ) (ψ.holds_expand θ σ)
  | _, .imp φ ψ, _, θ, σ => imp_congr (φ.holds_expand θ σ) (ψ.holds_expand θ σ)
  | _, .all x p φ, _, θ, σ => forall_congr' fun v => by
    refine (φ.holds_expand θ.lift (σ.push (t := .val p) v)).trans ?_
    have e : (θ.lift (t := .val p)).rd (base σ) ((Reading.of σ).push v) = _ :=
      rd_lift (Reading.of σ) θ v
    exact iff_of_eq (congrArg (Form.sem (base σ) · φ) e)
  | _, .call n body κ, _, θ, σ => by
    refine (body.holds_expand (κ.comp θ) σ).trans ?_
    rw [rd_comp]; rfl

theorem Form.holds_toFml (φ : Form C Γ) (σ : State C Γ) :
    holds σ φ.toFml ↔ φ.sem (base σ) (.of σ) := by
  rw [Form.toFml, φ.holds_expand, rd_id]

/-- **Unfolding is exact**, whatever the arguments: no definedness premise. -/
theorem Pred.holds_unfold {ps : Ctx} (P : Pred C ps) (θ : Binding C Γ ps) (σ : State C Γ) :
    holds σ (P.call θ).toFml ↔ holds σ (P.unfold θ).toFml := by
  rw [Form.holds_toFml, Form.holds_toFml, Pred.unfold, Form.sem_inst]; rfl

/-! ## Where the arguments return: the state a call reads -/

/-- The argument `a` returns the value `v` in `σ`. -/
def Arg.Is (σ : State C Γ) : {t : LTy} → Arg C Γ t → t.TDenote C σ.H → Prop
  | _, .val t, v => t.eval σ = some v
  | _, .path p, v => ∃ r, v = some r ∧ p.eval σ = some r
  | _, .mref i, v => ∃ r : HRef σ.H _, v = some r ∧ i.eval σ = some r.id
  | _, .store s, w => s.eval σ = some w
  | _, .net, l => l = σ.net
  | _, .oldNet i, l => l = TEnv.get i σ.env
  | _, .int t, n => t.eval σ = some n

def ArgList.Are (σ : State C Γ) : {ps : Ctx} → ArgList C Γ ps → TEnv C σ.H ps → Prop
  | _, .nil, _ => True
  | _, .cons a as, e => a.Is σ e.1 ∧ as.Are σ e.2

/-- The state a call's body runs over: the caller's, with the storage `st`,
the ledger `n` and the locals `e` in place of its own. -/
def frame (σ : State C Γ) (st : Storage C) (n : Ledger) (e : TEnv C σ.H Δ) : State C Δ :=
  { σ with storage := st, net := n, env := e }

/-- The binding returns in `σ`: the storage `st`, the ledger `n` and the
arguments' values `e`. -/
def Binding.Binds (θ : Binding C Γ Δ) (σ : State C Γ) (st : Storage C) (n : Ledger)
    (e : TEnv C σ.H Δ) : Prop :=
  θ.st.eval σ = some st ∧ θ.net.Is σ n ∧ θ.args.Are σ e

theorem rdArg_of_is (σ : State C Γ) {t : LTy} (a : Arg C Γ t) {v : t.TDenote C σ.H}
    (h : a.Is σ v) : rdArg (base σ) (.of σ) a = rdLocal t v := by
  cases a with
  | val t =>
    exact (rd_of σ t).trans (Prod.ext h (Tm.denote_eval σ t _ h))
  | path p =>
    obtain ⟨r, rfl, h⟩ := h
    exact (rd_of σ p).trans (Prod.ext h (Tm.denote_eval σ p _ h))
  | mref i =>
    obtain ⟨r, rfl, h⟩ := h
    exact (rd_of σ i).trans (Prod.ext h rfl)
  | store s => exact (rd_of σ s).trans (Prod.ext h (Tm.denote_eval σ s _ h))
  | net => exact Eq.symm h
  | oldNet i => exact (rdEnv_get σ.env i).trans (Eq.symm h)
  | int t => exact (rd_of σ t).trans (Prod.ext h (Tm.denote_eval σ t _ h))

theorem rdArgs_of_are (σ : State C Γ) : {ps : Ctx} → (as : ArgList C Γ ps) →
    {e : TEnv C σ.H ps} → as.Are σ e → rdArgs (base σ) (.of σ) as = rdEnv ps e
  | _, .nil, _, _ => rfl
  | _, .cons a as, _, h => Prod.ext (rdArg_of_is σ a h.1) (rdArgs_of_are σ as h.2)

theorem Binding.Binds.rd {θ : Binding C Γ Δ} {σ : State C Γ} {st : Storage C} {n : Ledger}
    {e : TEnv C σ.H Δ} (h : θ.Binds σ st n e) :
    θ.rd (base σ) (.of σ) = Reading.of (frame σ st n e) := by
  have hs : SpecPred.rd (base σ) (.of σ) θ.st = (some st, st.obs) :=
    (rd_of σ θ.st).trans (Prod.ext h.1 (Tm.denote_eval σ θ.st _ h.1))
  have hn : rdArg (base σ) (.of σ) θ.net = n := rdArg_of_is σ θ.net h.2.1
  unfold Binding.rd
  rw [hs, hn, rdArgs_of_are σ θ.args h.2.2]
  rfl

/-- **Substitution is state capture**: where the binding returns, a
specification under it holds exactly where the specification holds in the
state it returns. -/
theorem Form.holds_inst {θ : Binding C Γ Δ} {σ : State C Γ} {st : Storage C} {n : Ledger}
    {e : TEnv C σ.H Δ} (h : θ.Binds σ st n e) (φ : Form C Δ) :
    holds σ (φ.inst θ).toFml ↔ holds (frame σ st n e) φ.toFml := by
  rw [Form.holds_toFml, Form.sem_inst, h.rd]
  exact (φ.holds_toFml (frame σ st n e)).symm

/-- **`\old(φ)`** is `φ` with the snapshots as storage and ledger, the locals
unchanged, whatever they hold. -/
theorem Form.holds_old (φ : Form C Γ) (s : Idx Γ .old) (n : Idx Γ .oldNet) (σ : State C Γ) :
    holds σ (φ.inst (.old s n)).toFml ↔
      holds (frame σ (TEnv.get s σ.env) (TEnv.get n σ.env) σ.env) φ.toFml := by
  have hs : SpecPred.rd (base σ) (.of σ) (.pvS s) = _ := rd_of σ (.pvS s)
  have hn : rdArg (base σ) (.of σ) (.oldNet n) = _ := rdArg_of_is σ (.oldNet n) rfl
  have : Binding.rd (base σ) (.of σ) (.old s n) =
      Reading.of (frame σ (TEnv.get s σ.env) (TEnv.get n σ.env) σ.env) := by
    unfold Binding.rd Binding.old
    rw [hs, hn, rdArgs_vars]
    rfl
  rw [Form.holds_toFml, Form.sem_inst, this]
  exact (φ.holds_toFml (frame σ (TEnv.get s σ.env) (TEnv.get n σ.env) σ.env)).symm

/-- A call where its binding returns is its body in the state it returns. -/
theorem Pred.holds_call {ps : Ctx} (P : Pred C ps) {θ : Binding C Γ ps} {σ : State C Γ}
    {st : Storage C} {n : Ledger} {e : TEnv C σ.H ps} (h : θ.Binds σ st n e) :
    holds σ (P.call θ).toFml ↔ holds (frame σ st n e) P.body.toFml :=
  (P.holds_unfold θ σ).trans (Form.holds_inst h P.body)

end Solidity.SpecPred
