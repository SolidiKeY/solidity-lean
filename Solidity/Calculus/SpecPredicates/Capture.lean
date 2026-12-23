import Solidity.Calculus.SpecPredicates.Reading

/-!
# The state a call reads

Where the arguments return (`Binding.Binds`) a call is its body in the state
they give (`Form.holds_inst`): substitution is state capture.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ Θ : Ctx}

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
