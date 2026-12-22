import Solidity.Calculus.SpecPredicates.Reading
import Solidity.Calculus.TermEq

/-!
# Folding, unfolding, lemmas and updates on closed predicate calls

* `SpecTaclet`: the rewrites `predUnfold`, `predFold` and `lemmaRewrite`, at
  any position of a specification (`Ctxt`), quantifiers included.
  `FCtxt.fill_congr` carries them to any position of a core formula, so also
  under updates and programs.
* `Form.unfoldAt?`, `Form.foldAt?`: the rewrites as functions, which check
  their input and refuse any other.
* `useLemma`: a proved `Lemma` at a call's arguments, with KeY's contract
  branches ("Pre", "Post") and one that the arguments return.
* `applyOnPred`: an update in front of a specification goes into the calls'
  bindings, KeY's `applyOnRigidFormula`; the calls stay closed.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ Θ : Ctx}

/-! ## Rewriting at a position -/

/-- Equivalent specifications are so at any position. -/
theorem Ctxt.fill_congr {φ ψ : Form C Δ}
    (h : ∀ σ : State C Δ, holds σ φ.toFml ↔ holds σ ψ.toFml) : {Γ : Ctx} → (K : Ctxt C Δ Γ) →
    (σ : State C Γ) → (holds σ (K.fill φ).toFml ↔ holds σ (K.fill ψ).toFml)
  | _, .here, σ => h σ
  | _, .not K, σ => not_congr (K.fill_congr h σ)
  | _, .andL K _, σ => and_congr (K.fill_congr h σ) Iff.rfl
  | _, .andR _ K, σ => and_congr Iff.rfl (K.fill_congr h σ)
  | _, .impL K _, σ => imp_congr (K.fill_congr h σ) Iff.rfl
  | _, .impR _ K, σ => imp_congr Iff.rfl (K.fill_congr h σ)
  | _, .all _ p K, σ => forall_congr' fun v => K.fill_congr h (σ.push (t := .val p) v)

theorem afterT_congr {m : Modality} {σ : State C Γ} {U : Upd C Γ Δ} {p q : State C Δ → Prop}
    (h : ∀ τ, p τ ↔ q τ) : U.afterT m σ p ↔ U.afterT m σ q :=
  ⟨fun hp => Upd.afterT_imp hp fun τ => (h τ).1, fun hq => Upd.afterT_imp hq fun τ => (h τ).2⟩

theorem afterRunTR_congr {α : Type} {m : Modality} {p q : α → Prop} {r : TRes α}
    (h : ∀ a, p a ↔ q a) : m.afterRunTR p r ↔ m.afterRunTR q r := by
  cases r with
  | error _ => exact Iff.rfl
  | ok a => exact and_congr (h a) Iff.rfl

/-- Equivalent formulas are so at any position of a core formula, under
updates and programs too. -/
theorem FCtxt.fill_congr {φ ψ : Fml C Δ} (h : ∀ σ : State C Δ, holds σ φ ↔ holds σ ψ) :
    {Γ : Ctx} → (K : FCtxt C Δ Γ) → (σ : State C Γ) →
    (holds σ (K.fill φ) ↔ holds σ (K.fill ψ))
  | _, .here, σ => h σ
  | _, .not K, σ => not_congr (K.fill_congr h σ)
  | _, .andL K _, σ => and_congr (K.fill_congr h σ) Iff.rfl
  | _, .andR _ K, σ => and_congr Iff.rfl (K.fill_congr h σ)
  | _, .impL K _, σ => imp_congr (K.fill_congr h σ) Iff.rfl
  | _, .impR _ K, σ => imp_congr Iff.rfl (K.fill_congr h σ)
  | _, .upd _ _ K, _ => afterT_congr (K.fill_congr h)
  | _, .modal _ _ _ K, _ => afterRunTR_congr (K.fill_congr h)
  | _, .havoc K, σ =>
    forall_congr' fun st => forall_congr' fun nt => forall_congr' fun sb =>
      K.fill_congr h (σ.havoc st nt sb)
  | _, .all _ p K, σ => forall_congr' fun v => K.fill_congr h (σ.push (t := .val p) v)
  | _, .bind _ _ _ K, σ => forall_congr' fun v => K.fill_congr h (σ.push v)
  | _, .anon xs K, σ => forall_congr' fun b => K.fill_congr h (σ.anon xs b)
  | _, .allocAll _ R K, σ => forall_congr' fun o =>
      K.fill_congr h ((σ.alloc o).1.push (t := .mem R) (some (σ.alloc o).2))
  | _, .grow K, σ => forall_congr' fun g => imp_congr Iff.rfl (K.fill_congr h (σ.adopt g).1)

/-- A specification has no program, whatever its closed calls stand for, so
the leaf rule `Proves.closeValid` applies to it. -/
theorem Form.expand_modalFree : {Δ : Ctx} → (φ : Form C Δ) → {Γ : Ctx} → (θ : Binding C Γ Δ) →
    (φ.expand θ).modalFree = true
  | _, .tt, _, _ | _, .eq _ _, _, _ | _, .wellFormed _, _, _ => rfl
  | _, .not φ, _, θ => φ.expand_modalFree θ
  | _, .and φ ψ, _, θ | _, .imp φ ψ, _, θ =>
    Bool.and_eq_true_iff.2 ⟨φ.expand_modalFree θ, ψ.expand_modalFree θ⟩
  | _, .all _ _ φ, _, θ => φ.expand_modalFree θ.lift
  | _, .call _ b κ, _, θ => b.expand_modalFree (κ.comp θ)

theorem Form.toFml_modalFree (φ : Form C Γ) : φ.toFml.modalFree = true := φ.expand_modalFree _

/-! ## Bindings that always return -/

/-- A unary symbol that returns where its argument does, a member, a ledger
entry or a cast. -/
def total1 {a s : Srt} : Op1 C a s → Bool
  | .net | .toInt | .field _ => true
  | _ => false

theorem total1_eval (g : State C []) {a s : Srt} (o : Op1 C a s) (h : total1 o = true)
    (v : a.Den C g.H) : ∃ w, o.eval g (some v) = some w := by
  rw [Op1.eval_eq_evalM]
  cases o <;> first | exact Bool.noConfusion h | exact ⟨_, rfl⟩

/-- A term that returns in every state: a value local, a constant (a literal,
`msg.sender`, a state variable's path, `storage`), a member of such a path,
a ledger entry.  A check, not a decision: any other term, a storage read or
arithmetic too, is refused though it may always return. -/
def returnsB : {s : Srt} → Tm C Γ s → Bool
  | _, .pvV _ | _, .pvS _ | _, .pvZ _ | _, .app0 _ => true
  | _, .netOf _ a => returnsB a
  | _, .app1 o x => total1 o && returnsB x
  | _, .pvP _ | _, .pvI _ | _, .app2 .. | _, .app3 .. => false

theorem returnsB_eval (σ : State C Γ) {s : Srt} (t : Tm C Γ s) (h : returnsB t = true) :
    ∃ v, t.eval σ = some v := by
  induction t with
  | pvV _ | pvS _ | pvZ _ => exact ⟨_, rfl⟩
  | app0 o => rw [Tm.eval_app0, Op0.eval_eq_evalM]; cases o <;> exact ⟨_, rfl⟩
  | netOf i a ih =>
    obtain ⟨v, hv⟩ := ih h
    exact ⟨_, by show (a.eval σ).bind _ = _; rw [hv]; rfl⟩
  | app1 o x ih =>
    obtain ⟨ho, hx⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨v, hv⟩ := ih hx
    rw [Tm.eval_app1, hv]
    exact total1_eval σ.glob o ho v
  | _ => cases h

def Arg.returnsB : {t : LTy} → Arg C Γ t → Bool
  | _, .val t => SpecPred.returnsB t
  | _, .path p => SpecPred.returnsB p
  | _, .mref _ => false
  | _, .store s => SpecPred.returnsB s
  | _, .net | _, .oldNet _ => true
  | _, .int t => SpecPred.returnsB t

def ArgList.returnsB : {ps : Ctx} → ArgList C Γ ps → Bool
  | _, .nil => true
  | _, .cons a as => a.returnsB && as.returnsB

/-- The binding returns in every state, read off its terms. -/
def Binding.returnsB (θ : Binding C Γ Δ) : Bool :=
  SpecPred.returnsB θ.st && θ.args.returnsB

theorem Arg.returnsB_is (σ : State C Γ) {t : LTy} (a : Arg C Γ t) (h : a.returnsB = true) :
    ∃ v, a.Is σ v := by
  cases a with
  | mref _ => cases h
  | net | oldNet _ => exact ⟨_, rfl⟩
  | path p => obtain ⟨r, hr⟩ := returnsB_eval σ p h; exact ⟨some r, r, rfl, hr⟩
  | _ => exact returnsB_eval σ _ h

theorem ArgList.returnsB_are (σ : State C Γ) : {ps : Ctx} → (as : ArgList C Γ ps) →
    as.returnsB = true → ∃ e, as.Are σ e
  | _, .nil, _ => ⟨(), trivial⟩
  | _, .cons a as, h => by
    obtain ⟨ha, has⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨v, hv⟩ := a.returnsB_is σ ha
    obtain ⟨e, he⟩ := as.returnsB_are σ has
    exact ⟨(v, e), hv, he⟩

theorem Binding.returnsB_binds {θ : Binding C Γ Δ} (h : θ.returnsB = true) (σ : State C Γ) :
    ∃ st n e, θ.Binds σ st n e := by
  obtain ⟨hs, ha⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨st, hst⟩ := returnsB_eval σ θ.st hs
  obtain ⟨n, hn⟩ : ∃ n, θ.net.Is σ n := by cases θ.net <;> exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := θ.args.returnsB_are σ ha
  exact ⟨st, n, e, hst, hn, he⟩

/-! ## The rewrites -/

/-- **The rewrites on predicate calls**, `find ⇝ replacewith` at a position
`K` (Lean only; the shape is KeY's rewrite taclet for an observer's
definition).  Each is an equivalence (`SpecTaclet.sound`), so it applies on
either side of a sequent. -/
inductive SpecTaclet (C : Contract) : {Γ : Ctx} → Form C Γ → Form C Γ → Prop where
  /-- `P(args) ⇝ body[args]`, Dafny's `reveal P()`: one step. -/
  | predUnfold {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps) :
      SpecTaclet C (K.fill (P.call θ)) (K.fill (P.unfold θ))
  /-- `body[args] ⇝ P(args)`. -/
  | predFold {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps) :
      SpecTaclet C (K.fill (P.unfold θ)) (K.fill (P.call θ))
  /-- `l[args] ⇝ r[args]` for a proved equivalence `l ↔ r`, which is
  proved for values: `returns` owes that the arguments have one in every
  state (`Binding.returnsB_binds` where `returnsB` checks it).  An argument
  that may revert goes through `useLemma`. -/
  | lemmaRewrite {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (l r : Form C ps) (θ : Binding C Δ ps)
      (proved : ∀ σ : State C ps, holds σ l.toFml ↔ holds σ r.toFml)
      (returns : ∀ σ : State C Δ, ∃ st n e, θ.Binds σ st n e) :
      SpecTaclet C (K.fill (l.inst θ)) (K.fill (r.inst θ))

theorem SpecTaclet.sound {φ ψ : Form C Γ} (r : SpecTaclet C φ ψ) (σ : State C Γ) :
    holds σ φ.toFml ↔ holds σ ψ.toFml := by
  cases r with
  | predUnfold K P θ => exact K.fill_congr (P.holds_unfold θ) σ
  | predFold K P θ => exact K.fill_congr (fun τ => (P.holds_unfold θ τ).symm) σ
  | lemmaRewrite K l r θ h hθ =>
    refine K.fill_congr (fun τ => ?_) σ
    obtain ⟨st, n, e, hb⟩ := hθ τ
    exact (Form.holds_inst hb l).trans ((h _).trans (Form.holds_inst hb r).symm)

/-! ## The rewrites, computed and checked -/

section DecEq

instance {s : Srt} : DecidableEq (Tm C Γ s) := fun t u =>
  decidable_of_iff (t.beqR u = true) ⟨Tm.eq_of_beqR, fun h => h ▸ t.beqR_self⟩

deriving instance DecidableEq for Arg
deriving instance DecidableEq for ArgList
deriving instance DecidableEq for Binding
deriving instance DecidableEq for Form

end DecEq

/-- A position as a path: `0` the first part of a connective or the only
one, `1` the second. -/
def Ctxt.pos : {Γ : Ctx} → Ctxt C Δ Γ → List Nat
  | _, .here => []
  | _, .not K | _, .andL K _ | _, .impL K _ | _, .all _ _ K => 0 :: K.pos
  | _, .andR _ K | _, .impR _ K => 1 :: K.pos

/-- What stands at a path, and the position it stands at. -/
def Form.at? : List Nat → {Γ : Ctx} → Form C Γ → Option ((Δ : Ctx) × Ctxt C Δ Γ × Form C Δ)
  | [], Γ, φ => some ⟨Γ, .here, φ⟩
  | 0 :: p, _, .not φ => (φ.at? p).map fun x => ⟨x.1, .not x.2.1, x.2.2⟩
  | 0 :: p, _, .and φ ψ => (φ.at? p).map fun x => ⟨x.1, .andL x.2.1 ψ, x.2.2⟩
  | 1 :: p, _, .and φ ψ => (ψ.at? p).map fun x => ⟨x.1, .andR φ x.2.1, x.2.2⟩
  | 0 :: p, _, .imp φ ψ => (φ.at? p).map fun x => ⟨x.1, .impL x.2.1 ψ, x.2.2⟩
  | 1 :: p, _, .imp φ ψ => (ψ.at? p).map fun x => ⟨x.1, .impR φ x.2.1, x.2.2⟩
  | 0 :: p, _, .all x q φ => (φ.at? p).map fun y => ⟨y.1, .all x q y.2.1, y.2.2⟩
  | _, _, _ => none

theorem Form.at?_fill : {p : List Nat} → {Γ : Ctx} → {φ : Form C Γ} →
    {x : (Δ : Ctx) × Ctxt C Δ Γ × Form C Δ} → φ.at? p = some x →
    x.2.1.fill x.2.2 = φ ∧ x.2.1.pos = p := by
  intro p
  induction p with
  | nil => intro Γ φ x h; simp only [Form.at?, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | cons d p ih =>
    intro Γ φ x h
    rcases d with _ | _ | d <;> cases φ <;>
      simp only [Form.at?, Option.map_eq_some_iff, reduceCtorEq] at h <;>
      · obtain ⟨y, hy, rfl⟩ := h
        obtain ⟨h₁, h₂⟩ := ih hy
        exact ⟨by simp only [Ctxt.fill, h₁], by simp only [Ctxt.pos, h₂]⟩

theorem Ctxt.at?_pos (φ : Form C Δ) : {Γ : Ctx} → (K : Ctxt C Δ Γ) →
    (K.fill φ).at? K.pos = some ⟨Δ, K, φ⟩
  | _, .here => rfl
  | _, .not K | _, .andL K _ | _, .andR _ K | _, .impL K _ | _, .impR _ K | _, .all _ _ K => by
    simp only [Ctxt.fill, Ctxt.pos, Form.at?, K.at?_pos φ, Option.map_some]

/-- Unfold the call at a path; refused where no call stands there. -/
def Form.unfoldAt? (p : List Nat) (φ : Form C Γ) : Option (Form C Γ) :=
  match φ.at? p with
  | some ⟨_, K, .call n body θ⟩ => some (K.fill (Pred.unfold ⟨n, body⟩ θ))
  | _ => none

/-- Fold what stands at a path to `P(θ)`; refused where it is not `P`'s body
at `θ`, compared as syntax. -/
def Form.foldAt? {ps : Ctx} (p : List Nat) (P : Pred C ps) (θ : Binding C Δ ps) (φ : Form C Γ) :
    Option (Form C Γ) :=
  match φ.at? p with
  | some ⟨Δ', K, χ⟩ =>
    if h : Δ' = Δ then
      if h ▸ χ = P.unfold θ then some (K.fill (h ▸ P.call θ)) else none
    else none
  | none => none

theorem Form.unfoldAt?_iff {p : List Nat} {φ ψ : Form C Γ} :
    φ.unfoldAt? p = some ψ ↔ ∃ (Δ ps : Ctx) (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps),
      K.pos = p ∧ φ = K.fill (P.call θ) ∧ ψ = K.fill (P.unfold θ) := by
  constructor
  · intro h
    unfold Form.unfoldAt? at h
    split at h
    · rename_i Δ K ps n body θ hx
      obtain ⟨h₁, h₂⟩ := Form.at?_fill hx
      exact ⟨Δ, ps, K, ⟨n, body⟩, θ, h₂, h₁.symm, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨Δ, ps, K, P, θ, rfl, rfl, rfl⟩
    simp only [Form.unfoldAt?, K.at?_pos, Pred.call]

theorem Form.foldAt?_iff {ps : Ctx} {p : List Nat} {P : Pred C ps} {θ : Binding C Δ ps}
    {φ ψ : Form C Γ} :
    φ.foldAt? p P θ = some ψ ↔ ∃ K : Ctxt C Δ Γ,
      K.pos = p ∧ φ = K.fill (P.unfold θ) ∧ ψ = K.fill (P.call θ) := by
  constructor
  · intro h
    unfold Form.foldAt? at h
    split at h
    · rename_i Δ' K χ hx
      obtain ⟨h₁, h₂⟩ := Form.at?_fill hx
      split at h
      · rename_i e; subst e
        split at h
        · rename_i e
          have e : χ = P.unfold θ := e
          subst e
          exact ⟨K, h₂, h₁.symm, (Option.some.inj h).symm⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨K, rfl, rfl, rfl⟩
    simp only [Form.foldAt?, K.at?_pos, dif_pos, if_true]

/-! ## Lemmas -/

/-- **A proved lemma**: `lemma name(ps) requires R ensures E`.  Its
statement may leave the predicates it names closed. -/
structure Lemma (C : Contract) (ps : Ctx) where
  name : String
  requires : Form C ps
  ensures : Form C ps
  proved : ∀ σ : State C ps, holds σ requires.toFml → holds σ ensures.toFml

/-- What sets a parameter to its argument.  A ledger always returns. -/
def Arg.rhs : {t : LTy} → Arg C Γ t → Rhs C Γ t
  | _, .val t => .val t
  | _, .path p => .path p
  | _, .mref i => .mref i
  | _, .store s => .store s
  | _, .net | _, .oldNet _ => .saveNet
  | _, .int t => .zint t

def ArgList.upd : {ps : Ctx} → ArgList C Γ ps → Upd C Γ (ps ++ Γ)
  | _, .nil => .nil
  | _, .cons a as => .decl as.upd (.user "arg") a.rhs

/-- `⟨params := args ‖ storage := st⟩ true`: the binding returns, as a core
formula (`¬ [ … ] false`, which also refuses an update out of gas). -/
def Binding.returnsF (θ : Binding C Γ Δ) : Fml C Γ :=
  .not (.upd .box (.snoc θ.args.upd (.storage θ.st)) .ff)

/-! ## Where an update of the storage and the locals lands -/

/-- The storage an update leaves, where it changes no other global part. -/
def stOf : {Δ : Ctx} → Upd C Γ Δ → Option (Tm C Γ .st)
  | _, .nil => some (.app0 .storage)
  | _, .snoc U (.local _ _) => stOf U
  | _, .snoc U (.storage s) => (stOf U).map fun _ => s
  | _, .snoc _ _ => none
  | _, .decl U _ _ => stOf U
  | _, .pop U _ => stOf U
  | _, .drop U _ => stOf U

theorem glob_of_stOf (σ : State C Γ) : {Δ : Ctx} → (U : Upd C Γ Δ) → {S : Tm C Γ .st} →
    {g : GlobT C σ.H} → stOf U = some S → U.globT σ = some g →
    ∃ st, S.eval σ = some st ∧ g.1 = { σ.glob with storage := st }
  | _, .nil, _, _, hS, hg => by cases hS; cases hg; exact ⟨σ.storage, rfl, rfl⟩
  | _, .snoc U (.local i r), S, g, hS, hg => by
    obtain ⟨g₀, h₀, h⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some g from hg)
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 (show (r.eval σ).bind _ = some g from h)
    cases h
    exact glob_of_stOf σ U hS h₀
  | _, .snoc U (.storage s), S, g, hS, hg => by
    obtain ⟨S₀, h₁, rfl⟩ := Option.map_eq_some_iff.1 (show (stOf U).map _ = some S from hS)
    obtain ⟨g₀, h₀, h⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some g from hg)
    obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.1 (show (s.eval σ).bind _ = some g from h)
    cases h
    obtain ⟨_, _, e⟩ := glob_of_stOf σ U h₁ h₀
    exact ⟨st, hst, by show { g₀.1 with storage := st } = _; rw [e]⟩
  | _, .snoc _ (.memory _), _, _, hS, _ | _, .snoc _ (.selfBalance ..), _, _, hS, _
  | _, .snoc _ (.net ..), _, _, hS, _ | _, .snoc _ (.pay ..), _, _, hS, _
  | _, .snoc _ (.netMt ..), _, _, hS, _ | _, .snoc _ (.setBalance _), _, _, hS, _ => nomatch hS
  | _, .decl U _ r, S, g, hS, hg => by
    obtain ⟨g₀, h₀, h⟩ := Option.bind_eq_some_iff.1 (show (U.globT σ).bind _ = some g from hg)
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact glob_of_stOf σ U hS h₀
  | _, .pop U _, _, _, hS, hg => glob_of_stOf σ U hS hg
  | _, .drop U _, _, _, hS, hg => glob_of_stOf σ U hS hg

/-- Such an update lands on the state it is applied in, with another storage
and other locals. -/
theorem lands_frame {σ : State C Γ} {U : Upd C Γ Δ} {S : Tm C Γ .st} {g : GlobT C σ.H}
    {σ' : State C Δ} (hS : stOf U = some S) (hL : U.Lands σ g σ') :
    ∃ (st : Storage C) (e : TEnv C σ.H Δ), S.eval σ = some st ∧ σ' = frame σ st σ.net e := by
  obtain ⟨st, hst, hg⟩ := glob_of_stOf σ U hS hL.1
  have h := hL.2.1.trans hg
  clear hL hg hS
  obtain ⟨s, H, hp, e, n, sb, tx⟩ := σ
  obtain ⟨s', H', hp', e', n', sb', tx'⟩ := σ'
  simp only [State.glob, State.mk.injEq] at h
  obtain ⟨rfl, rfl, h, -, rfl, rfl, rfl⟩ := h
  cases h
  exact ⟨_, e', hst, rfl⟩

/-! ### The binding's formula -/

theorem Arg.is_of_rhs {σ : State C Γ} {t : LTy} (a : Arg C Γ t) {v : t.TDenote C σ.H}
    (h : a.rhs.eval σ = some (LTy.VDen.ofT t v)) : ∃ v, a.Is σ v := by
  cases a with
  | net | oldNet _ => exact ⟨_, rfl⟩
  | val t => exact ⟨v, h⟩
  | int t => exact ⟨v, h⟩
  | store s =>
    obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨w, hw⟩
  | path p =>
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨some r, r, rfl, hr⟩
  | mref i =>
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, hrn⟩ := Option.map_eq_some_iff.1 (Option.some.inj h).symm
    exact ⟨some r, r, rfl, hrn ▸ hn⟩

theorem ArgList.are_of_held {σ : State C Γ} : {ps : Ctx} → (as : ArgList C Γ ps) →
    (e : TEnv C σ.H (ps ++ Γ)) → (∀ {t : LTy} (i : Idx (ps ++ Γ) t),
      Held.OKV σ (LTy.VDen.ofT t (TEnv.get i e)) (as.upd.held i)) → ∃ e, as.Are σ e
  | _, .nil, _, _ => ⟨(), trivial⟩
  | _, .cons a as, e, h => by
    obtain ⟨v, hv⟩ := a.is_of_rhs (v := e.1) (h .here)
    obtain ⟨e', he⟩ := as.are_of_held e.2 fun i => h (.there i)
    exact ⟨(v, e'), hv, he⟩

theorem ArgList.stOf_upd : {ps : Ctx} → (as : ArgList C Γ ps) →
    stOf as.upd = some (.app0 .storage)
  | _, .nil => rfl
  | _, .cons _ as => as.stOf_upd

theorem Arg.rhs_of_is {σ : State C Γ} {t : LTy} (a : Arg C Γ t) {v : t.TDenote C σ.H}
    (h : a.Is σ v) : ∃ v : t.TDenote C σ.H, a.rhs.eval σ = some (LTy.VDen.ofT t v) := by
  cases a with
  | net | oldNet _ => exact ⟨σ.net, rfl⟩
  | val t => exact ⟨v, h⟩
  | int t => exact ⟨v, h⟩
  | store s => exact ⟨v, by show (s.eval σ).bind _ = _; rw [show s.eval σ = some v from h]; rfl⟩
  | path p =>
    obtain ⟨r, rfl, h⟩ := h
    exact ⟨some r, by show (p.eval σ).bind _ = _; rw [h]; rfl⟩
  | mref i =>
    obtain ⟨r, rfl, h⟩ := h
    exact ⟨some r, by show (i.eval σ).bind _ = _; rw [h]; rfl⟩

theorem ArgList.held_of_are {σ : State C Γ} : {ps : Ctx} → (as : ArgList C Γ ps) →
    {e : TEnv C σ.H ps} → as.Are σ e → as.upd.globT σ = some σ.globG ∧
      ∃ e : TEnv C σ.H (ps ++ Γ), ∀ {t : LTy} (i : Idx (ps ++ Γ) t),
        Held.OKV σ (LTy.VDen.ofT t (TEnv.get i e)) (as.upd.held i)
  | _, .nil, _, _ => ⟨rfl, σ.env, fun _ => rfl⟩
  | _, .cons a as, e, h => by
    obtain ⟨v, hv⟩ := a.rhs_of_is h.1
    obtain ⟨hg, e', he⟩ := as.held_of_are h.2
    refine ⟨?_, (v, e'), fun i => ?_⟩
    · show (as.upd.globT σ).bind (fun g => (a.rhs.eval σ).bind fun _ => some g) = _
      rw [hg, hv]; rfl
    · cases i with
      | here => exact hv
      | there i => exact he i

/-- **`Binding.returnsF` says that the binding returns.** -/
theorem Binding.holds_returnsF (θ : Binding C Γ Δ) (σ : State C Γ) :
    holds σ θ.returnsF ↔ ∃ st n e, θ.Binds σ st n e := by
  have hS : stOf (.snoc θ.args.upd (.storage θ.st) : Upd C Γ (Δ ++ Γ)) = some θ.st := by
    show (stOf θ.args.upd).map _ = _
    rw [θ.args.stOf_upd]; rfl
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h ?_
    refine Upd.afterT_intro (fun _ => trivial) fun g σ' hL => ?_
    refine absurd ?_ hn
    obtain ⟨st, e, hst, rfl⟩ := lands_frame hS hL
    obtain ⟨n, hn⟩ : ∃ n, θ.net.Is σ n := by cases θ.net <;> exact ⟨_, rfl⟩
    obtain ⟨e', he⟩ := θ.args.are_of_held e fun i => (Held.OK_iff_OKV σ _ i _).1 (hL.2.2 i)
    exact ⟨st, n, e', hst, hn, he⟩
  · rintro ⟨st, n, e, hst, -, he⟩ h
    obtain ⟨hg, e', he'⟩ := θ.args.held_of_are he
    refine Upd.afterT.of_lands (σ' := frame σ st σ.net e')
      (g := σ.globG.withStorage st) h ⟨?_, rfl, fun i => ?_⟩ trivial
    · show (θ.args.upd.globT σ).bind (fun g => (θ.st.eval σ).bind fun st => _) = _
      rw [hg, hst]; rfl
    · exact (Held.OK_iff_OKV σ (frame σ st σ.net e') i _).2 (he' i)

/-- **Use of a proved lemma** on a sequent `H ⟹ φ`, KeY's contract branches:

```
"Returns":  H ⟹ ⟨params := args⟩ true
"Pre":      H ⟹ requires[args]
"Post":     H ⟹ ensures[args] → φ
```

The predicates in the lemma stay closed. -/
theorem useLemma {ps : Ctx} (L : Lemma C ps) (θ : Binding C Γ ps) (H : Hyps C [] Γ) (φ : Fml C Γ)
    (returns : Fml.Valid (H.wrap θ.returnsF))
    (pre : Fml.Valid (H.wrap (L.requires.inst θ).toFml))
    (post : Fml.Valid (H.wrap (.imp (L.ensures.inst θ).toFml φ))) : Fml.Valid (H.wrap φ) := by
  intro σ
  refine H.wrap_and (φ := .and θ.returnsF (L.requires.inst θ).toFml) (fun τ h hφ => ?_) σ
    (H.wrap_and (χ := .and θ.returnsF (L.requires.inst θ).toFml) (fun _ a b => ⟨a, b⟩) σ (returns σ) (pre σ)) (post σ)
  obtain ⟨hr, hp⟩ := h
  obtain ⟨st, n, e, hb⟩ := (θ.holds_returnsF τ).1 hr
  exact hφ ((Form.holds_inst hb _).2 (L.proved _ ((Form.holds_inst hb _).1 hp)))

/-! ### An update through a closed call -/

/-- What an update leaves in a local, as an argument: nothing where it unsets
an alias or empties a ledger. -/
def rhsArg : {t : LTy} → Rhs C Γ t → Option (Arg C Γ t)
  | _, .val t => some (.val t)
  | _, .path p => some (.path p)
  | _, .mref i => some (.mref i)
  | _, .store s => some (.store s)
  | _, .saveNet => some .net
  | _, .zint t => some (.int t)
  | _, .unset | _, .saveNetMt => none

/-- The same for a local the update may have kept. -/
def heldArg {t : LTy} : Held C Γ t → Option (Arg C Γ t)
  | .pos i => some (.var i)
  | .rhs r => rhsArg r

/-- One argument per local of `Δ`. -/
def ArgList.tab : (Δ : Ctx) → ({t : LTy} → Idx Δ t → Option (Arg C Γ t)) → Option (ArgList C Γ Δ)
  | [], _ => some .nil
  | _ :: Δ, f => (f .here).bind fun a => (tab Δ fun i => f (.there i)).map (.cons a)

/-- An update of the storage and the locals as a binding. -/
def updBinding? (U : Upd C Γ Δ) : Option (Binding C Γ Δ) :=
  (stOf U).bind fun S => (ArgList.tab Δ fun i => heldArg (U.held i)).map fun as => ⟨S, .net, as⟩

theorem rdArg_heldArg {σ : State C Γ} {t : LTy} {v : t.TDenote C σ.H} (x : Held C Γ t)
    {a : Arg C Γ t} (ha : heldArg x = some a) (hx : Held.OKV σ (LTy.VDen.ofT t v) x) :
    rdArg (base σ) (.of σ) a = rdLocal t v := by
  cases x with
  | pos i =>
    cases ha
    have e : rdArg (base σ) (.of σ) (.var i) = rdLocal t (TEnv.get i σ.env) := by
      cases t <;> exact rdEnv_get σ.env i
    refine e.trans ?_
    have hx : LTy.VDen.ofT t v = LTy.VDen.ofT t (TEnv.get i σ.env) := hx
    cases t with
    | mem R => exact Prod.ext hx.symm rfl
    | _ => exact congrArg _ hx.symm
  | rhs r =>
    cases r with
    | unset | saveNetMt => cases ha
    | saveNet => cases ha; exact Option.some.inj hx
    | val t => cases ha; exact rdArg_of_is σ (.val t) hx
    | zint t => cases ha; exact rdArg_of_is σ (.int t) hx
    | store s =>
      cases ha
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 hx
      cases h
      exact rdArg_of_is σ (.store s) hw
    | path p =>
      cases ha
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 hx
      exact rdArg_of_is σ (.path p) ⟨r, (Option.some.inj h).symm, hr⟩
    | mref i =>
      cases ha
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 hx
      exact (rd_of σ i).trans (Prod.ext (hn.trans (Option.some.inj h)) rfl)

theorem rdArgs_tab {σ : State C Γ} : (Δ : Ctx) → (e : TEnv C σ.H Δ) →
    (f : {t : LTy} → Idx Δ t → Option (Arg C Γ t)) → {as : ArgList C Γ Δ} →
    ArgList.tab Δ f = some as →
    (∀ {t : LTy} (i : Idx Δ t) {a}, f i = some a →
      rdArg (base σ) (.of σ) a = rdLocal t (TEnv.get i e)) →
    rdArgs (base σ) (.of σ) as = rdEnv Δ e
  | [], _, _, _, h, _ => by cases h; rfl
  | _ :: Δ, e, f, _, h, hf => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Prod.ext (hf .here ha) (rdArgs_tab Δ e.2 _ has fun i => hf (.there i))

/-- A specification under an update's binding holds where the specification
holds after the update. -/
theorem holds_updBinding {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    {σ : State C Γ} {g : GlobT C σ.H} {σ' : State C Δ} (hL : U.Lands σ g σ') (φ : Form C Δ) :
    holds σ (φ.inst η).toFml ↔ holds σ' φ.toFml := by
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.1 hη
  obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨st, e, hst, rfl⟩ := lands_frame hS hL
  rw [Form.holds_toFml, Form.sem_inst, Form.holds_toFml]
  have ha : rdArgs (base σ) (.of σ) as = rdEnv Δ e :=
    rdArgs_tab Δ e _ has fun i _ h =>
      rdArg_heldArg _ h ((Held.OK_iff_OKV σ _ i _).1 (hL.2.2 i))
  have hs : rd (base σ) (.of σ) S = (some st, st.obs) :=
    (rd_of σ S).trans (Prod.ext hst (Tm.denote_eval σ S _ hst))
  have : Binding.rd (base σ) (.of σ) ⟨S, .net, as⟩ = Reading.of (frame σ st σ.net e) := by
    unfold Binding.rd
    rw [ha, hs]
    rfl
  rw [this]
  exact Iff.rfl

/-- **`{U} φ` from `φ[U]`**, under the box (KeY's `applyOnRigidFormula`, the
direction a proof uses): an update of the storage and the locals goes into
the bindings; every call stays closed.  `updBinding?` refuses an update that
writes memory, a balance or the ledger, unsets an alias or empties a ledger. -/
theorem applyOnPred {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    (φ : Form C Δ) (σ : State C Γ) (h : holds σ (φ.inst η).toFml) :
    holds σ (.upd .box U φ.toFml) :=
  Upd.afterT_intro (fun _ => trivial) fun _ _ hL => (holds_updBinding hη hL φ).1 h

end Solidity.SpecPred
