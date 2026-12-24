import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.Calculus.SpecPredicates.Print
import Solidity.Examples.Summaries.Support

/-!
# One predicate shared by the contracts of three functions

```
contract Pool { uint reserve; uint owed; fund(v) promise(v) settle(v) }
predicate solvent() { owed <= reserve }
predicate covers(uint v) { owed + v <= reserve }
lemma coversSolvent(uint v) requires covers(v) ensures solvent()

fund(v), settle(v):  requires solvent()   ensures solvent()
promise(v):          requires covers(v)   ensures solvent()
```

The contracts are under the box: an overflow or underflow reverts, and
nothing is claimed then.

Closed, proved for arbitrary predicates, so nothing can have been unfolded:

* the walk through each body (`fund_closed`, `promise_closed`,
  `settle_closed`), down to one update of the storage before the predicate;
* a call by its contract (`call_keeps`), calls in sequence
  (`sequence_closed`) and the use of the lemma before a call
  (`lemma_closed`).

Unfolded, at the four facts that compare the two variables:
`coversSolvent_valid`, `fundStep`, `promiseStep` and `settleStep`; and in the
controls, by evaluation.  No contract of a function holds for every `R` and
`S` (`not_every_predicate`, at `R = S = fives()`), so each needs a fact about
the bodies.

Control: `promise_needs_covers`, `promise(v)` with `requires solvent()` only.
-/

namespace Solidity.Examples.SpecPredicates.Solvent

open Solidity Solidity.SpecPred
open Solidity.Automation.Summary
open Summaries.Support (certifyVoid)
open scoped Solidity.SpecPred

def Pool : Contract := contract!{
  uint reserve;
  uint owed;
  function fund(uint v) { reserve = reserve + v; }
  function promise(uint v) { owed = owed + v; }
  function settle(uint v) { owed = owed - v; reserve = reserve - v; }
}

local instance : InContract := ⟨Pool⟩
open scoped Solidity.Scoped

variable {Γ Δ Θ : Ctx}

/-! ## The predicates and the lemma -/

abbrev reserve : Tm Pool Γ (.path (.prim .uint)) := .app0 (.root "reserve" rfl)
abbrev owed : Tm Pool Γ (.path (.prim .uint)) := .app0 (.root "owed" rfl)

/-- `r` read in the storage `s`. -/
abbrev readAt (s : Tm Pool Γ .st) (r : Tm Pool Γ (.path (.prim .uint))) :
    Tm Pool Γ (.val .uint) :=
  .app2 .find s r

abbrev plus (a b : Tm Pool Γ (.val .uint)) : Tm Pool Γ (.val .uint) :=
  .app2 (.binop .add rfl) a b
abbrev minus (a b : Tm Pool Γ (.val .uint)) : Tm Pool Γ (.val .uint) :=
  .app2 (.binop .sub rfl) a b

abbrev le (a b : Tm Pool Γ (.val .uint)) : Form Pool Γ :=
  .eq (.app2 (.binop .le rfl) a b) (.app0 (.lit (p := .bool) true))

/-- `predicate solvent() { owed <= reserve }` -/
def solvent : Pred Pool [] :=
  ⟨"solvent", le (readAt (.app0 .storage) owed) (readAt (.app0 .storage) reserve)⟩

/-- `predicate covers(uint v) { owed + v <= reserve }`, false where `owed + v`
overflows. -/
def covers : Pred Pool [.val .uint] :=
  ⟨"covers", le (plus (readAt (.app0 .storage) owed) (.pvV .here))
    (readAt (.app0 .storage) reserve)⟩

example : (solvent.call { args := args![] }).toFml =
    cdlIn![]{ find(storage, owed) <= find(storage, reserve) } := rfl

example : (covers.call { args := args![.val (.pvV .here)] }).toFml =
    cdlIn![uint v]{ find(storage, owed) + v <= find(storage, reserve) } := rfl

/-- `covers(v) → solvent()`, both unfolded. -/
theorem coversSolvent_valid : Fml.Valid (.all (.user "v") .uint
    (.imp (covers.call { args := args![.val (.pvV .here)] }).toFml
      (solvent.call { args := args![] }).toFml)) := by
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `lemma coversSolvent(uint v) requires covers(v) ensures solvent()` -/
def coversSolvent : Lemma Pool [.val .uint] where
  name := "coversSolvent"
  requires := covers.call { args := args![.val (.pvV .here)] }
  ensures := solvent.call { args := args![] }
  proved σ := coversSolvent_valid (σ.withEnv ()) σ.env.1

/-! ## What each function writes

The facts that need the predicates' bodies. -/

abbrev write (s : Tm Pool Γ .st) (r : Tm Pool Γ (.path (.prim .uint)))
    (v : Tm Pool Γ (.val .uint)) : Tm Pool Γ .st :=
  .app3 .save s r (.app1 .sval v)

/-- The storage after `fund(v)`. -/
def funded : Tm Pool [.val .uint] .st :=
  write (.app0 .storage) reserve (plus (readAt (.app0 .storage) reserve) (.pvV .here))

/-- The storage after `promise(v)`. -/
def promised : Tm Pool [.val .uint] .st :=
  write (.app0 .storage) owed (plus (readAt (.app0 .storage) owed) (.pvV .here))

/-- The storage after `owed = owed - v;`. -/
def paid : Tm Pool [.val .uint] .st :=
  write (.app0 .storage) owed (minus (readAt (.app0 .storage) owed) (.pvV .here))

/-- The storage after `settle(v)`. -/
def settled : Tm Pool [.val .uint] .st :=
  write paid reserve (minus (readAt paid reserve) (.pvV .here))

/-- `∀ uint v; R(v) → [storage := T] S()`. -/
abbrev Step (R : Form Pool [.val .uint]) (T : Tm Pool [.val .uint] .st) (S : Pred Pool []) : Prop :=
  Fml.Valid (.all (.user "v") .uint (.imp R.toFml
    (.upd .box (.snoc .nil (.storage T)) (S.call { args := args![] }).toFml)))

/-- `solvent() → [storage := funded] solvent()` -/
theorem fundStep : Step (solvent.call { args := args![] }) funded solvent := by
  unfold Step
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `covers(v) → [storage := promised] solvent()` -/
theorem promiseStep : Step (covers.call { args := args![.val (.pvV .here)] }) promised solvent := by
  unfold Step
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `solvent() → [storage := settled] solvent()` -/
theorem settleStep : Step (solvent.call { args := args![] }) settled solvent := by
  unfold Step
  sol_prove
  all_goals (sol_leaf; sol_close)

/-! ## A walk with the predicate closed -/

/-- `τ` is the state `η` leads to from `σ`: what a term or a specification
reads in `τ`, it reads in `σ` under `η`. -/
def Reads {C : Contract} (σ : State C Γ) (η : Binding C Γ Δ) (τ : State C Δ) : Prop :=
  ∃ st n e, τ = frame σ st n e ∧ η.rd (base σ) (.of σ) = .of (frame σ st n e)

/-- A state leads to itself. -/
theorem Reads.refl {C : Contract} (σ : State C Γ) : Reads σ (.id Γ) σ :=
  ⟨σ.storage, σ.net, σ.env, rfl, rd_id _⟩

/-- Past a hidden local, whatever its value. -/
theorem Reads.hidden {C : Contract} {σ : State C Γ} {η : Binding C Γ Δ} {τ : State C Δ}
    {x : Var} {p : PrimTy} {φ : Fml C (.val p :: Δ)} (r : Reads σ η τ)
    (h : ∀ (v : p.Denote) τ', Reads σ (Binding.comp (Θ := .val p :: Δ)
      { args := .cons (.val (.app0 (.lit v))) (.vars Δ) } η) τ' → holds τ' φ) :
    holds τ (.bind .box x (.val p) φ) := fun (v : p.Denote) => by
  obtain ⟨st, n, e, rfl, hr⟩ := r
  refine h v _ ⟨st, n, (v, e), rfl, ?_⟩
  rw [rd_comp, hr]
  unfold Binding.rd
  rw [rdArgs, rdArgs_vars]
  rfl

/-- Past an update of the storage and the locals: its binding composes. -/
theorem Reads.lands {C : Contract} {σ : State C Γ} {η : Binding C Γ Δ} {τ : State C Δ}
    {U : Upd C Δ Θ} {κ : Binding C Δ Θ} {φ : Fml C Θ} (r : Reads σ η τ)
    (hκ : updBinding? U = some κ) (h : ∀ τ', Reads σ (κ.comp η) τ' → holds τ' φ) :
    holds τ (.upd .box U φ) :=
  Upd.afterT_intro (fun _ => trivial) fun _ τ' hL => by
    obtain ⟨st, n, e, rfl, hr⟩ := r
    obtain ⟨S, hS, hκ⟩ := Option.bind_eq_some_iff.1 hκ
    obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.1 hκ
    obtain ⟨st', e', hst, rfl⟩ := lands_frame hS hL
    refine h _ ⟨st', n, e', rfl, ?_⟩
    have ha := rdArgs_tab (σ := frame σ st n e) Θ e' _ has fun i _ h =>
      rdArg_heldArg _ h ((Held.OK_iff_OKV _ _ i _).1 (hL.2.2 i))
    have hs : rd (base σ) (.of (frame σ st n e)) S = (some st', st'.obs) :=
      (rd_of (frame σ st n e) S).trans (Prod.ext hst (Tm.denote_eval _ S _ hst))
    rw [rd_comp, hr]
    exact congr (congrArg (SpecPred.Reading.mk · n) hs) ha

/-- After the last update: `S()` holds if it does after the one update
`{ storage := T }`, `T` the storage the whole walk wrote.  `T` returns, since
the walk landed. -/
theorem Reads.close {C : Contract} {σ : State C Γ} {η : Binding C Γ Δ} {τ : State C Δ}
    {S : Pred C []} (r : Reads σ η τ) {T : Tm C Γ .st} (hT : η.st = T) (hn : η.net = .net)
    (h : holds σ (.upd .box (.snoc .nil (.storage T)) (S.call { args := args![] }).toFml)) :
    holds τ (S.call { args := args![] }).toFml := by
  obtain ⟨st, n, e, rfl, hr⟩ := r
  subst hT
  have hs : η.st.eval σ = some st :=
    (congrArg Prod.fst (rd_of σ η.st)).symm.trans (congrArg (·.st.1) hr)
  obtain rfl : σ.net = n := by simpa only [Binding.rd, hn, rdArg] using congrArg (·.net) hr
  have := h.of_lands (σ' := frame σ st σ.net σ.env) (g := σ.globG.withStorage st)
    ⟨by show (η.st.eval σ).bind _ = _; rw [hs]; rfl, rfl, fun i => (Held.OK_iff_OKV _ _ i _).2 rfl⟩
  rw [Form.holds_toFml] at this ⊢
  exact this

/-! ## The contracts -/

/-- `requires R(v) ensures S()` for a body of `Pool`. -/
def Keeps {Γf : Ctx} (body : Prog Pool [.val .uint] Γf) (R : Form Pool [.val .uint])
    (S : Pred Pool []) : Specification Pool [.val .uint] [] Γf :=
  { body := body, requires := R.toFml, ensures := (S.call { args := args![] }).toFml }

def fundBody := summary_body dl!{ [ fund(4); ] true }
def promiseBody := summary_body dl!{ [ promise(4); ] true }
def settleBody := summary_body dl!{ [ settle(4); ] true }

/-- `closed_walk h`: the body by the calculus's rules, each update into the
closed call's binding, the `Step` `h` at the end. -/
local macro "closed_walk " h:term : tactic => `(tactic| (
  refine certifyVoid _ (.snoc .nil .uint (.user "v") (.simple (.lit 0 rfl))) ?_ rfl rfl
  refine Proves.fmlValid (R := .all) (.allIntro (.intro (.updIntro ?_)))
  repeat first
    | refine Proves.updIntro ?_
    | refine Proves.update rfl ?_
    | refine Proves.bind rfl ?_
    | refine Proves.unfold rfl ?_
  refine .closeHolds ?_ (Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩)
  intro σ v hR
  have r := Reads.refl (σ.push (t := .val .uint) v)
  repeat first
    | refine r.lands (by rfl) fun _ r => ?_
    | refine r.hidden fun _ _ r => ?_
  exact r.close rfl rfl ($h σ v hR)))

variable {R : Form Pool [.val .uint]} {S : Pred Pool []}

/-- `fund(v)`, for every `R` and `S`: its contract from its `Step`. -/
theorem fund_closed (h : Step R funded S) : (Keeps fundBody R S).Certified := by
  closed_walk h

/-- `promise(v)`, for every `R` and `S`. -/
theorem promise_closed (h : Step R promised S) : (Keeps promiseBody R S).Certified := by
  closed_walk h

/-- `settle(v)`, for every `R` and `S`. -/
theorem settle_closed (h : Step R settled S) : (Keeps settleBody R S).Certified := by
  closed_walk h

/-- `fund(v)` with `requires solvent() ensures solvent()`. -/
theorem fund_keeps : (Keeps fundBody (solvent.call { args := args![] }) solvent).Certified :=
  fund_closed fundStep

/-- `promise(v)` with `requires covers(v) ensures solvent()`. -/
theorem promise_keeps :
    (Keeps promiseBody (covers.call { args := args![.val (.pvV .here)] }) solvent).Certified :=
  promise_closed promiseStep

/-- `settle(v)` with `requires solvent() ensures solvent()`. -/
theorem settle_keeps : (Keeps settleBody (solvent.call { args := args![] }) solvent).Certified :=
  settle_closed settleStep

/-! ## Calls by contract, the predicates closed -/

/-- A specification reads as a first-order formula with more locals around
it, whatever its calls stand for: what the contract rule asks of `ensures`. -/
theorem wkFO_some {C : Contract} : {Δ : Ctx} → (φ : Form C Δ) → {Γ Θ : Ctx} →
    (θ : Binding C Γ Δ) → (h : Thin Γ Θ) → ∃ ψ, (φ.expand θ).wkFO h = some ψ
  | _, .tt, _, _, _, _ | _, .eq _ _, _, _, _, _ | _, .wellFormed _, _, _, _, _ => ⟨_, rfl⟩
  | _, .not φ, _, _, θ, h => by
    obtain ⟨a, ha⟩ := wkFO_some φ θ h
    exact ⟨_, by rw [Form.expand, Fml.wkFO_not, ha]; rfl⟩
  | _, .and φ ψ, _, _, θ, h | _, .imp φ ψ, _, _, θ, h => by
    obtain ⟨a, ha⟩ := wkFO_some φ θ h
    obtain ⟨b, hb⟩ := wkFO_some ψ θ h
    exact ⟨_, by rw [Form.expand]; simp only [Fml.wkFO_and, Fml.wkFO_imp, ha, hb]; rfl⟩
  | _, .all _ _ φ, _, _, θ, h => by
    obtain ⟨a, ha⟩ := wkFO_some φ θ.lift h.keep
    exact ⟨_, by rw [Form.expand, Fml.wkFO_all, ha]; rfl⟩
  | _, .call _ b κ, _, _, θ, h => wkFO_some b (κ.comp θ) h

/-- **A call by a contract `requires R(v) ensures S()`**, for every `R` and
`S`: `R(i)` before the call, and the rest of the program from any state where
`S()` holds. -/
theorem call_keeps {Γf Γ₁ Γ₂ : Ctx} {body : Prog Pool [.val .uint] Γf} {R : Form Pool [.val .uint]}
    {S : Pred Pool []} (c : (Keeps body R S).Certified) {f : Name} {x : Var}
    (i : Idx Γ (.val .uint)) {ω : Prog Pool Γ Γ₁} {κ : Frames Pool Γ₁ Γ₂} {φ : Fml Pool Γ₂}
    {τ : State Pool Γ} (before : holds τ (R.inst { args := args![.val (.pvV i)] }).toFml)
    (after : ∀ τ : State Pool Γ, holds τ (S.call { args := args![] }).toFml →
      holds τ (.modal .box ω κ φ)) :
    holds τ (.modal .box
      (.cons (.call f (.snoc .nil .uint x (.simple (.local i))) .none body) ω) κ φ) := by
  refine holds_callContract (c.contract _) c.within (c.writes _) ?_ ?_
  · have hb : ({ args := args![.val (.pvV i)] } : Binding Pool Γ _).Binds τ τ.storage τ.net
        (TEnv.get i τ.env, ()) := ⟨rfl, rfl, rfl, trivial⟩
    unfold Fml.callPre
    rw [holds_modal_iff, Args.runSt_declsThen]
    exact ⟨(Form.holds_inst hb R).1 before, nofun⟩
  · unfold Fml.callPost
    rw [holds_modal_iff, Args.runSt_declsThen]
    refine ⟨Upd.afterT_intro (fun _ => trivial) fun _ τ₁ _ st nt sb hS => ?_, nofun⟩
    obtain ⟨ψ, hψ⟩ := wkFO_some (S.call { args := args![] }) (.id _)
      (Thin.atop (Olds ++ [.val .uint]) Γ)
    have hS : holds _ (((S.call { args := args![] }).toFml.wkFO _).getD .tt) := hS
    rw [show (S.call _).toFml.wkFO _ = some ψ from hψ] at hS
    have hS := (Form.holds_toFml _ _).1 ((holds_wkFO _ _ hψ _).1 hS)
    have hM := (holds_modal_iff _ _ _ _).1 (after
      ((τ₁.havoc st nt sb).drop (Ext.append Γ (Olds ++ [LTy.val PrimTy.uint])))
      ((Form.holds_toFml _ _).2 hS))
    rw [holds_modal_iff]
    simpa only [Prog.runSt_nil, Except.bind, Frames.runSt_pop, Frames.runSt_seq] using hM

/-- `K(v) → [ promise(v); settle(w); fund(w); ] S()` from the three contracts:
the `ensures` of each call is the `requires` of the next. -/
theorem sequence_closed (K : Pred Pool [.val .uint]) (S : Pred Pool [])
    (hp : (Keeps promiseBody (K.call { args := args![.val (.pvV .here)] }) S).Certified)
    (hs : (Keeps settleBody (S.call { args := args![] }) S).Certified)
    (hf : (Keeps fundBody (S.call { args := args![] }) S).Certified) :
    Fml.Valid dl![.box]{ ∀ uint v; ∀ uint w;
      ‹(K.call { args := args![.val (.pvV (.there .here))] }).toFml› →
      ⟨[ promise(v); settle(w); fund(w); ]⟩ ‹(S.call { args := args![] }).toFml› } :=
  fun _ _ _ h => call_keeps hp (.there .here) h fun _ h => call_keeps hs .here h fun _ h =>
    call_keeps hf .here h fun _ h => (holds_modal_iff _ _ _ _).2 ⟨h, nofun⟩

/-- `K(v) → [ fund(w); ] S()` from a lemma `K(v) ⊢ S()` (`useLemma`) and
`fund`'s contract. -/
theorem lemma_closed (K : Pred Pool [.val .uint]) (S : Pred Pool []) (L : Lemma Pool [.val .uint])
    (hr : L.requires = K.call { args := args![.val (.pvV .here)] })
    (he : L.ensures = S.call { args := args![] })
    (hf : (Keeps fundBody (S.call { args := args![] }) S).Certified) :
    Fml.Valid dl![.box]{ ∀ uint v; ∀ uint w;
      ‹(K.call { args := args![.val (.pvV (.there .here))] }).toFml› →
      ⟨[ fund(w); ]⟩ ‹(S.call { args := args![] }).toFml› } := by
  have solves : Fml.Valid (Hyps.wrap (.pre (.all (.all .nil (.user "v") .uint) (.user "w") .uint)
      (K.call { args := args![.val (.pvV (.there .here))] }).toFml)
      (S.call { args := args![] }).toFml) := by
    refine useLemma L { args := args![.val (.pvV (.there .here))] } _ _ ?_ ?_ ?_
    · intro _ _ _ _
      exact (Binding.holds_returnsF _ _).2 (Binding.returnsB_binds rfl _)
    · rw [hr]; exact fun _ _ _ h => h
    · rw [he]; exact fun _ _ _ _ h => h
  exact fun σ v w h => call_keeps hf .here (solves σ v w h) fun _ h =>
    (holds_modal_iff _ _ _ _).2 ⟨h, nofun⟩

/-- `covers(v) → [ promise(v); settle(w); fund(w); ] solvent()` -/
theorem sequence_solvent : Fml.Valid dl![.box]{ ∀ uint v; ∀ uint w;
    ‹(covers.call { args := args![.val (.pvV (.there .here))] }).toFml› →
    ⟨[ promise(v); settle(w); fund(w); ]⟩ ‹(solvent.call { args := args![] }).toFml› } :=
  sequence_closed covers solvent promise_keeps settle_keeps fund_keeps

/-- `covers(v) → [ fund(w); ] solvent()`: `fund` owes `solvent()`, which the
lemma gives. -/
theorem covered_fund_solvent : Fml.Valid dl![.box]{ ∀ uint v; ∀ uint w;
    ‹(covers.call { args := args![.val (.pvV (.there .here))] }).toFml› →
    ⟨[ fund(w); ]⟩ ‹(solvent.call { args := args![] }).toFml› } :=
  lemma_closed covers solvent coversSolvent rfl rfl fund_keeps

/-! ## Controls -/

/-- `reserve = 5`, `owed = 5`, `v = 1`. -/
def full : State Pool [.val .uint] :=
  { State.init Pool with
    storage := (((Storage.init Pool).write (.ofRoot "reserve" rfl)
      (.prim (p := .uint) ⟨5, rfl⟩)).bind
        (·.write (.ofRoot "owed" rfl) (.prim (p := .uint) ⟨5, rfl⟩))).getD (Storage.init Pool)
    env := (⟨1, rfl⟩, ()) }

/-- `full` is solvent and does not cover `v`. -/
theorem full_solvent : holds full (solvent.call { args := args![] }).toFml ∧
    ¬ holds full (covers.call { args := args![.val (.pvV .here)] }).toFml :=
  ⟨show _ = _ by decide +kernel, show ¬ (_ = _) by decide +kernel⟩

/-- **`promise(v)` with `requires solvent()` only does not keep `solvent()`**:
from `full` it leaves `owed = 6` and `reserve = 5`. -/
theorem promise_needs_covers :
    ¬ (Keeps promiseBody (solvent.call { args := args![] }) solvent).Certified := fun c => by
  have h := (c.contract (CallRet.none (Γ := [])) full full_solvent.1).1
  revert h
  show ¬ (_ = _)
  decide +kernel

/-- `predicate fives() { reserve == 5 && owed == 5 }` -/
def fives : Pred Pool [] :=
  ⟨"fives", .and (.eq (readAt (.app0 .storage) reserve) (.app0 (.lit (p := .uint) ⟨5, rfl⟩)))
    (.eq (readAt (.app0 .storage) owed) (.app0 (.lit (p := .uint) ⟨5, rfl⟩)))⟩

/-- `full` satisfies `fives()`. -/
theorem full_fives : holds full (fives.call { args := args![] }).toFml := by
  show _ = _ ∧ _ = _
  decide +kernel

/-- None of the functions keeps every predicate: `fives()` holds in `full` and
not after `fund(1)`, `promise(1)` or `settle(1)`.  So none of the contracts
`requires R(v) ensures S()` holds for every `R` and `S`. -/
theorem not_every_predicate :
    ¬ (Keeps fundBody (fives.call { args := args![] }) fives).Certified ∧
    ¬ (Keeps promiseBody (fives.call { args := args![] }) fives).Certified ∧
    ¬ (Keeps settleBody (fives.call { args := args![] }) fives).Certified := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
  · have h := (c.contract (CallRet.none (Γ := [])) full full_fives).1
    revert h
    show ¬ (_ = _ ∧ _ = _)
    decide +kernel

/-- info: 'Solidity.Examples.SpecPredicates.Solvent.coversSolvent_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms coversSolvent_valid
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.fund_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fund_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.promise_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms promise_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.settle_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms settle_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.fund_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fund_closed
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.promise_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms promise_closed
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.settle_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms settle_closed
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.call_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.sequence_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequence_closed
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.lemma_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemma_closed
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.sequence_solvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequence_solvent
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.covered_fund_solvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms covered_fund_solvent
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.promise_needs_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms promise_needs_covers
/-- info: 'Solidity.Examples.SpecPredicates.Solvent.not_every_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms not_every_predicate

end Solidity.Examples.SpecPredicates.Solvent
