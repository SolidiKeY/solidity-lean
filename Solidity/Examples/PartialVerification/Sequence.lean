import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Calculus.Surface

/-! # Two assembly holes in sequence, a check between them

An independent use of `Solidity.Goals.partialVerificationSound` on

```solidity
uint total;
uint x; uint y;
assembly { /* writes x */ }  require(x <= 100);
assembly { /* writes y */ }  require(y <= x);
total = x + y;
```

* `guarded_claim`: wherever the body returns, `total <= 200` (attained, `guarded_reaches`),
  and wherever it reaches the store, `x + y` does not overflow and the store returns.
* `second_hole_keeps`, `guarded_first_check`: the second hole keeps `x`, so the first check still holds.
* `variant_refuted`: both false once the second hole may write `x` too, by the outcomes of
  `variant_exceeds` (`total = 202`) and `variant_overflows`.
* `repaired_claim`: true again with the first check repeated after that hole.
* `guarded_filled`, `repaired_filled`: the same of the typed run under every conforming filler.
* `swap_holes`, `swap_holes_then`: in the abstraction (not for one given filler) two adjacent holes
  exchange, disjoint or not, when neither writes memory while the other assigns a memory local;
  `swap_holes_separated`: without that premise two holes with disjoint footprints do not.

The holes' footprints are given by hand: no import mode prints such a body yet. -/

namespace Solidity.Examples.PartialVerification.Sequence

open Solidity Solidity.Frontend.Havoc

/-! ## The bodies -/

def Total : Contract := contract!{
  uint total;
}
local instance : InContract := ⟨Total⟩
open scoped Solidity.Scoped

abbrev Locals : Ctx := [.val .uint, .val .uint]
abbrev x : Idx Locals (.val .uint) := .there .here
abbrev y : Idx Locals (.val .uint) := .here

/-- `require(a <= b);` -/
def requireLe (a b : Simple Total Locals .uint) : Stmt Total Locals Locals :=
  .require (.binop .le rfl rfl (.simple a) (.simple b))

/-- `require(x <= 100);`, `require(y <= x);` -/
def checkX : Stmt Total Locals Locals := requireLe (.local x) (.lit 100 rfl)
def checkY : Stmt Total Locals Locals := requireLe (.local y) (.local x)
/-- `total = x + y;` -/
def store : Stmt Total Locals Locals :=
  .assign (.root "total" rfl)
    (.val (.binop .add rfl rfl (.simple (.local x)) (.simple (.local y))))
/-- `uint x; uint y;` -/
def decls : Prog Total [] Locals :=
  .cons (.declLocal .uint (.user "x") none) (.cons (.declLocal .uint (.user "y") none) .nil)

/-- The supported pieces are what the Solidity text elaborates to. -/
example : dl!{ [ uint x; uint y; require(x <= 100); require(y <= x); total = x + y; ] true } =
    .modal .box (.cons (.declLocal .uint (.user "x") none) (.cons (.declLocal .uint (.user "y") none)
      (.cons checkX (.cons checkY (.cons store .nil))))) .nil .tt := rfl

/-- One supported statement; and an assembly block writing at most the locals `ls`. -/
def one (s : Stmt Total Locals Locals) : HProg Total Locals Locals := .prog (.cons s .nil)
def asm (ls : List ((t : LTy) × Idx Locals t)) : HProg Total Locals Locals :=
  .hole .assembly { locals := ls }

/-- The body up to its store: the second hole writes `y` only. -/
def guarded : HProg Total [] Locals :=
  .seq (.prog decls) (.seq (asm [⟨_, x⟩]) (.seq (one checkX) (.seq (asm [⟨_, y⟩]) (one checkY))))
/-- The variant: the second hole may write both locals. -/
def variant : HProg Total [] Locals :=
  .seq (.prog decls) (.seq (asm [⟨_, x⟩]) (.seq (one checkX)
    (.seq (asm [⟨_, x⟩, ⟨_, y⟩]) (one checkY))))
/-- The variant with `require(x <= 100)` repeated after the second hole. -/
def repaired : HProg Total [] Locals :=
  .seq (.prog decls) (.seq (asm [⟨_, x⟩]) (.seq (one checkX)
    (.seq (asm [⟨_, x⟩, ⟨_, y⟩]) (.seq (one checkX) (one checkY)))))
/-- A body: the checks and holes, then the store. -/
def body (p : HProg Total [] Locals) : HProg Total [] Locals := .seq p (one store)

def valX (σ : State Total Locals) : Int := (TEnv.get x σ.env).1
def valY (σ : State Total Locals) : Int := (TEnv.get y σ.env).1
/-- The word `total` holds. -/
def total {Γ : Ctx} (σ : State Total Γ) : Int :=
  (SVal.view (σ.storage.get (f := "total") (T := .prim .uint) rfl) : PrimTy.uint.Denote).1

/-- Where the store is reached from `σ`, it returns, with the exact sum (no overflow). -/
def StoreOk (σ : State Total Locals) : Prop :=
  ∃ o, store.runR σ = .ok o ∧ total o.st = valX σ + valY σ

/-- The claim about a body: `total` is at most twice the literal wherever it
returns, and the store does not overflow wherever it is reached. -/
def Claim (p : HProg Total [] Locals) : Prop :=
  (∀ σ o, (body p).Runs havoc σ (.ok o) → total o.st ≤ 2 * 100) ∧
  (∀ σ o, p.Runs havoc σ (.ok o) → StoreOk o.st)

/-! ## Runs read back -/
section Runs
variable {C : Contract} {I : Interp C} {Γ Γ₁ Γ₂ : Ctx}

theorem runs_seq_ok {p : HProg C Γ Γ₁} {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {o : Out C σ.H Γ₂}
    (h : (HProg.seq p q).Runs I σ (.ok o)) :
    ∃ (o₁ : Out C σ.H Γ₁) (o₂ : Out C o₁.st.H Γ₂),
      p.Runs I σ (.ok o₁) ∧ q.Runs I o₁.st (.ok o₂) ∧ o.st = o₂.st := by
  generalize hr : (Except.ok o : TRes (Out C σ.H Γ₂)) = r at h
  cases h with
  | seqOk h₁ h₂ => obtain ⟨o₂, rfl, rfl⟩ := tmap_ok_inv hr.symm; exact ⟨_, o₂, h₁, h₂, rfl⟩
  | seqErr => cases hr

/-- A sequence of runs that return. -/
theorem runs_seq {p : HProg C Γ Γ₁} {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {o₁ : Out C σ.H Γ₁}
    {o₂ : Out C o₁.st.H Γ₂} (h₁ : p.Runs I σ (.ok o₁)) (h₂ : q.Runs I o₁.st (.ok o₂)) :
    (HProg.seq p q).Runs I σ (.ok ⟨o₂.st, o₁.ext.trans o₂.ext⟩) := .seqOk h₁ h₂

variable {k : HavocKind} {fp : Footprint Γ} {σ : State C Γ} {o : Out C σ.H Γ}
theorem runs_hole_ok (h : (HProg.hole k fp).Runs havoc σ (.ok o)) : fp.Leaves σ o := by
  cases h with | hole h => exact h
theorem runs_hole (h : fp.Leaves σ o) : (HProg.hole k fp).Runs havoc σ (.ok o) := .hole h
end Runs

theorem runs_one {I : Interp Total} {s σ} {r : TRes (Out Total σ.H Locals)} :
    (one s).Runs I σ r ↔ r = s.runR σ := by
  rw [one, runs_prog_iff]; show r = TRun.seq s.runR TRun.nil σ ↔ _
  unfold TRun.seq TRun.nil; cases s.runR σ <;> rfl

theorem requireLe_ok {I : Interp Total} {a b : Simple Total Locals .uint} {σ : State Total Locals}
    {o : Out Total σ.H Locals} (h : (one (requireLe a b)).Runs I σ (.ok o)) :
    o.st = σ ∧ (a.evalT σ).1 ≤ (b.evalT σ).1 := by
  obtain ⟨v, hv, hr⟩ := tbind_ok_inv (runs_one.mp h).symm
  cases v <;> cases hr; exact ⟨rfl, of_decide_eq_true (Except.ok.inj hv)⟩

theorem requireLe_runs {I : Interp Total} {a b : Simple Total Locals .uint} {σ : State Total Locals}
    (h : (a.evalT σ).1 ≤ (b.evalT σ).1) :
    (one (requireLe a b)).Runs I σ (.ok ⟨σ, List.prefix_refl _⟩) := by
  refine runs_one.mpr (Eq.symm ?_); show TRun.require _ σ = _
  have : (Val.binop .le rfl rfl (.simple a) (.simple b)).evalT σ = .ok (true : Bool) :=
    congrArg Except.ok (decide_eq_true h)
  unfold TRun.require; rw [this]; rfl

/-- The store from any state: the exact sum, or a revert past the word bound. -/
theorem store_run (σ : State Total Locals) :
    (valX σ + valY σ < 2 ^ 256 → StoreOk σ) ∧
    (2 ^ 256 ≤ valX σ + valY σ → store.runR σ = .error .revert) := by
  have h1 := (TEnv.get x σ.env).2; have h2 := (TEnv.get y σ.env).2
  have hs : store.runR σ = (TRes.ofOpt (PrimTy.uint.ofInt? (valX σ + valY σ)) >>= fun v =>
      pure (SVal.prim v)) >>= fun sv =>
        TRes.ofOpt (σ.storage.write (SRef.ofRoot "total" rfl) sv) >>= fun st =>
          pure ⟨σ.withStorage st, List.prefix_refl _⟩ := rfl
  have hr : PrimTy.uint.inRange (valX σ + valY σ) = true ↔ valX σ + valY σ < 2 ^ 256 := by
    simp only [PrimTy.inRange, decide_eq_true_eq] at h1 h2 ⊢; unfold valX valY; omega
  constructor <;> intro h
  · rw [PrimTy.ofInt?, dif_pos (hr.mpr h)] at hs
    refine ⟨_, hs, ?_⟩; unfold total; erw [SFields.get_set_same]; rfl
  · rw [PrimTy.ofInt?, dif_neg fun e => by have := hr.mp e; omega] at hs; exact hs

/-! ## The claim, from the checks -/
/-- Wherever `p` leaves both checks true, its body meets the claim. -/
theorem claim_of_checks {p : HProg Total [] Locals}
    (h : ∀ σ o, p.Runs havoc σ (.ok o) → valX o.st ≤ 100 ∧ valY o.st ≤ valX o.st) : Claim p := by
  have hok : ∀ σ o, p.Runs havoc σ (.ok o) → StoreOk o.st := fun σ o hr =>
    (store_run o.st).1 (by have := h σ o hr; omega)
  refine ⟨fun σ o hr => ?_, hok⟩
  obtain ⟨o₁, o₂, h₁, h₂, e⟩ := runs_seq_ok hr
  obtain ⟨o', hs, ht⟩ := hok σ o₁ h₁
  cases hs.symm.trans (runs_one.mp h₂).symm
  have := h σ o₁ h₁; rw [e, ht]; omega

/-- **The second hole keeps `x`**, and with it the first check. -/
theorem second_hole_keeps {σ : State Total Locals} {o : Out Total σ.H Locals}
    (h : (asm [⟨_, y⟩]).Runs havoc σ (.ok o)) :
    valX o.st = valX σ ∧
      (valX σ ≤ 100 → (one checkX).Runs havoc o.st (.ok ⟨o.st, List.prefix_refl _⟩)) := by
  have hx : valX o.st = valX σ :=
    congrArg Subtype.val ((runs_hole_ok h).2.2.2.2 _ x (by simp))
  exact ⟨hx, fun hc => requireLe_runs (hx ▸ hc : valX o.st ≤ 100)⟩

/-- Wherever the guarded body reaches its store, both checks hold. -/
theorem guarded_checks (σ : State Total []) (o : Out Total σ.H Locals)
    (h : guarded.Runs havoc σ (.ok o)) : valX o.st ≤ 100 ∧ valY o.st ≤ valX o.st := by
  obtain ⟨_, _, _, h, e⟩ := runs_seq_ok h
  obtain ⟨_, _, _, h, e₁⟩ := runs_seq_ok h
  obtain ⟨_, _, hc, h, e₂⟩ := runs_seq_ok h
  obtain ⟨_, _, hy, hd, e₃⟩ := runs_seq_ok h
  obtain ⟨es, hc⟩ := requireLe_ok hc
  obtain ⟨et, hd⟩ := requireLe_ok hd
  rw [e, e₁, e₂, e₃, et]
  exact ⟨by rw [(second_hole_keeps hy).1, es]; exact hc, hd⟩

/-- The first check still holds after the second hole: repeating it at the
end of the guarded body never reverts. -/
theorem guarded_first_check (σ : State Total []) (o : Out Total σ.H Locals)
    (h : guarded.Runs havoc σ (.ok o)) :
    (one checkX).Runs havoc o.st (.ok ⟨o.st, List.prefix_refl _⟩) :=
  requireLe_runs (guarded_checks σ o h).1

/-- **The claim of the guarded body.** -/
theorem guarded_claim : Claim guarded := claim_of_checks guarded_checks

/-- **The claim of the repaired variant.** -/
theorem repaired_claim : Claim repaired := by
  refine claim_of_checks fun σ o h => ?_
  obtain ⟨_, _, _, h, e⟩ := runs_seq_ok h
  obtain ⟨_, _, _, h, e₁⟩ := runs_seq_ok h
  obtain ⟨_, _, _, h, e₂⟩ := runs_seq_ok h
  obtain ⟨_, _, _, h, e₃⟩ := runs_seq_ok h
  obtain ⟨_, _, hc, hd, e₄⟩ := runs_seq_ok h
  obtain ⟨es, hc⟩ := requireLe_ok hc
  obtain ⟨et, hd⟩ := requireLe_ok hd
  rw [e, e₁, e₂, e₃, e₄, et]
  exact ⟨by rw [es]; exact hc, hd⟩

/-! ## The variant's outcomes -/
/-- The locals `a` and `b` over `σ`. -/
def locals (σ : State Total []) (a b : PrimTy.uint.Denote) : State Total Locals :=
  (σ.push (t := .val .uint) a).push (t := .val .uint) b

theorem decls_runs (σ : State Total []) :
    (HProg.prog decls).Runs havoc σ (.ok ⟨locals σ ⟨0, rfl⟩ ⟨0, rfl⟩, List.prefix_refl _⟩) :=
  (runs_prog_iff _ _ _ _).mpr rfl

/-- A hole over two words, `x` written only if listed. -/
theorem asm_runs {ls : List ((t : LTy) × Idx Locals t)} (σ : State Total [])
    (a b a' b' : PrimTy.uint.Denote) (hx : ⟨_, x⟩ ∉ ls → a' = a) (hy : ⟨_, y⟩ ∉ ls → b' = b) :
    (asm ls).Runs havoc (locals σ a b) (.ok ⟨locals σ a' b', List.prefix_refl _⟩) := by
  refine .hole ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, ?_⟩
  exact fun | _, .here, hi => hy hi | _, .there .here, hi => hx hi

theorem checkX_runs {I : Interp Total} (σ : State Total []) (a b : PrimTy.uint.Denote) (h : a.1 ≤ 100) :
    (one checkX).Runs I (locals σ a b) (.ok ⟨locals σ a b, List.prefix_refl _⟩) := requireLe_runs h
theorem checkY_runs {I : Interp Total} (σ : State Total []) (a b : PrimTy.uint.Denote) (h : b.1 ≤ a.1) :
    (one checkY).Runs I (locals σ a b) (.ok ⟨locals σ a b, List.prefix_refl _⟩) := requireLe_runs h
theorem store_locals (σ : State Total []) (a b : PrimTy.uint.Denote) (h : a.1 + b.1 < 2 ^ 256) :
    ∃ o, store.runR (locals σ a b) = .ok o ∧ total o.st = a.1 + b.1 := (store_run _).1 h

/-- The guarded body attains its bound: an outcome with `total = 200`. -/
theorem guarded_reaches (σ : State Total []) :
    ∃ o, (body guarded).Runs havoc σ (.ok o) ∧ total o.st = 200 := by
  have h : guarded.Runs havoc σ (.ok ⟨locals σ ⟨100, rfl⟩ ⟨100, rfl⟩, List.prefix_refl _⟩) :=
    runs_seq (decls_runs σ) (runs_seq (asm_runs σ _ _ ⟨100, rfl⟩ _ (by simp) fun _ => rfl)
      (runs_seq (checkX_runs σ _ _ (Int.le_refl _)) (runs_seq
        (asm_runs σ _ _ _ ⟨100, rfl⟩ (fun _ => rfl) (by simp)) (checkY_runs σ _ _ (Int.le_refl _)))))
  obtain ⟨o, hs, ht⟩ := store_locals σ ⟨100, rfl⟩ ⟨100, rfl⟩ (show (100 : Int) + 100 < 2 ^ 256 by omega)
  exact ⟨_, runs_seq h (runs_one.mpr hs.symm), ht⟩

/-- The variant reaches its store with any `y <= x`. -/
theorem variant_runs (σ : State Total []) (a b : PrimTy.uint.Denote) (h : b.1 ≤ a.1) :
    variant.Runs havoc σ (.ok ⟨locals σ a b, List.prefix_refl _⟩) :=
  runs_seq (decls_runs σ) (runs_seq (asm_runs σ _ _ ⟨0, rfl⟩ _ (fun _ => rfl) fun _ => rfl)
    (runs_seq (checkX_runs σ _ _ (show (0 : Int) ≤ 100 by decide)) (runs_seq
      (asm_runs σ _ _ a b (by simp) (by simp)) (checkY_runs σ _ _ h))))

/-- An outcome of the variant past the bound: `total = 202`, stored from `x = y = 101`. -/
theorem variant_exceeds (σ : State Total []) :
    ∃ o, (body variant).Runs havoc σ (.ok o) ∧ total o.st = 202 := by
  obtain ⟨o, hs, ht⟩ := store_locals σ ⟨101, rfl⟩ ⟨101, rfl⟩ (show (101 : Int) + 101 < 2 ^ 256 by omega)
  exact ⟨_, runs_seq (variant_runs σ _ _ (Int.le_refl _)) (runs_one.mpr hs.symm), ht⟩

def maxWord : PrimTy.uint.Denote := ⟨2 ^ 256 - 1, by simp only [PrimTy.inRange, decide_eq_true_eq]; omega⟩
/-- An outcome of the variant whose store overflows, and reverts: both locals the largest word. -/
theorem variant_overflows (σ : State Total []) :
    variant.Runs havoc σ (.ok ⟨locals σ maxWord maxWord, List.prefix_refl _⟩) ∧
      store.runR (locals σ maxWord maxWord) = .error .revert :=
  ⟨variant_runs σ maxWord maxWord (Int.le_refl _),
    (store_run _).2 (show (2 : Int) ^ 256 ≤ (2 ^ 256 - 1) + (2 ^ 256 - 1) by omega)⟩

/-- **The variant refutes both parts of the claim.** -/
theorem variant_refuted :
    (¬ ∀ σ o, (body variant).Runs havoc σ (.ok o) → total o.st ≤ 2 * 100) ∧
    (¬ ∀ σ o, variant.Runs havoc σ (.ok o) → StoreOk o.st) := by
  constructor <;> intro h
  · obtain ⟨o, hr, ht⟩ := variant_exceeds (State.init Total); have := h _ o hr; omega
  · obtain ⟨hr, hs⟩ := variant_overflows (State.init Total)
    obtain ⟨_, hk, _⟩ := h _ _ hr; cases hs.symm.trans hk

/-! ## Every conforming filler -/
/-- The claim of the typed run, each hole run by `f`. -/
def FilledClaim (f : Filler Total) (p : HProg Total [] Locals) : Prop :=
  (∀ σ o, (body p).fill f σ = .ok o → total o.st ≤ 2 * 100) ∧
  (∀ σ o, p.fill f σ = .ok o → StoreOk o.st)

/-- A claim on the abstraction holds of the typed run, by the goal's theorem. -/
theorem filled {p : HProg Total [] Locals} (h : Claim p) (f : Filler Total) (hf : f.Conforms) :
    FilledClaim f p :=
  have transfer := partialVerificationSound_proof.2.1 Total f hf [] Locals
  ⟨fun σ => transfer (body p) σ (fun r => ∀ o, r = .ok o → total o.st ≤ 2 * 100)
      fun _ hr o e => h.1 σ o (e ▸ hr),
   fun σ => transfer p σ (fun r => ∀ o, r = .ok o → StoreOk o.st)
      fun _ hr o e => h.2 σ o (e ▸ hr)⟩

theorem guarded_filled : ∀ f : Filler Total, f.Conforms → FilledClaim f guarded := filled guarded_claim
theorem repaired_filled : ∀ f : Filler Total, f.Conforms → FilledClaim f repaired := filled repaired_claim

def idle : Filler Total := fun _ _ σ => .ok ⟨σ, List.prefix_refl _⟩
theorem idle_conforms : idle.Conforms := fun _ fp σ => fp.leaves_self σ
theorem fill_seq {f : Filler Total} {Γ Γ₁ Γ₂ : Ctx} {p : HProg Total Γ Γ₁} {q : HProg Total Γ₁ Γ₂}
    {σ : State Total Γ} {o₁ : Out Total σ.H Γ₁} {o₂ : Out Total o₁.st.H Γ₂}
    (h₁ : p.fill f σ = .ok o₁) (h₂ : q.fill f o₁.st = .ok o₂) :
    (HProg.seq p q).fill f σ = .ok ⟨o₂.st, o₁.ext.trans o₂.ext⟩ := by
  show TRun.seq (p.fill f) (q.fill f) σ = _; simp only [TRun.seq, h₁, h₂]; rfl

theorem fill_one {f : Filler Total} {s σ} {r : TRes (Out Total σ.H Locals)} (h : (one s).Runs f.graph σ r) :
    (one s).fill f σ = r :=
  (runs_one.mp ((one s).fill_runs f σ)).trans (runs_one.mp h).symm

/-- Not vacuous: `idle` conforms, and both bodies return under it. -/
theorem idle_returns (σ : State Total []) :
    (∃ o, (body guarded).fill idle σ = .ok o) ∧ ∃ o, (body repaired).fill idle σ = .ok o := by
  have hx := fill_one (checkX_runs (I := idle.graph) σ ⟨0, rfl⟩ ⟨0, rfl⟩ (show (0 : Int) ≤ 100 by decide))
  have hy := fill_one (checkY_runs (I := idle.graph) σ ⟨0, rfl⟩ ⟨0, rfl⟩ (Int.le_refl _))
  obtain ⟨o, hs, _⟩ := store_locals σ ⟨0, rfl⟩ ⟨0, rfl⟩ (show (0 : Int) + 0 < 2 ^ 256 by omega)
  have hs := fill_one (f := idle) (runs_one.mpr hs.symm)
  have hd : (HProg.prog decls).fill idle σ = .ok ⟨locals σ ⟨0, rfl⟩ ⟨0, rfl⟩, List.prefix_refl _⟩ := rfl
  have hole (ls) (τ : State Total Locals) : (asm ls).fill idle τ = .ok ⟨τ, List.prefix_refl _⟩ := rfl
  exact ⟨⟨_, fill_seq (fill_seq hd (fill_seq (hole _ _) (fill_seq hx (fill_seq (hole _ _) hy)))) hs⟩,
    ⟨_, fill_seq (fill_seq hd (fill_seq (hole _ _) (fill_seq hx
      (fill_seq (hole _ _) (fill_seq hx hy))))) hs⟩⟩

/-! ## Exchanging adjacent holes -/
section Swap
variable {C : Contract} {Γ Γ' : Ctx}

/-- The local `i` is in the footprint. -/
abbrev Writes (a : Footprint Γ) {t : LTy} (i : Idx Γ t) : Prop := ⟨t, i⟩ ∈ a.locals

/-- No component and no local is in both footprints. -/
def Disjoint (a b : Footprint Γ) : Prop :=
  (a.storage && b.storage) = false ∧ (a.balances && b.balances) = false ∧
  (a.memory && b.memory) = false ∧ ∀ v ∈ a.locals, v ∉ b.locals

/-- `a` writes no memory, or `b` assigns no memory local. -/
def NoFreshRef (a b : Footprint Γ) : Prop :=
  a.memory = true → ∀ (R : RefTy) (i : Idx Γ (.mem R)), ¬ Writes b i

/-- Locals with a chosen property at each position. -/
theorem env_exists {H : HTy} : {Γ : Ctx} → {P : (t : LTy) → Idx Γ t → t.TDenote C H → Prop} →
    (∀ t i, ∃ v, P t i v) → ∃ e : TEnv C H Γ, ∀ t i, P t i (TEnv.get i e)
  | [], _, _ => ⟨(), fun _ i => nomatch i⟩
  | _ :: _, P, h => by
    obtain ⟨v, hv⟩ := h _ .here
    obtain ⟨e, he⟩ := env_exists (P := fun t i => P t (.there i)) fun t i => h t (.there i)
    exact ⟨(v, e), fun t i => by cases i with | here => exact hv | there i => exact he t i⟩

/-- The writes of two holes, made in the other order. -/
theorem leaves_swap {a b : Footprint Γ} (hm : NoFreshRef a b) {σ : State C Γ} {o₁ : Out C σ.H Γ}
    {o₂ : Out C o₁.st.H Γ} (h₁ : a.Leaves σ o₁) (h₂ : b.Leaves o₁.st o₂) :
    ∃ (m : Out C σ.H Γ) (e : m.st.H <+: o₂.st.H), b.Leaves σ m ∧ a.Leaves m.st ⟨o₂.st, e⟩ := by
  obtain ⟨t₁, s₁, b₁, m₁, l₁⟩ := h₁
  obtain ⟨t₂, s₂, b₂, m₂, l₂⟩ := h₂
  -- the heap between: `b`'s where it writes memory, else the first one
  have mid : ∃ (H : HTy) (hp : Heap H) (e₁ : σ.H <+: H) (e₂ : H <+: o₂.st.H),
      (b.memory = false → H = σ.H ∧ HEq hp σ.heap) ∧
      (a.memory = false → o₂.st.H = H ∧ HEq o₂.st.heap hp) ∧
      ∀ (t : LTy) (i : Idx Γ t), Writes b i →
        ∃ v : t.TDenote C H, LTy.TDenote.wk e₂ t v = TEnv.get i o₂.st.env := by
    cases hb : b.memory with
    | true => exact ⟨o₂.st.H, o₂.st.heap, o₁.ext.trans o₂.ext, List.prefix_refl _, nofun,
        fun _ => ⟨rfl, HEq.rfl⟩, fun t i _ => ⟨_, LTy.TDenote.wk_self _ t _⟩⟩
    | false =>
      refine ⟨σ.H, σ.heap, List.prefix_refl _, o₁.ext.trans o₂.ext, fun _ => ⟨rfl, HEq.rfl⟩,
        fun ha => ⟨(m₂ hb).1.trans (m₁ ha).1, (m₂ hb).2.trans (m₁ ha).2⟩, fun t i hi => ?_⟩
      generalize TEnv.get i o₂.st.env = w, o₁.ext.trans o₂.ext = e
      cases ha : a.memory with
      | true => cases t with
        | mem R => exact absurd hi (hm ha R i)
        | _ => exact ⟨w, rfl⟩
      | false =>
        have hH := (m₂ hb).1.trans (m₁ ha).1
        revert w e; rw [hH]; exact fun w e => ⟨w, LTy.TDenote.wk_self e t w⟩
  obtain ⟨H, hp, e₁, e₂, hb, ha, hl⟩ := mid
  obtain ⟨env, he⟩ := env_exists (C := C) (H := H) (Γ := Γ)
    (P := fun t i v => (Writes b i → LTy.TDenote.wk e₂ t v = TEnv.get i o₂.st.env) ∧
      (¬ Writes b i → v = LTy.TDenote.wk e₁ t (TEnv.get i σ.env)))
    fun t i => by
      by_cases hi : Writes b i
      · obtain ⟨v, hv⟩ := hl t i hi; exact ⟨v, fun _ => hv, fun h => absurd hi h⟩
      · exact ⟨_, fun h => absurd h hi, fun _ => rfl⟩
  refine ⟨⟨⟨if b.storage then o₂.st.storage else σ.storage, H, hp, env,
    if b.balances then o₂.st.net else σ.net,
    if b.balances then o₂.st.selfBalance else σ.selfBalance, σ.tx⟩, e₁⟩, e₂,
    ⟨rfl, fun h => by simp [h], fun h => by simp [h], hb, fun t i hi => (he t i).2 hi⟩,
    t₂.trans t₁, fun h => ?_, fun h => ?_, ha, fun t i hi => ?_⟩
  · cases hs : b.storage <;> first | rfl | exact (s₂ hs).trans (s₁ h)
  · cases hs : b.balances
    · exact ⟨(b₂ hs).1.trans (b₁ h).1, (b₂ hs).2.trans (b₁ h).2⟩
    · exact ⟨rfl, rfl⟩
  · show TEnv.get i o₂.st.env = LTy.TDenote.wk e₂ t (TEnv.get i env)
    by_cases hj : Writes b i
    · exact ((he t i).1 hj).symm
    · rw [l₂ t i hj, l₁ t i hi, (he t i).2 hj, LTy.TDenote.wk_trans, LTy.TDenote.wk_trans]

theorem swap_half {a b : Footprint Γ} (hm : NoFreshRef a b) {j k : HavocKind} {σ : State C Γ}
    {r : TRes (Out C σ.H Γ)}
    (h : (HProg.seq (.hole j a) (.hole k b)).Runs havoc σ r) :
    (HProg.seq (.hole k b) (.hole j a)).Runs havoc σ r := by
  cases h with
  | seqErr => exact .seqErr (.hole trivial)
  | @seqOk _ _ _ _ _ _ _ r h₁ h₂ =>
    cases r with
    | error => exact .seqErr (.hole trivial)
    | ok =>
      obtain ⟨m, e, hb, ha⟩ := leaves_swap hm (runs_hole_ok h₁) (runs_hole_ok h₂)
      have := runs_seq (runs_hole (k := k) hb) (runs_hole (k := j) ha); exact this

/-- **Two adjacent holes exchange**: the same outcomes in either order, halts
included, when neither writes memory while the other assigns a memory local. The
footprints need not be disjoint. -/
theorem swap_holes {a b : Footprint Γ} (hab : NoFreshRef a b) (hba : NoFreshRef b a)
    (j k : HavocKind) (σ : State C Γ) (r : TRes (Out C σ.H Γ)) :
    (HProg.seq (.hole j a) (.hole k b)).Runs havoc σ r ↔
      (HProg.seq (.hole k b) (.hole j a)).Runs havoc σ r :=
  ⟨swap_half hab, swap_half hba⟩

/-- The same before any continuation `q`. -/
theorem swap_holes_then {a b : Footprint Γ} (hab : NoFreshRef a b) (hba : NoFreshRef b a)
    (j k : HavocKind) (q : HProg C Γ Γ') (σ : State C Γ) (r : TRes (Out C σ.H Γ')) :
    (HProg.seq (.hole j a) (.seq (.hole k b) q)).Runs havoc σ r ↔
      (HProg.seq (.hole k b) (.seq (.hole j a) q)).Runs havoc σ r := by
  have half {a b : Footprint Γ} (hm : NoFreshRef a b) {j k : HavocKind}
      (h : (HProg.seq (.hole j a) (.seq (.hole k b) q)).Runs havoc σ r) :
      (HProg.seq (.hole k b) (.seq (.hole j a) q)).Runs havoc σ r := by
    cases h with
    | seqErr => exact .seqErr (.hole trivial)
    | seqOk h₁ h => cases h with
      | seqErr => exact .seqErr (.hole trivial)
      | @seqOk _ _ _ _ _ _ _ r h₂ h₃ =>
        obtain ⟨m, e, hb, ha⟩ := leaves_swap hm (runs_hole_ok h₁) (runs_hole_ok h₂)
        have := HProg.Runs.seqOk (runs_hole (k := k) hb) (.seqOk (runs_hole (k := j) ha) h₃)
        cases r <;> exact this
  exact ⟨half hab, half hba⟩
end Swap

/-- The holes of `guarded`, were they adjacent. -/
example (σ : State Total Locals) (r : TRes (Out Total σ.H Locals)) :
    (HProg.seq (asm [⟨_, x⟩]) (asm [⟨_, y⟩])).Runs havoc σ r ↔
      (HProg.seq (asm [⟨_, y⟩]) (asm [⟨_, x⟩])).Runs havoc σ r :=
  swap_holes (by intro h; cases h) (by intro h; cases h) _ _ σ r

/-- **Disjointness alone is not enough**: a hole that allocates, then one that
points a memory local at the new object. In the other order the local is
written while the object does not exist yet, so that outcome is lost. -/
theorem swap_holes_separated : ∃ (Γ : Ctx) (a b : Footprint Γ) (σ : State Total Γ)
    (r : TRes (Out Total σ.H Γ)), Disjoint a b ∧
    (HProg.seq (.hole .assembly a) (.hole .assembly b)).Runs havoc σ r ∧
    ¬ (HProg.seq (.hole .assembly b) (.hole .assembly a)).Runs havoc σ r := by
  let A : RefTy := .array (.prim .uint)
  let i : Idx [.mem A] (.mem A) := .here
  let σ : State Total [.mem A] := (State.init Total).push (t := .mem A) none
  let g := σ.allocDefaultG A rfl
  let a : Footprint [.mem A] := { memory := true }
  let b : Footprint [.mem A] := { locals := [⟨_, i⟩] }
  have h₁ : a.Leaves σ ⟨g.st, g.ext⟩ :=
    ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun, fun t i _ => TEnv.get_wk _ i _⟩
  have h₂ : b.Leaves g.st ⟨g.st.setLocal i (some g.val), List.prefix_refl _⟩ := by
    refine ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, fun t j hj => ?_⟩
    cases j with
    | here => exact absurd (List.mem_singleton.mpr rfl) hj
    | there j => cases j
  refine ⟨_, a, b, σ, _, ⟨rfl, rfl, rfl, nofun⟩, runs_seq (runs_hole h₁) (runs_hole h₂), fun h => ?_⟩
  obtain ⟨m, ⟨_, _⟩, hb, ha, e⟩ := runs_seq_ok h; cases e
  have hH : m.st.H = [] := ((runs_hole_ok hb).2.2.2.1 rfl).1
  have hw := (runs_hole_ok ha).2.2.2.2 _ i nofun
  obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp hw.symm
  have := r.get?; simp [hH] at this

/-- info: 'Solidity.Examples.PartialVerification.Sequence.guarded_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guarded_claim
/-- info: 'Solidity.Examples.PartialVerification.Sequence.guarded_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guarded_reaches
/-- info: 'Solidity.Examples.PartialVerification.Sequence.guarded_first_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guarded_first_check
/-- info: 'Solidity.Examples.PartialVerification.Sequence.second_hole_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms second_hole_keeps
/-- info: 'Solidity.Examples.PartialVerification.Sequence.variant_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms variant_refuted
/-- info: 'Solidity.Examples.PartialVerification.Sequence.repaired_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_claim
/-- info: 'Solidity.Examples.PartialVerification.Sequence.guarded_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guarded_filled
/-- info: 'Solidity.Examples.PartialVerification.Sequence.repaired_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_filled
/-- info: 'Solidity.Examples.PartialVerification.Sequence.idle_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms idle_returns
/-- info: 'Solidity.Examples.PartialVerification.Sequence.swap_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms swap_holes
/-- info: 'Solidity.Examples.PartialVerification.Sequence.swap_holes_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms swap_holes_then
/-- info: 'Solidity.Examples.PartialVerification.Sequence.swap_holes_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms swap_holes_separated

end Solidity.Examples.PartialVerification.Sequence
