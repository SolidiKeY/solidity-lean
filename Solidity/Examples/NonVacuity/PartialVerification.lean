import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Syntax.Splice

/-!
# Partial verification: its premises are met by a body with a hole

`Solidity.Goals.partialVerificationSound` at one body with a real hole:

```solidity
contract Vault {
    uint total;
    function f() {
        total = 7; uint a = 7; uint b = 7;
        assembly { … }                      // may write storage and `b`
        uint c = a; uint d = b;
    }
}
```

* Premises and conclusion: `mayScribble_conforms`, `scribble_conforms`,
  `row_c`, and the five clauses at this body, `goal_at_body`.
* Two behaviours of the hole: `scribble` writes its footprint, `halts`
  reverts; `two_behaviours`.
* Outside the footprint, `c == 7` after every run (`row_c`); inside it, the
  same claim of `d`, and of `total`, is false (`row_d_false`,
  `row_total_false`).
* Each premise dropped alone, with the conclusion false: `clause1_needs_conforms`,
  `clause1_needs_run`, `clause2_needs_conforms`, `clause2_needs_row`,
  `clause5_needs_mem`. Clauses 3 and 4 have no hypothesis, only a shape (no
  hole; a call's footprint): `clause3_needs_no_hole`, `clause4_needs_storage`,
  `clause4_needs_balances` leave the shape.
-/

namespace Solidity.Examples.NonVacuity.PartialVerification

open Solidity Solidity.Frontend.Havoc

def Vault : Contract := contract!{ uint total; }

/-- The locals at the hole: `b`, then `a`. -/
abbrev Mid : Ctx := [.val .uint, .val .uint]

/-- The locals at the end: `d`, `c`, `b`, `a`. -/
abbrev End : Ctx := .val .uint :: .val .uint :: Mid

abbrev a : Idx Mid (.val .uint) := .there .here
abbrev b : Idx Mid (.val .uint) := .here
abbrev c : Idx End (.val .uint) := .there .here
abbrev d : Idx End (.val .uint) := .here

/-- `total = 7; uint a = 7; uint b = 7;` -/
def before : Prog Vault [] Mid :=
  sol[Vault]{ total = 7; uint a = 7; uint b = 7; }

/-- `uint c = a; uint d = b;` -/
def after : Prog Vault Mid End :=
  .cons (.declLocal .uint (.user "c") (some (.simple (.local a))))
    (.cons (.declLocal .uint (.user "d") (some (.simple (.local (.there b))))) .nil)

/-- What the assembly block may write: storage and `b`. -/
def footprint : Footprint Mid := { storage := true, locals := [⟨.val .uint, b⟩] }

/-- The whole body, the assembly block a hole. -/
def body : HProg Vault [] End :=
  .seq (.prog before) (.seq (.hole .assembly footprint) (.prog after))

abbrev seven : PrimTy.uint.Denote := ⟨7, rfl⟩
abbrev nine : PrimTy.uint.Denote := ⟨9, rfl⟩
abbrev zero : PrimTy.uint.Denote := ⟨0, rfl⟩

theorem nine_ne_seven : nine ≠ seven := by decide
theorem zero_ne_seven : zero ≠ seven := by decide
theorem nine_ne_zero : nine ≠ zero := by decide

/-- `total` read from a storage. -/
def total (st : Storage Vault) : Option (SVal .uint) := st.find (SRef.ofRoot "total" rfl)

/-- The state at the hole: `total`, `a` and `b` are `7`. -/
def atHole (σ : State Vault []) : State Vault Mid :=
  { σ with
    storage := σ.storage.set (f := "total") rfl (.prim seven)
    env := (seven, seven, ()) }

theorem before_run (σ : State Vault []) :
    before.runR σ = .ok ⟨atHole σ, List.prefix_refl _⟩ := rfl

/-- The state `after` leaves. -/
def finish (τ : State Vault Mid) : State Vault End :=
  { τ with env := (TEnv.get b τ.env, TEnv.get a τ.env, τ.env) }

theorem after_run (τ : State Vault Mid) :
    after.runR τ = .ok ⟨finish τ, List.prefix_refl _⟩ := rfl

theorem total_atHole (σ : State Vault []) : total (atHole σ).storage = some (.prim seven) :=
  congrArg some (SFields.get_set_same (f := "total") σ.storage rfl (.prim seven))

/-! ## Behaviours of the hole -/

/-- `9` in each listed `uint` local. -/
def nines {H : HTy} {Γ : Ctx} : List ((t : LTy) × Idx Γ t) → TEnv Vault H Γ → TEnv Vault H Γ
  | [], e => e
  | ⟨.val .uint, i⟩ :: xs, e => nines xs (TEnv.set i nine e)
  | _ :: xs, e => nines xs e

theorem get_nines {H : HTy} {Γ : Ctx} {t : LTy} (i : Idx Γ t) :
    (xs : List ((t : LTy) × Idx Γ t)) → (e : TEnv Vault H Γ) →
      (⟨t, i⟩ : (t : LTy) × Idx Γ t) ∉ xs → TEnv.get i (nines xs e) = TEnv.get i e := by
  intro xs e h
  fun_induction nines xs e with
  | case1 => rfl
  | case2 j xs e ih =>
    rw [ih fun hm => h (.tail _ hm)]
    refine TEnv.get_set_ne j i nine e fun hij => h ?_
    have ht := Idx.getElem?_toNat j
    rw [hij, Idx.getElem?_toNat i] at ht
    cases Option.some.inj ht
    rw [Idx.toNat_inj j i hij]
    exact .head _
  | case3 e x xs _ ih => exact ih fun hm => h (.tail _ hm)

/-- A block that writes its whole footprint: `total` is zeroed, each listed
`uint` local is `9`. -/
def scribble : Filler Vault := fun _ fp σ =>
  .ok ⟨{ σ with storage := if fp.storage then Storage.init Vault else σ.storage,
                env := nines fp.locals σ.env }, List.prefix_refl _⟩

/-- A block that reverts. -/
def halts : Filler Vault := fun _ _ _ => .error .revert

/-- A block that writes `a`, which its footprint does not list. -/
def stray : Filler Vault := @fun Γ _ _ => match Γ with
  | [.val .uint, .val .uint] => fun σ => .ok ⟨σ.setLocal a nine, List.prefix_refl _⟩
  | _ => fun σ => .ok ⟨σ, List.prefix_refl _⟩

/-- A block that may do either: write its footprint or revert. -/
def mayScribble : Interp Vault := fun k fp σ r => r = scribble k fp σ ∨ r = halts k fp σ

theorem scribble_conforms : scribble.Conforms := by
  intro Γ k fp σ
  refine ⟨rfl, fun h => ?_, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, fun t i hi => ?_⟩
  · simp [h]
  · rw [LTy.TDenote.wk_self]
    exact get_nines i fp.locals σ.env hi

theorem halts_conforms : halts.Conforms := fun _ _ _ => trivial

theorem mayScribble_conforms : mayScribble.Conforms := by
  intro _ k fp σ r h
  rcases h with rfl | rfl
  · exact scribble_conforms k fp σ
  · exact halts_conforms k fp σ

/-! ## Claims about the end of the body -/

variable {σ : State Vault []}

/-- The run, if it ends normally, leaves `7` in the local `i`. -/
def Is7 (i : Idx End (.val .uint)) (r : TRes (Out Vault σ.H End)) : Prop :=
  ∀ o, r = .ok o → TEnv.get i o.st.env = seven

/-- The run, if it ends normally, leaves `7` in `total`. -/
def Total7 (r : TRes (Out Vault σ.H End)) : Prop :=
  ∀ o, r = .ok o → total o.st.storage = some (.prim seven)

/-- The filled body ends normally where its hole does. -/
theorem fill_ok (f : Filler Vault) {o : Out Vault (atHole σ).H Mid}
    (h : f .assembly footprint (atHole σ) = .ok o) :
    ∃ o', body.fill f σ = .ok o' ∧ o'.st = finish o.st := by
  refine ⟨⟨finish o.st, o.ext⟩, ?_, rfl⟩
  show TRun.seq before.runR (TRun.seq (f .assembly footprint) after.runR) σ = _
  simp only [TRun.seq, before_run, h, after_run, Except.map]

/-- With the hole read by `scribble` the body ends normally, `c` as `a` was
and the footprint changed. -/
theorem fill_scribble (σ : State Vault []) : ∃ o, body.fill scribble σ = .ok o ∧
    TEnv.get c o.st.env = seven ∧ TEnv.get d o.st.env = nine ∧
    total o.st.storage = some (.prim zero) := by
  obtain ⟨o, ho, e⟩ := fill_ok (σ := σ) scribble rfl
  exact ⟨o, ho, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl⟩

theorem fill_halts (σ : State Vault []) : body.fill halts σ = .error .revert := by
  show TRun.seq before.runR (TRun.seq (halts .assembly footprint) after.runR) σ = _
  simp only [TRun.seq, before_run, halts, Except.map]

theorem not_is7_stray (σ : State Vault []) : ¬ Is7 c (body.fill stray σ) := fun h => by
  obtain ⟨o, ho, e⟩ := fill_ok (σ := σ) stray rfl
  have h7 := h o ho
  rw [e] at h7
  exact nine_ne_seven h7

theorem not_is7_scribble (σ : State Vault []) : ¬ Is7 d (body.fill scribble σ) := fun h =>
  let ⟨o, ho, _, h9, _⟩ := fill_scribble σ
  nine_ne_seven (h9.symm.trans (h o ho))

/-- A sequence that ends normally: both parts do. -/
theorem runs_seq_ok {C : Contract} {I : Interp C} {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁}
    {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {o : Out C σ.H Γ₂}
    (h : (HProg.seq p q).Runs I σ (.ok o)) :
    ∃ o₁ o₂, p.Runs I σ (.ok o₁) ∧ q.Runs I o₁.st (.ok o₂) ∧ o.st = o₂.st := by
  generalize hr : (Except.ok o : TRes (Out C σ.H Γ₂)) = r at h
  cases h with
  | seqOk h₁ h₂ =>
    obtain ⟨o₂, rfl, rfl⟩ := tmap_ok_inv hr.symm
    exact ⟨_, o₂, h₁, h₂, rfl⟩
  | seqErr => cases hr

/-- **Outside the footprint**: whatever the hole does, `c == 7` at the end. -/
theorem row_c (σ : State Vault []) : ∀ r, body.Runs havoc σ r → Is7 c r := by
  rintro _ h o rfl
  obtain ⟨o₁, o₂, h₁, h₂, he⟩ := runs_seq_ok h
  obtain ⟨o₃, o₄, h₃, h₄, he'⟩ := runs_seq_ok h₂
  cases h₃ with
  | hole hl =>
    have e₁ := ((runs_prog_iff _ _ _ _).1 h₁).trans (before_run σ)
    have e₄ := ((runs_prog_iff _ _ _ _).1 h₄).trans (after_run _)
    have ha := hl.2.2.2.2 _ a fun hm => by cases hm with | tail _ hm => cases hm
    cases e₁
    cases e₄
    rw [he, he']
    exact ha

/-! ## The premises met, the conclusion there -/

/-- A filler `I` admits at the hole runs the body as `I` does. -/
theorem runs_fill {I : Interp Vault} {f : Filler Vault}
    (h : ∀ τ : State Vault Mid, I .assembly footprint τ (f .assembly footprint τ))
    (σ : State Vault []) : body.Runs I σ (body.fill f σ) := by
  show HProg.Runs I body σ (TRun.seq before.runR (TRun.seq (f .assembly footprint) after.runR) σ)
  have hb := HProg.Runs.prog (I := I) before σ
  rw [before_run] at hb
  have hh := h (atHole σ)
  simp only [TRun.seq, before_run]
  cases hf : f .assembly footprint (atHole σ) with
  | error e => rw [hf] at hh; exact .seqOk hb (.seqErr (.hole hh))
  | ok o => rw [hf] at hh; exact .seqOk hb (.seqOk (.hole hh) (.prog after o.st))

/-- The assembly block's own runs: it may write its footprint … -/
theorem runs_scribble (σ : State Vault []) : body.Runs mayScribble σ (body.fill scribble σ) :=
  runs_fill (fun _ => Or.inl rfl) σ

/-- … or revert. -/
theorem runs_halts (σ : State Vault []) : body.Runs mayScribble σ (body.fill halts σ) :=
  runs_fill (fun _ => Or.inr rfl) σ

/-- The goal's five clauses at this body, their premises discharged; the
premise of the first, `p.Runs I σ r`, by the two runs above. -/
theorem goal_at_body (σ : State Vault []) :
    (body.Runs havoc σ (body.fill scribble σ) ∧ body.Runs havoc σ (body.fill halts σ)) ∧
    (∀ f : Filler Vault, f.Conforms → Is7 c (body.fill f σ)) ∧
    (∀ r, (HProg.prog before).Runs havoc σ r ↔ r = before.runR σ) ∧
    (∀ (τ : State Vault Mid) (st : Storage Vault) (nt : Ledger) (sb : PrimTy.uint.Denote),
      (Footprint.call false [⟨.val .uint, b⟩]).Leaves τ ⟨τ.havoc st nt sb, List.prefix_refl _⟩) ∧
    HavocKind.allows [.assembly] body.kinds = false := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := partialVerificationSound_proof
  exact ⟨⟨h₁ _ _ mayScribble_conforms _ _ _ _ _ (runs_scribble σ),
      h₁ _ _ mayScribble_conforms _ _ _ _ _ (runs_halts σ)⟩,
    fun f hf => h₂ _ f hf _ _ body σ (Is7 c) (row_c σ),
    fun r => h₃ _ _ _ before σ r, fun τ => h₄ _ _ false _ τ,
    h₅ _ _ _ body .assembly (.head _)⟩

/-- **Two behaviours** the hole admits: one ends normally with the footprint
changed (`d` read `9` from `b`, `total` is `0`), one reverts. -/
theorem two_behaviours (σ : State Vault []) :
    (∃ o, body.Runs havoc σ (.ok o) ∧ TEnv.get d o.st.env = nine ∧
      total o.st.storage = some (.prim zero)) ∧
    body.Runs havoc σ (.error .revert) := by
  obtain ⟨⟨h₁, h₂⟩, _⟩ := goal_at_body σ
  obtain ⟨o, ho, _, hd, ht⟩ := fill_scribble σ
  exact ⟨⟨o, ho ▸ h₁, hd, ht⟩, fill_halts σ ▸ h₂⟩

/-- **Inside the footprint**: the claim of `row_c` is false of `d`. -/
theorem row_d_false (σ : State Vault []) : ¬ ∀ r, body.Runs havoc σ r → Is7 d r := fun h =>
  not_is7_scribble σ (h _ (goal_at_body σ).1.1)

/-- … and of `total`, `7` before the hole. -/
theorem row_total_false (σ : State Vault []) : ¬ ∀ r, body.Runs havoc σ r → Total7 r := fun h =>
  let ⟨⟨o, ho, _, h0⟩, _⟩ := two_behaviours σ
  zero_ne_seven (SVal.prim.inj (Option.some.inj (h0.symm.trans (h _ ho o rfl))))

/-! ## Each premise dropped alone, the conclusion false -/

theorem not_runs_stray (σ : State Vault []) : ¬ body.Runs havoc σ (body.fill stray σ) := fun h =>
  not_is7_stray σ (row_c σ _ h)

theorem stray_not_conforms : ¬ stray.Conforms := fun h =>
  not_is7_stray (State.init Vault) ((goal_at_body _).2.1 stray h)

/-- Clause 1 without `I.Conforms`: a block that writes `a` has a run the
abstraction lacks. -/
theorem clause1_needs_conforms (σ : State Vault []) :
    ¬ Interp.Conforms (Filler.graph stray) ∧
      ∃ r, body.Runs (Filler.graph stray) σ r ∧ ¬ body.Runs havoc σ r :=
  ⟨fun h => stray_not_conforms fun k fp τ => h k fp τ _ rfl,
    _, body.fill_runs stray σ, not_runs_stray σ⟩

/-- Clause 1 without `p.Runs I σ r`: a result that is no run of the body. -/
theorem clause1_needs_run (σ : State Vault []) :
    mayScribble.Conforms ∧ ∃ r, ¬ body.Runs mayScribble σ r ∧ ¬ body.Runs havoc σ r :=
  ⟨mayScribble_conforms, _, fun h => not_runs_stray σ (h.overapprox mayScribble_conforms),
    not_runs_stray σ⟩

/-- Clause 2 without `f.Conforms`: the row holds, the filled run breaks it. -/
theorem clause2_needs_conforms (σ : State Vault []) :
    ¬ stray.Conforms ∧ (∀ r, body.Runs havoc σ r → Is7 c r) ∧ ¬ Is7 c (body.fill stray σ) :=
  ⟨stray_not_conforms, row_c σ, not_is7_stray σ⟩

/-- Clause 2 without the row: a conforming filler, and a claim inside the
footprint. -/
theorem clause2_needs_row (σ : State Vault []) :
    scribble.Conforms ∧ (¬ ∀ r, body.Runs havoc σ r → Is7 d r) ∧
      ¬ Is7 d (body.fill scribble σ) :=
  ⟨scribble_conforms, row_d_false σ, not_is7_scribble σ⟩

/-- Clause 3 has no hypothesis but its shape, a body without holes: with the
hole, no single result is the abstraction's. -/
theorem clause3_needs_no_hole (σ : State Vault []) :
    ¬ ∃ r₀, ∀ r, body.Runs havoc σ r ↔ r = r₀ := by
  rintro ⟨r₀, h⟩
  obtain ⟨⟨o, ho, _⟩, he⟩ := two_behaviours σ
  cases ((h _).1 ho).trans ((h _).1 he).symm

/-- Clause 4 has no hypothesis but its shape, a call's footprint: without its
storage, a resumption that zeroes `total` is outside it. -/
theorem clause4_needs_storage (σ : State Vault []) :
    ¬ ({ Footprint.call false [] with storage := false } : Footprint Mid).Leaves (atHole σ)
      ⟨(atHole σ).havoc (Storage.init Vault) σ.net σ.selfBalance, List.prefix_refl _⟩ := fun h =>
  zero_ne_seven (SVal.prim.inj (Option.some.inj ((congrArg total (h.2.1 rfl)).trans
    (total_atHole σ))))

/-- … and without its balances, one that changes the contract's funds. -/
theorem clause4_needs_balances :
    ¬ ({ Footprint.call false [] with balances := false } : Footprint []).Leaves (State.init Vault)
      ⟨(State.init Vault).havoc (Storage.init Vault) [] nine, List.prefix_refl _⟩ := fun h =>
  nine_ne_zero (h.2.2.1 rfl).2

/-- Clause 5 without `k ∈ p.kinds`: denying a kind the body does not use
admits it. -/
theorem clause5_needs_mem :
    HavocKind.external ∉ body.kinds ∧ HavocKind.allows [.external] body.kinds ≠ false := by
  decide

/-! ## Axioms -/

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.goal_at_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms goal_at_body

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.two_behaviours' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms two_behaviours

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.row_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms row_c

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.row_d_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms row_d_false

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.row_total_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms row_total_false

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause1_needs_conforms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clause1_needs_conforms

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause1_needs_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clause1_needs_run

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause2_needs_conforms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clause2_needs_conforms

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause2_needs_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clause2_needs_row

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause3_needs_no_hole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clause3_needs_no_hole

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause4_needs_storage' depends on axioms: [propext]
-/
#guard_msgs in #print axioms clause4_needs_storage

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause4_needs_balances' depends on axioms: [propext]
-/
#guard_msgs in #print axioms clause4_needs_balances

/--
info: 'Solidity.Examples.NonVacuity.PartialVerification.clause5_needs_mem' depends on axioms: [propext]
-/
#guard_msgs in #print axioms clause5_needs_mem

end Solidity.Examples.NonVacuity.PartialVerification
