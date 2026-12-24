import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Tools.Run
import Solidity.Calculus.Surface
import Solidity.Calculus.Sum.Update

/-!
# Partial verification: a hole in one branch, and the policy that denies it

```solidity
contract Branches {
    bool fast; uint x;
    function bump() public {
        if (fast) { assembly { /* may write storage */ } } else { x += 1; }
    }
}
```

The body is written by hand as an abstracted program (`HProg`); no import mode
prints one. From `!fast` its outcomes are exactly those of `x += 1;`
(`slow_exact`), so what the typed branch does is proved in spite of the hole
(`slow_grows`). From `fast` the hole may leave any storage (`fast_any_storage`),
and "`x` grew by 1" fails (`fast_refutes`). A local outside a hole's footprint
keeps its value over a block (`block_keeps`). The kinds a body uses are
computed and denied (`denied`), and a body without holes is its typed run
(`holeless_exact`, `kinds_nil_exact`).
-/

namespace Solidity.Examples.PartialVerification.Branches

open Solidity Solidity.Frontend.Havoc
open Solidity.MappingSum (readWord read_save bounds)

def Branches : Contract := contract!{ bool fast; uint x; }

local instance : InContract := ⟨Branches⟩
open scoped Scoped

abbrev fastAt : SRef Branches (.prim .bool) := .ofRoot "fast" rfl
abbrev xAt : SRef Branches (.prim .uint) := .ofRoot "x" rfl

/-- `x += 1;` -/
def addOne : Prog Branches [] [] := sol{ x += 1; }

/-- `assembly { … }`, which may halt or write storage, and writes nothing else. -/
def asm : HProg Branches [] [] := .hole .assembly { storage := true }

/-- `if (fast) { assembly { … } } else { x += 1; }` -/
def bump : HProg Branches [] [] :=
  .ite (.read (.root "fast" rfl)) .refl asm .refl (.prog addOne)

/-- The state's `fast`. -/
def Fast (σ : State Branches []) (b : Bool) : Prop :=
  σ.storage.find fastAt = some (.prim (p := .bool) b)

/-- `x` grew by 1, if the run ends normally. -/
def Grew (σ : State Branches []) (r : TRes (Out Branches σ.H [])) : Prop :=
  ∀ o, r = .ok o → readWord o.st.storage xAt = readWord σ.storage xAt + 1

private theorem fast_eval {σ : State Branches []} {b : Bool} (h : Fast σ b) :
    (Val.read (.root "fast" rfl) : Val Branches [] .bool).evalT σ = .ok b := by
  show (TRes.ofOpt (σ.storage.find fastAt) >>= fun v => pure v.view) = _
  rw [show σ.storage.find fastAt = _ from h]; rfl

private theorem map_drop_refl {σ : State Branches []} (r : TRes (Out Branches σ.H [])) :
    (r.map fun o => (⟨o.st.drop .refl, o.ext⟩ : Out Branches σ.H [])) = r := by
  cases r <;> rfl

/-! ## From `!fast`: the hole costs nothing -/

/-- From `!fast` the outcomes of the abstraction are the typed branch's one
result, whether it stores the sum or halts at an overflow. -/
theorem slow_exact {σ : State Branches []} (h : Fast σ false)
    (r : TRes (Out Branches σ.H [])) : bump.Runs havoc σ r ↔ r = addOne.runR σ := by
  constructor
  · intro hr
    cases hr with
    | iteErr hc => rw [fast_eval h] at hc; cases hc
    | iteThen hc hv => rw [fast_eval h] at hc; cases hc; cases hv
    | iteElse _ _ he => rw [map_drop_refl]; exact (runs_prog_iff _ _ _ _).mp he
  · rintro rfl
    have := HProg.Runs.iteElse (h₁ := .refl) (h₂ := .refl) (t := asm) (fast_eval h) rfl
      (HProg.Runs.prog (I := havoc) addOne σ)
    rwa [map_drop_refl] at this

/-- `x += 1;` adds 1 to `x` when it ends normally. -/
theorem addOne_grows (σ : State Branches []) : Grew σ (addOne.runR σ) := by
  intro o ho
  replace ho : TRun.seq (fun τ => opStoreT τ .add xAt ⟨1, rfl⟩) TRun.nil σ = .ok o := ho
  unfold TRun.seq at ho
  split at ho
  · rename_i o' h'
    obtain ⟨old, hf, h'⟩ := tbind_ok_inv h'
    obtain ⟨w, hw, h'⟩ := tbind_ok_inv h'
    obtain ⟨st, hs, h'⟩ := tbind_ok_inv h'
    cases h'; cases ho
    show readWord st xAt = _
    rw [read_save (TRes.ofOpt_ok hs)]
    unfold readWord
    rw [TRes.ofOpt_ok hf]
    cases old with
    | prim x =>
      have hw : PrimTy.uint.ofInt? (x.val + 1) = some w := TRes.ofOpt_ok hw
      simp only [PrimTy.ofInt?] at hw
      split at hw <;> cases hw
      rfl
  · cases ho

/-- From `!fast` the claim holds of every outcome of the abstraction. -/
theorem slow_grows {σ : State Branches []} (h : Fast σ false)
    (r : TRes (Out Branches σ.H [])) (hr : bump.Runs havoc σ r) : Grew σ r :=
  (slow_exact h r).mp hr ▸ addOne_grows σ

/-- The claim is not vacuous: from the initial state, `fast` unset, the
abstraction ends normally, and `x` is 1. -/
theorem slow_init : Fast (State.init Branches) false ∧
    ∃ o, bump.Runs havoc (State.init Branches) (.ok o) ∧ readWord o.st.storage xAt = 1 := by
  refine ⟨rfl, ?_⟩
  cases hr : addOne.runR (State.init Branches) with
  | error e => exact absurd hr (by intro h; cases h)
  | ok o => exact ⟨o, (slow_exact (σ := State.init Branches) rfl _).mpr hr.symm, addOne_grows _ o hr⟩

/-! ## From `fast`: the claim fails -/

/-- From `fast` every storage is an outcome of the abstraction. -/
theorem fast_any_storage {σ : State Branches []} (h : Fast σ true) (st : Storage Branches) :
    bump.Runs havoc σ (.ok ⟨σ.withStorage st, List.prefix_refl _⟩) :=
  have hole : asm.Runs havoc σ (.ok ⟨σ.withStorage st, List.prefix_refl _⟩) :=
    .hole ⟨rfl, nofun, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, fun _ i => nomatch i⟩
  .iteThen (h₁ := .refl) (h₂ := .refl) (e := .prog addOne) (fast_eval h) rfl hole

/-- From `fast`, whatever `x` holds, the claim fails: the hole may reset the
storage, which leaves `x` at 0, not one more than it was. -/
theorem fast_refutes {σ : State Branches []} (h : Fast σ true) :
    bump.Runs havoc σ (.ok ⟨σ.withStorage (Storage.init Branches), List.prefix_refl _⟩) ∧
    ¬ Grew σ (.ok ⟨σ.withStorage (Storage.init Branches), List.prefix_refl _⟩) := by
  refine ⟨fast_any_storage h _, fun hg => ?_⟩
  have h0 : (0 : Int) = readWord σ.storage xAt + 1 := hg _ rfl
  have := (bounds σ.storage xAt).1
  omega

/-- Some state has `fast` set. -/
theorem fast_state : ∃ σ : State Branches [], Fast σ true := by
  cases h : (State.init Branches).storage.save fastAt (.prim (p := .bool) true) with
  | none => cases h
  | some st => exact ⟨(State.init Branches).withStorage st, Storage.find_save_same h⟩

/-! ## A block with a local around a hole -/

/-- `uint t = 1;` -/
def declT {C : Contract} {Γ : Ctx} : Prog C Γ (.val .uint :: Γ) :=
  .cons (.declLocal .uint (.user "t") (some (.simple (.lit 1 rfl)))) .nil

/-- `{ uint t = 1; assembly { … } }`, the hole within the footprint `fp`. -/
def aroundHole {C : Contract} {Γ : Ctx} (fp : Footprint (.val .uint :: Γ)) : HProg C Γ Γ :=
  .block (.push .refl) (.seq (.prog declT) (.hole .assembly fp))

/-- An outer local the footprint does not list keeps its value after the
block (weakened along the heap, which the hole may grow). -/
theorem block_keeps {C : Contract} {Γ : Ctx} (fp : Footprint (.val .uint :: Γ))
    {t : LTy} (i : Idx Γ t) (hi : ⟨t, .there i⟩ ∉ fp.locals) {σ : State C Γ} {o : Out C σ.H Γ}
    (h : (aroundHole fp).Runs havoc σ (.ok o)) :
    TEnv.get i o.st.env = LTy.TDenote.wk o.ext t (TEnv.get i σ.env) := by
  generalize hr : (Except.ok o : TRes _) = r at h
  cases h with
  | block hb =>
    cases hb with
    | seqErr _ => cases hr
    | seqOk hp hh =>
      cases (runs_prog_iff _ _ _ _).mp hp
      cases hh with
      | hole hl =>
        rename_i r
        cases r with
        | error _ => cases hr
        | ok o₂ => cases hr; exact hl.2.2.2.2 t (.there i) hi

/-- The same for a word: the outer `y` reads the same after the block. -/
theorem block_keeps_word {C : Contract} (σ : State C [.val .uint]) (o : Out C σ.H [.val .uint])
    (h : (aroundHole { storage := true, memory := true, locals := [⟨_, .here⟩] }).Runs havoc σ (.ok o)) :
    TEnv.get .here o.st.env = TEnv.get .here σ.env :=
  block_keeps _ .here (by simp) h

/-- That block can end normally, the hole doing nothing. -/
theorem block_ends {C : Contract} (σ : State C [.val .uint]) :
    (aroundHole { storage := true, memory := true, locals := [⟨_, .here⟩] }).Runs havoc σ
      (.ok ⟨σ, List.prefix_refl _⟩) := by
  let τ := σ.push (t := .val .uint) ⟨1, rfl⟩
  have hole : (HProg.hole (C := C) .assembly
      { storage := true, memory := true, locals := [⟨.val .uint, .here (Γ := [.val .uint])⟩] }).Runs
      havoc τ (.ok ⟨τ, List.prefix_refl _⟩) := .hole (Footprint.leaves_self _ τ)
  exact .block (.seqOk (σ := σ) (o := ⟨τ, List.prefix_refl _⟩) (.prog declT σ) hole)

/-- A control: once the footprint lists `y`, the block may leave any word in it. -/
theorem block_listed {C : Contract} (σ : State C [.val .uint]) (w : PrimTy.uint.Denote) :
    (aroundHole { locals := [⟨_, .there .here⟩] }).Runs havoc σ
      (.ok ⟨σ.setLocal .here w, List.prefix_refl _⟩) := by
  let τ := σ.push (t := .val .uint) ⟨1, rfl⟩
  have hole : (HProg.hole (C := C) .assembly
      { locals := [⟨.val .uint, .there (.here (Γ := []))⟩] }).Runs havoc τ
      (.ok ⟨τ.setLocal (.there .here) w, List.prefix_refl _⟩) := by
    refine .hole ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩, fun t i hi => ?_⟩
    refine (?_ : _ = TEnv.get i τ.env).trans (LTy.TDenote.wk_self _ t _).symm
    match i with
    | .here => rfl
    | .there .here => exact absurd (List.mem_singleton.mpr rfl) hi
  exact .block (.seqOk (σ := σ) (o := ⟨τ, List.prefix_refl _⟩) (.prog declT σ) hole)

/-! ## Kinds and the policy -/

/-- `assembly { … }` and then a call to an undeclared contract. -/
def two : HProg Branches [] [] := .seq asm (.hole .external (.call false []))

theorem two_kinds : two.kinds = [.assembly, .external] := rfl

/-- Denying either kind refuses the body (the goal's last part). -/
theorem denied (k : HavocKind) : HavocKind.allows [k] two.kinds = false :=
  partialVerificationSound_proof.2.2.2.2 _ _ _ two k (by cases k <;> decide)

/-- Denying nothing admits it. -/
theorem admitted : HavocKind.allows [] two.kinds = true := rfl

/-- The branching body is refused for its one hole, though from `!fast` the
hole is never reached: the policy reads the body, not its runs. -/
theorem bump_denied : bump.kinds = [.assembly] ∧
    HavocKind.allows [.assembly] bump.kinds = false ∧
    HavocKind.allows [.external] bump.kinds = true := ⟨rfl, rfl, rfl⟩

/-! ## Without holes -/

/-- A typed program has no kinds, and its outcomes are exactly its typed run
(the goal's third part). -/
theorem holeless_exact {C : Contract} {Γ Γ' : Ctx} (P : Prog C Γ Γ') :
    (HProg.prog P).kinds = [] ∧ ∀ (σ : State C Γ) (r : TRes (Out C σ.H Γ')),
      (HProg.prog P).Runs havoc σ r ↔ r = P.runR σ :=
  ⟨rfl, partialVerificationSound_proof.2.2.1 C Γ Γ' P⟩

/-- A run of a body without kinds is the run its pieces combine to. -/
private theorem kinds_nil_unique {C : Contract} (f : Filler C) {Γ Γ' : Ctx} {p : HProg C Γ Γ'}
    {σ : State C Γ} {r : TRes (Out C σ.H Γ')} (h : p.Runs havoc σ r) (hk : p.kinds = []) :
    r = p.fill f σ := by
  induction h with
  | prog => rfl
  | hole => cases hk
  | seqOk _ _ ih₁ ih₂ =>
    have hk := List.append_eq_nil_iff.mp hk
    simp only [HProg.fill, TRun.seq, ← ih₁ hk.1, ← ih₂ hk.2]
  | seqErr _ ih =>
    simp only [HProg.fill, TRun.seq, ← ih (List.append_eq_nil_iff.mp hk).1]
  | iteErr hc => simp only [HProg.fill, TRun.ite, hc]; rfl
  | iteThen hc hv _ ih =>
    simp only [HProg.fill, TRun.ite, hc, ← ih (List.append_eq_nil_iff.mp hk).1]
    simp [bind, Except.bind, hv]
  | iteElse hc hv _ ih =>
    simp only [HProg.fill, TRun.ite, hc, ← ih (List.append_eq_nil_iff.mp hk).2]
    simp [bind, Except.bind, hv]
  | block _ ih => simp only [HProg.fill, TRun.block, ← ih hk]

/-- So for sequences, branches and blocks too: a body whose kinds are empty
has one outcome, its pieces run by the typed run's own combinators; the filler
is never read. That it is an outcome is the goal's second part. -/
theorem kinds_nil_exact {C : Contract} {Γ Γ' : Ctx} (p : HProg C Γ Γ') (hk : p.kinds = [])
    (f : Filler C) (σ : State C Γ) (r : TRes (Out C σ.H Γ')) :
    p.Runs havoc σ r ↔ r = p.fill f σ := by
  refine ⟨fun h => kinds_nil_unique f h hk, ?_⟩
  rintro rfl
  have h := partialVerificationSound_proof.2.1 C (fun _ _ σ => .ok ⟨σ, List.prefix_refl _⟩)
    (fun _ fp σ => fp.leaves_self σ) Γ Γ' p σ (p.Runs havoc σ) fun _ h => h
  rwa [kinds_nil_unique f h hk] at h

/-- info: 'Solidity.Examples.PartialVerification.Branches.slow_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slow_exact
/-- info: 'Solidity.Examples.PartialVerification.Branches.slow_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slow_grows
/-- info: 'Solidity.Examples.PartialVerification.Branches.slow_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slow_init
/-- info: 'Solidity.Examples.PartialVerification.Branches.fast_any_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fast_any_storage
/-- info: 'Solidity.Examples.PartialVerification.Branches.fast_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fast_refutes
/-- info: 'Solidity.Examples.PartialVerification.Branches.fast_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fast_state
/-- info: 'Solidity.Examples.PartialVerification.Branches.block_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms block_keeps
/-- info: 'Solidity.Examples.PartialVerification.Branches.block_keeps_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms block_keeps_word
/-- info: 'Solidity.Examples.PartialVerification.Branches.block_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms block_ends
/-- info: 'Solidity.Examples.PartialVerification.Branches.block_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms block_listed
/-- info: 'Solidity.Examples.PartialVerification.Branches.denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms denied
/-- info: 'Solidity.Examples.PartialVerification.Branches.holeless_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms holeless_exact
/-- info: 'Solidity.Examples.PartialVerification.Branches.kinds_nil_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kinds_nil_exact

end Solidity.Examples.PartialVerification.Branches
