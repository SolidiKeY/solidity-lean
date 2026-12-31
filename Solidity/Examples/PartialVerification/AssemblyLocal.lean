import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.SumInvariants.Operations
import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Syntax.Splice

/-!
# Partial verification: an assembly block that writes one local

```solidity
contract Pot {
    uint total;
    function add() public {
        uint x;
        assembly { … }          // writes x, nothing else
        require(x <= 100);
        total += x;
    }
}
```

The block is read as a hole whose footprint is `x` alone, so it may leave any
value in `x`, or halt. Every outcome of that abstraction that returns has
`total` grown by at most 100 and the balances unchanged (`body_bounded`), and
`Solidity.Goals.partialVerificationSound` carries this to the body run with any
conforming filler, one that stays within the footprint of every hole it could
be put in (`filled_bounded`). `writeLit 42`, which reads `x := 42`, is one: the
filled body adds exactly 42 (`filled_42`). Controls: without the `require`, an
outcome grows `total` by 101 (`unchecked_outcome`); a filler that writes storage
does not stay within the footprint (`writeTotal_outside`), and with it the
bound fails (`writeTotal_unbounded`).

No import mode prints such a body yet, so `body` is written by hand, over the
contract `Pot`, which declares `total` only; its supported statements are
compared with the elaborated Solidity (`supported_eq`). What a real `assembly`
block does is not modelled: that it conforms is the hypothesis of the transfer.
-/

namespace Solidity.Examples.PartialVerification.AssemblyLocal

open Solidity.Frontend.Havoc
open Solidity.MappingSum (Word readWord read_save word_bounds After)
open Solidity.Examples.SumInvariants

/-! ## The contract and its abstracted body -/

/-- `contract Pot { uint total; }` -/
def Pot : Contract := contract!{ uint total; }

/-- `total` -/
abbrev total : SRef Pot (.prim .uint) := .ofRoot "total" rfl

/-- The literal limit, `100`. -/
abbrev limit : Int := 100

/-- `uint x;` -/
abbrev declX : Stmt Pot [] [.val .uint] := .declLocal .uint (.user "x") none

/-- `require(x <= 100);` -/
abbrev requireX : Stmt Pot [.val .uint] [.val .uint] :=
  .require (.binop (p := .uint) .le rfl rfl (.simple (.local .here))
    (.simple (.lit limit (by decide))))

/-- `total += x;` -/
abbrev addX : Stmt Pot [.val .uint] [.val .uint] :=
  .opAssign .add rfl rfl (.root "total" rfl) (.simple (.local .here))

/-- The supported statements are what the elaborator reads from the Solidity. -/
theorem supported_eq : (.cons declX (.cons requireX (.cons addX .nil)) : Prog Pot [] _) =
    sol[Pot]{ uint x; require(x <= 100); total += x; } := rfl

/-- The assembly block's footprint: the local `x` only. -/
abbrev onlyX : Footprint [.val .uint] := { locals := [⟨.val .uint, .here⟩] }

/-- `assembly { … }`, a hole that may write `x`. -/
abbrev asm : HProg Pot [.val .uint] [.val .uint] := .hole .assembly onlyX

/-- `uint x; assembly { … } require(x <= 100); total += x;` -/
def body : HProg Pot [] [.val .uint] :=
  .seq (.prog (.cons declX .nil)) (.seq asm (.prog (.cons requireX (.cons addX .nil))))

/-- `uint x; assembly { … } total += x;`: the body without its `require`. -/
def unchecked : HProg Pot [] [.val .uint] :=
  .seq (.prog (.cons declX .nil)) (.seq asm (.prog (.cons addX .nil)))

/-- If the outcome returns, `total` grew by at most the limit, and the
balances (the ledger and the contract's own funds) are unchanged. -/
def Bounded {Γ Γ' : Ctx} (σ : State Pot Γ) (r : TRes (Out Pot σ.H Γ')) : Prop :=
  ∀ o, r = .ok o →
    readWord σ.storage total ≤ readWord o.st.storage total ∧
    readWord o.st.storage total ≤ readWord σ.storage total + limit ∧
    o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance

/-! ## Every outcome of the abstraction -/

/-- A returning outcome of a sequence comes from one of each part. -/
theorem seq_ok {C : Contract} {I : Interp C} {Γ Γ₁ Γ₂ : Ctx} {p : HProg C Γ Γ₁}
    {q : HProg C Γ₁ Γ₂} {σ : State C Γ} {r : TRes (Out C σ.H Γ₂)} {o : Out C σ.H Γ₂}
    (h : HProg.Runs I (.seq p q) σ r) (hr : r = .ok o) :
    ∃ (o₁ : Out C σ.H Γ₁) (o₂ : Out C o₁.st.H Γ₂), HProg.Runs I p σ (.ok o₁) ∧
      HProg.Runs I q o₁.st (.ok o₂) ∧ o.st = o₂.st := by
  cases h with
  | seqErr => cases hr
  | seqOk hp hq => obtain ⟨o₂, rfl, rfl⟩ := tmap_ok_inv hr; exact ⟨_, o₂, hp, hq, rfl⟩

/-- `require(x <= 100); total += x;` from any value of `x`. -/
theorem checked_add (s : State Pot [.val .uint]) :
    After s (Prog.runR (.cons requireX (.cons addX .nil))) fun t =>
      readWord s.storage total ≤ readWord t.storage total ∧
      readWord t.storage total ≤ readWord s.storage total + limit ∧
      t.net = s.net ∧ t.selfBalance = s.selfBalance := by
  rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
  apply MappingSum.seq
  intro o hr; obtain ⟨b, hb, hr⟩ := tbind_ok_inv hr
  cases b <;> cases hr
  have hx : (TEnv.get .here s.env : Word).val ≤ limit := of_decide_eq_true (Except.ok.inj hb)
  apply MappingSum.seq; apply Operations.rootOp; intro v t hv ht; apply MappingSum.done
  have hv : v.val = readWord s.storage total + (TEnv.get .here s.env : Word).val :=
    Accounting.checked hv
  have h0 := (word_bounds (TEnv.get .here s.env)).1
  have ht : readWord t total = v.val := read_save ht
  exact ⟨by show _ ≤ readWord t total; omega, by show readWord t total ≤ _; omega, rfl, rfl⟩

/-- **Every outcome of the abstraction**: if the body returns, `total` grew by
at most the limit and the balances are unchanged, whatever the block left in `x`. -/
theorem body_bounded (σ : State Pot []) (r : TRes (Out Pot σ.H [.val .uint]))
    (h : body.Runs havoc σ r) : Bounded σ r := by
  intro o hr
  obtain ⟨o₁, o₂, h₁, h₂, e⟩ := seq_ok h hr
  obtain ⟨o₃, o₄, h₃, h₄, e'⟩ := seq_ok h₂ rfl
  cases (runs_prog_iff _ _ _ _).1 h₁
  have h₄ := checked_add o₃.st o₄ ((runs_prog_iff _ _ _ _).1 h₄).symm
  cases h₃ with
  | hole hl =>
    obtain ⟨-, hs, hb, -⟩ := hl
    rw [e, e']; rw [hs rfl, (hb rfl).1, (hb rfl).2] at h₄; exact h₄

/-! ## Transfer to the filled body -/

/-- **The filled body**, for every conforming filler (`Filler.Conforms`: within
the footprint at every hole and state, not only at `asm`): the bound of
`body_bounded` holds, by `Solidity.Goals.partialVerificationSound`. -/
theorem filled_bounded (f : Filler Pot) (hf : f.Conforms) (σ : State Pot []) :
    Bounded σ (body.fill f σ) :=
  partialVerificationSound_proof.2.1 Pot f hf _ _ body σ (Bounded σ) (body_bounded σ)

/-! ## A conforming filler: `assembly { x := n }` -/

/-- `x := n`, `x` the first local the footprint lists; nothing when that is
not a `uint` (a filler steps at every hole, whatever its footprint). -/
def writeLit {C : Contract} (n : Word) : Filler C := fun _ fp σ =>
  match fp.locals with
  | ⟨.val .uint, i⟩ :: _ => .ok ⟨σ.setLocal i n, List.prefix_refl _⟩
  | _ => .ok ⟨σ, List.prefix_refl _⟩

/-- Writing one listed local stays within the footprint. -/
theorem leaves_setLocal {C : Contract} {Γ : Ctx} {t : LTy} {fp : Footprint Γ} {i : Idx Γ t}
    (hi : ⟨t, i⟩ ∈ fp.locals) (σ : State C Γ) (v : t.TDenote C σ.H) :
    fp.Leaves σ ⟨σ.setLocal i v, List.prefix_refl _⟩ := by
  refine ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩,
    fun u j hj => ?_⟩
  refine (TEnv.get_set_ne i j v σ.env fun e => hj ?_).trans (LTy.TDenote.wk_self _ u _).symm
  have ht := i.getElem?_toNat
  rw [e, j.getElem?_toNat] at ht
  cases ht; cases Idx.toNat_inj i j e; exact hi

/-- `writeLit n` conforms, at every hole of every body. -/
theorem writeLit_conforms {C : Contract} (n : Word) : Filler.Conforms (C := C) (writeLit n) := by
  intro Γ k fp σ
  dsimp only [writeLit]
  split
  · rename_i h; exact leaves_setLocal (by rw [h]; exact List.mem_cons_self) σ n
  · exact fp.leaves_self σ

/-- `total` is read, and a write of it succeeds, in every storage. -/
theorem total_ops (s : Storage Pot) (v : Word) :
    (∃ w : Word, s.find total = some (.prim w)) ∧ ∃ t, s.save total (.prim v) = some t := by
  constructor
  · cases h : s.find total with
    | none => cases h
    | some w => cases w with | prim w => exact ⟨w, rfl⟩
  · exact ⟨_, rfl⟩

/-- `total += x;` when the sum is a word. -/
theorem addX_run (s : State Pot [.val .uint])
    (hw : readWord s.storage total + (TEnv.get .here s.env : Word).val < Semantics.uintBound) :
    ∃ t, TRun.opAssign (C := Pot) .add (.root "total" rfl) (.simple (.local .here)) s =
        .ok ⟨s.withStorage t, List.prefix_refl _⟩ ∧
      readWord t total = readWord s.storage total + (TEnv.get .here s.env : Word).val := by
  obtain ⟨w, hf⟩ := (total_ops s.storage (PrimTy.dflt .uint)).1
  have hr : readWord s.storage total = w.val := by unfold readWord; rw [hf]
  rw [hr] at hw ⊢
  have h0 := (word_bounds (TEnv.get .here s.env)).1
  have h1 := (word_bounds w).1
  have hin : PrimTy.uint.inRange (w.val + (TEnv.get .here s.env : Word).val) = true :=
    decide_eq_true ⟨by omega, hw⟩
  obtain ⟨t, ht⟩ := (total_ops s.storage ⟨_, hin⟩).2
  refine ⟨t, ?_, read_save ht⟩
  show opStoreT s .add total (TEnv.get .here s.env) = _
  have hc : compoundT .add .uint w.val (TEnv.get .here s.env : Word).val = some ⟨_, hin⟩ :=
    dif_pos hin
  unfold opStoreT
  rw [hf]
  show (TRes.ofOpt (compoundT .add .uint w.val (TEnv.get .here s.env : Word).val) >>= _) = _
  rw [hc]
  cases ht; rfl

/-- `x := n` with `n` within the limit, from any state where `total + n` is a
word: the filled body returns, and adds exactly `n`. -/
theorem filled_writeLit (n : Word) (hn : n.val ≤ limit) (σ : State Pot [])
    (hw : readWord σ.storage total + n.val < Semantics.uintBound) :
    ∃ o, body.fill (writeLit n) σ = .ok o ∧
      readWord o.st.storage total = readWord σ.storage total + n.val ∧
      o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance := by
  obtain ⟨t, ha, ht⟩ := addX_run (σ.push (t := .val .uint) n) hw
  refine ⟨⟨(σ.push (t := .val .uint) n).withStorage t, List.prefix_refl _⟩, ?_, ht,
    rfl, rfl⟩
  have hq : TRun.require (C := Pot) (.binop (p := .uint) .le rfl rfl (.simple (.local .here))
      (.simple (.lit limit (by decide)))) (σ.push (t := .val .uint) n) =
      .ok ⟨σ.push (t := .val .uint) n, List.prefix_refl _⟩ := by
    show (if boolT (decide (n.val ≤ limit)) then _ else _) = _
    rw [decide_eq_true hn]; rfl
  have tail : Prog.runR (.cons requireX (.cons addX .nil)) (σ.push (t := .val .uint) n) =
      .ok ⟨(σ.push (t := .val .uint) n).withStorage t, List.prefix_refl _⟩ := by
    rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
    unfold TRun.seq; rw [hq]; dsimp only; rw [ha]; rfl
  show TRun.seq (Prog.runR (.cons declX .nil))
    (TRun.seq _ (Prog.runR (.cons requireX (.cons addX .nil)))) σ = _
  have head : Prog.runR (C := Pot) (.cons declX .nil) σ =
      .ok ⟨σ.push (t := .val .uint) (PrimTy.dflt .uint), List.prefix_refl _⟩ := by
    rw [Prog.runR_eq]; rfl
  unfold TRun.seq; rw [head]
  show Except.map _ (Except.map _ (Prog.runR _ (σ.push (t := .val .uint) n))) = _
  rw [tail]; rfl

/-- The literal of the concrete filler, `42`. -/
abbrev n42 : Word := ⟨42, by decide⟩

/-- **`assembly { x := 42 }`**: from any state where `total + 42` is a word, the
filled body returns with `total` grown by exactly 42. -/
theorem filled_42 (σ : State Pot []) (hw : readWord σ.storage total + 42 < Semantics.uintBound) :
    ∃ o, body.fill (writeLit n42) σ = .ok o ∧
      readWord o.st.storage total = readWord σ.storage total + 42 ∧
      o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance :=
  filled_writeLit n42 (by decide) σ hw

/-- `filled_bounded` at this filler: its bound holds of every filled run. -/
example (σ : State Pot []) : Bounded σ (body.fill (writeLit n42) σ) :=
  filled_bounded _ (writeLit_conforms n42) σ

/-! ## Control: the `require` is needed -/

/-- `x := 101` is an outcome of the block, and the body without the `require`
then takes `total` from 0 to 101. -/
theorem unchecked_outcome : ∃ o : Out Pot (State.init Pot).H [.val .uint],
    unchecked.Runs havoc (State.init Pot) (.ok o) ∧
      readWord (State.init Pot).storage total = 0 ∧ readWord o.st.storage total = 101 := by
  have h : (match unchecked.fill (writeLit ⟨101, by decide⟩) (State.init Pot) with
    | .ok o => decide (readWord (State.init Pot).storage total = 0 ∧
        readWord o.st.storage total = 101)
    | .error _ => false) = true := by decide +kernel
  have hf := (unchecked.fill_runs (writeLit ⟨101, by decide⟩) (State.init Pot)).overapprox
    (Filler.conforms_graph (writeLit_conforms _))
  split at h
  · rename_i o e; rw [e] at hf; exact ⟨o, hf, of_decide_eq_true h⟩
  · cases h

/-- `body_bounded` is false of the body without the `require`. -/
theorem unchecked_unbounded : ¬ ∀ (σ : State Pot []) (r : TRes (Out Pot σ.H [.val .uint])),
    unchecked.Runs havoc σ r → Bounded σ r := fun h => by
  obtain ⟨o, hr, h0, h1⟩ := unchecked_outcome
  have := (h _ _ hr o rfl).2.1; unfold limit at this; omega

/-! ## Control: a storage write is outside the footprint -/

/-- `sstore(total.slot, n)` in place of every hole. -/
def writeTotal (n : Word) : Filler Pot := fun _ _ σ =>
  .ok ⟨σ.withStorage ((σ.storage.save total (.prim n)).getD σ.storage), List.prefix_refl _⟩

/-- Wherever `total` is not already `n`, the write is no outcome of the hole. -/
theorem writeTotal_outside (n : Word) (s : State Pot [.val .uint])
    (h : readWord s.storage total ≠ n.val) :
    ¬ onlyX.Outcome s (writeTotal n .assembly onlyX s) := by
  intro hl
  obtain ⟨t, ht⟩ := (total_ops s.storage n).2
  have hs : (s.storage.save total (.prim n)).getD s.storage = s.storage := hl.2.1 rfl
  rw [ht] at hs; change t = _ at hs; subst hs
  exact h (read_save ht)

/-- The literal of the storage-writing filler, `1000`. -/
abbrev n1000 : Word := ⟨1000, by decide⟩

/-- So the storage-writing filler does not conform. -/
theorem writeTotal_not_conforms : ¬ Filler.Conforms (writeTotal n1000) := fun h =>
  writeTotal_outside n1000 ((State.init Pot).push (t := .val .uint) (PrimTy.dflt .uint))
    (by decide +kernel) (h _ _ _)

/-- Filled with that write, the body returns from the initial state with
`total` taken from 0 to 1000. -/
theorem writeTotal_filled : ∃ o, body.fill (writeTotal n1000) (State.init Pot) = .ok o ∧
    readWord (State.init Pot).storage total = 0 ∧ readWord o.st.storage total = 1000 := by
  have h : (match body.fill (writeTotal n1000) (State.init Pot) with
    | .ok o => decide (readWord (State.init Pot).storage total = 0 ∧
        readWord o.st.storage total = 1000)
    | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i o e; exact ⟨o, e, of_decide_eq_true h⟩
  · cases h

/-- So `filled_bounded` is false without its hypothesis. -/
theorem writeTotal_unbounded :
    ¬ Bounded (State.init Pot) (body.fill (writeTotal n1000) (State.init Pot)) := fun hb => by
  obtain ⟨o, hr, h0, h1⟩ := writeTotal_filled
  have := (hb o hr).2.1; unfold limit at this; omega

/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.body_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_bounded
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.checked_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checked_add
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.filled_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms filled_bounded
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.writeLit_conforms' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms writeLit_conforms
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.filled_42' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms filled_42
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.unchecked_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_outcome
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.unchecked_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_unbounded
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.writeTotal_not_conforms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeTotal_not_conforms
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.writeTotal_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeTotal_unbounded
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.filled_writeLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms filled_writeLit
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.writeTotal_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeTotal_outside
/-- info: 'Solidity.Examples.PartialVerification.AssemblyLocal.writeTotal_filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writeTotal_filled

end Solidity.Examples.PartialVerification.AssemblyLocal
