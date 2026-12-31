import Solidity.Examples.Benchmark.Inheritance.ModifierOverride
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Deploy
import Solidity.Semantics.RunAccel

/-!
# Total specifications of overridden modifiers and a skipped body

The contract `C` of `Examples/Benchmark/Inheritance/ModifierOverride.lean`, unchanged.
Specification clauses cannot spell `|`, so the calls that `|=` into `data` are specified by
their typed run: `Ors s m` says that `s` returns from every typed state, in any scope, with
`data` or-ed with `m` and the rest of the state unchanged.

* `f1_ors`, `f2_ors`, `f3_ors`, `f4_ors`, `constructor_ors`: the masks `0x300`, `0x20`,
  `0x300`, `0x4000`, `0x4300`; `deploy_data`: a deployment without value
  leaves `0x4300`.
* `A_f3_total`, `getData_total`: total specifications with `requires true`.
* `f3_f4_comm`, `f3_idem`, `f4_idem`: equal runs, not only equal `data`.
* `writers_bit0`: no sequence of `f1`, `f3`, `f4` from zeroed storage sets bit `0x1`;
  `body_sets_bit0` is the control, the statement `mod2` skips does set it.
* `constructor_bit5`: the constructor leaves bit `0x20` at `0`, and `f2_sets_bit5`: `f2` sets it.
-/

namespace Solidity.Examples.TotalSpecs.ModifierOverride

open scoped Scoped
open Solidity.Examples.Benchmark.Inheritance.ModifierOverride
local instance : InContract := ⟨C⟩

/-! ## The calls -/

def f1Call : Fml C [] := dl!{ [ f1(); ] true }
def f2Call : Fml C [] := dl!{ [ f2(); ] true }
def f3Call : Fml C [] := dl!{ [ f3(); ] true }
def f4Call : Fml C [] := dl!{ [ f4(); ] true }
def A_f3Call : Fml C [] := dl!{ [ A_f3(); ] true }
def ctorCall : Fml C [] := dl!{ [ constructor(); ] true }
def getDataCall : Fml C [] := dl!{ [ r = getData(); ] true }

variable {Γ : Ctx}

/-- `f1();`, in any scope. -/
def f1 : Stmt C Γ Γ := .call "f1" .nil .none (call_part% 2 f1Call)
/-- `f2();`, in any scope. -/
def f2 : Stmt C Γ Γ := .call "f2" .nil .none (call_part% 2 f2Call)
/-- `f3();`, in any scope. -/
def f3 : Stmt C Γ Γ := .call "f3" .nil .none (call_part% 2 f3Call)
/-- `f4();`, in any scope. -/
def f4 : Stmt C Γ Γ := .call "f4" .nil .none (call_part% 2 f4Call)
/-- `constructor();`, in any scope. -/
def ctor : Stmt C Γ Γ := .call "constructor" .nil (.rets .nil) (call_part% 2 ctorCall)

/-- These are the calls the elaborator writes. -/
theorem calls_elaborated :
    (sol{ f1(); f2(); f3(); f4(); } : Prog C [] []) =
      .cons f1 (.cons f2 (.cons f3 (.cons f4 .nil))) ∧
    (sol{ constructor(); } : Prog C [] []) = .cons ctor .nil := ⟨rfl, rfl⟩

/-! ## `data`, read and written -/

/-- `C` declares `uint256 data`. -/
theorem dataMem : C.rootType "data" = some (.prim .uint) := rfl

/-- `data`, as a number. -/
def dataNat (σ : State C Γ) : Nat := (σ.storage.get dataMem).view.1.toNat

/-- The state with `data = n`, all else as it was. -/
def putData (σ : State C Γ) (n : Nat) : State C Γ :=
  σ.withStorage (σ.storage.set dataMem (.prim (uintD n)))

/-- `data` is a word. -/
theorem dataNat_lt (σ : State C Γ) : dataNat σ < 2 ^ 256 := Decide.uint_toNat_lt _

/-- A word written is read back. -/
theorem dataNat_putData (σ : State C Γ) {n : Nat} (h : n < 2 ^ 256) :
    dataNat (putData σ n) = n := by
  show ((σ.storage.set dataMem (.prim (uintD n))).get dataMem).view.1.toNat = n
  rw [SFields.get_set_same, SVal.view_prim, uintD_val (by omega) (by omega)]; rfl

/-- The second write wins. -/
theorem putData_putData (σ : State C Γ) (n k : Nat) :
    putData (putData σ n) k = putData σ k := by
  show σ.withStorage ((σ.storage.set dataMem _).set dataMem _) = _
  rw [SFields.set_set]; rfl

/-- Writing `data` back changes nothing. -/
theorem putData_self (σ : State C Γ) : putData σ (dataNat σ) = σ := by
  have h : SVal.prim (uintD (dataNat σ)) = σ.storage.get dataMem := by
    generalize hv : σ.storage.get dataMem = v
    cases v with
    | prim x =>
      have hd : dataNat σ = x.1.toNat := by unfold dataNat; rw [hv]; rfl
      rw [hd, Decide.uint_toNat_cast]
      exact congrArg SVal.prim (Subtype.ext (uintD_val (uint_bounds x).1 (uint_bounds x).2))
  show σ.withStorage (σ.storage.set dataMem _) = σ
  rw [h, SFields.set_get_self]; rfl

/-- A mask or-ed in is set. -/
theorem or_and_mask (n m : Nat) : (n ||| m) &&& m = m :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and, Nat.testBit_or]; cases n.testBit i <;> cases m.testBit i <;> rfl

/-! ## Runs that or a mask into `data` -/

/-- `s` returns from every typed state, with `data | m` in `data` and all else unchanged. -/
def Ors (s : TStep C Γ Γ) (m : Nat) : Prop :=
  m < 2 ^ 256 ∧ ∀ σ, ∃ o, s σ = .ok o ∧ o.st = putData σ (dataNat σ ||| m)

namespace Ors

/-- The empty program ors nothing. -/
theorem nil : Ors (Prog.runR (.nil : Prog C Γ Γ)) 0 :=
  ⟨by decide, fun σ => ⟨_, rfl, by rw [Nat.or_zero, putData_self]⟩⟩

/-- The masks of a sequence are or-ed. -/
theorem cons {s : Stmt C Γ Γ} {P : Prog C Γ Γ} {a b : Nat} (hs : Ors s.runR a)
    (hP : Ors P.runR b) : Ors (Prog.runR (.cons s P)) (a ||| b) := by
  refine ⟨Nat.or_lt_two_pow hs.1 hP.1, fun σ => ?_⟩
  obtain ⟨o, ho, hσ⟩ := hs.2 σ
  obtain ⟨o', ho', hσ'⟩ := hP.2 o.st
  refine ⟨⟨o'.st, o.ext.trans o'.ext⟩, ?_, ?_⟩
  · exact (Prog.run_cons_ok ho).trans (congrArg (Except.map _) ho')
  · show o'.st = _
    rw [hσ', hσ, dataNat_putData _ (Nat.or_lt_two_pow (dataNat_lt σ) hs.1), putData_putData,
      Nat.or_assoc]

/-- `data = data | c;`, as `data |= c;` elaborates. -/
theorem assign (c : Nat) (hc : c < 2 ^ 256) (h₁ h₂ h₃) :
    Ors (Stmt.runR (Γ := Γ) (.assign (.root "data" dataMem)
      (.val (.binop .bor h₁ h₂ (.read (.root "data" dataMem)) (.simple (.lit c h₃)))))) c := by
  refine ⟨hc, fun σ => ?_⟩
  have hv : (Val.binop .bor h₁ h₂ (.read (.root "data" dataMem)) (.simple (.lit c h₃))).evalT σ =
      .ok (uintD (dataNat σ ||| c : Nat)) := by
    have hb := Decide.bor_val h₁ (σ.storage.get dataMem).view ⟨c, h₃⟩
    rw [show ((⟨c, h₃⟩ : PrimTy.uint.Denote).val.toNat) = c from rfl] at hb
    have hn := Nat.or_lt_two_pow (dataNat_lt σ) hc
    show (TRes.ofOpt (BinOp.bor.evalT h₁ (σ.storage.get dataMem).view ⟨c, h₃⟩) : TRes _) = _
    rw [hb]
    show TRes.ofOpt (PrimTy.uint.ofInt? ((dataNat σ ||| c : Nat) : Int)) = _
    rw [Decide.uint_ofInt?_of_val (uintD_val (by omega) (by omega))]
    rfl
  refine ⟨⟨putData σ (dataNat σ ||| c), List.prefix_refl _⟩, ?_, rfl⟩
  show ((Val.evalT σ _ >>= fun v => pure (SVal.prim v)) >>= _) = _
  rw [hv]
  rfl

/-- `if (false) { … }` skips its block. -/
theorem skip {Γ₁ : Ctx} (P : Prog C Γ Γ₁) :
    Ors (Stmt.runR (.ite (.simple (.bool false)) P .nil)) 0 :=
  ⟨by decide, fun σ => ⟨⟨σ, List.prefix_refl _⟩, rfl, by rw [Nat.or_zero, putData_self]⟩⟩

/-- A call without parameters and results does what its body does. -/
theorem call {f : Name} {P : Prog C [] []} {m : Nat} (h : Ors P.runR m)
    (ret : CallRet Γ [] Γ := .none)
    (enter : ∀ τ : State C [], ret.enterT τ = ⟨τ, List.prefix_refl _⟩ := by exact fun _ => rfl)
    (leave : ∀ {H : HTy} (e : TEnv C H Γ), ret.leaveT e () = e := by exact fun _ => rfl) :
    Ors (Stmt.runR (.call f .nil ret P)) m := by
  refine ⟨h.1, fun σ => ?_⟩
  obtain ⟨⟨τ, e⟩, ho, hτ⟩ := h.2 (σ.withEnv (() : TEnv C σ.H []))
  dsimp only at hτ
  subst hτ
  refine ⟨⟨putData σ (dataNat σ ||| m), e⟩, ?_, rfl⟩
  show TRun.callFrom ret _ P.runR σ
    (ret.enterT (σ.withEnv (() : TEnv C σ.H []) : State C [])) = _
  rw [enter]
  unfold TRun.callFrom
  rw [ho]
  show Except.ok (Out.mk (State.withEnv _ (ret.leaveT (TEnv.wk _ Γ σ.env) ())) _) = _
  rw [leave, TEnv.wk_self]
  rfl

/-- Two steps that or the same mask are the same step. -/
theorem unique {s t : TStep C Γ Γ} {m : Nat} (hs : Ors s m) (ht : Ors t m) : s = t := by
  funext σ
  obtain ⟨⟨τ, e⟩, ho, hτ⟩ := hs.2 σ
  obtain ⟨⟨τ', e'⟩, ho', hτ'⟩ := ht.2 σ
  dsimp only at hτ hτ'
  subst hτ hτ'
  rw [ho, ho']

/-- The new `data`, as the goal of a run. -/
theorem data {s : TStep C Γ Γ} {m : Nat} (h : Ors s m) (σ : State C Γ) :
    ∃ o, s σ = .ok o ∧ dataNat o.st = dataNat σ ||| m := by
  obtain ⟨o, ho, hσ⟩ := h.2 σ
  exact ⟨o, ho, by rw [hσ, dataNat_putData _ (Nat.or_lt_two_pow (dataNat_lt σ) h.1)]⟩

end Ors

/-! ## (1), (3): the masks -/

/-- `f3()` ors `0x300`. -/
theorem f3_ors : Ors (Stmt.runR (f3 (Γ := Γ))) 0x300 :=
  .call (.cons (.assign 0x300 (by decide) rfl rfl rfl) .nil)
/-- `f2()` ors `0x20`. -/
theorem f2_ors : Ors (Stmt.runR (f2 (Γ := Γ))) 0x20 :=
  .call (.cons (.assign 0x20 (by decide) rfl rfl rfl) .nil)
/-- `f4()` ors `0x4000`. -/
theorem f4_ors : Ors (Stmt.runR (f4 (Γ := Γ))) 0x4000 :=
  .call (.cons (.assign 0x4000 (by decide) rfl rfl rfl) .nil)
/-- `f1()` ors `0x300`: `mod2` calls `C.f3()` and skips the body. -/
theorem f1_ors : Ors (Stmt.runR (f1 (Γ := Γ))) 0x300 :=
  .call (.cons f3_ors (.cons (.skip _) .nil))
/-- The constructor ors `0x4300`: `C.mod1` calls `f4()`, then the body `f1()`. -/
theorem constructor_ors : Ors (Stmt.runR (ctor (Γ := Γ))) 0x4300 :=
  .call (.cons f4_ors (.cons f1_ors .nil)) (.rets .nil)

/-- `f1();` returns from every typed state, with `data | 0x300`. -/
theorem f1_run (σ : State C Γ) :
    ∃ o, Stmt.run σ f1 = .ok o ∧ dataNat o.st = dataNat σ ||| 0x300 := f1_ors.data σ
/-- `f2();` returns from every typed state, with `data | 0x20`. -/
theorem f2_run (σ : State C Γ) :
    ∃ o, Stmt.run σ f2 = .ok o ∧ dataNat o.st = dataNat σ ||| 0x20 := f2_ors.data σ
/-- `f3();` returns from every typed state, with `data | 0x300`. -/
theorem f3_run (σ : State C Γ) :
    ∃ o, Stmt.run σ f3 = .ok o ∧ dataNat o.st = dataNat σ ||| 0x300 := f3_ors.data σ
/-- `f4();` returns from every typed state, with `data | 0x4000`. -/
theorem f4_run (σ : State C Γ) :
    ∃ o, Stmt.run σ f4 = .ok o ∧ dataNat o.st = dataNat σ ||| 0x4000 := f4_ors.data σ
/-- `constructor();` returns from any `data`, with `data | 0x4300`. -/
theorem constructor_run (σ : State C Γ) :
    ∃ o, Stmt.run σ ctor = .ok o ∧ dataNat o.st = dataNat σ ||| 0x4300 := constructor_ors.data σ

/-- Zeroed storage: `data` is `0` in the initial state… -/
theorem dataNat_init : dataNat (State.init C) = 0 := rfl
/-- …and where a deployment starts. -/
theorem dataNat_deploy (tx : TTx) : dataNat (State.deploy C tx) = 0 := rfl

/-- From `data == 0` the constructor leaves `0x4300`. -/
theorem constructor_zeroed (σ : State C Γ) (h : dataNat σ = 0) :
    ∃ o, Stmt.run σ ctor = .ok o ∧ dataNat o.st = 0x4300 := by
  obtain ⟨o, ho, hd⟩ := constructor_run σ
  exact ⟨o, ho, by rw [hd, h, Nat.zero_or]⟩

/-- A deployment that sends no value returns, with `data == 0x4300`. -/
theorem deploy_data (tx : TTx) (h : tx.msgValue.1 = 0) :
    ∃ τ, C.deployT (sol{ constructor(); } : Prog C [] []) tx = .ok τ ∧ dataNat τ = 0x4300 := by
  obtain ⟨o, ho, hd⟩ := (constructor_ors.cons .nil).data (State.deploy C tx)
  refine ⟨o.st, ?_, by rw [hd, dataNat_deploy]; rfl⟩
  unfold Contract.deployT
  rw [h, if_neg (by decide)]
  show (Prog.runR (.cons ctor .nil) _ >>= _) = _
  rw [ho]
  rfl

/-! ## (2): total specifications -/

/-- `requires true; ensures data == \old(data);` of `function A_f3() public virtual {}`,
for a call in any context `Γ`. -/
theorem A_f3_total :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 A_f3Call)
      cdlIn![]{ true }
      cdlIn![old, oldNet]{ find(storage, data) = find(old, data) }
      cdlIn![old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires true; ensures \result == data; assignable \nothing;` of
`function getData() public returns (uint256 r) { return data; }`. -/
theorem getData_total :
    TotalSpec (call_part% 1 getDataCall) (call_part% 2 getDataCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = find(storage, data) }
      cdlIn![old, oldNet, uint res]{ find(storage, data) = find(old, data) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 getDataCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## (4): order and repetition -/

/-- `f3(); f4();` and `f4(); f3();` are the same run from every typed state. -/
theorem f3_f4_comm (σ : State C Γ) :
    Prog.run σ (.cons f3 (.cons f4 .nil)) = Prog.run σ (.cons f4 (.cons f3 .nil)) :=
  congrFun ((f3_ors.cons (f4_ors.cons .nil)).unique (f4_ors.cons (f3_ors.cons .nil))) σ

/-- `f3(); f3();` runs as `f3();`. -/
theorem f3_idem (σ : State C Γ) :
    Prog.run σ (.cons f3 (.cons f3 .nil)) = Prog.run σ (.cons f3 .nil) :=
  congrFun (Ors.unique (m := 0x300) (f3_ors.cons (f3_ors.cons .nil)) (f3_ors.cons .nil)) σ

/-- `f4(); f4();` runs as `f4();`. -/
theorem f4_idem (σ : State C Γ) :
    Prog.run σ (.cons f4 (.cons f4 .nil)) = Prog.run σ (.cons f4 .nil) :=
  congrFun (Ors.unique (m := 0x4000) (f4_ors.cons (f4_ors.cons .nil)) (f4_ors.cons .nil)) σ

/-! ## (5): bit `0x1` -/

/-- The functions `f1`, `f3` and `f4`. -/
inductive Writer | f1 | f3 | f4

/-- The call of a writer. -/
def Writer.call : Writer → Stmt C Γ Γ
  | .f1 => ModifierOverride.f1
  | .f3 => ModifierOverride.f3
  | .f4 => ModifierOverride.f4

/-- The calls of `ws`, in order. -/
def calls : List Writer → Prog C Γ Γ
  | [] => .nil
  | w :: ws => .cons w.call (calls ws)

/-- Each sequence ors a mask without bit `0x1`. -/
theorem calls_ors : (ws : List Writer) →
    ∃ m, Ors (Prog.runR (calls (Γ := Γ) ws)) m ∧ m &&& 0x1 = 0
  | [] => ⟨0, .nil, rfl⟩
  | w :: ws => by
    obtain ⟨m, hm, h0⟩ := calls_ors ws
    have hw : ∃ k, Ors (Stmt.runR (w.call (Γ := Γ))) k ∧ k &&& 0x1 = 0 := by
      cases w
      · exact ⟨_, f1_ors, rfl⟩
      · exact ⟨_, f3_ors, rfl⟩
      · exact ⟨_, f4_ors, rfl⟩
    obtain ⟨k, hk, hk0⟩ := hw
    exact ⟨k ||| m, hk.cons hm, by rw [Nat.and_distrib_right, hk0, h0]; rfl⟩

/-- **From zeroed storage every sequence of `f1`, `f3` and `f4` returns with bit `0x1` clear.** -/
theorem writers_bit0 (ws : List Writer) (σ : State C Γ) (h : dataNat σ = 0) :
    ∃ o, Prog.run σ (calls ws) = .ok o ∧ dataNat o.st &&& 0x1 = 0 := by
  obtain ⟨m, hm, h0⟩ := calls_ors (Γ := Γ) ws
  obtain ⟨o, ho, hd⟩ := hm.data σ
  exact ⟨o, ho, by rw [hd, h, Nat.zero_or, h0]⟩

/-- `f1`'s body as written, `data |= 0x1;`. -/
def f1Written : Prog C [] [] := sol{ data |= 0x1; }

/-- `f1` runs `f3()` and then its written body under `if (false)`. -/
theorem f1_skips : (f1 : Stmt C Γ Γ) = .call "f1" .nil .none
    (.cons f3 (.cons (.ite (.simple (.bool false)) f1Written .nil) .nil)) := rfl

/-- Control: the skipped body, run, sets bit `0x1`, so it is the skip that keeps it clear. -/
theorem body_sets_bit0 (σ : State C []) :
    ∃ o, Prog.run σ f1Written = .ok o ∧ dataNat o.st &&& 0x1 = 0x1 := by
  have hw : Ors (Prog.runR f1Written) 0x1 := .cons (.assign 0x1 (by decide) rfl rfl rfl) .nil
  obtain ⟨o, ho, hd⟩ := hw.data σ
  exact ⟨o, ho, by rw [hd, or_and_mask]⟩

/-! ## (6): bit `0x20` -/

/-- The constructor calls `f4` and `f1`, whose body calls `f3` (`f1_skips`), and not `f2`. -/
theorem ctor_calls : (ctor : Stmt C Γ Γ) =
    .call "constructor" .nil (.rets .nil) (.cons f4 (.cons f1 .nil)) := rfl

/-- **From zeroed storage the constructor returns with bit `0x20` clear**: it does not
reach `f2` (`ctor_calls`). -/
theorem constructor_bit5 (σ : State C Γ) (h : dataNat σ = 0) :
    ∃ o, Stmt.run σ ctor = .ok o ∧ dataNat o.st &&& 0x20 = 0 := by
  obtain ⟨o, ho, hd⟩ := constructor_zeroed σ h
  exact ⟨o, ho, by rw [hd]; rfl⟩

/-- `f2()` does set bit `0x20`. -/
theorem f2_sets_bit5 (σ : State C Γ) :
    ∃ o, Stmt.run σ f2 = .ok o ∧ dataNat o.st &&& 0x20 = 0x20 := by
  obtain ⟨o, ho, hd⟩ := f2_run σ
  exact ⟨o, ho, by rw [hd, or_and_mask]⟩

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f1_run

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f2_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f2_run

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f3_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f3_run

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f4_run

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f1_ors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f1_ors

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f2_ors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f2_ors

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f3_ors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f3_ors

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f4_ors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f4_ors

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.constructor_ors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_ors

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.constructor_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_run

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.constructor_zeroed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_zeroed

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.deploy_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deploy_data

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.A_f3_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms A_f3_total

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.getData_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms getData_total

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f3_f4_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f3_f4_comm

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f3_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f3_idem

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f4_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f4_idem

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.writers_bit0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms writers_bit0

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f1_skips' depends on axioms: [propext] -/
#guard_msgs in
#print axioms f1_skips

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.body_sets_bit0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms body_sets_bit0

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.constructor_bit5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constructor_bit5

/-- info: 'Solidity.Examples.TotalSpecs.ModifierOverride.f2_sets_bit5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms f2_sets_bit5

end Solidity.Examples.TotalSpecs.ModifierOverride
