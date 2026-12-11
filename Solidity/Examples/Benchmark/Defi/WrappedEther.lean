import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Tools.Run
import Solidity.Tools.Counterexample

/-!
# DeFi: WETH deposit/withdraw accounting

Source: Solmate v6 `src/tokens/WETH.sol`:
<https://github.com/transmissions11/solmate/blob/v6/src/tokens/WETH.sol>.

This benchmark isolates deposit and withdraw from inherited ERC20 transfers.
The inherited `_mint` and `_burn` accounting is inlined; events and metadata
are omitted. The low-level ETH call is represented by `transfer`, retaining
burn-before-payment order. This is a model-level accounting benchmark, not an
EVM callback or gas-stipend equivalence claim. The source's checked supply
increment and balance decrement, and unchecked companion updates, are retained.
The receive entry point is omitted: it only delegates to deposit.

The natural specifications retain both supply and individual balances. A
successful wrap/unwrap must debit the same amount it credited. No assumption
about an initially empty mapping or global supply equality is implicit.
-/
namespace Solidity.Examples.Benchmark.Defi.WrappedEther

/-! ## Refuting through a failing clause term

`Fml.eval3` reads an equation with a side that does not return as unknown;
`holds` reads it false when the other side returns.  The two lemmas below
certify such a counterexample: the update and the run are evaluated by the
kernel, the failing equation by `Tm.denote_eval`. -/

section
open Solidity.Tools
variable {C : Contract}

/-- Whether `a`, `c` and `d` return in `σ` and the checked `op` fails on
`c` and `d` (an overflow): the equation `a = c op d` then fails. -/
private def binopFails {Γ : Ctx} {op : BinOp} {q : PrimTy} (h : op.accepts q = true)
    (a : Tm C Γ (.val (op.ret q))) (c d : Tm C Γ (.val q)) (σ : State C Γ) : Bool :=
  match a.eval σ, c.eval σ, d.eval σ with
  | some _, some y, some z => (binopT op h y (some z)).isNone
  | _, _, _ => false

/-- An equation `a = c op d` is false where `a`, `c`, `d` return and `op`
fails on them: its right side denotes nothing, its left side a value. -/
private theorem not_holds_eq_binop {Γ : Ctx} {σ : State C Γ} {op : BinOp} {q : PrimTy}
    {h : op.accepts q = true} {a : Tm C Γ (.val (op.ret q))} {c d : Tm C Γ (.val q)}
    (hc : binopFails h a c d σ = true) :
    ¬ holds σ (.eq a (.app2 (.binop op h) c d)) := by
  unfold binopFails at hc
  rw [holds_eq]
  cases ha : a.eval σ <;> cases hcv : c.eval σ <;> cases hd : d.eval σ <;>
    simp only [ha, hcv, hd, Bool.false_eq_true] at hc
  rename_i x y z
  rw [Tm.denote_eval σ a x ha]
  show ¬ some x = (c.denote σ).bind fun y => binopT op h y (d.denote σ)
  rw [Tm.denote_eval σ c y hcv, Tm.denote_eval σ d z hd, Option.bind_some,
    Option.isNone_iff_eq_none.mp hc]
  nofun

/-- `{U} [P] φ` is false where the update returns and the run of `P` ends
in a state that `test` accepts, and `test` accepts only states refuting `φ`. -/
private theorem not_holds_upd_modal {Γ Δ Γ₁ Γ₀ : Ctx} {σ : State C Γ} {m m' : Modality}
    {U : Upd C Γ Δ} {P : Prog C Δ Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (test : State C Γ₀ → Bool) (ht : ∀ τ, test τ = true → ¬ holds τ φ)
    (hc : (match U.applyV σ with
      | some q => match σ.lift? q with
        | some σ' => match Prog.runFramesF loopFuel σ' P κ with
          | .ok τ => test τ
          | .error _ => false
        | none => false
      | none => false) = true) :
    ¬ holds σ (.upd m U (.modal m' P κ φ)) := by
  show ¬ U.afterT m σ (holds · _)
  rw [Upd.afterT_applyV]
  cases hU : U.applyV σ with
  | none => simp only [hU, Bool.false_eq_true] at hc
  | some q =>
    simp only [hU] at hc
    cases hl : σ.lift? q with
    | none => simp only [hl, Bool.false_eq_true] at hc
    | some σ' =>
      simp only [hl] at hc
      have happ := Prog.runFramesF_approx loopFuel σ' P κ
      cases hr : Prog.runFramesF loopFuel σ' P κ with
      | error => simp only [hr, Bool.false_eq_true] at hc
      | ok τ =>
        simp only [hr] at hc
        rw [hr] at happ
        obtain ⟨hg, hl'⟩ := State.lift?_spec hl
        intro hall
        have hm := hall σ' hg hl'
        simp only [holds, ← happ.eq nofun, Modality.afterRunTR] at hm
        exact ht τ hc hm.1

end


def WrappedEther : Contract := contract!{
  uint public totalSupply;
  mapping(address => uint) public balanceOf;
  ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + msg.value;
  ensures totalSupply == \old(totalSupply) + msg.value;
  function deposit() public payable {
    totalSupply += msg.value;
    unchecked { balanceOf[msg.sender] += msg.value; };
  }
  ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount;
  ensures totalSupply == \old(totalSupply) - amount;
  ensures msg.sender != this -> net(msg.sender) == \old(net(msg.sender)) - amount;
  ensures msg.sender == this -> net(msg.sender) == \old(net(msg.sender));
  function withdraw(uint amount) public {
    balanceOf[msg.sender] -= amount;
    unchecked { totalSupply -= amount; };
    msg.sender.transfer(amount);
  }
}

local instance : InContract := ⟨WrappedEther⟩
open scoped Scoped

/-- Wrap: mint exactly the attached value. -/
def deposit_obligation : Fml WrappedEther [] := spec!{ deposit }
/- Refuted by the concrete run below; sol_prove leaves: the payable snapshot, mapping save and wrapping addition
leave balance=old balance+value and supply=old supply+value. The source relies on
a global supply invariant absent from a mere typed-storage layout. -/
/-- Unwrap: burn and return exactly the requested value. -/
def withdraw_obligation : Fml WrappedEther [] := spec!{ withdraw }
/- Refuted by the concrete run below; sol_prove leaves: after checked balance debit, wrapping supply debit and
pay, show both old-storage equations and oldNet debit/self-payment. Closure needs
wrapping arithmetic bounds from a supply invariant as well as ledger snapshots. -/

/-- A typed but unreachable WETH store: zero supply, one account credited `b`. -/
private def inconsistentStore (b : Nat) : Storage WrappedEther :=
  .cons (.prim (uintOfNat 0))
    (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat b)) .nil)
      (.prim (uintOfNat 0))) .nil)

/-- Refuted over arbitrary typed stores: wrapping a wei with balance=max and
supply=0 yields supply=1 and balance=0, not old balance+1. This is not a reachable
WETH exploit; the missing global invariant is precisely what rules it out. -/
example :
    ((Prog.run { State.ofStorage (inconsistentStore (2 ^ 256 - 1)) with
        tx := { msgSender := uintOfNat 1, msgValue := uintOfNat 1 } }
      (sol{ deposit(); uint b = balanceOf[msg.sender]; uint s = totalSupply; })).toOption.map
        fun o => (o.st.env.1.1, o.st.env.2.1.1)) = some (1, 0) := by
  decide +kernel

/-- Refuted over arbitrary typed stores: burning a wei with balance=1 and
supply=0 wraps supply to max, rather than old supply-1. The balance debit succeeds
and the payment is funded. No invariant premise is added to rescue the clause. -/
example :
    ((Prog.run { State.ofStorage (inconsistentStore 1) with
        selfBalance := uintOfNat 1,
        tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 2 } }
      (sol{ withdraw(1); uint s = totalSupply; })).toOption.map
        fun o => o.st.env.1.1) = some (2 ^ 256 - 1) := by
  decide +kernel

/-- `deposit()`, `totalSupply += msg.value; unchecked { balanceOf[msg.sender] += msg.value; }`,
against `ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + msg.value`: refuted
over arbitrary typed stores.  Account `1` holding `2^256 - 1` with supply `0` wraps a wei:
its balance becomes `0`, while the clause's `(2^256 - 1) + 1` does not return. -/
theorem deposit_refuted : ¬ (⊢ spec!{ deposit }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel []
    { State.ofStorage (inconsistentStore (2 ^ 256 - 1)) with
      tx := { msgSender := uintOfNat 1, msgValue := uintOfNat 1 } }
    (Fml.not_holds_imp_of_not_holds ?_ ?_))
  case refine_2 =>
    refine not_holds_upd_modal (binopFails (op := .add) (q := .uint) _ _ _ _)
      (fun _ h hh => not_holds_eq_binop h hh.1) ?_
    decide +kernel
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

/-- `withdraw(uint amount)`, `balanceOf[msg.sender] -= amount; unchecked { totalSupply -= amount; }`
then `msg.sender.transfer(amount)`, against `ensures totalSupply == \old(totalSupply) - amount`:
refuted over arbitrary typed stores.  Account `1` holding `1` with supply `0`, in a contract
funded `1`, burns a wei: the supply wraps to `2^256 - 1`, while the clause's `0 - 1` does not
return. -/
theorem withdraw_refuted : ¬ (⊢ spec!{ withdraw }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel [(.user "amount", .uint (uintOfNat 1))]
    { State.ofStorage (inconsistentStore 1) with
      selfBalance := uintOfNat 1,
      tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 2 } }
    (Fml.not_holds_imp_of_not_holds ?_ ?_))
  case refine_2 =>
    refine not_holds_upd_modal (binopFails (op := .sub) (q := .uint) _ _ _ _)
      (fun _ h hh => not_holds_eq_binop h hh.2.1) ?_
    decide +kernel
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.Defi.WrappedEther
