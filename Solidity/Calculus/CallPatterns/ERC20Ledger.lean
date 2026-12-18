import Solidity.Calculus.CallPatterns.ERC20

/-!
# `balanceOf` and token balances

`balanceOf` decodes its `uint256` (`BalanceOf.run`) and needs no premise.

The token's balances are not part of this contract's state, so
`balanceAccounting` and `noFeeOnTransfer` are assumptions about the token,
stated on a ghost ledger before and after the move the call's arguments name
(`SafeCall.move`): the sender is debited the amount, the receiver credited,
nobody else changes; the receiver is credited the whole amount. The
conclusions (`TokenMove.mirror_in`, `mirror_out`) follow from them by
rewriting: what is checked is that each is named in the proof's type and
that a token breaking one breaks the conclusion (`feeMove`, `Sound.lean`).
-/

namespace Solidity.CallPatterns

open Semantics

variable {C : Contract} {Γ : Ctx}

/-! ## `balanceOf` -/

/-- `try token.balanceOf(owner) returns (uint b) { into = b; } catch { revert(); }`. -/
structure BalanceOf (C : Contract) (Γ : Ctx) where
  token : Simple C Γ .uint
  owner : Simple C Γ .uint
  into : Idx Γ (.val .uint)

namespace BalanceOf

def ext (c : BalanceOf C Γ) : ExtCall C Γ :=
  ⟨c.token, "balanceOf", [⟨.uint, c.owner⟩], .static, .unknown⟩

def binder : Binders [.val .uint] := Binders.nil.snoc .uint (.user "b")

def assign (c : BalanceOf C Γ) : Prog C (.val .uint :: Γ) (.val .uint :: Γ) :=
  .cons (.assignLocal (.there c.into) (.simple (.local .here))) .nil

def stmt (c : BalanceOf C Γ) : Stmt C Γ Γ :=
  .tryCall c.ext binder c.assign SafeCall.revertProg .none SafeCall.revertProg
    SafeCall.revertProg .nil .nil false

def outcome (c : BalanceOf C Γ) (σ : State C Γ) : Option ExtResult :=
  if (c.token.evalT σ).1 = 0 then none else lookupBy (c.ext.keyT σ) σ.tx.ext

/-- The specification: the first returned word is the balance read. -/
def result (c : BalanceOf C Γ) (σ : State C Γ) : TRes (Out C σ.H Γ) :=
  match c.outcome σ with
  | some (.ok (w :: _)) => .ok ⟨σ.setLocal c.into w, List.prefix_refl _⟩
  | _ => .error .revert

/-- A `balanceOf` call runs as its specification, with no premise. -/
theorem run (c : BalanceOf C Γ) (σ : State C Γ) : c.stmt.runR σ = c.result σ := by
  show TRun.tryCall c.ext binder c.assign.ext c.assign.runR SafeCall.revertProg.ext
    SafeCall.revertProg.runR .none SafeCall.revertProg.ext SafeCall.revertProg.runR
    SafeCall.revertProg.ext SafeCall.revertProg.runR .nil
    (Prog.nil : Prog C [.val .uint] _).ext Prog.nil.runR false σ = _
  unfold TRun.tryCall result outcome
  by_cases h0 : (c.token.evalT σ).1 = 0
  · simp only [ext, h0, if_true]
  · simp only [ext] at h0 ⊢
    simp only [h0, if_false, Bool.false_and, Bool.false_eq_true]
    generalize lookupBy _ σ.tx.ext = r
    rcases r with _ | ((_ | ⟨w, ws⟩) | _ | _ | _)
    all_goals try rfl

end BalanceOf

/-! ## Token balances -/

/-- A token's balances, a ghost of the calling contract: the semantics keeps
no state of another contract. -/
abbrev TokenLedger := Nat → Nat

/-- An accepted ERC-20 movement of `amount` from `src` to `dst`, the ledger
before and after it, and what `dst` was credited. -/
structure TokenMove where
  pre : TokenLedger
  post : TokenLedger
  src : Nat
  dst : Nat
  amount : Nat
  credit : Nat

namespace TokenMove

/-- `balanceAccounting`: the sender is debited the amount, the receiver
credited, nobody else's balance changes. -/
def Accounting (m : TokenMove) : Prop :=
  m.src ≠ m.dst ∧ m.post m.src = m.pre m.src - m.amount ∧
    m.post m.dst = m.pre m.dst + m.credit ∧
    ∀ a, a ≠ m.src → a ≠ m.dst → m.post a = m.pre a

/-- `noFeeOnTransfer`: the receiver is credited the whole amount. -/
def FeeFree (m : TokenMove) : Prop := m.credit = m.amount

def accountingPremise (m : TokenMove) : ProtocolPremise := ⟨.balanceAccounting, m.Accounting⟩
def feePremise (m : TokenMove) : ProtocolPremise := ⟨.noFeeOnTransfer, m.FeeFree⟩

/-- A receiver that mirrors its balance gains exactly the amount. -/
theorem mirror_in (m : TokenMove) (self : Nat) (hdst : m.dst = self) :
    ProtocolProof [m.accountingPremise, m.feePremise] (m.post self = m.pre self + m.amount) := by
  intro premises
  obtain ⟨_, _, credited, _⟩ : m.Accounting := premises _ (List.Mem.head _)
  have fee : m.FeeFree := premises _ (List.Mem.tail _ (List.Mem.head _))
  subst hdst
  rw [credited, fee]

/-- A sender that mirrors its balance loses exactly the amount; the fee is
the receiver's concern. -/
theorem mirror_out (m : TokenMove) (self : Nat) (hsrc : m.src = self) :
    ProtocolProof [m.accountingPremise] (m.post self = m.pre self - m.amount) := by
  intro premises
  obtain ⟨_, debited, _, _⟩ : m.Accounting := premises _ (List.Mem.head _)
  subst hsrc
  exact debited

end TokenMove

namespace SafeCall

/-- The movement an accepted call makes, by its arguments in `σ`: `transfer`
moves from this contract, `transferFrom` from `src`; `approve` moves nothing. -/
def move (c : SafeCall C Γ) (σ : State C Γ) (pre post : TokenLedger) (credit : Nat) :
    Option TokenMove :=
  match c.fn with
  | .transfer to amount =>
    some ⟨pre, post, σ.tx.selfAddress.1.toNat, (to.evalT σ).1.toNat, (amount.evalT σ).1.toNat, credit⟩
  | .transferFrom src to amount =>
    some ⟨pre, post, (src.evalT σ).1.toNat, (to.evalT σ).1.toNat, (amount.evalT σ).1.toNat, credit⟩
  | .approve .. => none

end SafeCall

end Solidity.CallPatterns
