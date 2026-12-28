import Solidity.Tools.Goal
import Solidity.Calculus.LoopFrames.Witness

/-! Loop invariant rules over a frame of locations: a mapping's entries, a
member of a struct, an element, in storage and in memory, instead of the state
variables a loop's body writes.  What the frame leaves out is kept with no
word in the invariant, and a frame that misses a write through an alias is
refused. -/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.LoopFrames

/-- The rules over a frame of locations are sound for every body the frame is
computed to cover; they keep a sibling field that the root rule loses; and a
frame that misses an aliased write is refused, and has to be. -/
@[goal Solidity.LoopFrames.fineLoopFrames_sound "dv2-fine-loop-frames"]
def fineLoopFrames : Prop :=
  -- The box rule: past `{anon(F; xs)}`, a state that differs from this one
  -- only at the locations of `F` and the locals the body writes, one turn
  -- keeps the invariant; then the loop, whatever its postcondition …
  (∀ (C : Contract) (Γ Γ₁ Γ₂ Γ₀ : Ctx) (F : LoopFrame C Γ) (k : Nat) (I c : Val C Γ .bool)
      (dec : Option (Val C Γ .uint)) (brk : Bool) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁)
      (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (σ : State C Γ),
    body.admits F = true →
    (boxPremise F k (invFml I qs) (loopBreak brk c) c body ω κ φ).holds σ →
    holds σ (.modal .box (.cons (.loop (.inv I dec brk qs) c body) ω) κ φ)) ∧
  -- … and the diamond rule, with a variant (a `push` past
  -- the longest array satisfies both modalities, as in the root rules).
  (∀ (C : Contract) (Γ Γ₁ Γ₂ Γ₀ : Ctx) (F : LoopFrame C Γ) (k : Nat) (I c : Val C Γ .bool)
      (d : Val C Γ .uint) (brk : Bool) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁)
      (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (σ : State C Γ),
    body.admits F = true →
    (diamondPremise F k I c d qs body ω κ φ).holds σ →
    holds σ (.modal .diamond (.cons (.loop (.inv I (some d) brk qs) c body) ω) κ φ)) ∧
  -- What an admitted frame means: a run of the body changes nothing outside
  -- `F`, read where it starts, in storage and in memory.
  (∀ (C : Contract) (Γ Γ₁ : Ctx) (F : LoopFrame C Γ) (body : Prog C Γ Γ₁) (σ : State C Γ)
      (o : Out C σ.H Γ₁),
    body.admits F = true → Prog.run σ body = .ok o → Keeps σ F σ (o.st.drop body.ext)) ∧
  -- A value `F` keeps (`Val.kept`, which reads the aliases) has its value in
  -- every state the premise ranges over: a fact about it needs no invariant.
  (∀ (C : Contract) (Γ : Ctx) (F : LoopFrame C Γ) (xs : List ((t : LTy) × Idx Γ t)) (p : PrimTy)
      (v : Val C Γ p) (σ τ : State C Γ),
    v.kept F xs = true → Keeps σ F σ τ → Outside xs σ.env τ.env →
    ((v.evalT τ : TRes p.Denote) = v.evalT σ)) ∧
  -- `while (i < n) { bank.balances[i] = 0; i = i + 1; }` with the invariant
  -- `true` and the frame `bank.balances[*]` keeps `bank.total == t` …
  (clearBody.admits balancesF = true ∧
    ∀ σ : State Ledgers ClearΓ, totalFact.evalT σ = .ok true →
      (plainPremise balancesF clearCond clearBody totalFact).holds σ ∧
      holds σ (plainBox clearCond clearBody totalFact)) ∧
  -- … which the root rule's premise, for the same loop, does not.
  (∃ σ : State Ledgers ClearΓ, totalFact.evalT σ = .ok true ∧
    ¬ holds σ ((loopStep 1 .box (.inv yes none false []) clearCond clearBody).fml .box
      .nil .nil (fact totalFact))) ∧
  -- `while (go) { a.balance = 0; go = false; }`, `a` an alias: the frame
  -- `accounts[0].balance` is refused, and with it the premise would hold and
  -- the loop would still break `accounts[1].balance == 1` …
  (aliasBody.admits entryF = false ∧
    ∃ σ : State Ledgers AliasΓ, (plainPremise entryF (loc .here) aliasBody entryFact).holds σ ∧
      ¬ holds σ (plainBox (loc .here) aliasBody entryFact)) ∧
  -- … the frame `a.balance` is taken, keeps `a.nonce`, and does not claim
  -- `accounts[1].balance`, which `a` may be.
  (aliasBody.admits aliasF = true ∧ nonceFact.kept aliasF aliasBody.locals = true ∧
    entryFact.kept aliasF aliasBody.locals = false) ∧
  -- `while (i < n) { xs[i] = 0; i = i + 1; }` in memory: the frame `xs[*]`
  -- keeps a member of another object …
  (memBody.admits xsF = true ∧
    ∀ σ : State Ledgers MemΓ, memberFact.evalT σ = .ok true →
      holds σ (plainBox memCond memBody memberFact)) ∧
  -- … but not an element of `ys`, which may be the same array; and the frame
  -- `ys[*]` is refused.
  (elementFact.kept xsF memBody.locals = false ∧ memBody.admits ysF = false)

end Solidity.Goals
