import Solidity.TokenSpec.Translate

/-! # What the generated specifications oblige

The generated clauses are installed in the contract, so their obligations are the
specification compiler's (`specObligation`), and `Committed` is the successful run they
speak of. A move of an external token owes a SafeERC20 call (`CallOb.sound`) under the
assumptions its token line names (`calls_assumed`). -/
namespace Solidity.TokenSpec
open Semantics CallPatterns
/-- The contract with each generated specification in place of its function's own. -/
def install (C : Contract) (out : List FnSpec) : Contract :=
  { C with funs := C.funs.map fun (n, d) =>
      (n, ((out.find? (·.fn == n)).map fun r => { d with spec := r.spec }).getD d) }
/-- `f`'s obligation is generated and valid. -/
def Discharged (D : Contract) (f : Name) : Prop :=
  ∃ φ, specObligation D f = .ok φ ∧ φ.Valid
/-- A committed call of `f`, from one storage to another: the run `f`'s obligation speaks
of, from any arguments and state in which its premises hold. Those are the ranges and
layout of typed values, what `msg.value` may be, and the contract's own invariants. -/
inductive Committed (D : Contract) (f : Name) : Storage D → Storage D → Prop
  | run {pieces : SpecPiecesContextV1 D f} {Γ Δ : NCtx} {pre : Fml D Γ.ctx} {U : Upd D Γ.ctx Δ.ctx}
      {Γ' : Ctx} {P : Prog D Δ.ctx Γ'} {σ : State D Γ.ctx} {g : GlobT D σ.H} {τ : State D Δ.ctx}
      {o : Out D τ.H Γ'}
      (compiled : specPiecesWithContextV1 D f = .ok pieces)
      (params : specParams D f = .ok Γ)
      (premises : NRead.conj (pieces.legacy.1 ++ pieces.legacy.2.1) Γ = .ok pre)
      (entry : Upd.resolveN (fun _ => none) Γ Γ .nil pieces.legacy.2.2.1 = .ok ⟨Δ, U⟩)
      (call : SProg.chain Δ.names Δ.ctx pieces.legacy.2.2.2.1 = .ok ⟨Γ', P⟩)
      (admitted : holds σ pre) (entered : U.Lands σ g τ) (ran : P.run τ = .ok o) :
      Committed D f σ.storage o.st.storage
/-! ## External moves -/
variable {C : Contract} {Γ : Ctx}
/-- The SafeERC20 call a move owes, at the operands the program passes. -/
def CallOb.safeCall (o : CallOb) (address party amount : Simple C Γ .uint) : SafeCall C Γ :=
  ⟨address, if o.inbound then .transferFrom party (.env .selfAddress rfl) amount
    else .transfer party amount⟩
/-- What is assumed of the token contract, never proved of it. -/
def CallOb.premises (o : CallOb) (c : SafeCall C Γ) (σ : State C Γ) (m : TokenMove) :
    List ProtocolPremise :=
  c.safePremises σ ++ m.accountingPremise :: if o.inbound then [m.feePremise] else []
/-- What the owed call does, in any contract. Its premises are exactly the assumptions the
token line is asked for. Under them it runs as SafeERC20's and this contract's balance at
the token changes by the amount: the change the clause states of the held variable. -/
def CallOb.Sound (o : CallOb) (C : Contract) : Prop :=
  ∀ (Γ : Ctx) (address party amount : Simple C Γ .uint) (σ : State C Γ)
    (pre post : TokenLedger) (credit : Nat) (m : TokenMove),
  let c := o.safeCall address party amount
  let self := σ.tx.selfAddress.1.toNat
  let a := (amount.evalT σ).1.toNat
  (o.premises c σ m).map (·.assumption) = needs o.inbound ∧
  (c.move σ pre post credit = some m →
    ProtocolProof (o.premises c σ m) (c.stmt.runR σ = c.safeResult σ ∧
      post self = if o.inbound then pre self + a else pre self - a))
theorem CallOb.sound (o : CallOb) : o.Sound C := by
  intro Γ address party amount σ pre post credit m c self a
  refine ⟨by unfold premises needs standard; cases o.inbound <;> rfl, fun moved premises =>
    ⟨c.run_safe σ fun p hp => premises p (List.mem_append_left _ hp), ?_⟩⟩
  have owed : ∀ p ∈ m.accountingPremise :: (if o.inbound then [m.feePremise] else []), p.claim :=
    fun p hp => premises p (List.mem_append_right _ hp)
  cases h : o.inbound <;> simp only [c, h, CallOb.safeCall, SafeCall.move, ↓reduceIte,
    Bool.false_eq_true, Option.some.injEq] at moved owed ⊢ <;> subst moved
  · exact TokenMove.mirror_out _ self rfl owed
  · exact TokenMove.mirror_in _ self rfl owed
/-- Accepted data owes calls of declared tokens only, each with every assumption the call
needs on the token's line. -/
theorem calls_assumed {s : TokenData} (ok : s.Ok C) {r : FnSpec} (hr : r ∈ s.specs C)
    {o : CallOb} (ho : o ∈ r.calls) :
    .ext o.token ∈ s.tokens ∧ ∀ p ∈ needs o.inbound, p ∈ o.token.assumes := by
  obtain ⟨f, hf, hr⟩ := List.mem_filterMap.mp hr
  split at hr
  · cases hr
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨c, hc, ho⟩ := List.mem_filterMap.mp ho
  obtain ⟨t, ht, ho⟩ := Option.bind_eq_some_iff.mp ho
  have rules : ∀ r ∈ c.op.rules C d s!"{f.fn}, token {c.token}" t, r.holds := fun r hr =>
    ok r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, by
      simp only [FnClauses.rules, hd]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simpa only [ht] using hr⟩)⟩))
  unfold Token.call? at ho
  split at ho
  · rename_i hop
    split at ho <;> cases ho
    rw [Option.some.inj hop] at rules
    exact ⟨List.mem_of_find?_eq_some ht, fun p hp =>
      rules _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩
  · cases ho
end Solidity.TokenSpec
