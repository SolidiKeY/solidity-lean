import Solidity.Tools.Goal
import Solidity.Calculus.SpecPredicates.Rules

/-! Named specification predicates and lemmas (dv4, new modules; Dafny's
`predicate`, `twostate predicate`, `opaque`/`reveal` and lemma calls; Lean
only, solkey has no user-defined predicate).

A specification `Form C Γ` may call a predicate `P : Pred C ps` at a binding
`θ`, which gives the storage and the ledger the body reads as current and
one typed argument per parameter.  The call carries its body, so recursion
cannot be written.  `φ.toFml` is the core formula, every call unfolded;
`P.unfold θ` is one step, the calls in the body still closed. -/

namespace Solidity.Goals

open Solidity Solidity.SpecPred

@[goal Solidity.SpecPred.specPredicates_proof "dv4-spec-predicates"]
def specPredicates : Prop :=
  ∀ (C : Contract) (Γ ps : Ctx),
  -- (1) A call means exactly its unfolded body, in every state and for every
  -- argument, also one that reverts.
  (∀ (P : Pred C ps) (θ : Binding C Γ ps) (σ : State C Γ),
    holds σ (P.call θ).toFml ↔ holds σ (P.unfold θ).toFml) ∧
  -- (2) One state: where the call's storage, ledger and arguments return
  -- `st`, `n` and `e`, it is the body in the caller's state with these.
  (∀ (P : Pred C ps) (θ : Binding C Γ ps) (σ : State C Γ) (st : Storage C) (n : Ledger)
      (e : TEnv C σ.H ps), θ.Binds σ st n e →
    (holds σ (P.call θ).toFml ↔ holds (frame σ st n e) P.body.toFml)) ∧
  -- (3) Two states: `\old` reads the state captured as `pre`, all else `cur`.
  (∀ (P : Pred₂ C ps) (pre cur : At C Γ) (args : ArgList C Γ ps) (σ : State C Γ)
      (st₀ st₁ : Storage C) (n₀ n₁ : Ledger) (e : TEnv C σ.H ps),
    pre.st.eval σ = some st₀ → pre.net.Is σ n₀ → cur.st.eval σ = some st₁ → cur.net.Is σ n₁ →
    args.Are σ e →
    (holds σ (P.call₂ pre cur args).toFml ↔
      holds (frame (Δ := Olds ++ ps) σ st₁ n₁ (n₀, (st₀, e))) P.body.toFml)) ∧
  -- (4) Substitution: a call under a binding `θ` is the call at the composed
  -- binding, still closed, and any specification under `θ`, quantifiers
  -- included, means the specification in the state `θ` returns.
  (∀ (Δ : Ctx) (θ : Binding C Γ Δ),
    (∀ (P : Pred C ps) (κ : Binding C Δ ps), (P.call κ).inst θ = P.call (κ.comp θ)) ∧
    ∀ (φ : Form C Δ) (σ : State C Γ) (st : Storage C) (n : Ledger) (e : TEnv C σ.H Δ),
      θ.Binds σ st n e → (holds σ (φ.inst θ).toFml ↔ holds (frame σ st n e) φ.toFml)) ∧
  -- (5) The checked rewrites do exactly this: `unfoldAt?` unfolds the call at
  -- a path, `foldAt?` folds an instance of `P`'s body, and each refuses
  -- anything else.
  (∀ (p : List Nat) (φ ψ : Form C Γ),
    (φ.unfoldAt? p = some ψ ↔
      ∃ (Δ qs : Ctx) (K : Ctxt C Δ Γ) (P : Pred C qs) (θ : Binding C Δ qs),
        K.pos = p ∧ φ = K.fill (P.call θ) ∧ ψ = K.fill (P.unfold θ)) ∧
    ∀ (Δ : Ctx) (P : Pred C ps) (θ : Binding C Δ ps),
      (φ.foldAt? p P θ = some ψ ↔
        ∃ K : Ctxt C Δ Γ, K.pos = p ∧ φ = K.fill (P.unfold θ) ∧ ψ = K.fill (P.call θ))) ∧
  -- (6) Unfolding, folding and rewriting by a proved equivalence keep the
  -- meaning at every position `K` of a formula, under quantifiers, updates
  -- and programs.
  (∀ φ ψ : Form C Γ, SpecTaclet C φ ψ → ∀ (Γ₀ : Ctx) (K : FCtxt C Γ Γ₀) (σ : State C Γ₀),
    holds σ (K.fill φ.toFml) ↔ holds σ (K.fill ψ.toFml)) ∧
  -- (7) A proved lemma is used in a sequent `H ⟹ φ` at arguments that
  -- return: its `requires` is owed, its `ensures` assumed.
  (∀ (L : Lemma C ps) (θ : Binding C Γ ps) (H : Hyps C [] Γ) (φ : Fml C Γ),
    (∀ σ : State C Γ, holds σ θ.returnsF ↔ ∃ st n e, θ.Binds σ st n e) ∧
    (Fml.Valid (H.wrap θ.returnsF) → Fml.Valid (H.wrap (L.requires.inst θ).toFml) →
      Fml.Valid (H.wrap (.imp (L.ensures.inst θ).toFml φ)) → Fml.Valid (H.wrap φ))) ∧
  -- (8) What a program leaves, an update of the storage and the locals, goes
  -- into the bindings: the calls behind it stay closed.
  (∀ (Δ : Ctx) (U : Upd C Γ Δ) (η : Binding C Γ Δ), updBinding? U = some η →
    ∀ (φ : Form C Δ) (σ : State C Γ), holds σ (φ.inst η).toFml → holds σ (.upd .box U φ.toFml))

end Solidity.Goals
