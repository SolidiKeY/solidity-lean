import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Conditional cut agreement for the builtin `erc7201` arm of `hoistWith`
(`hoistERC7201With`). The measure, knot, cutoff, arguments, reader scope and
initial state are arbitrary; no stability, entry equality or blanket callback
agreement is assumed. Only the single reached hoist callback, at the
synthesized masking expression, needs a strict decrease. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The expression the nonliteral path hands to its hoist callback:
`band(uint256(keccak256(abi.encode(subW(uint256(keccak256(a)), 1)))), 2^256-256)`. -/
def erc7201Synth (a : RawExpr) : RawExpr :=
  .binop .band
    (.call "uint256" [.call "keccak256" [.call "abi.encode"
      [.binop .subW (.call "uint256" [.call "keccak256" [a]]) (.num 1)]]])
    (.num (2 ^ 256 - 256))

/-- The production ERC-7201 helper with the knot's actual callback record. -/
abbrev erc7201WithKnot (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistERC7201With C (callBodyRec C k).hoist args

omit [FreshNames] in
/-- Every arity other than one refuses before any callback, with its exact error. -/
theorem hoistERC7201With_arity (H : RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr) (h : ∀ a, args ≠ [a]) :
    hoistERC7201With C H args = throw "erc7201 takes one string argument" := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · exact (h a rfl).elim
  · rfl

omit [FreshNames] in
/-- A literal folds to its root without reaching the callback. -/
theorem hoistERC7201With_literal (H : RawExpr → ElabM (SProg C × RawExpr))
    (a : RawExpr) (bs : List Nat) (h : a.bytesLit? = some bs) :
    hoistERC7201With C H [a] = pure ([], .num (ERC7201.root (bs.map UInt8.ofNat)).val) := by
  simp only [hoistERC7201With, h]

omit [FreshNames] in
/-- A nonliteral is exactly the callback at the synthesized expression, at the
incoming scope, state and memo. -/
theorem hoistERC7201With_synth (H : RawExpr → ElabM (SProg C × RawExpr))
    (a : RawExpr) (h : a.bytesLit? = none) :
    hoistERC7201With C H [a] = H (erc7201Synth a) := by
  simp only [hoistERC7201With, h, erc7201Synth, pure_bind]

omit [FreshNames] in
/-- Request form: when the callback is the knot's Hoist request, only that one
request at the synthesized expression and the actual scope must decrease.
Refusals and literal folds need no premise; failures and complete results
(program, output, context, counter, memo) are retained. -/
theorem hoistERC7201Request_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (args : List RawExpr)
    (h_synth_decrease : ∀ a, args = [a] → a.bytesLit? = none →
      WellFoundedRelation.rel (μ (.hoist (erc7201Synth a)) sc) level) :
    hoistERC7201With C (fun e => ElabV2.cut μ level k (.hoist e)) args sc st memo =
      hoistERC7201With C (fun e => k (.hoist e)) args sc st memo := by
  apply hoistERC7201With_agree C _ _ sc args _ st memo
  intro a ha hn st' memo'
  change ElabV2.cut μ level k (.hoist (erc7201Synth a)) sc st' memo' =
    k (.hoist (erc7201Synth a)) sc st' memo'
  simp only [ElabV2.cut, if_pos (h_synth_decrease a ha hn)]
  rfl

/-- Production form, with the knot's call-body record: the reached callback is
its structural hoister at the synthesized expression, from the incoming state
and memo. Only the knot sites that run actually reaches must decrease. -/
theorem hoistERC7201_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (args : List RawExpr)
    (h_synth_decrease : ∀ a, args = [a] → a.bytesLit? = none → ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist (erc7201Synth a)) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level) :
    erc7201WithKnot C (ElabV2.cut μ level k) args sc st memo =
      erc7201WithKnot C k args sc st memo := by
  dsimp only [erc7201WithKnot]
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hoistERC7201With_arity C _ [] (fun _ h => by cases h),
      hoistERC7201With_arity C _ [] (fun _ h => by cases h)]
  · cases hn : a.bytesLit? with
    | some bs =>
      rw [hoistERC7201With_literal C _ a bs hn, hoistERC7201With_literal C _ a bs hn]
    | none =>
      rw [hoistERC7201With_synth C _ a hn, hoistERC7201With_synth C _ a hn]
      exact (decodeActualHoist_cut_run C μ level k (erc7201Synth a) sc st memo
        (h_synth_decrease a rfl hn)).symm
  · rw [hoistERC7201With_arity C _ (a :: b :: rest) (fun _ h => by cases h),
      hoistERC7201With_arity C _ (a :: b :: rest) (fun _ h => by cases h)]

end Solidity.ElabAgree
