import Solidity.Correctness.Elab.Congruence

/-! Callback agreement for the unchanged ABI decoder. This is a helper
agreement, not elaborator totality. -/
namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Decoder callbacks preserve the complete run, including failures and memo.
The memory callback receives the expression returned by the preceding hoist.
Statement and byte decoding callbacks run in the original scope. -/
theorem abiDecodeWith_agree_callbacks
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (hp : ∀ b ty, args = [b, ty] →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])))
    (hh : ∀ b ty i n, args = [b, ty, .num i, .num n] → Agree sc (H b) (K b))
    (hm : ∀ a ty i n, args = [a, ty, .num i, .num n] →
      ∀ P b, Out sc (H a) (P, b) → Agree sc (M b) (N b))
    (hs : ∀ ss, Agree sc (S ss) (T ss))
    (hd : ∀ b ty i n, args = [b, .name ty, .num i, .num n] →
      ∀ d, Agree sc (D ty d (32 * i) n) (E ty d (32 * i) n)) :
    Agree sc (abiDecodeWith C H M S D f args)
      (abiDecodeWith C K N T E f args) := by
  unfold abiDecodeWith
  agree_run
  all_goals subst_vars
  all_goals first
    | exact hp _ _ ‹_›
    | exact hh _ _ _ _ ‹_›
    | exact hm _ _ _ _ ‹_› _ _ ‹_›
    | exact hs _
    | exact hd _ _ _ _ ‹_› _

/-- The public rewrite calls only the synthesized internal decoder request;
its malformed tuple refusal needs no callback agreement. -/
theorem abiDecodeWith_public_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (b ty : RawExpr)
    (h : (ty matches .tuple _) = false →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))) :
    Agree sc (abiDecodeWith C H M S D "abi.decode" [b, ty])
      (abiDecodeWith C K N T E "abi.decode" [b, ty]) := by
  rw [ElabControlProof.decode_front_eq, ElabControlProof.decode_front_eq]
  cases ty <;> first | exact agree_refl _ _ | exact h rfl

end Solidity.ElabAgree
