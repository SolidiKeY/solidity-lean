import Solidity.Correctness.Elab.HoistEncodeCongruence
import Solidity.Correctness.Elab.CallBodyCut

/-! Success and refusal controls for the actual standard flat encoder. -/
namespace Solidity.Examples.ElabTotal.HoistEncodeFlatConditional
open Solidity Semantics ElabAgree
variable (C : Contract) [FreshNames]

private def statementKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => pure []
  | .hoist _ => throw "unexpected hoist"
  | .callRet .. => throw "unexpected call"

/-- `abi.encode()` allocates the result, total and offset captures, retaining
all incoming context and memo even with an empty argument list. -/
theorem empty_full (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (statementKnot C) false [] [] none sc st memo =
      .ok ((([], .name (toString (Var.fresh "mv" st.2))), (st.1, st.2 + 3)), memo) := by
  rfl

/-- A cut at the child's own level refuses the first generated declaration:
strict decrease is necessary even when encoding no arguments. -/
theorem empty_cut_refused (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C))
      false [] [] none sc st memo = .error "" := by
  rfl

private def firstOnly : ElabV2.Call → ElabScope → Nat
  | .stmt (.decl (.named "uint") _ _), _ => 0
  | _, _ => 1

private def refusingKnot (i : ElabV2.Call) : ElabM (ElabV2.Call.Res C i) :=
  throw "first generated declaration"

/-- The first generated declaration fails below the cut. The subsequent
memory allocation is outside the cut, but is never reached. -/
theorem first_refusal (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (ElabV2.cut firstOnly 1 (refusingKnot C))
      false [] [] none sc st memo = .error "first generated declaration" := by
  rfl

/-- Empty arguments decline nested dispatch regardless of selector or marks,
without invoking any of the supplied callbacks or altering state. -/
example (kind : RawExpr → ElabM AbiKind)
    (mem : RawExpr → ElabM (SProg C × String))
    (stmts : List RawStmt → ElabM (SProg C))
    (marks : List (Option AbiKind)) (sel : Option RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiEncodeNested? C kind mem stmts [] marks sel sc st memo = .ok ((none, st), memo) :=
  encodeNested_flat_run C kind mem stmts [] marks sel sc st memo rfl

private theorem empty_sites (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatSites C (fun _ _ => (0 : Nat)) 1 (statementKnot C) false [] [] none sc st memo := by
  repeat' first
  | (intro a st' memo' h
     cases h)
  | exact Nat.zero_lt_succ 0
  | exact True.intro
  | exact ⟨_, _, rfl, rfl⟩
  | constructor

private theorem refusal_sites (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatSites C firstOnly 1 (refusingKnot C) false [] [] none sc st memo := by
  repeat' first
  | (intro a st' memo' h
     cases h)
  | exact Nat.zero_lt_succ 0
  | exact True.intro
  | exact ⟨_, _, rfl, rfl⟩
  | constructor

/-- The proved conditional theorem retains the complete successful result. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 (statementKnot C))
      false [] [] none sc st memo =
      .ok ((([], .name (toString (Var.fresh "mv" st.2))), (st.1, st.2 + 3)), memo) := by
  rw [encodeFlat_cut_run C _ _ _ _ _ _ _ _ _ _ (empty_sites C sc st memo)]
  exact empty_full C sc st memo

/-- The premise is constructible with an unreachable allocation outside the cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (ElabV2.cut firstOnly 1 (refusingKnot C))
      false [] [] none sc st memo = .error "first generated declaration" := by
  rw [encodeFlat_cut_run C _ _ _ _ _ _ _ _ _ _ (refusal_sites C sc st memo)]
  rfl

/-- A non-strict cut cannot satisfy the exported reached-site premise. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ¬ encodeFlatSites C (fun _ _ => (0 : Nat)) 0 (statementKnot C) false [] [] none sc st memo := by
  intro h
  have he := encodeFlat_cut_run C _ _ _ _ _ _ _ _ _ _ h
  rw [empty_cut_refused, empty_full] at he
  cases he

private def standardWordKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt (.decl (.named "uint") _ (some (.num n))) =>
    if n == 32 then throw "standard head" else throw "nonstandard head"
  | .stmt _ => throw "unexpected statement"
  | _ => throw "unexpected entry"

/-- A boolean literal has a standard 32-byte head; a packed one-byte head would
produce a different error. Reaching this declaration also checks that the
literal needs no argument capture. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (standardWordKnot C) false [.bool true] [some .bool] none sc st memo =
      .error "standard head" := by
  simp only [encodeFlatWithKnot, abiEncodeWith, abiEncodeNested?, List.any_cons, List.any_nil,
    Bool.or_false, Option.any, synth, ↓reduceIte]
  rfl

/-- A kind refusal precedes every recursive callback, even at an empty cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    encodeFlatWithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C))
      true [.bool true] [some .bool] none sc st memo = .error "string.concat takes `string`s" := by
  simp only [encodeFlatWithKnot, abiEncodeWith, abiEncodeNested?, List.any_cons, List.any_nil,
    Bool.or_false, Option.any, synth, ↓reduceIte]
  rfl

end Solidity.Examples.ElabTotal.HoistEncodeFlatConditional
