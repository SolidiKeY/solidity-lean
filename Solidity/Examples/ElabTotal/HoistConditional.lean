import Solidity.Correctness.Elab.KnotStable.HoistConditional

/-! Hoist cut controls retain complete stores and distinguish reached callbacks
from refusals. These check elaboration, not execution of emitted EVM code. -/
namespace Solidity.Examples.ElabTotal.HoistConditional
open Semantics ElabAgree ElabAgree.HoistConditional

private def C : Contract := { vars := [] }
private def sc : ElabScope := { funs := [], unchecked := true }
private def st : ECtx × Nat := ([], 7)
private def memo : CallMemo := { starts := [("seed", 3)] }
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0
private abbrev cut (k : DecodeKnot C) := ElabV2.cut rank 1 k
private abbrev run (k : DecodeKnot C) (e : RawExpr) := knotF C k (.hoist e) sc st memo
variable (k : DecodeKnot C)

/-- Fractional constant refusal precedes every callback, even a zero cut. -/
example : run (ElabV2.cut rank 0 k) (.binop .div (.num 1) (.num 2)) =
    run k (.binop .div (.num 1) (.num 2)) := by
  exact foldError_cut_run rank 0 k _ sc st memo "a non-integral rational constant" rfl

/-- Folding changes the constructor from addition to a literal before Hoist. -/
example : run (ElabV2.cut rank 0 k) (.binop .add (.num 2) (.num 3)) =
    run k (.binop .add (.num 2) (.num 3)) := by
  exact leaf_cut_run rank 0 k _ (.num 5) sc st memo rfl trivial

/-- Tuple refusal also reaches no callback. -/
example : run (ElabV2.cut rank 0 k) (.tuple [.num 1]) = run k (.tuple [.num 1]) := by
  exact leaf_cut_run rank 0 k _ (.tuple [.num 1]) sc st memo rfl trivial

/-- The selected builtin keccak arity refusal survives the outer dispatcher. -/
example : run (ElabV2.cut rank 0 k) (.call "keccak256" []) =
    run k (.call "keccak256" []) := by
  exact keccakBadArity_entry_cut_run rank 0 k [] sc st memo rfl (by decide)

/-- Ecrecover has a different arity guard from the three unary hashes. -/
example : run (ElabV2.cut rank 0 k) (.call "ecrecover" [.num 1]) =
    run k (.call "ecrecover" [.num 1]) := by
  exact hashBadArity_entry_cut_run rank 0 k .ecrecover [.num 1] sc st memo rfl (by decide)

/-- All three transformed ecrecover callback categories fit a strict cut. -/
example : run (cut k) (.call "ecrecover" [.num 1, .num 2, .num 3, .num 4]) =
    run k (.call "ecrecover" [.num 1, .num 2, .num 3, .num 4]) := by
  apply ecrecover_entry_cut_run rank 1 k sc st memo _ _ _ _ rfl
  all_goals intros; exact Nat.zero_lt_succ 0

/-- Public decoding forwards the actual generated internal call. -/
example : run (cut k) (.call "abi.decode" [.name "payload", .name "uint"]) =
    run k (.call "abi.decode" [.name "payload", .name "uint"]) := by
  apply publicDecode_entry_cut_run rank 1 k _ _ sc st memo rfl
  intro _
  exact Nat.zero_lt_succ 0

/-- A malformed internal decoder bypasses all callbacks at a zero cut. -/
example : run (ElabV2.cut rank 0 k) (.call abiDecodeName []) =
    run k (.call abiDecodeName []) := by
  apply decodeBadArity_entry_cut_run rank 0 k _ [] sc st memo (Or.inr rfl) rfl
  all_goals intros; simp

/-- Complete internal decoding retains its actual state-dependent trace. -/
example : run (cut k) (.call abiDecodeName [.name "payload", .name "uint", .num 0, .num 1]) =
    run k (.call abiDecodeName [.name "payload", .name "uint", .num 0, .num 1]) := by
  apply decode_entry_cut_run rank 1 k _ _ sc st memo (Or.inr rfl) rfl
  intros
  exact Nat.zero_lt_succ 0

/-- An assignment contains a live ordinary-call child, not merely a leaf. -/
example : run (cut k) (.assign (.name "x") (.call "f" [])) =
    run k (.assign (.name "x") (.call "f" [])) := by
  apply structural_entry_cut_run rank 1 k _ sc st memo
  · intros; simp
  · intros; exact Nat.zero_lt_succ 0

/-- Byte allocation compares the generated declaration at its fresh counter. -/
example : (callBodyRec C (cut k)).abiMemBytes (.num 9) sc st memo =
    (callBodyRec C k).abiMemBytes (.num 9) sc st memo := by
  apply abiMemBytes_cut_run rank 1 k (.num 9) sc st memo
  intros
  exact Nat.zero_lt_succ 0

private def hook : DecodeKnot C := fun i => match i with
  | .stmt (.declMemory (.named "bytes") "mv7" (some (.num 9))) => do
    unless (← get).2 == 8 && (← getThe CallMemo).starts == [("seed", 3)] do
      throw "wrong reached store"
    modify fun (Γ, n) => (("mv7", .mem (.array (.prim .uint))) :: Γ, n + 4)
    modifyThe CallMemo fun m => { m with starts := ("allocated", 8) :: m.starts }
    pure []
  | _ => throw "unexpected callback"

-- A successful declaration returns its changed context, counter and memo.
#guard match (callBodyRec C (cut hook)).abiMemBytes (.num 9) sc st memo with
  | .ok ((([], "mv7"), (Γ, 12)), m) =>
    Γ == [("mv7", .mem (.array (.prim .uint)))] && m.starts == [("allocated", 8), ("seed", 3)]
  | _ => false
-- The same actual declaration cannot be skipped by a nondecreasing cut.
#guard match (callBodyRec C (ElabV2.cut rank 0 hook)).abiMemBytes (.num 9) sc st memo with
  | .error "" => true
  | _ => false

-- A named memory bytes value needs no callback, even at a zero cut.
#guard match (callBodyRec C (ElabV2.cut rank 0 hook)).abiMemBytes (.name "saved")
    sc ([("saved", .mem (.array (.prim .uint)))], 7) memo with
  | .ok ((([], "saved"), (Γ, 7)), m) =>
    Γ == [("saved", .mem (.array (.prim .uint)))] && m.starts == [("seed", 3)]
  | _ => false
-- A user declaration shadows the builtin: this is the ordinary return refusal.
#guard match knotF C hook (.hoist (.call "keccak256" []))
    { sc with funs := [("keccak256", { params := [], body := [] })] } st memo with
  | .error "keccak256 returns no value" => true
  | _ => false

/-- The successful literal ERC-7201 route needs no callback, even at zero cut. -/
example : run (ElabV2.cut rank 0 k) (.call "erc7201" [.call "#bytes" [.num 97]]) =
    run k (.call "erc7201" [.call "#bytes" [.num 97]]) := by
  exact erc7201Literal_entry_cut_run rank 0 k _ [97] sc st memo rfl rfl

end Solidity.Examples.ElabTotal.HoistConditional
