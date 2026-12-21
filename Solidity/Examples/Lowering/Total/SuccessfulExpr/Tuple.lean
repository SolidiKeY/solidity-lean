import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Tuple

/-! Positive and refusal-boundary checks for tuple components. These check
Source inference and producer spelling, not runtime or external EVM behavior. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Tuple

open Source
open Solidity.Correctness.Lowering.Total
open Decode Decode.SuccessfulExpr.Tuple CallSpellExt

private def Γ : Source.Ctx :=
  { env := (Syn.unit .nil).env, scope := none,
    locals := [("x", .int IntTy.u256), ("b", .bool)] }
private abbrev InfersAs (n : Nat) (a : Syn .expr) (τ : STy) :=
  ∃ d, Typed.inferN n Γ a = some ⟨τ, d⟩

-- A singleton expression context preserves both scalar and reference types.
example : InfersAs 3 (.tuple (.some (.ident "x")) .nil) (.int IntTy.u256) :=
  inferN_paren_success rfl
example : InfersAs 3 (.tuple (.some (.ident "b")) .nil) .bool :=
  inferN_paren_success rfl
example : ∃ d, LVal.inferN 3 Γ (.tuple (.some (.ident "x")) .nil) =
    some ⟨.int IntTy.u256, d⟩ := ⟨_, inferN_lvalParen rfl⟩
example : ∃ d, Typed.inferN 3
    {Γ with locals := [("a", .array .storage .bool none)]}
    (.tuple (.some (.ident "a")) .nil) =
      some ⟨.array .storage .bool none, d⟩ := inferN_paren_success rfl

example : TypedSlots.inferN 1 Γ .nil = some ⟨[], .nil⟩ := inferN_slots_nil
example : ∃ d, TypedSlots.inferN 3 Γ (.cons (.some (.ident "x")) .nil) =
    some ⟨[.int IntTy.u256], d⟩ := ⟨_, inferN_slots_singleton rfl⟩
example : ∃ d, TypedSlots.inferN 4 Γ
    (.cons (.some (.ident "x")) (.cons (.some (.ident "b")) .nil)) =
      some ⟨[.int IntTy.u256, .bool], d⟩ :=
  ⟨_, inferN_slots_cons rfl (inferN_slots_singleton rfl)⟩

-- Constant parentheses use the first inference branch, including at fuel one.
example : InfersAs 2 (.tuple (.some (.lit (.num (.dec 1 0 0)))) .nil)
    (.rational (NumLit.dec 1 0 0).value) := inferN_paren_success rfl
#guard (Typed.inferN 1 Γ (.tuple (.some (.lit (.num (.dec 1 0 0)))) .nil)).isSome

-- Missing components and failed child inference are refused, not discarded.
example : TypedSlots.inferN 3 Γ (.cons .none .nil) = none := inferN_slots_hole _
example : TypedSlots.inferN 0 Γ .nil = none := inferN_slots_zero _
example : Typed.inferN 3 Γ (.tuple .none .nil) = none := inferN_emptyHead _
example : Typed.inferN 3 Γ (.tuple (.some (.ident "missing")) .nil) = none :=
  (inferN_paren_refused (Γ := Γ) (a := .ident "missing") (n := 2) rfl).trans rfl
example : TypedSlots.inferN 3 Γ (.cons (.some (.ident "missing")) .nil) = none :=
  inferN_slots_child_refused _ rfl
#guard (TypedSlots.inferN 1 Γ (.cons (.some (.ident "x")) .nil)).isNone
#guard (Typed.inferN 3 Γ (.tuple (.some (.ident "x")) (.cons .none .nil))).isNone
#guard (LVal.inferN 3 Γ (.tuple (.some (.lit (.bool true))) .nil)).isNone

-- A successful head cannot hide a missing or untypable later component.
#guard (TypedSlots.inferN 4 Γ
  (.cons (.some (.ident "x")) (.cons .none .nil))).isNone
#guard (TypedSlots.inferN 4 Γ
  (.cons (.some (.ident "x")) (.cons (.some (.ident "missing")) .nil))).isNone

variable (T : Tables) (R : Registry)
example : ComponentsX T R [] .nil ∧ Calls.components T R [] = some .nil :=
  components_nil
example : ComponentsX T R [.bool true] (.cons (.some (.lit (.bool true))) .nil) ∧
    Calls.components T R [.bool true] = some (.cons (.some (.lit (.bool true))) .nil) :=
  components_singleton (.bool true)
example : ∃ d, ComponentsX T R [.bool true] (.cons (.some (.lit (.bool true))) .nil) ∧
    Calls.components T R [.bool true] = some (.cons (.some (.lit (.bool true))) .nil) ∧
    TypedSlots.inferN 2 Γ (.cons (.some (.lit (.bool true))) .nil) =
      some ⟨[.bool], d⟩ := ⟨_, singleton_infers (.bool true) rfl⟩

-- A registered bytes literal is retained; no restriction to v1 spellings.
example (bs : List Nat) :
    ComponentsX T registry1 [.bytesLit bs]
      (.cons (.some (BytesLiteral.spelling bs)) .nil) ∧
    Calls.components T registry1 [.bytesLit bs] =
      some (.cons (.some (BytesLiteral.spelling bs)) .nil) :=
  components_singleton (Calls.expr_spellsX _ _ (Decode.SuccessfulExpr.bytes_call rfl bs))
example (bs : List Nat) : ∃ d,
    TypedSlots.inferN 2 Γ (.cons (.some (BytesLiteral.spelling bs)) .nil) =
      some ⟨[.stringLit (BytesLiteral.bytes bs)], d⟩ :=
  ⟨_, inferN_slots_singleton (Decode.SuccessfulExpr.inferN_bytes bs)⟩

example : Calls.expr T R (.tuple []) = none := decode_empty_refused
example (e : RawExpr) : Calls.expr T R (.tuple [e]) = none := decode_singleton_refused e

-- Component decoding preserves refusal at both the head and a later slot.
example : Calls.components T R [.tuple []] = none := rfl
example : Calls.components T R [.bool true, .tuple []] = none := rfl

variable (C : Contract) [FreshNames]
-- Actual successful producer callbacks supply component spelling.
example : ElabControlProof.Obs
    (hoistArgsWith C (fun _ => pure ([], .bool true)) [])
    (fun out => ∃ s, ComponentsX T R out.2 s ∧ Calls.components T R out.2 = some s) :=
  hoistArgs_components C _ _ (by simp)
example : ElabControlProof.Obs
    (hoistArgsWith C (fun _ => pure ([], .bool true)) [.named "S" ["x"] [.num 1]])
    (fun out => ∃ s, ComponentsX T R out.2 s ∧ Calls.components T R out.2 = some s) :=
  hoistArgs_components C _ _ (fun _ _ => ElabControlProof.obs_pure ⟨_, .bool true⟩)

-- Tuple-assignment contexts retain effects of an ignored singleton value.
example (rc : ElabRec C) (pr : PanicProducerRec C) :
    elabTupleWith C rc pr [] (.tuple []) false = pr.elabStmtsP [] :=
  elabTuple_empty C rc pr false
example (rc : ElabRec C) (pr : PanicProducerRec C) :
    elabTupleWith C rc pr [none] (.tuple [.num 1]) false = pr.elabStmtsP [] := by
  simpa using elabTuple_ignored C rc pr (.num 1) false
example (rc : ElabRec C) (pr : PanicProducerRec C) :
    elabTupleWith C rc pr [none] (.tuple [.incDec .postInc (.name "x")]) true =
      pr.elabStmtsP [.eval [.incDec .postInc (.name "x")]] := by
  simpa using elabTuple_ignored C rc pr (.incDec .postInc (.name "x")) true

-- Compose the callback run, spelling and actual child inference in one check.
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    hoistArgsWith C (fun _ => pure ([], .bool true)) [.num 7] sc st m =
      .ok ((([], [.bool true]), st), m) ∧
    ComponentsX T R [.bool true] (.cons (.some (.lit (.bool true))) .nil) ∧
    Calls.components T R [.bool true] = some (.cons (.some (.lit (.bool true))) .nil) ∧
    TypedSlots.inferN 2 Γ (.cons (.some (.lit (.bool true))) .nil) =
      some ⟨[.bool], .cons (.bool true) .nil⟩ :=
  hoistArgs_singleton_infers C _ _ _ _ _ _ _ _ _ rfl (.bool true) rfl

example : hoistArgsWith C (fun _ => pure ([], .bool true)) [] = pure ([], []) ∧
    ComponentsX T R [] .nil ∧ Calls.components T R [] = some .nil ∧
    TypedSlots.inferN 1 Γ .nil = some ⟨[], .nil⟩ := hoistArgs_empty_infers C _

-- Singleton preparation preserves callback failure, including its diagnostic.
example (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    hoistArgsWith C (fun _ _ _ _ => .error "tuple child") [.num 7] sc st m =
      .error "tuple child" := by
  rw [hoistArgs_singleton]
  rfl

-- Callback statements and updated state/memo survive singleton preparation.
example (P : SProg C) (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) :
    hoistArgsWith C (fun _ _ _ _ => .ok (((P, .bool true), st'), m'))
      [.num 7] sc st m = .ok (((P, [.bool true]), st'), m') := by
  rw [hoistArgs_singleton]
  rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Tuple
