import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.Total

/-! Further successful-output bounds. These do not construct public recursion. -/
namespace Solidity.UncheckedNegationEntryV2
open ElabV3 ElabControlProof ElabAgree.HoistConditional
variable [FreshNames]

/-- Actual ordinary ABI encoding returns an atom after its original argument
preparation, independently of callback output shapes. -/
theorem functional_standardEncode_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) (builtin : sc.funs.all (·.1 != "abi.encode") = true)
    (st : ECtx × Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (st' : ECtx × Nat) (memo' : CallMemo)
    (run : functional C k (.hoist (.call "abi.encode" args)) sc st memo =
      .ok ((out, st'), memo')) : exprPotential w out.2 = w.atom := by
  change hoistWith C (ElabAgree.callBodyRec C k) (.call "abi.encode" args) sc st memo = _ at run
  have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
      (read >>= F) sc st memo = F sc sc st memo := rfl
  have fold : (liftM (RawExpr.call "abi.encode" args).foldConst : ElabM RawExpr) =
      pure (.call "abi.encode" args) := rfl
  have hp : "abi.encode".startsWith "#bytesPrefix" = false := by decide
  have he : ("abi.encode" == "erc7201") = false := by decide
  have hh : isHashName "abi.encode" = false := rfl
  have hs : ("abi.encode" == "abi.encodeWithSelector" || "abi.encode" == "abi.encodeWithSignature" ||
      "abi.encode" == "abi.encodeCall") = false := by decide
  have ha : ("abi.encode" == "abi.encode" || "abi.encode" == "abi.encodePacked" ||
      "abi.encode" == "string.concat" || "abi.encode" == "bytes.concat") = true := by decide
  have hn : ("abi.encode" == "abi.encode") = true := rfl
  have ht : ("abi.encode" == "string.concat") = false := by decide
  unfold hoistWith at run
  rw [fold] at run
  simp -zeta only [pure_bind] at run
  change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo = _ at run
  rw [read_at] at run
  simp -zeta only [builtin, hp, he, hh, hs, ha, hn, ht, Bool.true_and,
    Bool.false_eq_true, if_false, if_true] at run
  have bound : Obs (do
      let marks ← abiMarks C args
      let (P, args') ← (ElabAgree.callBodyRec C k).hoistArgs
        ((encodeInputs args).map fun (a : RawExpr) => if a.bytesLit?.isSome then .num 0 else a)
      let (Q, e) ← abiEncodeWith C (ElabAgree.callBodyRec C k) true false
        (encodeRestored (encodeInputs args) args') marks none
      pure (P ++ Q, e)) (fun out => exprPotential w out.2 = w.atom) := by
    with_reducible apply obs_any
    intro marks
    with_reducible apply obs_any
    rintro ⟨P, args'⟩
    with_reducible apply obs_bind (encode_output_potential w C _ true false _ marks none)
    rintro ⟨Q, e⟩ he
    with_reducible apply obs_pure
    exact he
  exact bound sc st memo out st' memo' run

/-- The actual reconstructed memory dispatcher returns atom potential on
success, independently of every supplied recursive callback output. -/
theorem recursiveCallbacks_memory_output_potential (w : ExprWeights) (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : RawExpr) (ty : String) (args : List RawExpr) :
    Obs ((recursiveCallbacks C k).fnMemoryDispatch h ty args)
      (fun out => exprPotential w out.2 = w.atom) := by
  unfold recursiveCallbacks
  rw [callbacks_memoryDispatch]
  intro sc st memo out st' memo' run
  obtain ⟨x, hx⟩ := memory_dispatch_result_name C _ h ty args sc st memo out st' memo' run
  simp only [hx, exprPotential]

end Solidity.UncheckedNegationEntryV2
