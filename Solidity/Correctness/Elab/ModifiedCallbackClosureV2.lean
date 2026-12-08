import Solidity.Syntax.Elab.ModifiedCallbackClosureV2
import Solidity.Correctness.Elab.Total
import Solidity.Syntax.Elab.UncheckedPublicEntryV2

namespace Solidity.ModifiedCallbackClosureV2

variable [FreshNames]

/-- The selected guarded arm is a leaf: its entire action uses no recursive
callback. This is a local arm fact, not a closed public callback triple. -/
def negationLeaf (C : Contract) (width : Nat) (dst arg : String) : ElabM (SProg C) :=
  UncheckedNegationProducerV2.produceRaw C default width dst arg

/-- Actual dispatch through the modified functional reaches the callback-free
leaf. Errors, contexts, counters and memo are included in the equality. The
hypotheses select the existing guarded arm and are not public-entry premises. -/
theorem selected_statement (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (Γ : ECtx) (dst arg : String) (dstWidth argWidth counter : Nat)
    (dstMeta argMeta : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dstWidth dstMeta))
    (ha : Semantics.lookupBy arg Γ = some (.val .int argWidth argMeta)) :
    (UncheckedPublicEntryV2.step C k).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo =
      negationLeaf C argWidth dst arg sc (Γ,counter) memo := by
  dsimp only [UncheckedPublicEntryV2.step, UncheckedPublicEntryV2.statementWith]
  rw [UncheckedNegationProducerV2.statementRaw_run C _ Γ dst arg dstWidth argWidth
    counter dstMeta argMeta sc memo unc hd ha]
  rw [UncheckedPublicEntryV2.producer_callback_independent C _ default argWidth dst arg]
  rfl

/-- Arbitrary recursive callback families agree on the selected whole action.
No agreement premise on either family, or on successful results, is used. -/
theorem selected_statement_congr (C : Contract)
    (k l : UncheckedPublicEntryV2.Callbacks C)
    (Γ : ECtx) (dst arg : String) (dstWidth argWidth counter : Nat)
    (dstMeta argMeta : List (String × Nat)) (sc : ElabScope) (memo : CallMemo)
    (unc : sc.unchecked = true)
    (hd : Semantics.lookupBy dst Γ = some (.val .int dstWidth dstMeta))
    (ha : Semantics.lookupBy arg Γ = some (.val .int argWidth argMeta)) :
    (UncheckedPublicEntryV2.step C k).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo =
    (UncheckedPublicEntryV2.step C l).statement
      (.assign (.name dst) (.unop .neg (.name arg))) sc (Γ,counter) memo := by
  rw [selected_statement C k Γ dst arg dstWidth argWidth counter dstMeta argMeta sc memo unc hd ha,
    selected_statement C l Γ dst arg dstWidth argWidth counter dstMeta argMeta sc memo unc hd ha]

/-- The actual modified functional preserves the published successful-output
height invariant. This constrains returned expressions, not action equality or
recursive descent; statement and call callbacks remain unrestricted. -/
theorem step_hoist_output_height (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C)
    (e : RawExpr)
    (bound : ∀ a, ElabControlProof.Obs (k.hoistCall a)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height a)) :
    ElabControlProof.Obs ((UncheckedPublicEntryV2.step C k).hoistCall e)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e) := by
  dsimp only [UncheckedPublicEntryV2.step, UncheckedPublicEntryV2.callbacks]
  exact ElabCallHeight.callbacks_closed_output_height C k.hoistCall k.statement
    (panicProducerWithCallbacks C k.statement k.callRet)
    (panicProducerWithCallbacks C k.statement k.callRet) e (fun a _ => bound a)
    ElabCallHeight.inlineSliceOpen_raw_height

end Solidity.ModifiedCallbackClosureV2
