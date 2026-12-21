import Solidity.Syntax.Elab.UncheckedNegationEntryV2.Closure
import Solidity.Syntax.Elab.MeasureV2

/-! The additive negation functional above frozen statement elaboration.
No recursive fixed point or public acceptance is asserted by this module. -/
namespace Solidity.UncheckedNegationEntryV2

variable [FreshNames]

/-- Rebuild the helper record using all three supplied recursive callbacks. -/
def recursiveCallbacks (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabRec C :=
  callbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
    (fun f args res w targets ctor resNew selfFrame =>
      k (.callRet f args res w targets ctor resNew selfFrame))

/-- Rank-independent functional. The guarded closed statement endpoint is the
statement arm; structural hoisting, calls and panic routes share its callback.
Constructing a recursive public entry still requires actual recursive equations. -/
def functional (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C) :=
  fun i => match i with
  | .hoist e => hoistWith C (recursiveCallbacks C k) e
  | .stmt s => closedStatement C (recursiveCallbacks C k) s
  | .callRet f args res w targets ctor resNew selfFrame =>
    elabCallRetWith C (recursiveCallbacks C k) f args res w targets ctor resNew selfFrame

/-- The statement equation has a closed direct-self callback. -/
theorem functional_stmt (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (s : RawStmt) :
    functional C k (.stmt s) = UncheckedNegationProducerV2.statementRaw C
      {recursiveCallbacks C k with elabStmtP := closedStatement C (recursiveCallbacks C k)} s :=
  congrFun (closedStatement_eq C (recursiveCallbacks C k)) s

/-- Hoisting is reconstructed from the supplied v2 callbacks. -/
theorem functional_hoist (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (e : RawExpr) :
    functional C k (.hoist e) = hoistWith C (recursiveCallbacks C k) e := rfl

/-- Call expansion is reconstructed from the supplied v2 callbacks. -/
theorem functional_call (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f args res w targets ctor resNew selfFrame) :
    functional C k (.callRet f args res w targets ctor resNew selfFrame) =
      elabCallRetWith C (recursiveCallbacks C k) f args res w targets ctor resNew selfFrame := rfl

#print axioms functional_stmt
end Solidity.UncheckedNegationEntryV2
