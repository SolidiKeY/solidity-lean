import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! Body entry of the actual Call arm is independent of syntax potential.
Dispatch stability remains the three invocation premises of the call congruence. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]

/-- The callback record used verbatim by `knotF`, with a supplied full knot. -/
abbrev callBodyRec (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C
      (hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          k (.callRet f args res w targets ctor resNew selfFrame)))
      (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))
    (panicProducerWithCallbacks C (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]


end Solidity.ElabAgree
