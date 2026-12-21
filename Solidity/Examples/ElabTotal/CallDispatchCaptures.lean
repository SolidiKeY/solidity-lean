import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Syntax.Elab.Stmt

/-! Executable rooted controls; the universal run facts are kernel proofs in
`Correctness/Elab/CallDispatchCaptures`. These checks assert no semantics. -/
namespace Solidity.Examples.ElabTotal.CallDispatchCaptures
open Semantics ElabAgree ElabCallHeight ElabV2
private def C : Contract := {
  vars := [("xs", .ref (.array (.prim .uint)))], evalOrder := .viaIR }
private def args : List RawExpr := [.name "xs", .num 7]
private def ps := ["uint[]memory", "uint"]
private def ty := "function(uint[]memory,uint)"
private def memTy := "function(uint[]memory,uint)returns(bytesmemory)"
private def sc : ElabScope := { funs := [] }

/-- The rooted producer exposes the proved shape, arity, and weighted bounds. -/
example out (run : Out sc (dispatchCaptures C (.name "h") ty ps args) out) :
    DispatchCaptureShape C (.name "h") ty ps args out ∧ DispatchNames out.2.2 ∧
    out.2.2.length = 2 ∧ listHeight out.1 ≤ 1 ∧
    stmtHeight (.call (.name "#callValue") out.2.2) ≤ cost "#callValue" + 1 ∧
    stmtHeight (.assign (.name "r") (.call "#callValue" out.2.2)) ≤ cost "#callValue" + 1 := by
  have b := dispatchCaptures_bounds C sc (.name "h") ty ps args out run
  exact ⟨dispatchCaptures_shape C sc (.name "h") ty ps args out run, b.1, b.2.1, b.2.2.2,
    dispatchCaptures_generated_bounds C sc (.name "h") ty ps args out run "#callValue" "r"⟩

/-- The internal prefix's validation supplies full arity at this root. -/
example d (run : Out sc (internalDispatchPrefix C "h" ty ps [] args none 256 false) d) :
    d.2.2.2.1.length = 2 ∧ listHeight d.2.1 ≤ 1 := by
  have b := internalDispatchPrefix_bounds C sc "h" ty ps [] args none 256 false d run
  exact ⟨b.2.2.1, b.2.2.2⟩

/-- The nonempty memory prefix exposes the same full-arity source bound. -/
example d (run : Out sc (memoryDispatchPrefix C (.name "h") memTy args) d) :
    d.actuals.length = 2 ∧ listHeight d.pre ≤ 1 := by
  obtain ⟨_, _, _, _, _, ha, hb⟩ := memoryDispatchPrefix_bounds C sc (.name "h") memTy args
    (by simp [args]) d run
  exact ⟨ha, hb⟩

-- The real storage alias precedes an ordinary capture. Its exact alias name
-- initializes the deferred copy after all arguments; every actual is a name.
#guard match (dispatchCaptures C (.name "h") ty ps args).runFrom sc ([],1) with
  | .ok ((pre, tag, actuals), (_, k)) => match pre, tag, actuals with
    | [.decl (.named t) "se1" (some (.name "h")),
       .declStorage (.array (.named "uint")) "sp3" (some (.name "xs")),
       .decl (.named "uint") "se4" (some (.num 7)),
       .declMemory (.array (.named "uint")) "se2" (some (.name "sp3"))],
      .name "se1", [.name "se2", .name "se4"] =>
      t == ty && k == 5 && !args.isEmpty && actuals.length == (args.zip ps).length &&
      decide (heights actuals = 1 ∧ listHeight pre ≤ max (height (.name "h")) (max (heights args) 1)) &&
      decide (stmtHeight (.call (.name "#callValue") actuals) ≤ cost "#callValue" + 1 ∧
        stmtHeight (.assign (.name "r") (.call "#callValue" actuals)) ≤ cost "#callValue" + 1)
    | _, _, _ => false
  | _ => false

-- Legacy copies storage at its position and retains the pure original tag.
#guard match (dispatchCaptures { C with evalOrder := {} } (.name "h") ty ps args).runFrom sc ([],1) with
  | .ok (([.declMemory (.array (.named "uint")) "se1" (some (.name "xs")),
      .decl (.named "uint") "se2" (some (.num 7))], .name "h", [.name "se1", .name "se2"]), (_,3)) => true
  | _ => false

#guard match (memoryDispatchPrefix C (.name "h") memTy args).runFrom sc ([],1) with
  | .ok (d, (_,6)) => match d.actuals with
    | [.name "se2", .name "se4"] => d.dst == "mv5" && d.pre.length == 4 && decide (listHeight d.pre ≤ 1)
    | _ => false
  | _ => false

-- Empty memory dispatch separately captures even a pure legacy tag.
#guard match (memoryDispatchPrefix { vars := [] } (.name "h")
    "function()returns(bytesmemory)" []).runFrom sc ([],1) with
  | .ok (d, _) => match d.pre, d.tag, d.actuals with
    | [.decl (.named _) "se1" (some (.name "h"))], .name "se1", [] => true
    | _, _, _ => false
  | _ => false
end Solidity.Examples.ElabTotal.CallDispatchCaptures
