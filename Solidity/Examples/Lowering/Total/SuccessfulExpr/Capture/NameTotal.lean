import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameTotal
import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRetained
import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRecapture
/-! The selection-free name theorem on an actual deep scalar run, and an actual successful
run that falls in its residual class: a distinct spelling with the same parsed name. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameTotal
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("unused", 7), ("unused", 9)]
private def ec : ECtx := [("pad", .val .bool 256 []), ("a", .val .uint 8 rows)]
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def source : List (String × STy) := [("pad", .bool), ("a", u8)]
private theorem context : RetainedContext ec source :=
  .cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) (.cons _ (.scalar C S
    (.existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
      (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl)))
    (by decide)) .nil)
/-- `bool pad; uint8 a; uint8 se1 = a;`: with no selection premise, the actual run yields the
Source child `a : uint8`, the retained output context and the read of `se1`. -/
theorem deep_scalar :
    (∃ d, Typed.infer (S.at source) (.ident "a") = some ⟨u8, d⟩) ∧
    RetainedContext (("se1", .val .uint 8 rows) :: ec) (("se1", u8) :: source) ∧
    ∃ d, Typed.infer (S.at (("se1", u8) :: source)) (.ident "se1") = some ⟨u8, d⟩ := by
  obtain ⟨_, _, branch⟩ := capture_name_total C S ec source context "a"
    (ScalarRetained.actual_capture .uint 8)
  rcases branch with ⟨bad, _⟩ | ⟨p, bits, rws, σ, raw, src, child, result⟩ | none | alias | other
  · cases bad
  · cases Option.some.inj raw
    cases Option.some.inj src
    rcases result with ⟨bad, _⟩ | ⟨_, _, _, retained, read⟩
    · cases bad
    · exact ⟨child, retained, read⟩
  · exact absurd rfl (none ("a", .val .uint 8 rows) (by simp [ec]))
  · obtain ⟨z, differs, same, member⟩ := alias
    simp only [ec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      at member
    rcases member with rfl | rfl
    · exact absurd same (by decide)
    · exact (differs rfl).elim
  · obtain ⟨τ, found, kind⟩ := other
    cases Option.some.inj found
    rcases kind with h | h | h <;> cases h
private def mismatch : ECtx := [("pad", .val .bool 256 []),
  ("se01", .val .uint 16 []), ("se1", .val .bool 256 [])]
/-- Residual class, inhabited by a successful run: guarded `se1` captures the `uint16` slot
spelled `se01`, while the raw lookup and Source read the `bool` spelled `se1`. The total
theorem claims only the producer outcome here. -/
theorem residual_alias :
    (captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] } (mismatch, 2) {}
      ).toOption.map (fun z => z.1.2.1.head?) = some (some ("se2", .val .uint 256 [])) ∧
    (∃ z, z ≠ "se1" ∧ Var.ofName z = Var.ofName "se1" ∧ z ∈ mismatch.map Prod.fst) ∧
    Semantics.lookupBy "se1" mismatch = some (.val .bool 256 []) :=
  ⟨congrArg (fun r => r.toOption.map (fun z => z.1.2.1.head?)) ScalarRecapture.mismatch_capture,
    ⟨"se01", by decide, rfl, by simp [mismatch]⟩, rfl⟩
/-- The residual class of a name with no local is nonempty for every name. -/
theorem residual_no_local (x : String) :
    ∀ entry ∈ ([] : ECtx), Var.ofName entry.1 ≠ Var.ofName x := by simp
open Lean Elab Command in
run_elab do
  for target in [``name_selection_cases, ``capture_name_total] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"
/-! Names with no local binding (`capture_unbound_name`): a primitive state variable is read
into a fresh slot, a state reference is kept, a function is read as its tag into a fresh `uint`
slot, and an unknown name is refused. -/
private def CS : Contract :=
  { vars := [("s", .prim .uint), ("m", .ref (.mapping .uint (.prim .uint)))]
    funs := [("f", { params := [], body := [] })] }
private def stateRun (x : String) : Except String (RawExpr × List String × Nat) :=
  ((captureExpr CS (.name x)).runFrom { funs := [] } ([], 1)).map fun (out, locals, n) =>
    (out.2, locals.map Prod.fst, n)
-- `uint s;` read as `uint se1 = s;`.
#guard match stateRun "s" with | .ok (.name "se1", ["se1"], 2) => true | _ => false
-- `mapping(uint => uint) m;` is kept: no slot, counter unchanged.
#guard match stateRun "m" with | .ok (.name "m", [], 1) => true | _ => false
-- The function `f`: not a state variable, so `capture_unbound_name` leaves only the tag branch
-- (a fresh `uint` slot holding the tag of `f`).
#guard match stateRun "f" with | .ok (.name "se1", ["se1"], 2) => true | _ => false
-- No local, no state variable and no function: refused.
#guard match stateRun "z" with | .error _ => true | _ => false
-- An assignment is never captured (`capture_assign_refused`): `s = 1` and `s += 1` are refused.
#guard match ((captureExpr CS (.assign (.name "s") (.num 1))).runFrom { funs := [] } ([], 1)) with
  | .error _ => true | _ => false
#guard match ((captureExpr CS (.opAssign .add (.name "s") (.num 1))).runFrom { funs := [] }
    ([], 1)) with
  | .error _ => true | _ => false
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameTotal
