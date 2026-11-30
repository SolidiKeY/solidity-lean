import Solidity.Syntax.Elab.ValuesV2

namespace Solidity.Examples.Syntax.Elab.ValuesV2

/-- Noncanonical aliases reserve their parsed identity, even with leading zeroes. -/
example : Solidity.ValuesV2.nextIndex ["first00", "sp007"] 0 = 8 := by rfl

/-- The noncanonical alias is avoided for every caller counter, not just zero. -/
example (start : Nat) :
    FreshNames.parse "first00" ≠
        some ("first", Solidity.ValuesV2.nextIndex ["first00"] start) ∧
      FreshNames.name "first" (Solidity.ValuesV2.nextIndex ["first00"] start) ∉
        ["first00"] :=
  ⟨Solidity.ValuesV2.parse_ne ["first00"] start "first" "first00" (by simp),
    Solidity.ValuesV2.spelling_not_mem ["first00"] start "first" (by decide)⟩

/-- A caller already above every protected index retains its counter. -/
example : Solidity.ValuesV2.nextIndex ["first00", "sp007"] 12 = 12 := by rfl

/-- An alias in the live context is skipped without changing that context. -/
example : (Solidity.ValuesV2.freshCapture [] "first").runFrom
    { funs := [] } ([("first00", .val .bool)], 0) =
    .ok (.fresh "first" 1, ([("first00", .val .bool)], 2)) := by rfl

/-- Names marked mutable by an enclosing callee are protected too. -/
example : (Solidity.ValuesV2.freshCapture [] "sp").runFrom
    { funs := [], mutableFreshNames := ["sp009"] } ([], 0) =
    .ok (.fresh "sp" 10, ([], 11)) := by rfl

/-- A base without the interface's round-trip law is refused. -/
example : (Solidity.ValuesV2.freshCapture [] "other").runFrom
    { funs := [] } ([], 0) = .error "unsupported fresh-name base other" := by rfl

/-- v1 remains unchanged: this is precisely the alias that v2 skips. -/
example : (Solidity.freshCapture "first").runFrom
    { funs := [] } ([("first00", .val .bool)], 0) =
    .ok (.fresh "first" 0, ([("first00", .val .bool)], 1)) := rfl

/-- Repeated allocations retain the advanced high-water mark. -/
example : ((do
    let a ← Solidity.ValuesV2.freshCapture ["first00"] "first"
    let b ← Solidity.ValuesV2.freshCapture ["first00"] "first"
    pure (a, b)) : ElabM (Var × Var)).runFrom { funs := [] } ([], 0) =
    .ok ((.fresh "first" 1, .fresh "first" 2), ([], 3)) := by rfl

private def contract : Contract :=
  { vars := [("sp00", .prim .uint), ("src", .ref (.array (.prim .uint)))],
    widths := [("src[]", 8)] }

/- A state-root alias is skipped and the reference's narrow shape is retained. -/
#guard match (Solidity.ValuesV2.captureRef contract [] "sp"
    (.alias (.array (.prim .uint))) (.name "src")).runFrom { funs := [] } ([], 0) with
  | .error _ => false
  | .ok (x, locals, next) =>
    x.idx == 1 && locals.map (fun (n, t) => (n, t.shape)) == [("sp1", [("[]", 8)])] && next == 2

/-- The exact API equation retains an arbitrary memo, including stored bodies. -/
example (memo : CallMemo) :
    (((Solidity.ValuesV2.freshCapture ["first00"] "first").run
      { funs := [] }).run ([], 0)).run memo =
      .ok ((.fresh "first" 1, ([], 2)), memo) :=
  Solidity.ValuesV2.freshCapture_run ["first00"] "first" (by decide) _ [] 0 memo

end Solidity.Examples.Syntax.Elab.ValuesV2
