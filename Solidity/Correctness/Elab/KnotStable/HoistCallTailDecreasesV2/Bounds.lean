import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Bounds

/-! # Version 2 of the inequalities of the call tail

`CallTailBoundsV2 C R p` bounds a potential `p`, in any type with a well-founded relation, at the
requests of the generic call tail, on raw syntax and scopes alone. Each clause carries its route's
side conditions: none is about a call recognised before the tail, such as a byte literal (`Enters`),
and `declaredResult` is for at most as many arguments as the source has. Captures and prepared
arguments are over-approximated, so a clause may ask more than production requests: `dispatchTree`
allows an argument as tag, which production never picks.
Version 1 implies version 2 on natural numbers (`CallTailBounds.version2`). -/
namespace Solidity.ElabAgree.HoistCallTailDecreases
open Semantics ElabV2 ElabV3.StructLiterals ElabKnotLaws.CallArm

/-- `f(args…)` reaches the tail at `sc`: the side conditions of `OpenRoutes.tail`. -/
structure Enters (sc : ElabScope) (f : String) (args : List RawExpr) : Prop where
  generic : Conversion.dedicated f args = false
  literal : (RawExpr.call f args).bytesLit? = none
  later : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false

/-- `f(args…)` is a struct literal with one argument per member. -/
structure Literal (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr) : Prop where
  enters : Enters sc f args
  unselected : Conversion.select C sc f args = none
  undeclared : sc.funs.all (·.1 != f) = true
  members : (C.structFields f).isEmpty = false
  arity : (C.structFields f).length = args.length

/-- `f(args…)` is a function call: no conversion and no struct literal. -/
structure Dispatched (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr) : Prop where
  enters : Enters sc f args
  unselected : Conversion.select C sc f args = none
  plain : (sc.funs.all (·.1 != f) && !(C.structFields f).isEmpty) = false

/-- `f(args…)` calls the function value `h` on `rest`. A declared name in `h` is
redirected instead. -/
structure ValueCall (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr)
    (h : RawExpr) (rest : List RawExpr) : Prop where
  dispatched : Dispatched C sc f args
  callee : Callee sc f args h rest
  value : ∀ g, h = .name g → sc.funs.any (·.1 == g) = false

/-- The request `i` is lower than the call `f(args…)` at the same scope. -/
abbrev Lowers {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α) (sc : ElabScope)
    (f : String) (args : List RawExpr) (i : Call) : Prop :=
  WellFoundedRelation.rel (p i sc) (p (.hoist (.call f args)) sc)

/-- **The inequalities of the call tail, version 2**: one field per kind of request, against
the requesting call at the same scope, under the side conditions of the route. -/
structure CallTailBoundsV2 (C : Contract) (R : RawExpr → RawExpr → Prop)
    {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α) : Prop where
  /-- The one argument of a conversion. -/
  conversion : ∀ sc f a i, Enters sc f [a] → (Conversion.select C sc f [a]).isSome = true →
    Requests C R a i → Lowers p sc f [a] i
  /-- An argument prepared for a call by name. -/
  argument : ∀ sc f args a i, Dispatched C sc f args → f ≠ callValueName → a ∈ args →
    Requests C R a i → Lowers p sc f args i
  /-- The copy of a reference argument that the source-order schedule runs last. -/
  lateCopy : ∀ sc f args T y x, Dispatched C sc f args → f ≠ callValueName →
    C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    Lowers p sc f args (.stmt (.declMemory T y (some (.name x))))
  /-- The result of a declared function, at the prepared arguments. -/
  declaredResult : ∀ sc f args args' res w resNew, Dispatched C sc f args → f ≠ callValueName →
    sc.funs.any (·.1 == f) = true → Prepared R args args' → args'.length ≤ args.length →
    (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
    Lowers p sc f args (.callRet f args' res w false false resNew false)
  /-- The scalar result of a function value, at the source arguments. -/
  valueResult : ∀ sc f args h rest x w, ValueCall C sc f args h rest →
    Lowers p sc f args (.callRet f args (some x) w false false true false)
  /-- A member capture under the source-order schedule. -/
  structCapture : ∀ sc f args m n y, Literal C sc f args → C.evalOrder.binaryLeftToRight = true →
    C.structName? f = some n → m ∈ (C.structFields f).zip args →
    Lowers p sc f args (.stmt (capture n m y))
  /-- The allocation and the member writes, from the captures or from the arguments. -/
  structWrite : ∀ sc f args values x s, Literal C sc f args →
    (C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name) →
    s ∈ writes C f values x → Lowers p sc f args (.stmt s)
  /-- The base of a `.push()` receiver. -/
  base : ∀ sc b i, Dispatched C sc callValueName [.field b "push"] → Requests C R b i →
    Lowers p sc callValueName [.field b "push"] i
  /-- The storage alias a `.push()` receiver leaves, at its hoisted base. -/
  push : ∀ sc b b' T x, Dispatched C sc callValueName [.field b "push"] → R b b' →
    Lowers p sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b'))
  /-- A declared name called through the reserved one. -/
  redirect : ∀ sc g rest, Dispatched C sc callValueName (.name g :: rest) →
    sc.funs.any (·.1 == g) = true → Lowers p sc callValueName (.name g :: rest) (.hoist (.call g rest))
  /-- A capture or the destination of a memory dispatch. -/
  dispatchCapture : ∀ sc f args h rest, ValueCall C sc f args h rest → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none] → Lowers p sc f args (.stmt s)
  /-- The test chain of a memory dispatch, on the callee, an argument or a capture. -/
  dispatchTree : ∀ sc f args h rest, ValueCall C sc f args h rest →
    ∀ tag dst (ys : List String) cands, (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
    ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    Lowers p sc f args (.stmt (memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands))

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- **Version 2 asks for no more than version 1**, on natural numbers. -/
theorem CallTailBounds.version2 (b : CallTailBounds C R p) : CallTailBoundsV2 C R p where
  conversion sc f a i _ _ r := b.argument sc f [a] a i List.mem_cons_self r
  argument sc f args a i _ _ ha r := b.argument sc f args a i ha r
  lateCopy sc f args T y x _ _ _ _ := b.lateCopy sc f args T y x
  declaredResult sc f args args' res w resNew _ _ _ h _ _ := b.callRet sc f args args' res w resNew h
  valueResult sc f args _ _ x w _ := b.callRet sc f args args (some x) w true fun _ h => .inl h
  structCapture sc f args m n y _ _ _ hm := b.structCapture sc f args m.2 n m.1 y (List.of_mem_zip hm).2
  structWrite sc f args values x s _ hv hs := b.structWrite sc f args values x s (hv.imp And.right And.right) hs
  base sc b' i _ r := b.argument sc _ _ _ i List.mem_cons_self
    (.operand (e := .field b' "push") List.mem_cons_self r)
  push sc b' b'' T x _ h := b.push sc b' b'' T x h
  redirect sc g rest _ h := b.redirect sc g rest h
  dispatchCapture sc f args h rest v := b.dispatchCapture sc f args h rest v.callee
  dispatchTree sc f args h rest v tag dst ys cands ht hn hc hd :=
    b.dispatchTree sc f args h rest v.callee tag dst _ ys cands ht hn hc hd (by split <;> simp [panicRevert])

end Solidity.ElabAgree.HoistCallTailDecreases
