import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2

/-! # The call tail at a lexicographic pair

For any first component `g` and second component `p`, each in a type with a well-founded relation:

* `TailRequest C R sc f args i`: `i` is one of the requests that `CallTailBoundsV2 C R` bounds at
  the call `f(args…)`, under the side conditions of its clause (`boundsV2_iff_requests`).
* `LexTailBounds C R g p`: at each of these requests `g` drops, or `g` is equal and `p` drops.
* `LexTailBounds.boundsV2`: it gives `CallTailBoundsV2 C R` at the pair. The converse holds too
  (`lexTailBounds_iff`), so no weaker inequality on `g` and `p` is enough.
* `boundsV2_of_steady`: bounds on `p` alone are enough when `g` rises at no request;
  `boundsV2_of_le` is the case of `g` in `Nat`.
* `boundsV2_mono`: the bounds pass to a finer output relation.
* `lexCallTailBelow`: the statement of `RankCompose.OpenRoutes.tail` at the pair, for a knot whose
  hoisted outputs respect `R` (the hypothesis `outputs`, not proved here).

No first component is chosen, and `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.TailLexLift
open Semantics ElabV2 ElabV3.StructLiterals CallArm ElabAgree ElabAgree.HoistCallTailDecreases
  ElabAgree.HoistConditional

variable {C : Contract} {R R' : RawExpr → RawExpr → Prop} {sc : ElabScope} {f : String}
  {args : List RawExpr} {i : Call} {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
  {g : Call → ElabScope → α} {p : Call → ElabScope → β}

/-- The requests of the call tail at `f(args…)`: one constructor per field of
`CallTailBoundsV2`, under the same side conditions. -/
inductive TailRequest (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) :
    String → List RawExpr → Call → Prop
  | conversion {f a i} : Enters sc f [a] → (Conversion.select C sc f [a]).isSome = true →
      Requests C R a i → TailRequest C R sc f [a] i
  | argument {f args a i} : Dispatched C sc f args → f ≠ callValueName → a ∈ args →
      Requests C R a i → TailRequest C R sc f args i
  | lateCopy {f args} (T y x) : Dispatched C sc f args → f ≠ callValueName →
      C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      TailRequest C R sc f args (.stmt (.declMemory T y (some (.name x))))
  | declaredResult {f args args' res w resNew} : Dispatched C sc f args → f ≠ callValueName →
      sc.funs.any (·.1 == f) = true → Prepared R args args' → args'.length ≤ args.length →
      (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
      TailRequest C R sc f args (.callRet f args' res w false false resNew false)
  | valueResult {f args h rest} (x w) : ValueCall C sc f args h rest →
      TailRequest C R sc f args (.callRet f args (some x) w false false true false)
  | structCapture {f args m n} (y) : Literal C sc f args → C.evalOrder.binaryLeftToRight = true →
      C.structName? f = some n → m ∈ (C.structFields f).zip args →
      TailRequest C R sc f args (.stmt (capture n m y))
  | structWrite {f args values x s} : Literal C sc f args →
      (C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
        C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name) →
      s ∈ writes C f values x → TailRequest C R sc f args (.stmt s)
  | base {b i} : Dispatched C sc callValueName [.field b "push"] → Requests C R b i →
      TailRequest C R sc callValueName [.field b "push"] i
  | push {b b'} (T x) : Dispatched C sc callValueName [.field b "push"] → R b b' →
      TailRequest C R sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b'))
  | redirect {g rest} : Dispatched C sc callValueName (.name g :: rest) →
      sc.funs.any (·.1 == g) = true →
      TailRequest C R sc callValueName (.name g :: rest) (.hoist (.call g rest))
  | dispatchCapture {f args h rest T y e s} : ValueCall C sc f args h rest →
      (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
      s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
        .declMemory T y none] → TailRequest C R sc f args (.stmt s)
  | dispatchTree {f args h rest tag} (dst) {ys : List String} {cands} :
      ValueCall C sc f args h rest → (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
      ys.length = rest.length → cands.length ≤ C.funs.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      TailRequest C R sc f args (.stmt (memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands))

/-- **`CallTailBoundsV2` is one inequality per request.** -/
theorem boundsV2_iff_requests :
    CallTailBoundsV2 C R p ↔ ∀ sc f args i, TailRequest C R sc f args i → Lowers p sc f args i where
  mp b sc f args i r := by
    cases r with
    | conversion e s r => exact b.conversion _ _ _ _ e s r
    | argument d n m r => exact b.argument _ _ _ _ _ d n m r
    | lateCopy T y x d n o k => exact b.lateCopy _ _ _ T y x d n o k
    | declaredResult d n k a l s => exact b.declaredResult _ _ _ _ _ _ _ d n k a l s
    | valueResult x w v => exact b.valueResult _ _ _ _ _ x w v
    | structCapture y l o n m => exact b.structCapture _ _ _ _ _ y l o n m
    | structWrite l v m => exact b.structWrite _ _ _ _ _ _ l v m
    | base d r => exact b.base _ _ _ d r
    | push T x d r => exact b.push _ _ _ T x d r
    | redirect d k => exact b.redirect _ _ _ d k
    | dispatchCapture v e m => exact b.dispatchCapture _ _ _ _ _ v _ _ _ _ e m
    | dispatchTree dst v t n c k => exact b.dispatchTree _ _ _ _ _ v _ dst _ _ t n c k
  mpr b :=
    { conversion := fun _ _ _ _ e s r => b _ _ _ _ (.conversion e s r)
      argument := fun _ _ _ _ _ d n m r => b _ _ _ _ (.argument d n m r)
      lateCopy := fun _ _ _ T y x d n o k => b _ _ _ _ (.lateCopy T y x d n o k)
      declaredResult := fun _ _ _ _ _ _ _ d n k a l s => b _ _ _ _ (.declaredResult d n k a l s)
      valueResult := fun _ _ _ _ _ x w v => b _ _ _ _ (.valueResult x w v)
      structCapture := fun _ _ _ _ _ y l o n m => b _ _ _ _ (.structCapture y l o n m)
      structWrite := fun _ _ _ _ _ _ l v m => b _ _ _ _ (.structWrite l v m)
      base := fun _ _ _ d r => b _ _ _ _ (.base d r)
      push := fun _ _ _ T x d r => b _ _ _ _ (.push T x d r)
      redirect := fun _ _ _ d k => b _ _ _ _ (.redirect d k)
      dispatchCapture := fun _ _ _ _ _ v _ _ _ _ e m => b _ _ _ _ (.dispatchCapture v e m)
      dispatchTree := fun _ _ _ _ _ v _ dst _ _ t n c k =>
        b _ _ _ _ (.dispatchTree dst v t n c k) }

/-- The pair of two potentials; its order is lexicographic, `g` first. -/
abbrev pair (g : Call → ElabScope → α) (p : Call → ElabScope → β) : Call → ElabScope → α × β :=
  fun i sc => (g i sc, p i sc)

/-- The request `i` is paid at the call `f(args…)`: `g` drops, or `g` is equal and `p` drops. -/
abbrev Pays (g : Call → ElabScope → α) (p : Call → ElabScope → β) (sc : ElabScope) (f : String)
    (args : List RawExpr) (i : Call) : Prop :=
  Lowers g sc f args i ∨ g i sc = g (.hoist (.call f args)) sc ∧ Lowers p sc f args i

/-- Paying a request is lowering the pair. -/
theorem pays_iff : Pays g p sc f args i ↔ Lowers (pair g p) sc f args i :=
  (Prod.lex_def (p := pair g p i sc) (q := pair g p (.hoist (.call f args)) sc)).symm

/-- **The inequalities of the call tail on two components**, field by field those of
`CallTailBoundsV2`, under the same side conditions. Which component pays is chosen per request.

At `p = potential C` and `R = Within C` (`RankPotential`) no landed theorem shows a field at which
`g` must drop. `RankPotential.potential_tailBounds` bounds `p` alone:

* under no further condition at `conversion`, `argument`, `lateCopy`, `structCapture`,
  `structWrite`, `base`, `push`, `redirect` and `dispatchCapture`;
* at `declaredResult`, whose callee is in scope and no `#callValue`;
* at `valueResult` and `dispatchTree` only for a call that is not `RankPotential.Early`. `Enters`
  excludes the byte literals, and `Conversion.select` converts an undeclared `address(…)`, so no
  `ValueCall` is one. That step is not a theorem here: it is for `et3r-rank-closed-tail-clauses`.

So `g` need not drop at any field, as far as this decides it, but it may rise at no request that
`p` pays. The landed conflicts of `conversion` and `argument` with `StmtDecreases.StmtBounds` at
`Within` (`HoistCallTailDecreases.Examples.conversion_own_conflict`, `argument_own_conflict`) are
about one potential in `Nat` that meets both; they do not make a field here fail. -/
structure LexTailBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (g : Call → ElabScope → α) (p : Call → ElabScope → β) : Prop where
  conversion : ∀ sc f a i, Enters sc f [a] → (Conversion.select C sc f [a]).isSome = true →
    Requests C R a i → Pays g p sc f [a] i
  argument : ∀ sc f args a i, Dispatched C sc f args → f ≠ callValueName → a ∈ args →
    Requests C R a i → Pays g p sc f args i
  lateCopy : ∀ sc f args T y x, Dispatched C sc f args → f ≠ callValueName →
    C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    Pays g p sc f args (.stmt (.declMemory T y (some (.name x))))
  declaredResult : ∀ sc f args args' res w resNew, Dispatched C sc f args → f ≠ callValueName →
    sc.funs.any (·.1 == f) = true → Prepared R args args' → args'.length ≤ args.length →
    (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
    Pays g p sc f args (.callRet f args' res w false false resNew false)
  valueResult : ∀ sc f args h rest x w, ValueCall C sc f args h rest →
    Pays g p sc f args (.callRet f args (some x) w false false true false)
  structCapture : ∀ sc f args m n y, Literal C sc f args → C.evalOrder.binaryLeftToRight = true →
    C.structName? f = some n → m ∈ (C.structFields f).zip args →
    Pays g p sc f args (.stmt (capture n m y))
  structWrite : ∀ sc f args values x s, Literal C sc f args →
    (C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name) →
    s ∈ writes C f values x → Pays g p sc f args (.stmt s)
  base : ∀ sc b i, Dispatched C sc callValueName [.field b "push"] → Requests C R b i →
    Pays g p sc callValueName [.field b "push"] i
  push : ∀ sc b b' T x, Dispatched C sc callValueName [.field b "push"] → R b b' →
    Pays g p sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b'))
  redirect : ∀ sc h rest, Dispatched C sc callValueName (.name h :: rest) →
    sc.funs.any (·.1 == h) = true →
    Pays g p sc callValueName (.name h :: rest) (.hoist (.call h rest))
  dispatchCapture : ∀ sc f args h rest, ValueCall C sc f args h rest → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none] → Pays g p sc f args (.stmt s)
  dispatchTree : ∀ sc f args h rest, ValueCall C sc f args h rest →
    ∀ tag dst (ys : List String) cands, (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
    ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    Pays g p sc f args (.stmt (memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands))

/-- **The two components give the bounds of the call tail at their pair.** -/
theorem LexTailBounds.boundsV2 (b : LexTailBounds C R g p) : CallTailBoundsV2 C R (pair g p) where
  conversion _ _ _ _ e s r := pays_iff.mp (b.conversion _ _ _ _ e s r)
  argument _ _ _ _ _ d n m r := pays_iff.mp (b.argument _ _ _ _ _ d n m r)
  lateCopy _ _ _ T y x d n o k := pays_iff.mp (b.lateCopy _ _ _ T y x d n o k)
  declaredResult _ _ _ _ _ _ _ d n k a l s := pays_iff.mp (b.declaredResult _ _ _ _ _ _ _ d n k a l s)
  valueResult _ _ _ _ _ x w v := pays_iff.mp (b.valueResult _ _ _ _ _ x w v)
  structCapture _ _ _ _ _ y l o n m := pays_iff.mp (b.structCapture _ _ _ _ _ y l o n m)
  structWrite _ _ _ _ _ _ l v m := pays_iff.mp (b.structWrite _ _ _ _ _ _ l v m)
  base _ _ _ d r := pays_iff.mp (b.base _ _ _ d r)
  push _ _ _ T x d r := pays_iff.mp (b.push _ _ _ T x d r)
  redirect _ _ _ d k := pays_iff.mp (b.redirect _ _ _ d k)
  dispatchCapture _ _ _ _ _ v _ _ _ _ e m := pays_iff.mp (b.dispatchCapture _ _ _ _ _ v _ _ _ _ e m)
  dispatchTree _ _ _ _ _ v _ dst _ _ t n c k :=
    pays_iff.mp (b.dispatchTree _ _ _ _ _ v _ dst _ _ t n c k)

/-- **The inequalities are the weakest**: the bounds at the pair ask for each of them. -/
theorem lexTailBounds_iff : LexTailBounds C R g p ↔ CallTailBoundsV2 C R (pair g p) where
  mp := LexTailBounds.boundsV2
  mpr b :=
    { conversion := fun _ _ _ _ e s r => pays_iff.mpr (b.conversion _ _ _ _ e s r)
      argument := fun _ _ _ _ _ d n m r => pays_iff.mpr (b.argument _ _ _ _ _ d n m r)
      lateCopy := fun _ _ _ T y x d n o k => pays_iff.mpr (b.lateCopy _ _ _ T y x d n o k)
      declaredResult := fun _ _ _ _ _ _ _ d n k a l s =>
        pays_iff.mpr (b.declaredResult _ _ _ _ _ _ _ d n k a l s)
      valueResult := fun _ _ _ _ _ x w v => pays_iff.mpr (b.valueResult _ _ _ _ _ x w v)
      structCapture := fun _ _ _ _ _ y l o n m =>
        pays_iff.mpr (b.structCapture _ _ _ _ _ y l o n m)
      structWrite := fun _ _ _ _ _ _ l v m => pays_iff.mpr (b.structWrite _ _ _ _ _ _ l v m)
      base := fun _ _ _ d r => pays_iff.mpr (b.base _ _ _ d r)
      push := fun _ _ _ T x d r => pays_iff.mpr (b.push _ _ _ T x d r)
      redirect := fun _ _ _ d k => pays_iff.mpr (b.redirect _ _ _ d k)
      dispatchCapture := fun _ _ _ _ _ v _ _ _ _ e m =>
        pays_iff.mpr (b.dispatchCapture _ _ _ _ _ v _ _ _ _ e m)
      dispatchTree := fun _ _ _ _ _ v _ dst _ _ t n c k =>
        pays_iff.mpr (b.dispatchTree _ _ _ _ _ v _ dst _ _ t n c k) }

/-- **Bounds on `p` alone are enough when `g` rises at no request** of the call tail: there `g` is
strictly lower or equal. -/
theorem boundsV2_of_steady (b : CallTailBoundsV2 C R p)
    (steady : ∀ sc f args i, TailRequest C R sc f args i →
      Lowers g sc f args i ∨ g i sc = g (.hoist (.call f args)) sc) :
    CallTailBoundsV2 C R (pair g p) :=
  boundsV2_iff_requests.mpr fun sc f args i r =>
    pays_iff.mp ((steady sc f args i r).imp_right (⟨·, boundsV2_iff_requests.mp b sc f args i r⟩))

/-- `boundsV2_of_steady` for a first component in `Nat`. -/
theorem boundsV2_of_le {g : Call → ElabScope → Nat} (b : CallTailBoundsV2 C R p)
    (le : ∀ sc f args i, TailRequest C R sc f args i → g i sc ≤ g (.hoist (.call f args)) sc) :
    CallTailBoundsV2 C R (pair g p) :=
  boundsV2_of_steady b fun sc f args i r => Nat.lt_or_eq_of_le (le sc f args i r)

/-! ## A finer output relation -/

theorem output_mono (sub : ∀ e e', R' e e' → R e e') {a b : RawExpr} (h : Output R' a b) :
    Output R a b := h.imp_right (sub _ _)

theorem prepared_mono (sub : ∀ e e', R' e e' → R e e') {args' : List RawExpr}
    (h : Prepared R' args args') : Prepared R args args' :=
  fun b hb => (h b hb).imp_right fun ⟨a, ha, o⟩ => ⟨a, ha, output_mono sub o⟩

theorem generated_mono (sub : ∀ e e', R' e e' → R e e') {e : RawExpr} {s : RawStmt}
    (h : Generated R' e s) : Generated R e s := by
  cases h with
  | power T r i ha hb hs => exact .power T r i (output_mono sub ha) (output_mono sub hb) hs
  | shortCircuit x short ha hs => exact .shortCircuit x short (sub _ _ ha) hs
  | ternary T x hc hs => exact .ternary T x (sub _ _ hc) hs
  | assign hr => exact .assign (output_mono sub hr)
  | opAssign op l r => exact .opAssign op l r

theorem requests_mono (sub : ∀ e e', R' e e' → R e e') {e : RawExpr} (h : Requests C R' e i) :
    Requests C R e i := by
  induction h with
  | call f args => exact .call f args
  | named f ns args => exact .named f ns args
  | operand ha _ ih => exact .operand ha ih
  | generated hs => exact .generated (generated_mono sub hs)

/-- **The bounds pass to a finer output relation.** -/
theorem boundsV2_mono (sub : ∀ e e', R' e e' → R e e') (b : CallTailBoundsV2 C R p) :
    CallTailBoundsV2 C R' p :=
  { b with
    conversion := fun _ _ _ _ e s r => b.conversion _ _ _ _ e s (requests_mono sub r)
    argument := fun _ _ _ _ _ d n m r => b.argument _ _ _ _ _ d n m (requests_mono sub r)
    declaredResult := fun _ _ _ _ _ _ _ d n k a l s =>
      b.declaredResult _ _ _ _ _ _ _ d n k (prepared_mono sub a) l s
    base := fun _ _ _ d r => b.base _ _ _ d (requests_mono sub r)
    push := fun _ _ _ T x d r => b.push _ _ _ T x d (sub _ _ r) }

/-! ## The route -/

/-- **The call tail decreases at the pair**, for every knot whose hoisted outputs respect `R`:
the statement of `RankCompose.OpenRoutes.tail` at `pair g p`. -/
theorem lexCallTailBelow [FreshNames] (b : LexTailBounds C R g p) (k : DecodeKnot C)
    (outputs : ∀ e, ElabControlProof.Obs ((callBodyRec C k).hoist e) fun out => R e out.2) :
    ∀ f args sc st memo, Conversion.dedicated f args = false →
      (RawExpr.call f args).bytesLit? = none →
      (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false →
      CallTailBelow (ElabV3.weightedRank C (pair g p))
        (ElabV3.weightedRank C (pair g p) (.hoist (.call f args)) sc) k f args sc st memo :=
  callTailBelow_of_outputsV2 b.boundsV2 k outputs

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLexLift.LexTailBounds.boundsV2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LexTailBounds.boundsV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailLexLift.lexCallTailBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lexCallTailBelow
end Solidity.ElabKnotLaws.RankClosed.TailLexLift
