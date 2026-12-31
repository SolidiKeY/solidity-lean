import Solidity.Correctness.Elab.KnotStable.RankClosed.TailCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailDispatchPayment

/-!
# Struct, push and dispatch tail descent

The six comparisons `structCapture`, `structWrite`, `push`, `redirect`, `dispatchCapture`
and `dispatchTree` are at the nested pair `pair (pair leading payment) q`, at the scope
and under the guards of their corresponding `TailLexLift.TailRequest` constructors.

Each comparison takes its own transfers from the landed count and loop payment to the
chosen scoped components. The payment transfer is needed on a leading tie. For
`redirect` and `dispatchTree`, the respective payment equivalence distinguishes
landed non-rise from the case that needs a separate scoped payment comparison.
A tie in both components needs strict descent of `q`.

The component choices and the discharge of these inputs for `TailAlignedRoute`
belong to `et3r-rank-open-discharge`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open TailLexLift (pair pays_iff)
open StatementLexLift (Stays)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call} {g : RawExpr → Nat}
  {leading payment : Call → ElabScope → Nat} {α : Type} [WellFoundedRelation α]
  {q : Call → ElabScope → α}

/-- Equality with the parent call at this site. -/
abbrev Tie (p : Call → ElabScope → Nat) (sc : ElabScope) (f : String)
    (args : List RawExpr) (i : Call) : Prop :=
  p i sc = p (.hoist (.call f args)) sc

/-- Transfer the count bound at this site to the scoped leading component. -/
abbrev LeadingTransfer (g : RawExpr → Nat) (leading : Call → ElabScope → Nat)
    (sc : ElabScope) (f : String) (args : List RawExpr) (i : Call) : Prop :=
  TailCodings.Paid g f args i → Stays leading i sc (leading (.hoist (.call f args)) sc)

/-- Transfer the landed payment bound at this site on a leading tie. -/
abbrev PaymentTransfer (leading payment : Call → ElabScope → Nat) (sc : ElabScope)
    (f : String) (args : List RawExpr) (i : Call) : Prop :=
  Tie leading sc f args i →
    Stays LoopPayment.payment i sc (LoopPayment.payment (.hoist (.call f args)) sc) →
    Stays payment i sc (payment (.hoist (.call f args)) sc)

private theorem lowers_of_ties
    (first : Stays leading i sc (leading (.hoist (.call f args)) sc))
    (second : Tie leading sc f args i → Stays payment i sc (payment (.hoist (.call f args)) sc))
    (last : Tie leading sc f args i → Tie payment sc f args i → Lowers q sc f args i) :
    Lowers (pair (pair leading payment) q) sc f args i := by
  apply pays_iff.mp
  rcases first with low | tie
  · exact .inl (pays_iff.mp (.inl low))
  rcases second tie with low | tie'
  · exact .inl (pays_iff.mp (.inr ⟨tie, low⟩))
  · exact .inr ⟨Prod.ext tie tie', last tie tie'⟩

private theorem lowers_of_transfers (first : TailCodings.Paid g f args i)
    (second : Tie leading sc f args i →
      Stays LoopPayment.payment i sc (LoopPayment.payment (.hoist (.call f args)) sc))
    (leadingTransfer : LeadingTransfer g leading sc f args i)
    (paymentTransfer : PaymentTransfer leading payment sc f args i)
    (trailingDrop : Tie leading sc f args i → Tie payment sc f args i → Lowers q sc f args i) :
    Lowers (pair (pair leading payment) q) sc f args i :=
  lowers_of_ties (leadingTransfer first) (fun tie => paymentTransfer tie (second tie)) trailingDrop

/-- The source-order capture of a struct member. -/
theorem structCapture (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    {m : (Name × Ty) × RawExpr} {n : Name} (y : String) (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = true) (name : C.structName? f = some n)
    (member : m ∈ (C.structFields f).zip args)
    (leadingTransfer : LeadingTransfer g leading sc f args (.stmt (capture n m y)))
    (paymentTransfer : PaymentTransfer leading payment sc f args (.stmt (capture n m y)))
    (trailingDrop : Tie leading sc f args (.stmt (capture n m y)) →
      Tie payment sc f args (.stmt (capture n m y)) → Lowers q sc f args (.stmt (capture n m y))) :
    Lowers (pair (pair leading payment) q) sc f args (.stmt (capture n m y)) :=
  lowers_of_transfers (TailCodings.structCapture count m n y literal order name member)
    (fun _ => TailDispatchPayment.structCapture y literal order name member)
    leadingTransfer paymentTransfer trailingDrop

/-- Allocation and member writes in both evaluation orders. -/
theorem structWrite (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    {values : List RawExpr} {x : String} {s : RawStmt} (literal : Literal C sc f args)
    (order : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (member : s ∈ writes C f values x)
    (leadingTransfer : LeadingTransfer g leading sc f args (.stmt s))
    (paymentTransfer : PaymentTransfer leading payment sc f args (.stmt s))
    (trailingDrop : Tie leading sc f args (.stmt s) →
      Tie payment sc f args (.stmt s) → Lowers q sc f args (.stmt s)) :
    Lowers (pair (pair leading payment) q) sc f args (.stmt s) :=
  lowers_of_transfers (TailCodings.structWrite count values x s literal order member)
    (fun _ => TailDispatchPayment.structWrite literal order member)
    leadingTransfer paymentTransfer trailingDrop

/-- The storage alias at the hoisted push base. -/
theorem push (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (keepCount : TailCodings.Keeps g R) (keepPayment : LoopPayment.OutputsKeep R)
    {b b' : RawExpr} (T : RawTy) (x : String)
    (dispatched : Dispatched C sc callValueName [.field b "push"]) (output : R b b')
    (leadingTransfer : LeadingTransfer g leading sc callValueName [.field b "push"]
      (.stmt (.declStoragePush T x b')))
    (paymentTransfer : PaymentTransfer leading payment sc callValueName [.field b "push"]
      (.stmt (.declStoragePush T x b')))
    (trailingDrop : Tie leading sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b')) →
      Tie payment sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b')) →
      Lowers q sc callValueName [.field b "push"] (.stmt (.declStoragePush T x b'))) :
    Lowers (pair (pair leading payment) q) sc callValueName [.field b "push"]
      (.stmt (.declStoragePush T x b')) :=
  lowers_of_transfers (TailCodings.push count keepCount b b' T x dispatched output)
    (fun _ => TailDispatchPayment.push keepPayment T x dispatched output)
    leadingTransfer paymentTransfer trailingDrop

/-- A redirect to a declared name. A strict leading drop pays even when the redirect adds charge. -/
theorem redirect (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    {d : String} {rest : List RawExpr}
    (dispatched : Dispatched C sc callValueName (.name d :: rest)) (known : TailCodings.Declared sc d)
    (leadingTransfer : LeadingTransfer g leading sc callValueName (.name d :: rest)
      (.hoist (.call d rest)))
    (paymentTransfer : PaymentTransfer leading payment sc callValueName (.name d :: rest)
      (.hoist (.call d rest)))
    (paymentOnRise : Tie leading sc callValueName (.name d :: rest) (.hoist (.call d rest)) →
      d = "#sliceCopy" → Stays payment (.hoist (.call d rest)) sc
        (payment (.hoist (.call callValueName (.name d :: rest))) sc))
    (trailingDrop : Tie leading sc callValueName (.name d :: rest) (.hoist (.call d rest)) →
      Tie payment sc callValueName (.name d :: rest) (.hoist (.call d rest)) →
      Lowers q sc callValueName (.name d :: rest) (.hoist (.call d rest))) :
    Lowers (pair (pair leading payment) q) sc callValueName (.name d :: rest) (.hoist (.call d rest)) := by
  refine lowers_of_ties (leadingTransfer (TailCodings.redirect count d rest dispatched known))
    ?_ trailingDrop
  intro tie
  by_cases other : d ≠ "#sliceCopy"
  · exact paymentTransfer tie ((TailDispatchPayment.redirect_iff d rest).mpr other)
  · exact paymentOnRise tie (Classical.not_not.mp other)

/-- The three captures and the destination declaration of a value dispatch. -/
theorem dispatchCapture (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    {h e : RawExpr} {rest : List RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (value : ValueCall C sc f args h rest) (expr : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (member : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none])
    (leadingTransfer : LeadingTransfer g leading sc f args (.stmt s))
    (paymentTransfer : PaymentTransfer leading payment sc f args (.stmt s))
    (trailingDrop : Tie leading sc f args (.stmt s) →
      Tie payment sc f args (.stmt s) → Lowers q sc f args (.stmt s)) :
    Lowers (pair (pair leading payment) q) sc f args (.stmt s) :=
  lowers_of_transfers (TailCodings.dispatchCapture count h rest value T y e s expr member)
    (fun _ => TailDispatchPayment.dispatchCapture value expr member)
    leadingTransfer paymentTransfer trailingDrop

section Tree
variable {h tag : RawExpr} {rest : List RawExpr} {ys : List String}
  {cands : List (String × Nat)}

/-- The statement of the `dispatchTree` request, including the scope's failure arm. -/
abbrev tree (sc : ElabScope) (tag : RawExpr) (dst : String) (ys : List String)
    (cands : List (String × Nat)) : Call :=
  .stmt (memoryChain tag dst (ys.map .name)
    (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)

/-- The dispatch test chain with either failure statement. On a leading tie the landed charge
fits if there is no slice-copy candidate or the parent has enough charge. -/
theorem dispatchTree (count : TailCodings.TailCount (TailCodings.Declared sc) g)
    (dst : String) (value : ValueCall C sc f args h rest)
    (expr : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t)
    (length : ys.length = rest.length) (size : cands.length ≤ C.funs.length)
    (known : ∀ c ∈ cands, TailCodings.Declared sc c.1)
    (leadingTransfer : LeadingTransfer g leading sc f args (tree sc tag dst ys cands))
    (paymentTransfer : PaymentTransfer leading payment sc f args (tree sc tag dst ys cands))
    (paymentOnRise : Tie leading sc f args (tree sc tag dst ys cands) →
      ¬ ((∀ c ∈ cands, c.1 ≠ "#sliceCopy") ∨ 3 ≤ LoopPayment.payment (.hoist (.call f args)) sc) →
      Stays payment (tree sc tag dst ys cands) sc (payment (.hoist (.call f args)) sc))
    (trailingDrop : Tie leading sc f args (tree sc tag dst ys cands) →
      Tie payment sc f args (tree sc tag dst ys cands) → Lowers q sc f args (tree sc tag dst ys cands)) :
    Lowers (pair (pair leading payment) q) sc f args (tree sc tag dst ys cands) := by
  refine lowers_of_ties
    (leadingTransfer (TailCodings.dispatchTree count h rest value tag dst ys cands expr length size known))
    ?_ trailingDrop
  intro tie
  by_cases fits : (∀ c ∈ cands, c.1 ≠ "#sliceCopy") ∨
      3 ≤ LoopPayment.payment (.hoist (.call f args)) sc
  · exact paymentTransfer tie ((TailDispatchPayment.dispatchTree_iff dst value expr).mpr fits)
  · exact paymentOnRise tie fits
end Tree

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.structCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.structWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structWrite
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.redirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.dispatchCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly.dispatchTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree

end Solidity.ElabKnotLaws.RankClosed.TailDispatchAssembly
