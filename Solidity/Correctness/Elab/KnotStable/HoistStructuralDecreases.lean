import Solidity.Correctness.Elab.KnotStable.HoistCallAssembly
import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Traversal
import Solidity.Syntax.Elab.MeasureV3

/-!
# The non-call branch of `HoistEntryBelow`

At every expression that is not an ordinary call, each invocation reached by the
production traversal is strictly below the entry at `ElabV3.weightedRank C p`,
for every natural potential `p` meeting `StructuralBounds`, a structure about
`p`, raw syntax and one scope. This neither defines a concrete `rankV3` nor
proves the elaborator-kernel goal, and it leaves the `.call` branch open: the
inequality for a nested call bounds its entry site, not what that entry reaches.

`R` relates a call to the expressions it may return. The total relation covers
an arbitrary knot (`structural_below_any`), but then a short-circuit left operand
or a condition may be any expression, and `total_outputs_conflict` shows that no
such potential also ranks every declaration above its initialiser. That ordering
is a natural one for the statement arm, not a proved obligation of it, so this
suggests, without proving, that a rank for the whole knot needs a smaller `R`
and `CallOutputs` for its knot.
-/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabCaptureProof HoistBranchConditional ElabV3
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
  {p : ElabV2.Call → ElabScope → Nat} {sc : ElabScope}

/-- Every reached site of a non-call expression is strictly below it, when the
knot returns for ordinary calls only what `R` allows. -/
theorem structural_below (B : StructuralBounds C R p sc) {k : DecodeKnot C}
    (outputs : CallOutputs R k sc) (e : RawExpr) (noncall : ∀ f args, e ≠ .call f args)
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site) :
    WellFoundedRelation.rel (weightedRank C p site.entry site.scope)
      (weightedRank C p (.hoist e) sc) := by
  obtain ⟨scope, plain, below⟩ := (hoist_sat B outputs e).reached reached
  obtain ⟨entry, scope', state, store⟩ := site
  dsimp only at scope plain below ⊢
  subst scope
  have own : bound p scope' e = p (.hoist e) scope' := by
    cases e <;> first | rfl | exact (noncall _ _ rfl).elim
  rw [own] at below
  cases entry with
  | callRet => exact plain.elim
  | hoist | stmt => exact Prod.Lex.right _ below

/-- The same for an arbitrary knot, reader, state and memo. -/
theorem structural_below_any (B : StructuralBounds C (fun _ _ => True) p sc) (k : DecodeKnot C)
    (e : RawExpr) (noncall : ∀ f args, e ≠ .call f args)
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site) :
    WellFoundedRelation.rel (weightedRank C p site.entry site.scope)
      (weightedRank C p (.hoist e) sc) :=
  structural_below B (fun _ _ _ _ _ _ _ _ => trivial) e noncall st memo site reached

/-- The second branch of `HoistEntryBelow`, at the entry's own rank. -/
theorem hoistEntryBelow_structural (B : StructuralBounds C R p sc) {k : DecodeKnot C}
    (outputs : CallOutputs R k sc) (e : RawExpr) (noncall : ∀ f args, e ≠ .call f args)
    (st : ECtx × Nat) (memo : CallMemo) :
    HoistConditional.HoistEntryBelow (weightedRank C p) (weightedRank C p (.hoist e) sc)
      k e sc st memo := by
  have below := structural_below B outputs e noncall st memo
  cases e <;> first | exact below | exact (noncall _ _ rfl).elim

omit [FreshNames] in
/-- With arbitrary call outputs, no potential ranks both the generated
statements below their expression and either consumer of the returned operand
(a declaration's initialiser, an `if`'s condition) above that operand. This
refutes a sufficient ordering, not the existence of a rank for the whole knot:
the statement arm traverses a structural initialiser or condition in place. -/
theorem total_outputs_conflict (B : StructuralBounds C (fun _ _ => True) p sc) :
    ¬ (∀ x e, p (.hoist e) sc < p (.stmt (.decl (.named "bool") x (some e))) sc) ∧
    ¬ (∀ e t f, p (.hoist e) sc < p (.stmt (.ite e t f)) sc) := by
  constructor
  · intro initialiser
    let e : RawExpr := .binop .and (.call "f" []) (.call "f" [])
    have down := B.generated e (.decl (.named "bool") "x" (some e))
      (.shortCircuit (x := "x") rfl (.call trivial) List.mem_cons_self)
    exact Nat.lt_asymm down (initialiser "x" e)
  · intro condition
    let e : RawExpr := .ternary (.call "f" []) (.num 0) (.num 0)
    have down := B.generated e _ (.ternaryIf (x := "x") (c' := e) (.call trivial))
    exact Nat.lt_asymm down (condition e _ _)

omit [FreshNames] in
/-- Growth of a returned expression at any weights: one capture's credit, and
nothing per level, provided calls grow by no more. This discharges `Hoisted`
premises of a potential built on `exprPotential` by arithmetic. -/
theorem Hoisted.potential_le (w : ExprWeights) (call : ∀ f, w.atom ≤ w.call f)
    (tuple : w.atom ≤ w.tuple) (named : w.atom ≤ w.named)
    (grow : ∀ c v, R c v →
      exprPotential w v ≤ exprPotential w c + max w.unary (w.call bytesLitName))
    {e v : RawExpr} (h : Hoisted C R e v) :
    exprPotential w v ≤ exprPotential w e + max w.unary (w.call bytesLitName) := by
  have least (e : RawExpr) : w.atom ≤ exprPotential w e := by
    induction e using RawExpr.rec (motive_2 := fun _ => True) <;> try trivial
    all_goals simp only [exprPotential]
    case call f _ _ => have := call f; omega
    all_goals omega
  induction h with
  | refl => omega
  | @atom e v atom =>
    have := captureAtom_potential_le w v atom
    have := least e
    omega
  | call out => exact grow _ _ out
  | named made out =>
    have := grow _ _ out
    cases made with
    | @intro f ns args _ _ =>
      have := named_selection_potential w ((C.structFields f).map (·.1)) ns args
      simp only [exprPotential] at *
      omega
  | field _ ih | unop _ ih | ternary _ ih => simp only [exprPotential]; omega
  | index _ _ iha ihb | binop _ _ iha ihb => simp only [exprPotential]; omega
  | modular mx my mz _ _ _ ihx ihy ihz =>
    have le {x a b c} (hx : x ∈ [a, b, c]) :
        exprPotential w x ≤ max (exprPotential w a) (max (exprPotential w b) (exprPotential w c)) := by
      have := argument_le w hx
      simpa only [exprPotentials, Nat.max_zero] using this
    have := le mx; have := le my; have := le mz
    simp only [exprPotential]
    omega
  | opAssign => simp only [exprPotential]; omega

end Solidity.ElabAgree.HoistStructuralDecreases
