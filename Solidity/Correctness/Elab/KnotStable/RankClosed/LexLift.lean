import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.Early

/-!
# The landed bounds at a lexicographic pair with any first component

`pair d q` puts a first component `d` before a potential `q`, both in `Nat`. **Every bound
on a pair here is conditional on `d`**: the plan step `et3r-rank-potential-bounds` chooses the first
component and supplies its hypotheses. The only one shown to meet them here is a constant.

* `lex_trans`: the lexicographic order of two transitive orders is `Transitive`;
* `pair_bounds_iff`: `BuiltinBoundsV2` at the pair, exactly when at each request and each
  generated statement `d` drops, or `d` does not rise and `q` drops;
* `NoRise`: the condition on `d` alone. It suffices beside the bounds of `q`
  (`pair_bounds_of_noRise`) and is necessary for the pair (`noRise_of_pair`);
* `bounds_narrow`, `early_narrow`: the bounds carry over to a narrower output relation;
* `pair_potential_bounds`, `pair_potential_early`: the statements of `RankOpen.bounds` and
  `RankOpen.early` at `pair d (potential C)`, for every relation that implies `Within C`;
* `pair_callValueBounds`: the seven fields of `CallArm.CallValueBounds` at the pair;
* `noRise_const`, `callValueNoRise_const`: a constant `d` meets the hypotheses, and the
  bounds of the pair are then those of `q` (`const_bounds_iff`, `const_callValueBounds_iff`).

No final potential or output relation is chosen here, the fields `outputs`, `routes` and
`stmt` of `RankOpen` are not treated, and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankPotential.LexLift
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases RankCompose CallArm

variable {C : Contract} {Q Q' : RawExpr → RawExpr → Prop} {G G' : RawExpr → RawStmt → Prop}
  {R R' : RawExpr → RawExpr → Prop} {d q : Call → ElabScope → Nat}

/-! ## The order -/

/-- The lexicographic order of two transitive orders is transitive. -/
theorem lex_trans {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
    (first : Transitive α) (second : Transitive β) : Transitive (α × β) := by
  intro a b c h h'
  cases h with
  | left _ _ h => cases h' with
    | left _ _ h' => exact .left _ _ (first h h')
    | right _ h' => exact .left _ _ h
  | right _ h => cases h' with
    | left _ _ h' => exact .left _ _ h'
    | right _ h' => exact .right _ (second h h')

/-- The instance the pair potentials use. -/
theorem pair_trans : Transitive (Nat × Nat) := lex_trans Nat.lt_trans Nat.lt_trans

/-- The first component `d` before the potential `q`. -/
def pair (d q : Call → ElabScope → Nat) (c : Call) (sc : ElabScope) : Nat × Nat :=
  (d c sc, q c sc)

/-- A pair drops when its first part does, or does not rise while the second drops. -/
theorem rel_iff {a a' b b' : Nat} :
    WellFoundedRelation.rel (a, b) (a', b') ↔ a < a' ∨ a ≤ a' ∧ b < b' := by
  refine (Prod.lex_def (r := (· < ·)) (s := (· < ·))).trans ?_
  dsimp only
  omega

/-! ## The bounds of the built-ins -/

/-- **The condition on the first component**: it does not rise from an expression to the
expressions `Q` re-issues, nor to the statements `G` generates, in one scope. -/
structure NoRise (Q : RawExpr → RawExpr → Prop) (G : RawExpr → RawStmt → Prop)
    (d : Call → ElabScope → Nat) : Prop where
  request : ∀ sc e a, Q e a → d (.hoist a) sc ≤ d (.hoist e) sc
  statement : ∀ sc e s, G e s → d (.stmt s) sc ≤ d (.hoist e) sc

/-- **The bounds at the pair**, exactly when each request and each generated statement drops
in `d`, or does not rise in `d` and drops in `q`. -/
theorem pair_bounds_iff : BuiltinBoundsV2 Q G (pair d q) ↔
    (∀ sc e a, Q e a → d (.hoist a) sc < d (.hoist e) sc ∨
      d (.hoist a) sc ≤ d (.hoist e) sc ∧ q (.hoist a) sc < q (.hoist e) sc) ∧
    (∀ sc e s, G e s → d (.stmt s) sc < d (.hoist e) sc ∨
      d (.stmt s) sc ≤ d (.hoist e) sc ∧ q (.stmt s) sc < q (.hoist e) sc) :=
  ⟨fun B => ⟨fun sc e a h => rel_iff.mp (B.request sc e a h),
      fun sc e s h => rel_iff.mp (B.statement sc e s h)⟩,
    fun B => ⟨fun sc e a h => rel_iff.mpr (B.1 sc e a h),
      fun sc e s h => rel_iff.mpr (B.2 sc e s h)⟩⟩

/-- Where `q` meets the bounds, `NoRise` is all the pair asks of `d`. -/
theorem pair_bounds_of_noRise (w : NoRise Q G d) (B : BuiltinBoundsV2 Q G q) :
    BuiltinBoundsV2 Q G (pair d q) :=
  pair_bounds_iff.mpr ⟨fun sc e a h => .inr ⟨w.request sc e a h, B.request sc e a h⟩,
    fun sc e s h => .inr ⟨w.statement sc e s h, B.statement sc e s h⟩⟩

/-- `NoRise` is necessary, whatever `q` is: no weaker condition on `d` is enough. -/
theorem noRise_of_pair (B : BuiltinBoundsV2 Q G (pair d q)) : NoRise Q G d where
  request sc e a h := ((pair_bounds_iff.mp B).1 sc e a h).elim Nat.le_of_lt And.left
  statement sc e s h := ((pair_bounds_iff.mp B).2 sc e s h).elim Nat.le_of_lt And.left

/-! ## Narrower relations -/

/-- The bounds carry over to fewer requests and fewer generated statements. -/
theorem bounds_mono {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (hQ : ∀ e a, Q' e a → Q e a) (hG : ∀ e s, G' e s → G e s)
    (B : BuiltinBoundsV2 Q G p) : BuiltinBoundsV2 Q' G' p :=
  ⟨fun sc e a h => B.request sc e a (hQ e a h), fun sc e s h => B.statement sc e s (hG e s h)⟩

/-- Fewer admitted outputs generate fewer statements. -/
theorem generated_mono (h : ∀ e a, R' e a → R e a) (e : RawExpr) (s : RawStmt) :
    Generated R' e s → Generated R e s
  | .power hx hy body hs => .power hx hy body hs
  | .shortLeft b x short r => .shortLeft b x short (h _ _ r)
  | .shortRight a b x short => .shortRight a b x short
  | .conditional r body hs => .conditional (h _ _ r) body hs
  | .assign l r held => .assign l (h _ _ r) held
  | .opAssign op l r => .opAssign op l r
  | .array hs => .array hs
  | .bytes literal hs => .bytes literal hs
  | .hashBytes kind x r => .hashBytes kind x (h _ _ r)
  | .recoverBytes x r => .recoverBytes x (h _ _ r)
  | .hashWord kind args T x b g => .hashWord kind args T x b g

/-- The same for the statements of a byte prefix. -/
theorem earlyGenerated_mono (h : ∀ e a, R' e a → R e a) (e : RawExpr) (s : RawStmt) :
    EarlyGenerated R' e s → EarlyGenerated R e s
  | .prefixBytes x hf r => .prefixBytes x hf (h _ _ r)
  | .prefixStep a hf hn hs => .prefixStep a hf hn hs

/-- **The bounds at `Generated R` hold at every `R'` that implies `R`.** -/
theorem bounds_narrow {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (h : ∀ e a, R' e a → R e a) (B : BuiltinBoundsV2 Q (Generated R) p) :
    BuiltinBoundsV2 Q (Generated R') p :=
  bounds_mono (fun _ _ => id) (generated_mono h) B

/-- **The bounds at `EarlyGenerated R` hold at every `R'` that implies `R`.** -/
theorem early_narrow {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (h : ∀ e a, R' e a → R e a) (B : BuiltinBoundsV2 Q (EarlyGenerated R) p) :
    BuiltinBoundsV2 Q (EarlyGenerated R') p :=
  bounds_mono (fun _ _ => id) (earlyGenerated_mono h) B

/-! ## The landed potential as the second component -/

/-- **The statement of `RankOpen.bounds` at `pair d (potential C)`**, conditional on `d`. -/
theorem pair_potential_bounds (narrow : ∀ e a, R' e a → Within C e a)
    (w : NoRise (MemberRequest C) (Generated R') d) :
    BuiltinBoundsV2 (MemberRequest C) (Generated R') (pair d (potential C)) :=
  pair_bounds_of_noRise w (bounds_narrow narrow (potential_bounds C))

/-- **The statement of `RankOpen.early` at `pair d (potential C)`**, conditional on `d`. -/
theorem pair_potential_early (narrow : ∀ e a, R' e a → Within C e a)
    (w : NoRise EarlyRequest (EarlyGenerated R') d) :
    BuiltinBoundsV2 EarlyRequest (EarlyGenerated R') (pair d (potential C)) :=
  pair_bounds_of_noRise w (early_narrow narrow (potential_early C))

/-- The two statements are the fields themselves; the other three stay hypotheses. -/
example [FreshNames] (narrow : ∀ e a, R' e a → Within C e a)
    (w : NoRise (MemberRequest C) (Generated R') d)
    (w' : NoRise EarlyRequest (EarlyGenerated R') d)
    (outputs : OutputsWithin R'
      (knotWith (ElabV3.weightedRank C (pair d (potential C))) C))
    (routes : OpenRoutes C (pair d (potential C))
      (knotWith (ElabV3.weightedRank C (pair d (potential C))) C))
    (stmt : StmtArmConditional.StmtSelectedDecreases C (pair d (potential C))) :
    RankOpen C R' (pair d (potential C)) :=
  ⟨pair_potential_bounds narrow w, pair_potential_early narrow w', outputs, routes, stmt⟩

/-! ## The call through a function value -/

section CallValue
variable {sc : ElabScope} {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)}
  {w : Nat} {resNew : Bool} {m n : Nat}

/-- **The condition on the first component at `#callValue(h, rest…)`**: it does not rise above
`m`, meant as its value at the parent, at any call `CallValueBounds` lists. In `Nat` that
is `CallValueBounds` below `m + 1`. -/
abbrev CallValueNoRise (C : Contract) (d : Call → ElabScope → Nat) (sc : ElabScope)
    (h : RawExpr) (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (resNew : Bool) (m : Nat) : Prop :=
  CallValueBounds C d sc h rest res w resNew (m + 1)

/-- Bounds pass to another potential and parent along an implication at each call. -/
theorem callValueBounds_imp {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
    {p : Call → ElabScope → α} {p' : Call → ElabScope → β} {a : α} {b : β}
    (imp : ∀ i, WellFoundedRelation.rel (p i sc) a → WellFoundedRelation.rel (p' i sc) b)
    (B : CallValueBounds C p sc h rest res w resNew a) :
    CallValueBounds C p' sc h rest res w resNew b where
  named g e := imp _ (B.named g e)
  callee ty y := imp _ (B.callee ty y)
  captured k := imp _ (B.captured k)
  member r r' g s e o x := imp _ (B.member r r' g s e o x)
  capture e s c := imp _ (B.capture e s c)
  destination e T y := imp _ (B.destination e T y)
  memoryChain e tag dst as cands fail o ns l len fs hf :=
    imp _ (B.memoryChain e tag dst as cands fail o ns l len fs hf)

private theorem step {i : Call} (hd : WellFoundedRelation.rel (d i sc) (m + 1))
    (hq : WellFoundedRelation.rel (q i sc) n) :
    WellFoundedRelation.rel (pair d q i sc) (m, n) :=
  rel_iff.mpr (.inr ⟨Nat.le_of_lt_succ hd, hq⟩)

/-- **Every field of `CallValueBounds` at the pair**, conditional on `d`. -/
theorem pair_callValueBounds (D : CallValueNoRise C d sc h rest res w resNew m)
    (B : CallValueBounds C q sc h rest res w resNew n) :
    CallValueBounds C (pair d q) sc h rest res w resNew (m, n) where
  named g e := step (D.named g e) (B.named g e)
  callee ty y := step (D.callee ty y) (B.callee ty y)
  captured k := step (D.captured k) (B.captured k)
  member r r' g s e o x := step (D.member r r' g s e o x) (B.member r r' g s e o x)
  capture e s c := step (D.capture e s c) (B.capture e s c)
  destination e T y := step (D.destination e T y) (B.destination e T y)
  memoryChain e tag dst as cands fail o ns l len fs hf :=
    step (D.memoryChain e tag dst as cands fail o ns l len fs hf)
      (B.memoryChain e tag dst as cands fail o ns l len fs hf)

/-- The condition is necessary, whatever `q` is. -/
theorem callValueNoRise_of_pair
    (B : CallValueBounds C (pair d q) sc h rest res w resNew (m, n)) :
    CallValueNoRise C d sc h rest res w resNew m :=
  callValueBounds_imp
    (fun _ r => Nat.lt_succ_of_le ((rel_iff.mp r).elim Nat.le_of_lt And.left)) B

/-! ## A constant first component -/

/-- A constant meets the condition at every `#callValue(h, rest…)`. -/
theorem callValueNoRise_const (c : Nat) :
    CallValueNoRise C (fun _ _ => c) sc h rest res w resNew c := by
  constructor <;> intros <;> exact Nat.lt_succ_self c

/-- With a constant first component the bounds of the pair are those of `q`. -/
theorem const_callValueBounds_iff (c : Nat) :
    CallValueBounds C (pair (fun _ _ => c) q) sc h rest res w resNew (c, n) ↔
      CallValueBounds C q sc h rest res w resNew n :=
  ⟨callValueBounds_imp fun _ r =>
      (rel_iff.mp r).elim (fun l => absurd l (Nat.lt_irrefl c)) And.right,
    pair_callValueBounds (callValueNoRise_const c)⟩

end CallValue

/-- A constant meets `NoRise`, at all requests and generated statements. -/
theorem noRise_const (c : Nat) : NoRise Q G fun _ _ => c :=
  ⟨fun _ _ _ _ => Nat.le_refl c, fun _ _ _ _ => Nat.le_refl c⟩

/-- With a constant first component the bounds of the pair are those of `q`. -/
theorem const_bounds_iff (c : Nat) :
    BuiltinBoundsV2 Q G (pair (fun _ _ => c) q) ↔ BuiltinBoundsV2 Q G q := by
  refine ⟨fun B => ?_, pair_bounds_of_noRise (noRise_const c)⟩
  have ⟨request, statement⟩ := pair_bounds_iff.mp B
  exact ⟨fun sc e a h => (request sc e a h).elim (absurd · (Nat.lt_irrefl c)) And.right,
    fun sc e s h => (statement sc e s h).elim (absurd · (Nat.lt_irrefl c)) And.right⟩

/-- `potential_bounds` again, from the lift at a constant. -/
example (c : Nat) : BuiltinBoundsV2 (MemberRequest C) (Generated (Within C)) (potential C) :=
  (const_bounds_iff c).mp (pair_potential_bounds (fun _ _ => id) (noRise_const c))

/-- `potential_early` again, from the lift at a constant. -/
example (c : Nat) : BuiltinBoundsV2 EarlyRequest (EarlyGenerated (Within C)) (potential C) :=
  (const_bounds_iff c).mp (pair_potential_early (fun _ _ => id) (noRise_const c))

/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.pair_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms pair_trans
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.pair_bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.noRise_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noRise_of_pair
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.pair_potential_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_potential_bounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.pair_potential_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_potential_early
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.pair_callValueBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_callValueBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.callValueNoRise_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValueNoRise_of_pair
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.const_bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms const_bounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankPotential.LexLift.const_callValueBounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms const_callValueBounds_iff

end Solidity.ElabKnotLaws.RankPotential.LexLift
