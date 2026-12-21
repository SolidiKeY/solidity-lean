import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.CalleeInference
namespace Solidity.Examples.Lowering.Total.AnnotatedExpr
open Solidity.Correctness.Lowering.Total
open Decode.RegisteredAnnotation CallSpellExt
open Decode.AnnotatedExpr
/-- Every actual chosen derivation of the numeral has the same complete annotated
constant computation, including arbitrary mode, plan and calldata flag. -/
example (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) {τ : Source.STy}
    (d : Source.Typed Γ (Decode.num 2) τ) :
    ∃ typeEq : τ = .rational (Source.Q.ofInt 2),
      ∀ (mode : Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (typeEq ▸ d).toR mode).eval G F (n + 1) plan known =
          pure (.const (Source.Q.ofInt 2)) := by
  obtain ⟨q, typeEq, constant, evaluation⟩ :=
    constRat_typed_annotate (T := T) (R := R) (e := .num 2) (.num 2) rfl d
  change some (Source.Q.ofInt 2) = some q at constant
  cases constant
  exact ⟨typeEq, evaluation⟩
/-- A negative raw denominator remains valid and is related by cross multiplication
 to the reduced Source value, retaining the actual chosen derivation's full computation. -/
example (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) {τ : Source.STy}
    (d : Source.Typed Γ (.mulDivMod .div (Decode.num 1)
      (.unaryPrefix .neg (Decode.num 2))) τ) :
    (-2 : Int) ≠ 0 ∧ ∃ (q : Source.Q) (typeEq : τ = .rational q),
      q.num * (-2) = (q.den : Int) ∧ Nat.gcd q.num.natAbs q.den = 1 ∧
      ∀ (mode : Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (typeEq ▸ d).toR mode).eval G F (n + 1) plan known = pure (.const q) := by
  obtain ⟨valid, q, typeEq, _, value, reduced, evaluated⟩ :=
    constRat_typed_value_annotate (T := T) (R := R)
      (e := .binop .div (.num 1) (.unop .neg (.num 2)))
      (.binop rfl (.num 1) (.neg (.num 2)) rfl) rfl d
  exact ⟨valid, q, typeEq, by simpa using value, reduced, evaluated⟩

private def negativeHalfRaw : RawExpr := .binop .div (.num 1) (.unop .neg (.num 2))
private def negativeHalfSource : Source.Syn .expr :=
  .mulDivMod .div (Decode.num 1) (.unaryPrefix .neg (Decode.num 2))
private def negativeHalfChosen (Γ : Source.Ctx) :=
  (Source.Typed.inferN 1 Γ negativeHalfSource).get (by rfl)
/-- The nonintegral raw fraction is refused by integer folding, while actual Source
inference already succeeds at horizon one. Neither success is assumed by this fixture. -/
example (Γ : Source.Ctx) :
    negativeHalfRaw.constRat? = some (1, -2) ∧
    negativeHalfRaw.foldConst = .error "a non-integral rational constant" ∧
    Source.Typed.inferN 1 Γ negativeHalfSource = some (negativeHalfChosen Γ) := by
  exact ⟨rfl, rfl, rfl⟩
/-- The actual inferred derivation evaluates to minus one half under every complete
mode, runtime plan, frame and calldata flag; the rational value is not truncated. -/
example (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) (mode : Mode)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.mk (negativeHalfChosen Γ).2.toR mode).eval G F (n + 1) plan known =
      pure (.const (Source.Q.mk (-1) 2 (by decide))) := by
  obtain ⟨_, q, typeEq, constant, _, _, evaluated⟩ :=
    constRat_typed_value_annotate (T := T) (R := R) (e := negativeHalfRaw)
      (.binop rfl (.num 1) (.neg (.num 2)) rfl) rfl (negativeHalfChosen Γ).2
  change some (Source.Q.mk (-1) 2 (by decide)) = some q at constant
  cases constant
  simpa using evaluated mode G F n plan known
/-- Even this constant returned by successful inference requires positive runtime fuel. -/
example (Γ : Source.Ctx) (mode : Mode) (G : Source.Glob Γ.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.mk (negativeHalfChosen Γ).2.toR mode).eval G F 0 plan known =
      Source.EM.halt .timeout := rfl

private def pairRaw : RawExpr := .binop .add (.num 1) (.num 1)
private def pairSource : Source.Syn .expr := .addSub .add (Decode.num 1) (Decode.num 1)
private def pairTyped (Γ : Source.Ctx) : Source.Typed Γ pairSource (.rational (Source.Q.ofInt 2)) :=
  .const rfl rfl rfl
private def pairRoot (Γ : Source.Ctx) (ambient : Bool) :
    Expr Γ.env Γ.tys (.rational (Source.Q.ofInt 2)) := ⟨(pairTyped Γ).toR, fun _ => ambient⟩
private def pairPlacement (Γ : Source.Ctx) (ambient : Bool) :
    Placement (Tree.fromRaw ambient pairRaw) (pairRoot Γ ambient) (pairRoot Γ ambient) where
  path := []
  occurrence := rfl
  rawPath := []
  original := pairRaw
  tree := Tree.fromRaw ambient pairRaw
  origin := rfl
  checked := by
    exact (Tree.checked_fromRaw ambient pairRaw).symm
/-- One actual folded inference result supports both the original provenance placement
and full evaluation equality, including zero fuel; its output raw tree is not substituted. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) (ambient : Bool) :
    ∃ t, ∃ folded : Source.Typed Γ t (.rational (Source.Q.ofInt 2)),
      Source.Typed.inferN 1 Γ t = some ⟨.rational (Source.Q.ofInt 2), folded⟩ ∧
      Nonempty (Placement (Tree.fromRaw ambient pairRaw)
        (Expr.mk folded.toR (fun _ => ambient)) (pairRoot Γ ambient)) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (pairRoot Γ ambient).eval G F fuel plan known =
          (Expr.mk folded.toR (fun _ => ambient)).eval G F fuel plan known := by
  obtain ⟨t, folded, _, inferred, moved, _, _, _, evaluated⟩ :=
    Placement.foldInput_eval (T := T) (R := R) (d := pairTyped Γ) (out := .num 2) C 0
      (.existing (.binop rfl (.num 1) (.num 1) rfl)) rfl rfl _ _ (pairPlacement Γ ambient)
  exact ⟨t, folded, inferred, ⟨moved⟩, evaluated⟩

private def castOneSource : Source.Syn .expr :=
  .call (.elemType Decode.uintElem (by decide)) (.positional (.cons (Decode.num 1) .nil))
private def castOneTyped (Γ : Source.Ctx) : Source.Typed Γ castOneSource (.int Source.IntTy.u256) :=
  ((Source.Typed.inferN 2 Γ castOneSource).get (by rfl)).2
private def castOneMode : Mode
  | [] => true
  | 0 :: _ => true
  | _ => false
private def castOneChild (Γ : Source.Ctx) : Expr Γ.env Γ.tys (.rational (Source.Q.ofInt 1)) :=
  ⟨.const (Source.Q.ofInt 1), fun _ => true⟩
private def castOnePlacement (Γ : Source.Ctx) :
    Placement (Tree.fromRaw true (.unop .toUint (.num 1)))
      (Expr.mk (castOneTyped Γ).toR (fun _ => true)) (castOneChild Γ) where
  path := [0]
  occurrence := rfl
  rawPath := [0]
  original := .num 1
  tree := Tree.fromRaw true (.num 1)
  origin := Tree.fromRaw_at_child true (i := 0) rfl []
  checked := (Tree.checked_fromRaw true (.num 1)).symm
private theorem castOneModes (Γ : Source.Ctx) :
    (Decode.AnnotatedExpr.Term.expr (castOneTyped Γ).toR).ModesAgree (fun _ => true) castOneMode := by
  intro path τ term found
  cases path with
  | nil => rfl
  | cons i rest =>
    cases i with
    | zero => rfl
    | succ i =>
      change (Decode.AnnotatedExpr.Term.expr
        (.convExplicit (.const (Source.Q.ofInt 1)) (by rfl) :
          Source.RExpr Γ.env Γ.tys (.int Source.IntTy.u256))).at ((i + 1) :: rest) = _ at found
      simp [Decode.AnnotatedExpr.Term.at, Decode.AnnotatedExpr.Term.parts] at found
/-- The placed constant retains every suffix flag while a nonexistent sibling flag
changes. Actual cast inference and unchanged folding preserve the complete computation. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) :
    castOneMode [1] = false ∧
    ∃ t, ∃ folded : Source.Typed Γ t (.int Source.IntTy.u256),
      Nonempty (Placement (Tree.fromRaw true (.unop .toUint (.num 1)))
        (Expr.mk folded.toR castOneMode) (castOneChild Γ)) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (castOneTyped Γ).toR (fun _ => true)).eval G F fuel plan known =
          (Expr.mk folded.toR castOneMode).eval G F fuel plan known := by
  obtain ⟨t, folded, _, _, moved, _, _, _, evaluated⟩ :=
    Placement.foldInput_reannotate (T := T) (R := R) (d := castOneTyped Γ)
      (out := .unop .toUint (.num 1)) C 1 (.existing (.toUint (.num 1))) rfl rfl
      _ _ castOneMode (castOnePlacement Γ) (by funext rest; rfl) (castOneModes Γ)
  exact ⟨rfl, t, folded, ⟨moved⟩, evaluated⟩

private def defaultZeroChosen (Γ : Source.Ctx) :=
  (Source.Typed.inferN 1 Γ (Decode.num 0)).get (by rfl)
private def defaultZeroExpr (Γ : Source.Ctx) : Expr Γ.env Γ.tys (.rational (Source.Q.ofInt 0)) :=
  ⟨(defaultZeroChosen Γ).2.toR, fun _ => true⟩
/-- A declared name without a zipped value selects zero and has no original origin. -/
example : (namedSelections ["x"] [] ["x"]).map Prod.snd = [.num 0] ∧
    namedOrigins ["x"] [] ["x"] [0] = none := ⟨rfl, rfl⟩
/-- Actual zero inference is placed in selected synthetic provenance. The constructed
mode routes through the original named tree, without claiming an original zero child. -/
example (Γ : Source.Ctx) :
    Nonempty (Placement (Tree.fromRaw true (.call "f" [.num 0]))
      (defaultZeroExpr Γ) (defaultZeroExpr Γ)) := by
  let link : Decode.AnnotatedExpr.ChildLink (defaultZeroExpr Γ) (defaultZeroExpr Γ) := ⟨[], rfl⟩
  exact ⟨Placement.ofNamedSelectedRouted (ambient := true) (f := "f")
    (ns := ["x"]) (args := []) (ps := ["x"]) link (Tree.fromRaw true (.num 0))
    (fun _ => some [0]) [0] rfl
    (Tree.fromRaw_at_child (raw := .call "f" [.num 0]) true (i := 0) rfl [])⟩
/-- The selected zero's actual chosen derivation evaluates at every positive horizon;
this is not a named-callback or parent-call admission claim. -/
example (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (defaultZeroExpr Γ).eval G F (n + 1) p known = pure (.const (Source.Q.ofInt 0)) := by
  cases known <;> rfl

/-- Actual inference and folding of one plus one tolerate opposite fallback flags:
the supplied raw origin exists, so the complete computation uses its stored flag. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) :
    ∃ t, ∃ folded : Source.Typed Γ t (.rational (Source.Q.ofInt 2)),
      Source.Typed.inferN 1 Γ t = some ⟨.rational (Source.Q.ofInt 2), folded⟩ ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (pairTyped Γ).toR
          ((Tree.fromRaw true pairRaw).routeMode (fun _ => some []) (fun _ => false))).eval
          G F fuel plan known =
        (Expr.mk folded.toR
          ((Tree.fromRaw true pairRaw).routeMode (fun _ => some []) (fun _ => true))).eval
          G F fuel plan known := by
  obtain ⟨t, folded, _, inferred, evaluated⟩ :=
    foldInput_routed_eval (T := T) (R := R) (d := pairTyped Γ) (out := .num 2) C 0
      (.existing (.binop rfl (.num 1) (.num 1) rfl)) rfl rfl
      (Tree.fromRaw true pairRaw) (fun _ => some []) (fun _ => false) (fun _ => true)
      (by intro path σ child found absent; simp [Tree.at] at absent)
  exact ⟨t, folded, inferred, evaluated⟩

/-- Every routed suffix uses a present raw root, so even arbitrary fallback changes
preserve the complete placed child annotation, including its nonoperational paths. -/
example {E : Source.Env} {Γ : Source.RCtx} (before after : Mode) :
    let raw := Tree.fromRaw true (.num 1)
    let term : Source.RExpr E Γ (.rational (Source.Q.ofInt 1)) := .const (Source.Q.ofInt 1)
    Nonempty (Placement raw (Expr.mk term (raw.routeMode (fun _ => some []) after))
      (Expr.mk term ((raw.routeMode (fun _ => some []) before).at []))) := by
  dsimp only
  let root : Expr E Γ (.rational (Source.Q.ofInt 1)) := ⟨.const (Source.Q.ofInt 1), fun _ => true⟩
  let link : Decode.AnnotatedExpr.ChildLink root root := ⟨[], rfl⟩
  have placed := Placement.ofRouted link (Tree.fromRaw true (.num 1)) (Tree.fromRaw true (.num 1))
    (fun _ => some []) before [] rfl rfl
  exact ⟨Placement.reannotateRouted _ _ _ before after placed
    (by intro suffix absent; simp [Tree.at] at absent)⟩

/-- One actual folded witness preserves both a complete routed child placement and
full runtime behavior, despite arbitrary differences between fallback functions. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) (before after : Mode) :
    let raw := Tree.fromRaw true pairRaw
    let child := Expr.mk (pairTyped Γ).toR ((raw.routeMode (fun _ => some []) before).at [])
    ∃ t, ∃ folded : Source.Typed Γ t (.rational (Source.Q.ofInt 2)),
      Source.Typed.inferN 1 Γ t = some ⟨.rational (Source.Q.ofInt 2), folded⟩ ∧
      Nonempty (Placement raw (Expr.mk folded.toR (raw.routeMode (fun _ => some []) after)) child) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (pairTyped Γ).toR (raw.routeMode (fun _ => some []) before)).eval G F fuel plan known =
          (Expr.mk folded.toR (raw.routeMode (fun _ => some []) after)).eval G F fuel plan known := by
  dsimp only
  let link : Decode.AnnotatedExpr.ChildLink (pairRoot Γ true) (pairRoot Γ true) := ⟨[], rfl⟩
  have placed := Placement.ofRouted link (Tree.fromRaw true pairRaw) (Tree.fromRaw true pairRaw)
    (fun _ => some []) before [] rfl rfl
  obtain ⟨t, folded, _, inferred, moved, _, _, _, evaluated⟩ :=
    Placement.foldInput_routed (T := T) (R := R) (d := pairTyped Γ) (out := .num 2) C 0
      (.existing (.binop rfl (.num 1) (.num 1) rfl)) rfl rfl
      (Tree.fromRaw true pairRaw) (fun _ => some []) before after placed
      (by intro tail absent; simp [Tree.at] at absent)
      (by intro path ρ term found absent; simp [Tree.at] at absent)
  exact ⟨t, folded, inferred, ⟨moved⟩, evaluated⟩

private def castRouteOrigins : List Nat → Option (List Nat)
  | [0] => some [0]
  | _ => some [7]
private def castRouteAfter : Mode
  | [] | [0] => false
  | _ => true

/-- A missing raw query really uses fallback, while the mapped child root uses its
stored checked flag even when the new fallback disagrees there. -/
example :
    let raw := Tree.fromRaw true (.unop .toUint (.num 1))
    (castRouteOrigins [0, 1]).bind raw.at = none ∧
    raw.routeMode castRouteOrigins (fun _ => true) [] = true ∧
    raw.routeMode castRouteOrigins castRouteAfter [] = false ∧
    castRouteAfter [0] = false ∧
    raw.routeMode castRouteOrigins castRouteAfter [0] = true ∧
    raw.routeMode castRouteOrigins castRouteAfter [0, 1] = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  rw [Tree.routeMode_found (Tree.fromRaw true (.unop .toUint (.num 1)))
    (Tree.fromRaw true (.num 1)) castRouteOrigins castRouteAfter [0] [0] rfl
    (Tree.fromRaw_at_child true (i := 0) rfl [])]
  exact Tree.checked_fromRaw true (.num 1)

/-- Actual cast inference supplies the child query. Its entire routed suffix mode
survives fallback changes at the parent and mapped root, including failed queries
below the child; this statement asserts no parent evaluator correspondence. -/
example (Γ : Source.Ctx) :
    let raw := Tree.fromRaw true (.unop .toUint (.num 1))
    Nonempty (Placement raw
      (Expr.mk (castOneTyped Γ).toR (raw.routeMode castRouteOrigins castRouteAfter))
      (Expr.mk (castOneChild Γ).term
        ((raw.routeMode castRouteOrigins (fun _ => true)).at [0]))) := by
  dsimp only
  let placed := Placement.ofRouted (castOnePlacement Γ).toChildLink
    (Tree.fromRaw true (.unop .toUint (.num 1))) (Tree.fromRaw true (.num 1))
    castRouteOrigins (fun _ => true) [0] rfl
    (Tree.fromRaw_at_child true (i := 0) rfl [])
  refine ⟨Placement.reannotateRouted _ _ _ (fun _ => true) castRouteAfter placed ?_⟩
  intro suffix absent
  change (castRouteOrigins ([0] ++ suffix)).bind
    (Tree.fromRaw true (.unop .toUint (.num 1))).at = none at absent
  change true = castRouteAfter ([0] ++ suffix)
  cases suffix with
  | nil =>
    change (Tree.fromRaw true (.unop .toUint (.num 1))).at [0] = none at absent
    rw [Tree.fromRaw_at_child true (i := 0) rfl []] at absent
    contradiction
  | cons i rest => rfl

/-- Missing raw origins at the actual cast root and below its constant child use
fallback. Changing only nonexistent sibling flags still joins exact child placement
with full evaluator transport for the same actually inferred folded witness. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) :
    let raw := Tree.fromRaw true (.unop .toUint (.num 1))
    let before := raw.routeMode castRouteOrigins (fun _ => true)
    let after := raw.routeMode castRouteOrigins castOneMode
    (castRouteOrigins []).bind raw.at = none ∧
    (castRouteOrigins [0, 1]).bind raw.at = none ∧
    before [1] = true ∧ after [1] = false ∧
    ∃ t, ∃ folded : Source.Typed Γ t (.int Source.IntTy.u256),
      Source.Typed.inferN 2 Γ t = some ⟨.int Source.IntTy.u256, folded⟩ ∧
      Nonempty (Placement raw (Expr.mk folded.toR after)
        (Expr.mk (castOneChild Γ).term (before.at [0]))) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Expr.mk (castOneTyped Γ).toR before).eval G F fuel plan known =
          (Expr.mk folded.toR after).eval G F fuel plan known := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  let placed := Placement.ofRouted (castOnePlacement Γ).toChildLink
    (Tree.fromRaw true (.unop .toUint (.num 1))) (Tree.fromRaw true (.num 1))
    castRouteOrigins (fun _ => true) [0] rfl
    (Tree.fromRaw_at_child true (i := 0) rfl [])
  obtain ⟨t, folded, _, inferred, moved, _, _, _, evaluated⟩ :=
    Placement.foldInput_routed (T := T) (R := R) (d := castOneTyped Γ)
      (out := .unop .toUint (.num 1)) C 1 (.existing (.toUint (.num 1))) rfl rfl
      (Tree.fromRaw true (.unop .toUint (.num 1))) castRouteOrigins
      (fun _ => true) castOneMode placed
      (by intro tail absent; rfl)
      (by intro path ρ term found absent; exact castOneModes Γ path term found)
  exact ⟨t, folded, inferred, ⟨moved⟩, evaluated⟩

/-- The earlier child-preserving reannotation changes a failed query at the actual
parent root, so it cannot satisfy operational mode agreement. -/
example (Γ : Source.Ctx) :
    let raw := Tree.fromRaw true (.unop .toUint (.num 1))
    ¬ (Term.expr (castOneTyped Γ).toR).ModesAgree
      (raw.routeMode castRouteOrigins (fun _ => true))
      (raw.routeMode castRouteOrigins castRouteAfter) := by
  dsimp only
  intro agree
  have failed := (Tree.routeMode_fallback_agree_iff _ _ _ _ _).mp agree
  have impossible := failed [] (castOneTyped Γ).toR rfl (by rfl)
  cases impossible

/-- A failed root query also distinguishes the entire routed mode functions;
retaining a proper child does not retain the root's complete suffix mode. -/
example :
    let raw := Tree.fromRaw true (.unop .toUint (.num 1))
    (raw.routeMode castRouteOrigins (fun _ => true)).at [] ≠
      (raw.routeMode castRouteOrigins castRouteAfter).at [] := by
  dsimp only
  intro same
  have failed := (Tree.routeMode_fallback_at_iff _ _ _ _ []).mp same
  have impossible := failed [] (by rfl)
  cases impossible

/-- Repeated declaration selections route the complete wrapping subtree back to
its first original occurrence, with arbitrary descendant routing and fallback. -/
example (ambient : Bool) (origins : List Nat → Option (List Nat)) (fallback : Mode) :
    let argument : RawExpr := .binop .addW (.num 1) (.num 2)
    (Tree.fromRaw ambient (.call "f" [argument, argument, .num 0])).routeMode
      (fun path => (origins path).map (1 :: ·)) fallback =
    (Tree.fromRaw ambient (.named "f" ["x"] [argument])).routeMode
      (fun path => (origins path).map (0 :: ·)) fallback := by
  exact named_selected_routeMode ambient "f" ["x"] [.binop .addW (.num 1) (.num 2)]
    ["x", "x", "missing"] 1 "x" rfl origins fallback

/-- The selected default has its own zero subtree rather than an invented original
argument, and all absent descendants retain the supplied fallback flags. -/
example (ambient : Bool) (origins : List Nat → Option (List Nat)) (fallback : Mode) :
    let argument : RawExpr := .binop .addW (.num 1) (.num 2)
    (Tree.fromRaw ambient (.call "f" [argument, argument, .num 0])).routeMode
      (fun path => (origins path).map (2 :: ·)) fallback =
    (Tree.fromRaw ambient (.num 0)).routeMode origins fallback := by
  exact named_selected_routeMode ambient "f" ["x"] [.binop .addW (.num 1) (.num 2)]
    ["x", "x", "missing"] 2 "missing" rfl origins fallback

/-- Actual zero inference retains the entire routed child while a repeated selection
moves its raw origin from original slot zero to declaration slot one. -/
example (Γ : Source.Ctx) (fallback : Mode) :
    let original := Tree.fromRaw true (.named "f" ["x"] [.num 0])
    let selected := Tree.fromRaw true (.call "f" [.num 0, .num 0])
    Nonempty (Placement selected
      (Expr.mk (defaultZeroExpr Γ).term (selected.routeMode (fun _ => some [1]) fallback))
      (Expr.mk (defaultZeroExpr Γ).term
        ((original.routeMode (fun _ => some [0]) fallback).at []))) := by
  dsimp only
  let link : ChildLink (defaultZeroExpr Γ) (defaultZeroExpr Γ) := ⟨[], rfl⟩
  let inner := Placement.ofRouted link (Tree.fromRaw true (.named "f" ["x"] [.num 0]))
    (Tree.fromRaw true (.num 0)) (fun _ => some [0]) fallback [0] rfl
    (Tree.fromRaw_at_child true (i := 0) rfl [])
  exact ⟨Placement.namedSelectedRouted (ps := ["x", "x"]) (j := 1) (key := "x")
    (suffix := []) (defaultZeroExpr Γ).term (fun _ => some []) fallback rfl rfl inner rfl⟩

/-- Missing zipped data uses actual inferred zero and a separate zero placement;
selected routing retains all child flags for an arbitrary fallback. -/
example (Γ : Source.Ctx) (fallback : Mode) :
    let zero := Tree.fromRaw true (.num 0)
    let selected := Tree.fromRaw true (.call "f" [.num 0])
    Nonempty (Placement selected
      (Expr.mk (defaultZeroExpr Γ).term (selected.routeMode (fun _ => some [0]) fallback))
      (Expr.mk (defaultZeroExpr Γ).term
        ((zero.routeMode (fun _ => some []) fallback).at []))) := by
  dsimp only
  let link : ChildLink (defaultZeroExpr Γ) (defaultZeroExpr Γ) := ⟨[], rfl⟩
  let inner := Placement.ofRouted link (Tree.fromRaw true (.num 0))
    (Tree.fromRaw true (.num 0)) (fun _ => some []) fallback [] rfl rfl
  exact ⟨Placement.namedDefaultRouted (f := "f") (ns := ["x"]) (args := [])
    (ps := ["x"]) (j := 0) (key := "x") (defaultZeroExpr Γ).term
    (fun _ => some []) fallback rfl rfl inner⟩

/-- Actual negative constant folding reaches its positive-numeral callback first.
A callback refusal survives verbatim and prevents narrowing and every continuation,
independently of scope, context, counter, memo and supplied provenance modes. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (msg : String)
    (t : Tree (.unop .neg (.num 1)))
    (next : SProg C → (Σ out, Tree (.unop .neg (.num 1)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let failing : ElabRec C := {rc with hoist := fun raw => match raw with
      | .num 1 => fun _ _ _ => .error msg
      | _ => rc.hoist raw}
    (do let (program, out) ← t.hoistSyntax C failing ambient; next program out) sc st memo =
      .error msg := by
  dsimp only
  rw [Tree.hoistSyntax_neg_bind_run t C _ ambient next sc st memo (by rfl)]
  rfl

/-- When the actual numeral callback refuses, even unrelated continuations give
identical complete actions: no successful child/narrowing pair can reach them. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (msg : String)
    (t : Tree (.unop .neg (.num 1)))
    (next next' : SProg C → (Σ out, Tree (.unop .neg (.num 1)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let failing : ElabRec C := {rc with hoist := fun _ _ _ _ => .error msg}
    (do let (program, out) ← t.hoistSyntax C failing ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C failing ambient; next' program out) sc st memo := by
  dsimp only
  apply Tree.hoistSyntax_neg_continuation_congr t C _ ambient next next' sc st memo (by rfl)
  intro P a st₁ memo₁ Q out st₂ memo₂ child capture
  cases child

/-- A successful child callback changes context, counter and memo. Literal narrowing
then succeeds without allocation, so continuation locality uses that returned state,
not the caller's counter; continuations may disagree at every other counter. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let advancing : ElabRec C := {rc with
      hoist := fun raw _ state cache =>
        .ok ((([], raw), (context, state.2 + 3)),
          {cache with starts := ("child", state.2) :: cache.starts})}
    (do let (program, out) ← t.hoistSyntax C advancing ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C advancing ambient
          (fun scope state cache => if state.2 = st.2 + 3 then next program out scope state cache
            else .error "unreached counter")) sc st memo := by
  dsimp only
  refine Tree.hoistSyntax_neg_continuation_congr (k := 2) t C _ ambient next
    (fun program out scope state cache => if state.2 = st.2 + 3 then next program out scope state cache
      else .error "unreached counter") sc st memo rfl ?_
  intro P a st₁ memo₁ Q out st₂ memo₂ child capture
  change Except.ok ((([], .num 2), (context, st.2 + 3)),
    {memo with starts := ("child", st.2) :: memo.starts}) =
    Except.ok (((P, a), st₁), memo₁) at child
  cases child
  change Except.ok ((([], .unop .neg (.num 2)), (context, st.2 + 3)),
    {memo with starts := ("child", st.2) :: memo.starts}) =
    Except.ok (((Q, out), st₂), memo₂) at capture
  cases capture
  simp

/-- The actual negative fold reaches numeral two only. A replacement callback may
refuse other inputs, and its continuation may refuse every counter except the one
returned after successful literal narrowing. Context and memo updates are retained. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let advancing : ElabRec C := {rc with
      hoist := fun raw _ state cache =>
        .ok ((([], raw), (context, state.2 + 3)),
          {cache with starts := ("child", state.2) :: cache.starts})}
    let restricted : ElabRec C := {advancing with hoist := fun raw => match raw with
      | .num 2 => advancing.hoist raw
      | _ => fun _ _ _ => .error "unreached child"}
    (do let (program, out) ← t.hoistSyntax C advancing ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C restricted ambient
          (fun scope state cache => if state.2 = st.2 + 3 then next program out scope state cache
            else .error "unreached counter")) sc st memo := by
  dsimp only
  refine Tree.hoistSyntax_neg_bind_congr (k := 2) t C _ _ ambient next
    (fun program out scope state cache => if state.2 = st.2 + 3 then next program out scope state cache
      else .error "unreached counter") sc st memo rfl rfl ?_
  intro P a st₁ memo₁ Q out st₂ memo₂ child capture
  change Except.ok ((([], .num 2), (context, st.2 + 3)),
    {memo with starts := ("child", st.2) :: memo.starts}) =
    Except.ok (((P, a), st₁), memo₁) at child
  cases child
  change Except.ok ((([], .unop .neg (.num 2)), (context, st.2 + 3)),
    {memo with starts := ("child", st.2) :: memo.starts}) =
    Except.ok (((Q, out), st₂), memo₂) at capture
  cases capture
  simp

section Comparison
open Source Source.EM
variable {E : Source.Env}
example {Γ} (G : Glob E) (F : Fr) :
    (Expr.compare .eq false (⟨.bool true, fun _ => true⟩ : Expr E Γ .bool)
      ⟨.bool false, fun _ => false⟩).eval G F 3 = pure (.val (.bool false)) := by
  rw [Expr.eval_compare G F 1]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- The comparison pair helper can time out before either operand executes. -/
example {Γ τ} (G : Glob E) (F : Fr) (op : Source.BinOp) (checked : Bool)
    (a b : Expr E Γ τ) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.compare op checked a b).eval G F 1 p known = halt .timeout := by
  cases known <;> rfl
/-- Every suffix of the left operand mode survives the Boolean parent. -/
example {Γ τ} (op : Source.BinOp) (checked : Bool) (a b : Expr E Γ τ) (suffix : List Nat) :
    (Expr.compare op checked a b).mode (0 :: suffix) = a.mode suffix := rfl
example {Γ τ} (op : Source.BinOp) (checked : Bool) (a b : Expr E Γ τ) :
    (Expr.compare op checked a b).at [0] = some ⟨τ, a⟩ ∧
      (Expr.compare op checked a b).at [1] = some ⟨τ, b⟩ :=
  ⟨Expr.compare_left op checked a b, Expr.compare_right op checked a b⟩
private def comparisonEntry : CallSpelling := ⟨"#compare", fun _ =>
  some (.equality .eq (.lit (.bool true)) (.lit (.bool false)))⟩
private def comparisonBuilt (Γ : Source.Ctx) : Expr Γ.env Γ.tys .bool :=
  Expr.compare .eq false
    ((⟨.bool true, fun _ => true⟩ : Expr Γ.env Γ.tys .bool).convert true (.inr rfl))
    ((⟨.bool false, fun _ => false⟩ : Expr Γ.env Γ.tys .bool).convert true (.inr rfl))
/-- The selected registry spelling derives the actual converted Boolean comparison. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.infer T [comparisonEntry] Γ "#compare" [] 2 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (comparisonBuilt Γ).mode⟩) =
      some (⟨.bool, comparisonBuilt Γ⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_compare (n := 1) (entry := comparisonEntry)
    (s := .equality .eq (.lit (.bool true)) (.lit (.bool false))) (da := Source.Typed.bool (Γ := Γ) true)
    (db := Source.Typed.bool (Γ := Γ) false) true rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (fun _ => true) (fun _ => true) (fun _ => false) true false
/-- The common-type wrapper is a real conversion; the original operand is below it. -/
example (Γ : Source.Ctx) :
    (comparisonBuilt Γ).at [0, 0] = some ⟨.bool, ⟨.bool true, fun _ => true⟩⟩ ∧
    (comparisonBuilt Γ).at [1, 0] = some ⟨.bool, ⟨.bool false, fun _ => false⟩⟩ := ⟨rfl, rfl⟩
/-- Both pipelines execute the actual converted comparison with its extra conversion horizon. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (comparisonBuilt Γ).eval G F 4 = pure (.val (.bool false)) := by
  rw [comparisonBuilt, Expr.eval_compare G F 2]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
private def constantComparisonEntry : CallSpelling := ⟨"#constantCompare", fun _ =>
  some (.order .lt (Decode.num 1) (Decode.num 2))⟩
/-- Constant comparison succeeds at inference fuel one although neither child infers at zero. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [constantComparisonEntry] Γ "#constantCompare" [] 1 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.bool, Expr.compareConst .lt (Q.ofInt 1) (Q.ofInt 2) mode⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) ∧
      Typed.inferN 0 Γ (Decode.num 1) = none ∧ Typed.inferN 0 Γ (Decode.num 2) = none := by
  refine ⟨?_, rfl, rfl⟩
  exact Registered.infer_compareConst (n := 0) (entry := constantComparisonEntry)
    (s := .order .lt (Decode.num 1) (Decode.num 2)) false rfl rfl rfl rfl rfl rfl
    (fun _ => true) mode
/-- Static rational operands have no resolved expression descendants at any suffix. -/
example {Γ} (mode : Mode) (i : Nat) (suffix : List Nat) :
    (Expr.compareConst (E := E) (Γ := Γ) .lt (Q.ofInt 1) (Q.ofInt 2) mode).at
      (i :: suffix) = none := Expr.compareConst_child _ _ _ _ _ _
/-- Both pipelines compute the ordered constant result with only the root evaluation tick. -/
example {Γ} (G : Glob E) (F : Fr) (mode : Mode) :
    (Expr.compareConst (Γ := Γ) .lt (Q.ofInt 1) (Q.ofInt 2) mode).eval G F 1 =
      pure (.val (.bool true)) := by
  rw [Expr.eval_compareConst G F 0]
  rfl
/-- Zero fuel still refuses before the constant comparison kernel. -/
example {Γ} (G : Glob E) (F : Fr) (mode : Mode) :
    (Expr.compareConst (Γ := Γ) .lt (Q.ofInt 1) (Q.ofInt 2) mode).eval G F 0 =
      halt .timeout := rfl
private def bitByte (v : Nat) : Syn .expr :=
  .call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (Decode.num v) .nil))
private def bitSix (Γ : Source.Ctx) : Typed Γ (bitByte 6) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (bitByte 6)).get (by rfl)).2
private def bitThree (Γ : Source.Ctx) : Typed Γ (bitByte 3) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (bitByte 3)).get (by rfl)).2
private def bitEntry : CallSpelling := ⟨"#xor", fun _ => some (.bitXor (bitByte 6) (bitByte 3))⟩
private def bitBuilt (Γ : Source.Ctx) : Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Expr.binary .bitXor false
    ((⟨(bitSix Γ).toR, fun _ => true⟩ : Expr Γ.env Γ.tys (.int IntTy.u8)).convert true (.inr rfl))
    ((⟨(bitThree Γ).toR, fun _ => false⟩ : Expr Γ.env Γ.tys (.int IntTy.u8)).convert true (.inr rfl))
/-- The selected uint8 XOR spelling derives inference with actual common-type conversions. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.infer T [bitEntry] Γ "#xor" [] 5 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (bitBuilt Γ).mode⟩) =
      some (⟨.int IntTy.u8, bitBuilt Γ⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_bit (n := 4) (entry := bitEntry)
    (s := .bitXor (bitByte 6) (bitByte 3)) (da := bitSix Γ) (db := bitThree Γ)
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) (fun _ => false) true false
/-- The original cast remains an expression beneath its actual common-type conversion. -/
example (Γ : Source.Ctx) :
    (bitBuilt Γ).at [0, 0] = some ⟨.int IntTy.u8, ⟨(bitSix Γ).toR, fun _ => true⟩⟩ ∧
    (∀ suffix, (bitBuilt Γ).mode (1 :: 0 :: suffix) = false) := ⟨rfl, fun _ => rfl⟩
/-- Both pipelines compute six XOR three as five through the actual conversion layers. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (bitBuilt Γ).eval G F 5 = pure (.val (intWrap IntTy.u8 5)) := by
  rw [bitBuilt, Expr.eval_binary G F 3 .bitXor rfl]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Boolean operands do not pass the actual bitwise type guard. -/
example (Γ : Source.Ctx) :
    Typed.inferN 2 Γ (.bitXor (.lit (.bool true)) (.lit (.bool false))) = none := rfl
private def shiftAmount (Γ : Source.Ctx) : Typed Γ (Decode.num 1) (.rational (Q.ofInt 1)) :=
  .const rfl rfl rfl
private def shiftEntry : CallSpelling := ⟨"#shift", fun _ => some (.shift .shl (bitByte 6) (Decode.num 1))⟩
private def shiftBuilt (Γ : Source.Ctx) : Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Expr.shiftLike .shl false
    ((⟨(bitSix Γ).toR, fun _ => true⟩ : Expr Γ.env Γ.tys (.int IntTy.u8)).convert true Source.shiftTy_conv)
    (⟨(shiftAmount Γ).toR, fun _ => false⟩ : Expr Γ.env Γ.tys (.rational (Q.ofInt 1))) rfl
/-- Actual registered shift inference preserves the rational amount without conversion. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.infer T [shiftEntry] Γ "#shift" [] 5 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (shiftBuilt Γ).mode⟩) =
      some (⟨.int IntTy.u8, shiftBuilt Γ⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_shift (n := 4) (entry := shiftEntry)
    (s := .shift .shl (bitByte 6) (Decode.num 1)) (da := bitSix Γ) (db := shiftAmount Γ)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) (fun _ => false) true false
/-- The left cast is below a conversion; the amount is the direct rational child. -/
example (Γ : Source.Ctx) :
    (shiftBuilt Γ).at [0, 0] = some ⟨.int IntTy.u8, ⟨(bitSix Γ).toR, fun _ => true⟩⟩ ∧
    (shiftBuilt Γ).at [1] = some ⟨.rational (Q.ofInt 1), ⟨.const (Q.ofInt 1), fun _ => false⟩⟩ :=
  ⟨rfl, rfl⟩
/-- Both pipelines shift six left by one through the actual resolved conversion layers. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (shiftBuilt Γ).eval G F 5 = pure (.val (intWrap IntTy.u8 12)) := by
  rw [shiftBuilt, Expr.eval_shiftLike G F 3]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- A Boolean amount is refused by the actual shift inference guard. -/
example (Γ : Source.Ctx) :
    Typed.inferN 5 Γ (.shift .shl (bitByte 6) (.lit (.bool true))) = none := rfl
private def logicalRight (Γ : Source.Ctx) : Typed Γ (.unaryPrefix .not (.lit (.bool true))) .bool :=
  ((Typed.inferN 2 Γ (.unaryPrefix .not (.lit (.bool true)))).get (by rfl)).2
private def logicalSource (disjunction : Bool) : Syn .expr :=
  if disjunction then .or (.lit (.bool true)) (.unaryPrefix .not (.lit (.bool true)))
  else .and (.lit (.bool false)) (.unaryPrefix .not (.lit (.bool true)))
private def logicalEntry (disjunction : Bool) : CallSpelling :=
  ⟨"#logical", fun _ => some (logicalSource disjunction)⟩
private def logicalBuilt (Γ : Source.Ctx) (disjunction : Bool) : Expr Γ.env Γ.tys .bool :=
  Expr.binary (if disjunction then .or else .and) false
    ⟨.bool disjunction, fun _ => false⟩ ⟨(logicalRight Γ).toR, fun _ => true⟩
/-- Both logical branches require actual Boolean child inference, even for the skipped child. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (disjunction : Bool) :
    (Registered.infer T [logicalEntry disjunction] Γ "#logical" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (logicalBuilt Γ disjunction).mode⟩) =
      some (⟨.bool, logicalBuilt Γ disjunction⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  cases disjunction
  · exact Registered.infer_logical (n := 2) (entry := logicalEntry false)
      (s := logicalSource false) (da := Typed.bool (Γ := Γ) false) (db := logicalRight Γ)
      rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) (fun _ => true) false
  · exact Registered.infer_logical (n := 2) (entry := logicalEntry true)
      (s := logicalSource true) (da := Typed.bool (Γ := Γ) true) (db := logicalRight Γ)
      rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) (fun _ => true) false
/-- The inferred right child remains present even when runtime short-circuiting skips it. -/
example (Γ : Source.Ctx) (disjunction : Bool) :
    (logicalBuilt Γ disjunction).at [1] = some ⟨.bool, ⟨(logicalRight Γ).toR, fun _ => true⟩⟩ := rfl
/-- Both pipelines skip the right child that would time out at the available predecessor fuel. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) (disjunction : Bool) :
    (logicalBuilt Γ disjunction).eval G F 2 = pure (.val (.bool disjunction)) ∧
      (Expr.mk (logicalRight Γ).toR (fun _ => true)).eval G F 1 = halt .timeout := by
  constructor
  · cases disjunction <;> rw [logicalBuilt, Expr.eval_logical G F 1 _ rfl] <;> rfl
  · rfl
/-- A skipped runtime operand still must infer as Boolean at construction time. -/
example (Γ : Source.Ctx) : Typed.inferN 2 Γ (.and (.lit (.bool false)) (Decode.num 1)) = none := rfl
private def notEntry : CallSpelling := ⟨"#not", fun _ => some (.unaryPrefix .not (.lit (.bool true)))⟩
private def notBuilt (Γ : Source.Ctx) : Expr Γ.env Γ.tys .bool :=
  Expr.unary .not false ⟨.bool true, fun _ => true⟩
/-- Registered Boolean negation uses the selected literal child inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.infer T [notEntry] Γ "#not" [] 2 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (notBuilt Γ).mode⟩) =
      some (⟨.bool, notBuilt Γ⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_not (n := 1) (entry := notEntry) (da := Typed.bool (Γ := Γ) true)
    rfl rfl rfl (fun _ => true) (fun _ => true) false
private def bitNotEntry : CallSpelling := ⟨"#bitNot", fun _ => some (.unaryPrefix .bitNot (bitByte 6))⟩
private def bitNotBuilt (Γ : Source.Ctx) : Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Expr.unary .bitNot false ⟨(bitSix Γ).toR, fun _ => true⟩
/-- Registered complement preserves the actual admitted uint8 cast and bits guard. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.infer T [bitNotEntry] Γ "#bitNot" [] 5 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (bitNotBuilt Γ).mode⟩) =
      some (⟨.int IntTy.u8, bitNotBuilt Γ⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_bitNot (n := 4) (entry := bitNotEntry) (da := bitSix Γ)
    rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) false
/-- The cast remains the direct expression child with its complete mode. -/
example (Γ : Source.Ctx) :
    (bitNotBuilt Γ).at [0] = some ⟨.int IntTy.u8, ⟨(bitSix Γ).toR, fun _ => true⟩⟩ :=
  Expr.unary_child _ _ _
/-- Actual unary evaluation computes Boolean not and the uint8 complement under both pipelines. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (notBuilt Γ).eval G F 2 = pure (.val (.bool false)) ∧
      (bitNotBuilt Γ).eval G F 3 = pure (.val (intWrap IntTy.u8 249)) := by
  constructor
  · rw [notBuilt, Expr.eval_unary G F 1]; rfl
  · rw [bitNotBuilt, Expr.eval_unary G F 2]; rfl
/-- Unary execution retains child timeout; wrong operand categories still fail inference. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (notBuilt Γ).eval G F 1 = halt .timeout ∧
      Typed.inferN 2 Γ (.unaryPrefix .not (Decode.num 1)) = none ∧
      Typed.inferN 2 Γ (.unaryPrefix .bitNot (.lit (.bool true))) = none := ⟨rfl, rfl, rfl⟩
private def negCtx (τ : STy) : Source.Ctx :=
  { env := (Syn.unit .nil).env, scope := none, locals := [("x", τ)] }
private def negLocal (τ : STy) : Typed (negCtx τ) (.ident "x") τ :=
  ((Typed.inferN 2 (negCtx τ) (.ident "x")).get (by rfl)).2
private def negI8 : IntTy := ⟨true, 8, by decide⟩
private def negEntry : CallSpelling := ⟨"#neg", fun _ => some (.unaryPrefix .neg (.ident "x"))⟩
private def negBuilt (τ : STy) (checked : Bool) (mode : Mode) : Expr (negCtx τ).env (negCtx τ).tys τ :=
  Expr.unary .neg checked ⟨(negLocal τ).toR, mode⟩
/-- The selected registered signed branch retains its chosen local and complete child mode. -/
example (T : Decode.Tables) (checked : Bool) (mode : Mode) :
    (Registered.infer T [negEntry] (negCtx (.int negI8)) "#neg" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (negBuilt (.int negI8) checked mode).mode⟩) =
      some (⟨.int negI8, negBuilt (.int negI8) checked mode⟩ :
        Σ τ, Expr (negCtx (.int negI8)).env (negCtx (.int negI8)).tys τ) := by
  exact Registered.infer_neg_int (n := 2) (entry := negEntry) (da := negLocal (.int negI8))
    rfl rfl rfl rfl rfl (fun _ => true) mode checked
/-- Fixed negation's selected inference preserves the fixed operand type without conversion. -/
example (T : Decode.Tables) (t : FixTy) (checked : Bool) (mode : Mode) :
    (Registered.infer T [negEntry] (negCtx (.fixed t)) "#neg" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (negBuilt (.fixed t) checked mode).mode⟩) =
      some (⟨.fixed t, negBuilt (.fixed t) checked mode⟩ :
        Σ τ, Expr (negCtx (.fixed t)).env (negCtx (.fixed t)).tys τ) := by
  exact Registered.infer_neg_fixed (n := 2) (entry := negEntry) (da := negLocal (.fixed t))
    rfl rfl rfl rfl (fun _ => true) mode checked
example (τ : STy) (checked : Bool) (mode : Mode) :
    (negBuilt τ checked mode).at [0] = some ⟨τ, ⟨(negLocal τ).toR, mode⟩⟩ := Expr.unary_child _ _ _
/-- Checked signed-minimum negation preserves the complete initial state and arithmetic panic. -/
example (G : Glob (negCtx (.int negI8)).env) (F : Fr)
    (state : Source.St (negCtx (.int negI8)).env) (mode : Mode) :
    ((negBuilt (.int negI8) true mode).eval G F 2).run (.cons (intWrap negI8 (-128)) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap negI8 (-128)) .nil, state)) := rfl
/-- Wrapping the same selected operation returns the signed minimum with unchanged state. -/
example (G : Glob (negCtx (.int negI8)).env) (F : Fr)
    (state : Source.St (negCtx (.int negI8)).env) (mode : Mode) :
    ((negBuilt (.int negI8) false mode).eval G F 2).run (.cons (intWrap negI8 (-128)) .nil, state) =
      (.ok (.val (intWrap negI8 (-128))), (.cons (intWrap negI8 (-128)) .nil, state)) := rfl
/-- The actual registered procedure refuses unsigned negation. -/
example (T : Decode.Tables) :
    Registered.infer T [negEntry] (negCtx (.int IntTy.u8)) "#neg" [] 3 (fun _ => true) = none := rfl
private def negConstantEntry : CallSpelling :=
  ⟨"#negConstant", fun _ => some (.unaryPrefix .neg (Decode.num 1))⟩
/-- Constant negation succeeds before child inference, unlike the procedural signed branch. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [negConstantEntry] Γ "#negConstant" [] 1 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational (Q.ofInt 1).neg, ⟨.const (Q.ofInt 1).neg, mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) ∧ Typed.inferN 0 Γ (Decode.num 1) = none := by
  refine ⟨?_, rfl⟩
  exact Registered.infer_neg_const (n := 0) (entry := negConstantEntry)
    rfl rfl rfl (fun _ => true) mode
/-- The folded rational has no runtime operand, even at deeper queried paths. -/
example {Γ} (q : Q) (mode : Mode) (i : Nat) (suffix : List Nat) :
    (Expr.mk (E := E) (Γ := Γ) (.const q.neg) mode).at (i :: suffix) = none := rfl
/-- One root tick returns the folded rational and preserves the full machine state. -/
example {Γ} (q : Q) (mode : Mode) (G : Glob E) (F : Fr)
    (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.const q.neg) mode).eval G F 1).run (locals, state) =
      (.ok (.const q.neg), (locals, state)) := rfl
/-- Zero fuel still times out before evaluating the folded constant. -/
example {Γ} (q : Q) (mode : Mode) (G : Glob E) (F : Fr) :
    (Expr.mk (Γ := Γ) (.const q.neg) mode).eval G F 0 = halt .timeout := rfl
private def bitNotConstantEntry (a : Syn .expr) : CallSpelling :=
  ⟨"#bitNotConstant", fun _ => some (.unaryPrefix .bitNot a)⟩
/-- Integer constant complement folds before child inference and retains the chosen annotation. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [bitNotConstantEntry (Decode.num 6)] Γ "#bitNotConstant" [] 1
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational (Q.ofInt (-7)), ⟨.const (Q.ofInt (-7)), mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) ∧ Typed.inferN 0 Γ (Decode.num 6) = none := by
  refine ⟨?_, rfl⟩
  exact Registered.infer_bitNot_const (n := 0) (entry := bitNotConstantEntry (Decode.num 6))
    rfl rfl rfl rfl (fun _ => true) mode
/-- The rational result has no runtime operand and preserves the entire state under both pipelines. -/
example {Γ} (mode : Mode) (G : Glob E) (F : Fr)
    (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    (Expr.mk (E := E) (Γ := Γ) (.const (Q.ofInt (-7))) mode).at [0] = none ∧
      ((Expr.mk (.const (Q.ofInt (-7))) mode).eval G F 1).run (locals, state) =
        (.ok (.const (Q.ofInt (-7))), (locals, state)) := ⟨rfl, rfl⟩
/-- A nonintegral constant is not admitted by either constant folding or the procedural bits guard. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    let half := Syn.mulDivMod .div (Decode.num 1) (Decode.num 2)
    half.const.isSome = true ∧ (half.const.bind Q.int?) = none ∧
      Registered.infer T [bitNotConstantEntry half] Γ "#bitNotConstant" [] 3
        (fun _ => true) = none := ⟨rfl, rfl, rfl⟩
private def divisionConstantEntry (divisor : Nat) : CallSpelling :=
  ⟨"#divisionConstant", fun _ => some (.mulDivMod .div (Decode.num 1) (Decode.num divisor))⟩
private def positiveHalf : Q := ⟨1, 2, by decide⟩
/-- Registered rational division succeeds with only parent inference fuel and no child derivations. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [divisionConstantEntry 2] Γ "#divisionConstant" [] 1
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational positiveHalf, ⟨.const positiveHalf, mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) ∧ Typed.inferN 0 Γ (Decode.num 2) = none := by
  refine ⟨?_, rfl⟩
  exact Registered.infer_div_const (n := 0) (entry := divisionConstantEntry 2)
    (quotient := positiveHalf) rfl rfl rfl rfl rfl rfl (fun _ => true) mode
/-- The nonintegral result remains a rational leaf and retains the entire machine state. -/
example {Γ} (mode : Mode) (G : Glob E) (F : Fr)
    (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    (Expr.mk (E := E) (Γ := Γ) (.const positiveHalf) mode).at [1] = none ∧
      ((Expr.mk (.const positiveHalf) mode).eval G F 1).run (locals, state) =
        (.ok (.const positiveHalf), (locals, state)) := ⟨rfl, rfl⟩
/-- Zero division fails constant evaluation and actual registered inference; it is not rounded. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Syn.mulDivMod .div (Decode.num 1) (Decode.num 0)).const = none ∧
      Registered.infer T [divisionConstantEntry 0] Γ "#divisionConstant" [] 3
        (fun _ => true) = none := ⟨rfl, rfl⟩
private def powerConstantEntry (base : Nat) (exponent : Syn .expr) : CallSpelling :=
  ⟨"#powerConstant", fun _ => some (.exp (Decode.num base) exponent)⟩
/-- Negative integral exponents are folded as rational reciprocals before child inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    let exponent := Syn.unaryPrefix .neg (Decode.num 1)
    (Registered.infer T [powerConstantEntry 2 exponent] Γ "#powerConstant" [] 1
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational positiveHalf, ⟨.const positiveHalf, mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) ∧ Typed.inferN 0 Γ exponent = none := by
  refine ⟨?_, rfl⟩
  exact Registered.infer_pow_const (n := 0)
    (entry := powerConstantEntry 2 (.unaryPrefix .neg (Decode.num 1)))
    rfl rfl rfl rfl rfl rfl (fun _ => true) mode
/-- The selected power's rational leaf has no operand query and evaluates at one root tick. -/
example {Γ} (mode : Mode) (G : Glob E) (F : Fr) :
    (Expr.mk (E := E) (Γ := Γ) (.const positiveHalf) mode).at [0] = none ∧
      (Expr.mk (Γ := Γ) (.const positiveHalf) mode).eval G F 1 = pure (.const positiveHalf) := ⟨rfl, rfl⟩
/-- Zero with a negative exponent and a nonintegral exponent are refused by actual registered inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    Registered.infer T [powerConstantEntry 0 (.unaryPrefix .neg (Decode.num 1))]
      Γ "#powerConstant" [] 3 (fun _ => true) = none ∧
      Registered.infer T [powerConstantEntry 2 (.mulDivMod .div (Decode.num 1) (Decode.num 2))]
        Γ "#powerConstant" [] 3 (fun _ => true) = none := ⟨rfl, rfl⟩
private def remainderConstantEntry (a b : Syn .expr) : CallSpelling :=
  ⟨"#remainderConstant", fun _ => some (.mulDivMod .mod a b)⟩
/-- Signed constant remainder truncates toward zero rather than taking a floor quotient. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [remainderConstantEntry (.unaryPrefix .neg (Decode.num 5)) (Decode.num 2)]
      Γ "#remainderConstant" [] 1 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational (Q.ofInt (-1)), ⟨.const (Q.ofInt (-1)), mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_mod_const (n := 0)
    (entry := remainderConstantEntry (.unaryPrefix .neg (Decode.num 5)) (Decode.num 2))
    (remainder := Q.ofInt (-1)) rfl rfl rfl rfl rfl rfl (fun _ => true) mode
/-- Fractional constant remainder is retained as a rational result before any child inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [remainderConstantEntry
      (.mulDivMod .div (Decode.num 5) (Decode.num 2)) (Decode.num 1)]
      Γ "#remainderConstant" [] 1 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational positiveHalf, ⟨.const positiveHalf, mode⟩⟩ :
        Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_mod_const (n := 0)
    (entry := remainderConstantEntry (.mulDivMod .div (Decode.num 5) (Decode.num 2)) (Decode.num 1))
    (remainder := positiveHalf) rfl rfl rfl rfl rfl rfl (fun _ => true) mode
/-- A zero divisor remains refused by the actual registered remainder procedure. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    Registered.infer T [remainderConstantEntry (Decode.num 5) (Decode.num 0)]
      Γ "#remainderConstant" [] 3 (fun _ => true) = none := rfl
private def halfSource : Syn .expr := .mulDivMod .div (Decode.num 1) (Decode.num 2)
private def sumConstantEntry (subtract : Bool) : CallSpelling :=
  ⟨"#sumConstant", fun _ => some (.addSub (if subtract then .sub else .add) halfSource halfSource)⟩
/-- Both rational sum branches reduce their intermediate denominators before registered inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (subtract : Bool) (mode : Mode) :
    let result := Q.ofInt (if subtract then 0 else 1)
    (Registered.infer T [sumConstantEntry subtract] Γ "#sumConstant" [] 1
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_addSub_const (n := 0) (entry := sumConstantEntry subtract)
    subtract rfl rfl rfl rfl _ (fun _ => true) mode
  cases subtract <;> rfl
private def productConstantEntry : CallSpelling :=
  ⟨"#productConstant", fun _ => some (.mulDivMod .mul halfSource (Decode.num 2))⟩
/-- Rational multiplication constructs the reduced result without spending child inference fuel. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Registered.infer T [productConstantEntry] Γ "#productConstant" [] 1
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational (Q.ofInt 1), ⟨.const (Q.ofInt 1), mode⟩⟩ : Σ τ, Expr Γ.env Γ.tys τ) ∧
      Typed.inferN 0 Γ halfSource = none := by
  refine ⟨?_, rfl⟩
  exact Registered.infer_mul_const (n := 0) (entry := productConstantEntry)
    rfl rfl rfl rfl rfl (fun _ => true) mode
/-- The actual power-size estimate refuses a large exponent before constructing its result. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Q.ofInt 65536).pow 257 = none ∧
      (Syn.exp (Decode.num 65536) (Decode.num 257)).const = none ∧
      Registered.infer T [powerConstantEntry 65536 (Decode.num 257)] Γ "#powerConstant" [] 3
        (fun _ => true) = none := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  · have hc : (Syn.exp (Decode.num 65536) (Decode.num 257)).const = none := by decide +kernel
    have hn : Typed.inferN 3 Γ (.exp (Decode.num 65536) (Decode.num 257)) = none := by
      rw [ArithmeticInference.inferN_bin rfl, ArithmeticInference.tryConst_none hc]
      rfl
    have hi : (Registered.infer T [powerConstantEntry 65536 (Decode.num 257)] Γ
        "#powerConstant" [] 3 (fun _ => true)).isSome = false := by
      rw [Registered.infer_isSome]
      change (Typed.inferN 3 Γ (.exp (Decode.num 65536) (Decode.num 257))).isSome = false
      rw [hn]; rfl
    cases he : Registered.infer T [powerConstantEntry 65536 (Decode.num 257)] Γ
      "#powerConstant" [] 3 (fun _ => true) <;> simp_all
/-- The same exponent is admitted for zero by the actual kernel shortcut, not a blanket bound. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (mode : Mode) :
    (Q.ofInt 0).pow 257 = some (Q.ofInt 0) ∧
      (Registered.infer T [powerConstantEntry 0 (Decode.num 257)] Γ "#powerConstant" [] 1
        (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
        some (⟨.rational (Q.ofInt 0), ⟨.const (Q.ofInt 0), mode⟩⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  have power : (Q.ofInt 0).pow 257 = some (Q.ofInt 0) := by decide +kernel
  refine ⟨power, ?_⟩
  exact Registered.infer_pow_const (n := 0) (entry := powerConstantEntry 0 (Decode.num 257))
    rfl rfl rfl rfl rfl power (fun _ => true) mode
private def parenEntry : CallSpelling :=
  ⟨"#paren", fun _ => some (.tuple (.some (.ident "x")) .nil)⟩
/-- Registered parentheses preserve the complete selected child's mode, including every suffix. -/
example (T : Decode.Tables) (τ : STy) (mode : Mode) :
    (Registered.infer T [parenEntry] (negCtx τ) "#paren" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨τ, ⟨(negLocal τ).toR, mode⟩⟩ : Σ σ, Expr (negCtx τ).env (negCtx τ).tys σ) := by
  exact Registered.infer_paren (n := 2) (entry := parenEntry) (child := negLocal τ)
    rfl rfl rfl rfl (fun _ => true) mode
private def parenChosen (T : Decode.Tables) (mode : Mode) :=
  ((Registered.infer T [parenEntry] (negCtx (.int IntTy.u8)) "#paren" [] 3
    (fun _ => true)).get (by rfl)).2.val.annotate mode
/-- The actual chosen parent is the local leaf, with no synthetic expression slot for parentheses. -/
example (T : Decode.Tables) (mode : Mode) (i : Nat) (suffix : List Nat) :
    parenChosen T mode = (⟨(negLocal (.int IntTy.u8)).toR, mode⟩ :
      Expr (negCtx (.int IntTy.u8)).env (negCtx (.int IntTy.u8)).tys (.int IntTy.u8)) ∧
      (parenChosen T mode).at (i :: suffix) = none := ⟨rfl, rfl⟩
/-- Erased parentheses add no runtime tick and preserve the complete local-read state. -/
example (T : Decode.Tables) (mode : Mode) (G : Glob (negCtx (.int IntTy.u8)).env) (F : Fr)
    (state : Source.St (negCtx (.int IntTy.u8)).env) :
    ((parenChosen T mode).eval G F 1).run (.cons (intWrap IntTy.u8 7) .nil, state) =
      (.ok (.val (intWrap IntTy.u8 7)), (.cons (intWrap IntTy.u8 7) .nil, state)) := rfl
private def parenLiteral (hex : Bool) : Syn .expr :=
  if hex then .lit (.num (.hex [10, 11] false)) else Decode.num 1
private def parenLiteralEntry (hex : Bool) : CallSpelling :=
  ⟨"#parenLiteral", fun _ => some (.tuple (.some (parenLiteral hex)) .nil)⟩
private def parenLiteralChild (Γ : Source.Ctx) (hex : Bool) :=
  (Typed.inferN 1 Γ (parenLiteral hex)).get (by cases hex <;> rfl)
/-- Both constant-first and hexadecimal-guard branches preserve the actual selected child and full mode. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (hex : Bool) (mode : Mode) :
    let child := parenLiteralChild Γ hex
    (Registered.infer T [parenLiteralEntry hex] Γ "#parenLiteral" [] 2 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨child.1, ⟨child.2.toR, mode⟩⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_paren_selected (n := 1) (entry := parenLiteralEntry hex)
    (child := (parenLiteralChild Γ hex).2) rfl rfl _ (fun _ => true) mode
  cases hex <;> rfl
/-- A present constant does not bypass the hexadecimal guard or its child inference fuel. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (parenLiteral true).const.isSome = true ∧
      Registered.infer T [parenLiteralEntry true] Γ "#parenLiteral" [] 1 (fun _ => true) = none ∧
      ((Registered.infer T [parenLiteralEntry true] Γ "#parenLiteral" [] 2 (fun _ => true)).map
        fun ⟨τ, _⟩ => τ) = some (.hexConst (Q.ofInt 171) 1) ∧
      ((Registered.infer T [parenLiteralEntry false] Γ "#parenLiteral" [] 1 (fun _ => true)).map
        fun ⟨τ, _⟩ => τ) = some (.rational (Q.ofInt 1)) := ⟨rfl, rfl, rfl, rfl⟩
private def tupleTailSource : Syn (.list (.opt .expr)) := .cons (.some (.lit (.bool false))) .nil
private def tupleTail (Γ : Source.Ctx) :=
  ((Source.TypedSlots.inferN 2 Γ tupleTailSource).get (by rfl)).2
private def tupleEntry : CallSpelling :=
  ⟨"#tuple", fun _ => some (.tuple (.some (.lit (.bool true))) tupleTailSource)⟩
private def tupleBuilt (Γ : Source.Ctx) (headMode tailMode : Mode) :=
  Expr.tuple false (Args.cons
    ((Expr.mk (Γ := Γ.tys) (.bool true) headMode).convert true Source.mobile_conv)
    ⟨(tupleTail Γ).toR, tailMode⟩)
/-- Registered tuple inference constructs actual mobile conversions and retains independent component modes. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (headMode tailMode : Mode) :
    (Registered.infer T [tupleEntry] Γ "#tuple" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (tupleBuilt Γ headMode tailMode).mode⟩) =
      some (⟨_, tupleBuilt Γ headMode tailMode⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_tuple (n := 2) (entry := tupleEntry)
    (head := Typed.bool true) (tail := tupleTail Γ) rfl rfl rfl rfl
    (fun _ => true) headMode tailMode true false
/-- The first original value is below the actual mobile conversion and argument helper. -/
example (Γ : Source.Ctx) (headMode tailMode : Mode) :
    (tupleBuilt Γ headMode tailMode).at [0, 0, 0] = some ⟨.bool, ⟨.bool true, headMode⟩⟩ := rfl
/-- The complete tuple action returns both components under either pipeline. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (tupleBuilt Γ (fun _ => true) (fun _ => true)).eval G F 5 =
      pure (.tuple (.cons (.val (.bool true)) (.cons (.val (.bool false)) .nil))) := rfl
private def twoSlots (Γ : Source.Ctx) : Source.TypedSlots Γ
    (.cons (.some (.lit (.bool true))) tupleTailSource) [.bool, .bool] :=
  .cons (.bool true) (tupleTail Γ)
/-- Recursively installed modes preserve the second original expression through the list and conversion. -/
example (Γ : Source.Ctx) (ambient : Bool) (modes : Nat → Mode) :
    (annotateSlots (twoSlots Γ) ambient modes).term = (twoSlots Γ).toR ∧
      (annotateSlots (twoSlots Γ) ambient modes).at [1, 0, 0] =
        some ⟨.bool, ⟨.bool false, modes 1⟩⟩ := by
  refine ⟨annotateSlots_term _ _ _, ?_⟩
  change (annotateSlots (.cons (.bool true) (tupleTail Γ)) ambient modes).at (1 :: [0, 0]) = _
  rw [annotateSlots_tail]
  exact annotateSlots_head (.bool false) .nil ambient (fun i => modes (i + 1))
/-- Tuple assembly exposes both original component modes below their actual conversions. -/
example (Γ : Source.Ctx) (modes : Nat → Mode) :
    (Expr.tuple false (annotateSlots (twoSlots Γ) true modes)).at [0, 0, 0] =
      some ⟨.bool, ⟨.bool true, modes 0⟩⟩ ∧
    (Expr.tuple false (annotateSlots (twoSlots Γ) true modes)).at [0, 1, 0, 0] =
      some ⟨.bool, ⟨.bool false, modes 1⟩⟩ := by
  constructor
  · exact annotateSlots_head (.bool true) (tupleTail Γ) true modes
  · change (annotateSlots (.cons (.bool true) (tupleTail Γ)) true modes).at (1 :: [0, 0]) = _
    rw [annotateSlots_tail]
    exact annotateSlots_head (.bool false) .nil true (fun i => modes (i + 1))
/-- The selected registered tuple uses the recursive component-mode constructor directly. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (modes : Nat → Mode) (ambient checked : Bool) :
    let built := Expr.tuple checked (annotateSlots (twoSlots Γ) ambient modes)
    (Registered.infer T [tupleEntry] Γ "#tuple" [] 3 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨_, built⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_tuple_components (n := 2) (entry := tupleEntry)
    (head := Typed.bool true) (tail := tupleTail Γ) rfl rfl rfl rfl
    (fun _ => true) modes ambient checked
/-- Independent component modes survive evaluation through the converted helper list. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) (modes : Nat → Mode) (ambient checked : Bool) :
    (Expr.tuple checked (annotateSlots (twoSlots Γ) ambient modes)).eval G F 5 =
      pure (.tuple (.cons (.val (.bool true)) (.cons (.val (.bool false)) .nil))) := rfl
/-- Descendant queries retain the first component's entire mode, including missing paths. -/
example {Γ : Source.Ctx} {a s τ τs} (first : Typed Γ a τ)
    (rest : Source.TypedSlots Γ s τs) (modes : Nat → Mode) (ambient checked : Bool) (path : List Nat) :
    (Expr.tuple checked (annotateSlots (.cons first rest) ambient modes)).at (0 :: 0 :: 0 :: path) =
      (Expr.mk first.toR (modes 0)).at path :=
  annotateSlots_head_at first rest ambient modes path
/-- The second component retains descendants after crossing the actual tail helper. -/
example {Γ : Source.Ctx} {a b s τ σ τs} (first : Typed Γ a τ) (second : Typed Γ b σ)
    (rest : Source.TypedSlots Γ s τs) (modes : Nat → Mode) (ambient checked : Bool) (path : List Nat) :
    (Expr.tuple checked (annotateSlots (.cons first (.cons second rest)) ambient modes)).at
        (0 :: 1 :: 0 :: 0 :: path) = (Expr.mk second.toR (modes 1)).at path := by
  change (annotateSlots (.cons first (.cons second rest)) ambient modes).at (1 :: 0 :: 0 :: path) = _
  rw [annotateSlots_tail]
  exact annotateSlots_head_at second rest ambient (fun i => modes (i + 1)) path
private def tupleSub : Syn .expr := .addSub .sub (bitByte 1) (bitByte 255)
private def tupleSubHead (Γ : Source.Ctx) : Typed Γ tupleSub (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ tupleSub).get (by rfl)).2
private def tupleSubEntry : CallSpelling :=
  ⟨"#tupleSub", fun _ => some (.tuple (.some tupleSub) tupleTailSource)⟩
private def tupleSubBuilt (Γ : Source.Ctx) (checked : Bool) :=
  Expr.tuple false (annotateSlots (.cons (tupleSubHead Γ) (tupleTail Γ)) true
    (fun i _ => if i = 0 then checked else true))
/-- Actual registered inference joins an arithmetic component to the recursively annotated tuple. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    (Registered.infer T [tupleSubEntry] Γ "#tupleSub" [] 5 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (tupleSubBuilt Γ checked).mode⟩) =
      some (⟨_, tupleSubBuilt Γ checked⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_tuple_components (n := 4) (entry := tupleSubEntry)
    (head := tupleSubHead Γ) (tail := tupleTail Γ) rfl rfl rfl rfl
    (fun _ => true) (fun i _ => if i = 0 then checked else true) true false
/-- The checked component panics despite the unchecked tuple root and the intervening conversion. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (tupleSubBuilt Γ true).eval G F 9 = Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Changing only the component mode retains the conversion and yields the complete wrapped pair. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (tupleSubBuilt Γ false).eval G F 9 =
      pure (.tuple (.cons (.val (intWrap IntTy.u8 2)) (.cons (.val (.bool false)) .nil))) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
private def tupleDivZero : Syn .expr := .mulDivMod .div (bitByte 1) (bitByte 0)
private def tupleFailureTail (Γ : Source.Ctx) :=
  ((Source.TypedSlots.inferN 5 Γ (.cons (.some tupleDivZero) .nil)).get (by rfl)).2
private def tupleFailureEntry : CallSpelling :=
  ⟨"#tupleFailure", fun _ => some (.tuple (.some tupleSub) (.cons (.some tupleDivZero) .nil))⟩
private def tupleFailureBuilt (Γ : Source.Ctx) (checked : Bool) :=
  Expr.tuple false (annotateSlots (.cons (tupleSubHead Γ) (tupleFailureTail Γ)) true
    (fun i _ => if i = 0 then checked else true))
/-- Both potentially failing components are admitted by actual registered tuple inference. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    (Registered.infer T [tupleFailureEntry] Γ "#tupleFailure" [] 6 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (tupleFailureBuilt Γ checked).mode⟩) =
      some (⟨_, tupleFailureBuilt Γ checked⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  exact Registered.infer_tuple_components (n := 5) (entry := tupleFailureEntry)
    (head := tupleSubHead Γ) (tail := tupleFailureTail Γ) rfl rfl rfl rfl
    (fun _ => true) (fun i _ => if i = 0 then checked else true) true false
/-- The first checked component fails before the distinct second-component division failure. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (tupleFailureBuilt Γ true).eval G F 10 = Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Wrapping the first component reaches the second component and retains its division failure. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    (tupleFailureBuilt Γ false).eval G F 10 = Source.EM.lift (Source.panic .divZero) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Argument occurrence composition preserves arbitrary suffix modes and absent descendants. -/
example {E : Source.Env} {Γ : Source.RCtx} {τs σ} (args : Decode.AnnotatedExpr.Args E Γ τs) (child : Expr E Γ σ)
    (stem suffix : List Nat) (found : args.at stem = some ⟨σ, child⟩) :
    args.at (stem ++ suffix) = child.at suffix := Args.at_after found suffix
/-- The selected original slot component can be followed through any of its descendants. -/
example {Γ : Source.Ctx} {a s τ τs} (first : Typed Γ a τ) (rest : Source.TypedSlots Γ s τs)
    (ambient : Bool) (modes : Nat → Mode) (suffix : List Nat) :
    (annotateSlots (.cons first rest) ambient modes).at ([0, 0] ++ suffix) =
      (Expr.mk first.toR (modes 0)).at suffix :=
  Args.at_after (annotateSlots_head first rest ambient modes) suffix
/-- A tuple helper path may cross conversions without changing an established raw placement. -/
example {e E Δ τs σ ρ} {raw : Tree e} {parent : Expr E Δ σ} {child : Expr E Δ ρ}
    (args : Decode.AnnotatedExpr.Args E Δ τs) (checked : Bool) (path : List Nat)
    (found : args.at path = some ⟨σ, parent⟩) (inner : Placement raw parent child) :
    ∃ placed : Placement raw (Expr.tuple checked args) child,
      placed.path = 0 :: (path ++ inner.path) ∧ placed.rawPath = inner.rawPath ∧
        (⟨placed.original, placed.tree⟩ : Σ original, Tree original) = ⟨inner.original, inner.tree⟩ := by
  have paths := inner.liftTuple_paths args checked path found
  exact ⟨inner.liftTuple args checked path found, paths.1, paths.2.1, rfl⟩
private def tupleRaw : RawExpr := .tuple [.bool true, .bool false]
private def tupleOriginEntry : CallSpelling := ⟨"#tupleOrigin", fun
  | [.tuple [.bool a, .bool b]] => some (.tuple (.some (.lit (.bool a))) (.cons (.some (.lit (.bool b))) .nil))
  | _ => none⟩
private def tupleOriginChosen (T : Decode.Tables) (Γ : Source.Ctx) :=
  (Registered.inferSyntax T [tupleOriginEntry] Γ "#tupleOrigin" [tupleRaw] 3 true).get (by rfl)
private def tupleOriginArgs (Γ : Source.Ctx) := annotateSlots (twoSlots Γ) true (fun _ _ => true)
/-- Actual selected registered syntax supplies the tuple carrier used for placement lifting. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (tupleOriginChosen T Γ).2.val.annotate (Expr.tuple true (tupleOriginArgs Γ)).mode =
      Expr.tuple true (tupleOriginArgs Γ) := rfl
private def tupleOriginHead (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (tupleOriginChosen T Γ).2.val.provenance
      (Expr.mk (.bool true) (fun _ => true) : Expr Γ.env Γ.tys .bool)
      (Expr.mk (.bool true) (fun _ => true) : Expr Γ.env Γ.tys .bool) where
  path := []
  occurrence := rfl
  rawPath := [0, 0]
  original := .bool true
  tree := Tree.fromRaw true (.bool true)
  origin := by
    rw [(tupleOriginChosen T Γ).2.property.2]
    calc
      _ = (Tree.fromRaw true tupleRaw).at [0] := Tree.fromRaw_at_child true (i := 0) rfl [0]
      _ = some ⟨.bool true, Tree.fromRaw true (.bool true)⟩ := Tree.fromRaw_at_child true (i := 0) rfl []
  checked := (Tree.checked_fromRaw true (.bool true)).symm
/-- The selected original Boolean survives the tuple helper and actual mobile conversion. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ∃ placed : Placement (tupleOriginChosen T Γ).2.val.provenance
        (Expr.tuple true (tupleOriginArgs Γ)) (Expr.mk (.bool true) (fun _ => true)),
      placed.path = [0, 0, 0] ∧ placed.rawPath = [0, 0] := by
  let placed := (tupleOriginHead T Γ).liftTuple (tupleOriginArgs Γ) true [0, 0]
    (annotateSlots_head (.bool true) (tupleTail Γ) true (fun _ _ => true))
  exact ⟨placed, rfl, rfl⟩
/-- Actual inferred arithmetic slots inherit complete Source behavior at every horizon and in either order. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    let slots := Source.TypedSlots.cons (tupleSubHead Γ) (tupleFailureTail Γ)
    (annotateSlots slots F.checked (fun _ _ => F.checked)).eval G F n plan known reverse =
      (if reverse then Source.evalArgsRev G F n slots.toR plan known
       else Source.evalArgs G F n slots.toR plan known) :=
  annotateSlots_eval_inherit _ G F n plan known reverse
/-- The inferred arithmetic tuple retains the full Source action at zero and positive fuel alike. -/
example (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    let slots := Source.TypedSlots.cons (tupleSubHead Γ) (tupleFailureTail Γ)
    (Expr.tuple F.checked (annotateSlots slots F.checked (fun _ _ => F.checked))).eval G F n plan known =
      Source.evalE G F n (.tuple slots.toR) plan known :=
  annotateSlots_tuple_eval_inherit _ G F n plan known
/-- Actual arithmetic tuple inference and complete evaluation agreement use the same assembled term. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Glob Γ.env) (F : Fr) :
    let slots := Source.TypedSlots.cons (tupleSubHead Γ) (tupleFailureTail Γ)
    let built := Expr.tuple F.checked (annotateSlots slots F.checked (fun _ _ => F.checked))
    (Registered.infer T [tupleFailureEntry] Γ "#tupleFailure" [] 6 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
        some (⟨_, built⟩ : Σ τ, Expr Γ.env Γ.tys τ) ∧
      ∀ (fuel : Nat) (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F fuel plan known = Source.evalE G F fuel (.tuple slots.toR) plan known :=
  Registered.infer_tuple_inherit (n := 5) (entry := tupleFailureEntry)
    (head := tupleSubHead Γ) (tail := tupleFailureTail Γ) rfl rfl rfl rfl (fun _ => true) G F
/-- Real head and nil-tail inference install an independently supplied complete component mode. -/
example (Γ : Source.Ctx) (ambient : Bool) (modes : Nat → Mode) :
    (Source.TypedSlots.inferN 2 Γ (.cons (.some (.lit (.bool true))) .nil)).map
      (fun ⟨types, slots⟩ => ⟨types, annotateSlots slots ambient modes⟩) =
        some (⟨[.bool], annotateSlots (.cons (Typed.bool true) .nil) ambient modes⟩ :
          Σ types, Decode.AnnotatedExpr.Args Γ.env Γ.tys (types.map STy.mobile)) :=
  annotateSlots_infer_cons (n := 1) rfl rfl ambient modes
/-- Helper fuel and omitted-slot refusals are retained by the actual slot inference procedure. -/
example (Γ : Source.Ctx) (n : Nat) :
    Source.TypedSlots.inferN 0 Γ (.nil) = none ∧
      Source.TypedSlots.inferN 1 Γ (.cons (.some (.lit (.bool true))) .nil) = none ∧
      Source.TypedSlots.inferN n Γ (.cons .none .nil) = none := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩
/-- Actual two-slot success yields both exact predecessor derivations without an assumed decomposition. -/
example (Γ : Source.Ctx) :
    ∃ (head : (τ : STy) × Typed Γ (.lit (.bool true)) τ)
      (tail : (types : List STy) × Source.TypedSlots Γ tupleTailSource types),
      Typed.inferN 2 Γ (.lit (.bool true)) = some head ∧
        Source.TypedSlots.inferN 2 Γ tupleTailSource = some tail ∧
        (⟨[.bool, .bool], twoSlots Γ⟩ : (types : List STy) ×
          Source.TypedSlots Γ (.cons (.some (.lit (.bool true))) tupleTailSource) types) =
          ⟨head.1 :: tail.1, .cons head.2 tail.2⟩ :=
  (slots_infer_cons_iff (n := 2) ⟨[.bool, .bool], twoSlots Γ⟩).mp rfl
private def tupleSelected (Γ : Source.Ctx) :=
  (Typed.inferN 3 Γ (.tuple (.some (.lit (.bool true))) tupleTailSource)).get (by rfl)
/-- Concrete tuple success recovers the exact selected head, nonempty tail and parent derivation. -/
example (Γ : Source.Ctx) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ (.lit (.bool true)) τ)
      (tail : Source.TypedSlots Γ tupleTailSource (σ :: σs)),
      Typed.inferN 2 Γ (.lit (.bool true)) = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN 2 Γ tupleTailSource = some ⟨σ :: σs, tail⟩ ∧
        tupleSelected Γ = ⟨_, .tuple head tail (List.cons_ne_nil σ σs)⟩ :=
  tuple_infer_success (n := 2) (result := tupleSelected Γ) rfl
/-- Computed tuple success assembles independently supplied complete modes on its exact chosen carrier. -/
example (Γ : Source.Ctx) (ambient checked : Bool) (modes : Nat → Mode) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ (.lit (.bool true)) τ)
      (tail : Source.TypedSlots Γ tupleTailSource (σ :: σs)),
      Typed.inferN 2 Γ (.lit (.bool true)) = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN 2 Γ tupleTailSource = some ⟨σ :: σs, tail⟩ ∧
        let built := Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)
        (⟨(tupleSelected Γ).1, ⟨(tupleSelected Γ).2.toR, built.mode⟩⟩ : Σ type, Expr Γ.env Γ.tys type) =
          ⟨_, built⟩ :=
  tuple_infer_assembled (n := 2) (result := tupleSelected Γ) rfl ambient checked modes
/-- The actual registered inference record supplies the receipt for recovering its tuple carrier. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (ambient checked : Bool) (modes : Nat → Mode) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ (.lit (.bool true)) τ)
      (tail : Source.TypedSlots Γ tupleTailSource (σ :: σs)),
      Typed.inferN 2 Γ (.lit (.bool true)) = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN 2 Γ tupleTailSource = some ⟨σ :: σs, tail⟩ ∧
        let built := Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)
        (⟨(tupleOriginChosen T Γ).1, (tupleOriginChosen T Γ).2.val.annotate built.mode⟩ :
          Σ type, Expr Γ.env Γ.tys type) = ⟨_, built⟩ :=
  Registered.tuple_assembled (n := 2) (tupleOriginChosen T Γ).2.val rfl
    (tupleOriginChosen T Γ).2.property.1 ambient checked modes
private def tupleWriteSource : Syn .expr := .assign .assign (.ident "x") (.lit (.bool true))
private def tupleReadTail := (.cons (.some (.ident "x")) .nil : Syn (.list (.opt .expr)))
private def tupleWriteHead : Typed (negCtx .bool) tupleWriteSource .bool :=
  ((Typed.inferN 3 (negCtx .bool) tupleWriteSource).get (by rfl)).2
private def tupleReadSlots :=
  ((Source.TypedSlots.inferN 3 (negCtx .bool) tupleReadTail).get (by rfl)).2
private def tupleWriteEntry : CallSpelling :=
  ⟨"#tupleWrite", fun _ => some (.tuple (.some tupleWriteSource) tupleReadTail)⟩
private def tupleWriteBuilt :=
  Expr.tuple false (annotateSlots (.cons tupleWriteHead tupleReadSlots) true (fun _ _ => true))
/-- The stateful tuple is admitted by actual registered head and tail inference. -/
example (T : Decode.Tables) :
    (Registered.infer T [tupleWriteEntry] (negCtx .bool) "#tupleWrite" [] 4 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate tupleWriteBuilt.mode⟩) =
        some (⟨_, tupleWriteBuilt⟩ : Σ type, Expr (negCtx .bool).env (negCtx .bool).tys type) :=
  Registered.infer_tuple_components (n := 3) (entry := tupleWriteEntry)
    (head := tupleWriteHead) (tail := tupleReadSlots) rfl rfl rfl rfl
    (fun _ => true) (fun _ _ => true) true false
/-- The second component sees the first component's write; complete locals and other state are retained. -/
example (G : Glob (negCtx .bool).env) (F : Fr) (state : Source.St (negCtx .bool).env) :
    (tupleWriteBuilt.eval G F 9).run (.cons (.bool false) .nil, state) =
      (.ok (.tuple (.cons (.val (.bool true)) (.cons (.val (.bool true)) .nil))),
        (.cons (.bool true) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
private def tupleWriteFailureEntry : CallSpelling :=
  ⟨"#tupleWriteFailure", fun _ =>
    some (.tuple (.some tupleWriteSource) (.cons (.some tupleDivZero) .nil))⟩
private def tupleWriteFailureBuilt :=
  Expr.tuple false (annotateSlots
    (.cons tupleWriteHead (tupleFailureTail (negCtx .bool))) true (fun _ _ => true))
/-- Actual registered inference admits the write followed by the potentially failing division. -/
example (T : Decode.Tables) :
    (Registered.infer T [tupleWriteFailureEntry] (negCtx .bool) "#tupleWriteFailure" [] 6
      (fun _ => true)).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate tupleWriteFailureBuilt.mode⟩) =
        some (⟨_, tupleWriteFailureBuilt⟩ : Σ type, Expr (negCtx .bool).env (negCtx .bool).tys type) :=
  Registered.infer_tuple_components (n := 5) (entry := tupleWriteFailureEntry)
    (head := tupleWriteHead) (tail := tupleFailureTail (negCtx .bool)) rfl rfl rfl rfl
    (fun _ => true) (fun _ _ => true) true false
/-- The later panic retains the earlier local write in this EM result, under both pipelines. -/
example (G : Glob (negCtx .bool).env) (F : Fr) (state : Source.St (negCtx .bool).env) :
    (tupleWriteFailureBuilt.eval G F 10).run (.cons (.bool false) .nil, state) =
      (.error (.revert (panicData .divZero)), (.cons (.bool true) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Mode choices outside the two actual tuple components cannot change their assembled annotation. -/
example (Γ : Source.Ctx) (ambient : Bool) (modes unused : Nat → Mode) :
    annotateSlots (twoSlots Γ) ambient (fun i => if i < 2 then modes i else unused i) =
      annotateSlots (twoSlots Γ) ambient modes := by
  apply annotateSlots_modes_congr
  intro i hi
  exact if_pos hi
/-- Equality of a two-component assembly recovers every descendant flag of its second component. -/
example (Γ : Source.Ctx) (ambient : Bool) (left right : Nat → Mode) (path : List Nat)
    (same : annotateSlots (twoSlots Γ) ambient left = annotateSlots (twoSlots Γ) ambient right) :
    left 1 path = right 1 path := by
  have agree := (annotateSlots_eq_iff (twoSlots Γ) ambient left right).mp same
  exact congrFun (agree 1 (by decide)) path
end Comparison

section NormalizeModes
/-- A wrapping and a checked argument under a builtin modular spelling. -/
private def mixedModular : RawExpr :=
  .call "addmod" [.binop .addW (.num 1) (.name "x"), .binop .add (.name "y") (.num 2), .num 7]
private theorem mixedFree : namedFree mixedModular = true := by
  simp [mixedModular, namedFree, children, RawExpr.parts]
/-- The actual normalizer rewrites the registered spelling and keeps each child's own mode:
the wrapping operand stays unchecked under a checked ambient, its sibling stays checked. -/
example : ∃ out, mixedModular.orderNamed [] = .ok out ∧
    out = .modular .addmod (.binop .addW (.num 1) (.name "x"))
      (.binop .add (.name "y") (.num 2)) (.num 7) ∧
    (Tree.fromRaw true out).mode true [] = true ∧
    (Tree.fromRaw true out).mode true [0] = false ∧
    (Tree.fromRaw true out).mode true [1] = true := by
  refine ⟨_, rfl, rfl, ?_⟩
  rw [orderNamed_fromRaw_mode (funs := []) true true mixedFree rfl]
  simp [Tree.mode, Tree.at, Tree.checked_fromRaw, Tree.child_fromRaw, mixedModular, children,
    RawExpr.parts, rootMode]
/-- A declared function named `addmod` keeps its registered call, and the wrapping slot its flag. -/
example : mixedModular.orderNamed [("addmod", { params := [], body := [] })] = .ok mixedModular ∧
    (Tree.fromRaw true mixedModular).mode true [0] = false := by
  refine ⟨rfl, ?_⟩
  simp [Tree.mode, Tree.at, Tree.checked_fromRaw, Tree.child_fromRaw, mixedModular, children,
    RawExpr.parts, rootMode, List.getElem_cons_zero]
/-- Opaque data under a rewritten modular spelling keeps its nested wrapping flag at depth three,
read off the normalized output through the transport theorem. -/
private def hiddenModular : RawExpr :=
  .call "mulmod" [.call "keccak256" [.call "abi.encode" [.binop .mulW (.num 3) (.name "z")]],
    .name "y", .num 5]
private theorem hiddenFree : namedFree hiddenModular = true := by
  simp [hiddenModular, namedFree, children, RawExpr.parts]
example : ∃ out, hiddenModular.orderNamed [] = .ok out ∧
    out = .modular .mulmod (.call "keccak256" [.call "abi.encode" [.binop .mulW (.num 3) (.name "z")]])
      (.name "y") (.num 5) ∧
    (Tree.fromRaw true out).mode true [0, 0, 0] = false ∧
    (Tree.fromRaw true out).mode true [0, 0] = true := by
  refine ⟨_, rfl, rfl, ?_⟩
  rw [orderNamed_fromRaw_mode (funs := []) true true hiddenFree rfl]
  simp [Tree.mode, Tree.at, Tree.checked_fromRaw, Tree.child_fromRaw, hiddenModular, children,
    RawExpr.parts, rootMode]
/-- Named calls are excluded: declaration ordering moves the wrapping operand from slot 0 to slot 1,
so the original path's flag is not the output's; `orderNamed_fromRaw_mode` must not apply. -/
private def swapped : RawExpr := .named "f" ["b", "a"] [.binop .addW (.num 1) (.name "x"), .name "y"]
private def swappedDecl : FunDecl := { params := [("a", .prim .uint), ("b", .prim .uint)], body := [] }
example : namedFree swapped = false ∧
    swapped.orderNamed [("f", swappedDecl)] =
      .ok (.call "f" [.name "y", .binop .addW (.num 1) (.name "x")]) ∧
    (Tree.fromRaw true swapped).mode true [0] = false ∧
    (Tree.fromRaw true (.call "f" [.name "y", .binop .addW (.num 1) (.name "x")])).mode true [0] =
      true := by
  refine ⟨by simp [swapped, namedFree], ?_, ?_, ?_⟩
  · apply orderNamed_selected _ "f" "f" _ _ _ swappedDecl rfl rfl
    · simp [RawExpr.hasIncDec, RawExpr.any]
    · rfl
  all_goals simp [Tree.mode, Tree.at, Tree.checked_fromRaw, Tree.child_fromRaw, swapped, children,
    RawExpr.parts, rootMode]
end NormalizeModes

end Solidity.Examples.Lowering.Total.AnnotatedExpr
