import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Correctness.Elab.HoistWriteCongruence
import Solidity.Correctness.Elab.HoistBasicCongruence
import Solidity.Correctness.Elab.KnotStable.HoistArithmeticConditional
import Solidity.Correctness.Elab.KnotStable.HoistBranchConditional
import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.HoistBytesPrefixConditional

/-! The nonrecursive part of the production Hoist dispatch. This checkpoint
 does not discharge the universal Hoist premise of `stableOfArms`: recursive
 families still require the published rank and their reached-state decreases. -/
namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

/-- The selected production cases covered here, computed from the actual fold
result, builtin-shadowing guard, hash selection and arity test. This is a case
partition for assembly, not a restriction on the eventual universal theorem. -/
def NonrecursiveDispatch (e : RawExpr) (sc : ElabScope) : Prop :=
  match e.foldConst with
  | .error _ => True
  | .ok folded => match folded with
    | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
    | .call f args =>
      sc.funs.all (·.1 != f) = true ∧ isHashName f = true ∧
        (if f = "ecrecover" then args.length ≠ 4 else args.length ≠ 1)
    | _ => False

/-- Assemble the selected nonrecursive production cases at the measured knot
and its actual entry cutoff. Equality of `.run sc` retains every incoming
context, locals, counter and memo, and the complete success or error result.
No recursive callback or decrease premise is needed in these cases. -/
theorem nonrecursive_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : NonrecursiveDispatch e sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  funext st memo
  cases folded_to : e.foldConst with
  | error err =>
    exact foldError_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
      e sc st memo err folded_to
  | ok folded =>
    cases folded with
    | num n =>
      exact leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
        e (.num n) sc st memo folded_to trivial
    | name x =>
      exact leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
        e (.name x) sc st memo folded_to trivial
    | bool b =>
      exact leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
        e (.bool b) sc st memo folded_to trivial
    | env key =>
      exact leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
        e (.env key) sc st memo folded_to trivial
    | tuple es =>
      exact leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C)
        e (.tuple es) sc st memo folded_to trivial
    | call f args =>
      simp only [NonrecursiveDispatch, folded_to] at selected
      obtain ⟨builtin, hash, bad⟩ := selected
      cases kind_eq : HashKind.ofName? f with
      | none => simp only [isHashName, kind_eq, Option.isSome_none, Bool.false_eq_true] at hash
      | some kind =>
        have name_eq : kind.toStr = f := by
          unfold HashKind.ofName? at kind_eq
          split at kind_eq <;> cases kind_eq <;> rfl
        have original : RawExpr.call f args = e := by
          rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        rw [← name_eq] at builtin bad ⊢
        exact hashBadArity_entry_cut_run μ (μ (.hoist (.call kind.toStr args)) sc)
          (knotWith μ C) kind args sc st memo builtin bad
    | _ => simp only [NonrecursiveDispatch, folded_to] at selected

attribute [local irreducible] hoistWith

/-- The selected compound-assignment refusal reaches no callback. The guard
is read from the actual folded constructor; all other write cases remain open.
This applies the production write congruence without assuming callback agreement. -/
theorem opAssign_refusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.opAssign _ l _) => l.hasIncDec = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | opAssign op l r =>
      simp only [folded_to] at selected
      have original : RawExpr.opAssign op l r = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.opAssign op l r) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) (knotWith μ C)))
        (.opAssign op l r) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.opAssign op l r) sc st memo
      exact ElabAgree.hoistWith_opAssign_agree C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) (knotWith μ C)))
        (ElabAgree.callBodyRec C (knotWith μ C)) sc op l r
        (fun pure_target => by simp only [selected, Bool.true_eq_false] at pure_target) st memo
    | _ => simp only [folded_to] at selected

/-- A unary arm with an actual folded numeric operand uses the closed
structural numeric producer. This includes negative constants produced by
folding a different source constructor, without a recursive cut obligation. -/
theorem numericUnary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ (.num _)) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      cases a with
      | num n =>
        funext st memo
        change hoistWith C
          (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))) e sc st memo =
          hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) e sc st memo
        exact ElabAgree.hoistWith_unop_agree C _ _ sc e (.num n) op folded_to
          (by rw [ElabAgree.Arithmetic.closed_num_eq, ElabAgree.Arithmetic.closed_num_eq]
              exact ElabAgree.agree_refl _ _) st memo
      | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- Actual builtin decoder calls with the wrong argument count refuse before
any callback. The selected fold, name guard and arity determine the production
branch; no observation or reached-state decrease is supplied by the caller. -/
theorem decodeBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          (f == "abi.decode" || f == abiDecodeName) = true ∧
          args.length ≠ (if f = "abi.decode" then 2 else 4)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, decoder, bad⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have name : f = "abi.decode" ∨ f = abiDecodeName := by
        simpa only [Bool.or_eq_true, beq_iff_eq] using decoder
      funext st memo
      apply decodeBadArity_entry_cut_run μ (μ (.hoist (.call f args)) sc)
        (knotWith μ C) f args sc st memo name builtin
      · intro hpublic b ty shape
        apply bad
        simp only [hpublic, ↓reduceIte, shape, List.length_cons, List.length_nil]
      · intro hinternal b ty i n shape
        apply bad
        simp only [hinternal, ↓reduceIte, shape, List.length_cons, List.length_nil]
    | _ => simp only [folded_to] at selected

/-- A builtin ERC-7201 call with one literal namespace performs no callback.
The fold, builtin selection, single argument and bytes recognition are read
from the actual production dispatch before applying the entry equality. -/
theorem erc7201Literal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = "erc7201" ∧
          match args with
          | [arg] => arg.bytesLit?.isSome = true
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, name, literal⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      subst f
      cases args with
      | nil => contradiction
      | cons arg rest =>
        cases rest with
        | cons next rest => contradiction
        | nil =>
          cases bytes : arg.bytesLit? with
          | none => simp only [bytes, Option.isSome_none, Bool.false_eq_true] at literal
          | some bs =>
            funext st memo
            exact erc7201Literal_entry_cut_run μ (μ (.hoist (.call "erc7201" [arg])) sc)
              (knotWith μ C) arg bs sc st memo builtin bytes
    | _ => simp only [folded_to] at selected

/-- A public decoder with a tuple type refuses before the generated internal
call. Its actual folded shape and builtin guard discharge the entry theorem
without a callback or rank-decrease premise. -/
theorem publicDecodeTuple_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [_, .tuple _]) =>
          sc.funs.all (·.1 != f) = true ∧ f = "abi.decode"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases args with
      | nil => simp only [folded_to] at selected
      | cons b rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons ty rest =>
          cases rest with
          | cons next rest => simp only [folded_to] at selected
          | nil =>
            cases ty with
            | tuple ts =>
              simp only [folded_to] at selected
              obtain ⟨builtin, name⟩ := selected
              subst f
              funext st memo
              exact publicDecode_entry_cut_run μ
                (μ (.hoist (.call "abi.decode" [b, .tuple ts])) sc)
                (knotWith μ C) b (.tuple ts) sc st memo builtin (by intro impossible; cases impossible)
            | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- The internal decoder refuses four arguments when the offset or length is
not a numeric constructor. The selected production shape supplies the refusal;
no callback observation or rank-decrease premise is needed. -/
theorem internalDecodeMalformed_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = abiDecodeName ∧
          match args with
          | [_, _, .num _, .num _] => False
          | [_, _, _, _] => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, name, malformed⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      subst f
      funext st memo
      apply decodeBadArity_entry_cut_run μ (μ (.hoist (.call abiDecodeName args)) sc)
        (knotWith μ C) abiDecodeName args sc st memo (Or.inr rfl) builtin
      · intro h
        exact False.elim ((by decide : abiDecodeName ≠ "abi.decode") h)
      · intro _ b ty i n shape
        simp only [shape] at malformed
    | _ => simp only [folded_to] at selected

/-- Unary dispatch over an actual leaf operand uses only the structural
closure and the leaf producer. This preserves name/environment reads and tuple
refusal as well as literals, without any recursive callback or decrease premise. -/
theorem leafUnary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ a) => match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))).hoist a)
          ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C) a a sc st memo
        cases a <;> simp only [folded_to] at selected
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) e sc st memo
      exact ElabAgree.hoistWith_unop_agree C _ _ sc e a op folded_to child st memo
    | _ => simp only [folded_to] at selected

/-- Ordinary binary dispatch with actual leaf operands preserves both
production evaluation orders, capture/refusal and narrow conversion. Power
and short-circuit arms remain separate cases of the eventual full theorem. -/
theorem leafBinary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => (op == .pow) = false ∧ op.shortCircuits = false ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
      ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))).hoist a)
      ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C) a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | binop op a b =>
      simp only [folded_to] at selected
      obtain ⟨ordinary, eager, left, right⟩ := selected
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) e sc st memo
      apply ElabAgree.hoistWith_ordinaryBinop_agree C _ _ sc e a b op folded_to ordinary eager
      exact ElabAgree.hoistBinopWith_agree C _ _ sc op a b (child a left) (child b right)
    | _ => simp only [folded_to] at selected

/-- Actual short-circuit dispatch with a leaf left operand and a number, name,
boolean or environment expression on the right needs no generated statement callback: its reached effects test is false.
Other short-circuit inputs remain obligations of the universal Hoist theorem. -/
theorem leafShortCircuit_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => op.shortCircuits = true ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | binop op a b =>
      simp only [folded_to] at selected
      obtain ⟨short, left, right⟩ := selected
      have original : RawExpr.binop op a b = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.binop op a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.binop op a b)) sc) (knotWith μ C))).hoist a)
          ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.binop op a b)) sc) (knotWith μ C)
          a a sc st memo
        cases a <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      apply ElabAgree.HoistBranchConditional.shortCircuit_at C μ _ _ sc st memo op a b short child
      intro captured st₁ memo₁ reached needed
      cases b <;> try contradiction
      all_goals
        simp only [RawExpr.hasCall, RawExpr.any, Bool.or_self, RawExpr.hasIncDec, hasNarrow,
          checkedNarrow?, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
          Option.isSome_none, powerDataNeeded, Bool.and_false, Bool.false_eq_true] at needed
    | _ => simp only [folded_to] at selected

/-- Actual conditional dispatch with a leaf condition and number, name,
boolean or environment branches has neither a string body nor an effects body.
All other conditional inputs remain part of the unfinished universal theorem. -/
theorem leafConditional_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.ternary c a b) =>
          (match c with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | ternary c a b =>
      simp only [folded_to] at selected
      obtain ⟨condition, left, right⟩ := selected
      have original : RawExpr.ternary c a b = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.ternary c a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.ternary c a b)) sc) (knotWith μ C))).hoist c)
          ((ElabAgree.callBodyRec C (knotWith μ C)).hoist c) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.ternary c a b)) sc) (knotWith μ C)
          c c sc st memo
        cases c <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      have noStrings : (hoistWith.stringsOnly a && hoistWith.stringsOnly b) = false := by
        cases a <;> try contradiction
        all_goals rfl
      have noEffects (Γ : ECtx) :
          ElabAgree.HoistBranchConditional.conditionalEffects C sc Γ a b = false := by
        cases a <;> try contradiction
        all_goals cases b <;> try contradiction
        all_goals
          simp only [ElabAgree.HoistBranchConditional.conditionalEffects, RawExpr.hasCall,
            RawExpr.any, Bool.or_self, RawExpr.hasIncDec, hasNarrow, checkedNarrow?,
            Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
            Option.isSome_none, powerDataNeeded, Bool.and_false]
      funext st memo
      apply ElabAgree.HoistBranchConditional.conditional_reached_at C μ _ _ sc st memo c a b
      · intro captured st₁ memo₁ reached body st' memo' branch
        cases branch <;> simp_all only [noStrings, noEffects, Bool.false_eq_true, Bool.true_eq_false]
      · exact child st memo
      · intro captured st₁ memo₁ reached strings effects
        simp only [noEffects, Bool.false_eq_true] at effects
    | _ => simp only [folded_to] at selected

/-- The actual selected address, enum or cast conversion refuses a wrong
argument count before reaching a callback. Selection retains production
priority and shadowing, and the equality retains the complete run result. -/
theorem conversionBadArity_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
          (ElabAgree.Conversion.select C sc f args).isSome = true ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨conversion, bad⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases chosen : ElabAgree.Conversion.select C sc f args with
      | none => simp only [chosen, Option.isSome_none, Bool.false_eq_true] at conversion
      | some arm =>
        funext st memo
        exact ElabAgree.Conversion.conversion_refusal_cut_run C μ
          (μ (.hoist (.call f args)) sc) (knotWith μ C) sc st memo f args arm chosen bad
    | _ => simp only [folded_to] at selected

/-- Actual field, index and array-allocation dispatch with leaf operands
uses the production basic congruences, including their capture, type checks
and refusals. Recursive operands and the distinct `#array` family remain open. -/
theorem leafAccess_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.field a _) => leaf a
      | .ok (.index a b) => leaf a ∧ leaf b
      | .ok (.newArr _ n) => leaf n
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))).hoist a)
        ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C) a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | field a f =>
      simp only [folded_to] at selected
      have original : (RawExpr.field a f) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.field a f) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.field a f)) sc) (knotWith μ C)))
        (.field a f) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.field a f) sc st memo
      exact ElabAgree.hoistWith_field_agree C _ _ sc a f (child a selected) st memo
    | index a b =>
      simp only [folded_to] at selected
      have original : (RawExpr.index a b) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.index a b) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.index a b)) sc) (knotWith μ C)))
        (.index a b) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.index a b) sc st memo
      exact ElabAgree.hoistWith_index_agree C _ _ sc a b (child a selected.1) (child b selected.2) st memo
    | newArr T n =>
      simp only [folded_to] at selected
      have original : (RawExpr.newArr T n) = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.newArr T n) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.newArr T n)) sc) (knotWith μ C)))
        (.newArr T n) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.newArr T n) sc st memo
      exact ElabAgree.hoistWith_newArr_agree C _ _ sc T n (child n selected) st memo
    | _ => simp only [folded_to] at selected

/-- Actual builtin byte-prefix calls with an unparsed width, a width outside
1..32, or a wrong argument count refuse before reaching any callback. The
selector reads production guards, without assuming a dynamic-bytes observation. -/
theorem bytesPrefixRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match (f.drop 12).toNat? with
          | none => True
          | some n => if (0 < n && n ≤ 32) then args.length ≠ 1 else True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, isPrefix, refused⟩ := selected
      have original : RawExpr.call f args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f args)) sc) (knotWith μ C)))
        (.call f args) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.call f args) sc st memo
      apply ElabAgree.HoistBytesPrefix.bytesPrefixHoist_refusal_cut_run C μ _ _
        sc st memo f args isPrefix builtin
      intro n a ⟨parsed, inRange, singleton, _⟩
      simp only [parsed, inRange, ↓reduceIte] at refused
      exact refused (by simp only [singleton, List.length_cons, List.length_nil])
    | _ => simp only [folded_to] at selected

/-- Actual selected address, enum and cast conversions with one leaf argument
preserve the complete run, including the conversion capture and its refusals.
Argument agreement is derived at the actual parent cutoff; no decrease or
callback observation is assumed. Recursive arguments remain unfinished. -/
theorem leafConversion_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) =>
          (ElabAgree.Conversion.select C sc f [a]).isSome = true ∧
          (match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b rest => simp only [folded_to] at selected
        | nil =>
          simp only [folded_to] at selected
          obtain ⟨conversion, leaf⟩ := selected
          have original : RawExpr.call f [a] = e := by
            rcases ElabHoist.foldConst_same_or_lit e (.call f [a]) folded_to with same | lit
            · exact same
            · cases lit
          subst e
          cases chosen : ElabAgree.Conversion.select C sc f [a] with
          | none => simp only [chosen, Option.isSome_none, Bool.false_eq_true] at conversion
          | some arm =>
            funext st memo
            apply ElabAgree.Conversion.knotF_conversion_cut_run_of_argument C μ
              (μ (.hoist (.call f [a])) sc) (knotWith μ C) sc st memo f [a] arm chosen
            intro arg singleton
            have same : a = arg := by injection singleton
            subst arg
            have leaf_run := leaf_cut_run μ (μ (.hoist (.call f [a])) sc)
              (knotWith μ C) a a sc st memo
            cases a <;> try contradiction
            case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
            all_goals
              simp only [structural_entry]
              exact leaf_run rfl trivial
    | _ => simp only [folded_to] at selected

/-- Actual builtin byte-prefix calls with a numeric, boolean, environment or
tuple argument refuse for every context. Their dynamic-bytes check is derived
from syntax, not supplied as an observation. Earlier width refusals also agree;
accepted byte-string operands and their recursive callbacks remain unfinished. -/
theorem bytesPrefixTypeRefusal_dispatch (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match a with
          | .num .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b rest => simp only [folded_to] at selected
        | nil =>
          simp only [folded_to] at selected
          obtain ⟨builtin, isPrefix, nonBytes⟩ := selected
          have emptyShape : sameShape [] dynBytesRows = false := by decide
          have notBytes (Γ : ECtx) : dynamicBytesExpr C Γ a = false := by
            cases a <;> simp only at nonBytes
            all_goals
              simp only [dynamicBytesExpr, exprShape, placeShape, widthPath?,
                emptyShape, Bool.false_and]
          have original : RawExpr.call f [a] = e := by
            rcases ElabHoist.foldConst_same_or_lit e (.call f [a]) folded_to with same | lit
            · exact same
            · cases lit
          subst e
          funext st memo
          change hoistWith C
            (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f [a])) sc) (knotWith μ C)))
            (.call f [a]) sc st memo =
            hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.call f [a]) sc st memo
          apply ElabAgree.HoistBytesPrefix.bytesPrefixHoist_refusal_cut_run C μ _ _
            sc st memo f [a] isPrefix builtin
          intro n arg ⟨_, _, singleton, dynamic⟩
          have same : a = arg := by injection singleton
          subst arg
          rw [notBytes] at dynamic
          cases dynamic
    | _ => simp only [folded_to] at selected

/-- Actual modular arithmetic with leaf operands preserves both IR and legacy
argument orders, the modulus check, captures and refusals. Recursive operands
remain obligations of the full Hoist arm; no rank premise is needed here. -/
theorem leafModular_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.modular _ a b k) => leaf a ∧ leaf b ∧ leaf k
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C))).hoist a)
        ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) (knotWith μ C) a a sc st memo
    cases a <;> try contradiction
    case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
    all_goals
      simp only [structural_entry]
      exact leaf_run rfl trivial
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | modular op a b k =>
      simp only [folded_to] at selected
      have original : RawExpr.modular op a b k = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.modular op a b k) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.modular op a b k)) sc) (knotWith μ C)))
        (.modular op a b k) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.modular op a b k) sc st memo
      apply ElabAgree.hoistWith_modular_agree
      · apply ElabAgree.hoistArgsWith_agree
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact child x selected.1
        · exact child x selected.2.1
        · exact child x selected.2.2
      · exact child k selected.2.2
      · apply ElabAgree.hoistArgsWith_agree
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact child x selected.2.1
        · exact child x selected.1
    | _ => simp only [folded_to] at selected

/-- Actual prefix/postfix increment and decrement with a leaf operand preserve
all typed-target checks, captures, narrow checks and refusals. Recursive
operands remain obligations of the full Hoist arm. -/
theorem leafIncDec_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.incDec _ a) => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | incDec op a =>
      simp only [folded_to] at selected
      have original : RawExpr.incDec op a = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.incDec op a) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C
            (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) (knotWith μ C))).hoist a)
          ((ElabAgree.callBodyRec C (knotWith μ C)).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.incDec op a)) sc)
          (knotWith μ C) a a sc st memo
        cases a <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) (knotWith μ C)))
        (.incDec op a) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.incDec op a) sc st memo
      exact ElabAgree.hoistWith_incDec_agree C _ _ sc op a child st memo
    | _ => simp only [folded_to] at selected

/-- Actual named-initializer refusals reach no reordered callback. The selected
case reads the production field, name-list and effect guards; successful named
initializers and their transformed call remain obligations of the full arm. -/
theorem namedRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.named f ns args) =>
        let fs := (C.structFields f).map (·.1)
        fs.isEmpty = true ∨ (ns.length == fs.length && fs.all ns.contains) = false ∨
          (ns != fs && args.any (·.hasIncDec)) = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | named f ns args =>
      simp only [folded_to] at selected
      have original : RawExpr.named f ns args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.named f ns args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      have agree := ElabAgree.hashNamedHoist_cut_run C μ (μ (.hoist (.named f ns args)) sc)
        (knotWith μ C) sc st memo f ns args (by
          dsimp only
          intro nonempty names effects
          rcases selected with empty | badNames | badOrder
          · rw [empty] at nonempty
            cases nonempty
          · rw [badNames] at names
            cases names
          · rw [badOrder] at effects
            cases effects)
      simpa only [structural_entry] using agree
    | _ => simp only [folded_to] at selected

/-- A single tuple argument reaches the ordinary hash pipeline, but its production
hoister refuses before bytes capture or result declaration. Thus no callback
rank obligation is introduced, even for effectful expressions inside the tuple. -/
theorem hashTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
        sc.funs.all (·.1 != f) = true ∧ isHashName f = true ∧
          f ≠ "ecrecover" ∧ ∃ ts, args = [.tuple ts]
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, hash, unary, ts, rfl⟩ := selected
      have original : RawExpr.call f [.tuple ts] = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call f [.tuple ts]) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      cases kind_eq : HashKind.ofName? f with
      | none => simp only [isHashName, kind_eq, Option.isSome_none, Bool.false_eq_true] at hash
      | some kind =>
        have name_eq : kind.toStr = f := by
          unfold HashKind.ofName? at kind_eq
          split at kind_eq <;> cases kind_eq <;> rfl
        subst f
        let cutoff := μ (.hoist (.call kind.toStr [.tuple ts])) sc
        let k := knotWith μ C
        let cut := ElabV2.cut μ cutoff k
        have child : ElabAgree.Agree sc
            ((ElabAgree.callBodyRec C cut).hoist (.tuple ts))
            ((ElabAgree.callBodyRec C k).hoist (.tuple ts)) := by
          intro st memo
          simp only [structural_entry]
          exact leaf_cut_run μ cutoff k (.tuple ts) (.tuple ts) sc st memo rfl trivial
        have refused (out : SProg C × RawExpr) :
            ¬ ElabAgree.Out sc ((ElabAgree.callBodyRec C cut).hoist (.tuple ts)) out := by
          rintro ⟨st, memo, st', memo', success⟩
          rw [structural_entry] at success
          change hoistWith C (ElabAgree.callBodyRec C cut) (.tuple ts) sc st memo = _ at success
          unfold hoistWith at success
          change Except.error _ = Except.ok _ at success
          cases success
        funext st memo
        change knotF C cut (.hoist (.call kind.toStr [.tuple ts])) sc st memo =
          knotF C k (.hoist (.call kind.toStr [.tuple ts])) sc st memo
        rw [hash_entry_run _ _ _ _ _ _ builtin, hash_entry_run _ _ _ _ _ _ builtin]
        exact ElabAgree.hoistHashWith_single_agree C
          (ElabAgree.callBodyRec C cut).hoist (ElabAgree.callBodyRec C k).hoist
          (ElabAgree.callBodyRec C cut).abiMemBytes (ElabAgree.callBodyRec C k).abiMemBytes
          (ElabAgree.callBodyRec C cut).elabStmtsP (ElabAgree.callBodyRec C k).elabStmtsP
          sc kind.toStr (.tuple ts) unary child
          (fun out success => (refused out success).elim)
          (fun out _ _ success _ _ => (refused out success).elim) st memo
    | _ => simp only [folded_to] at selected

/-- Empty selector/signature/encodeCall arguments are refused by actual selector
preparation, before receiver effects, hoisting or encoding can call the knot. -/
theorem selectorEmptyRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f []) =>
        sc.funs.all (·.1 != f) = true ∧
          (f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
            f = "abi.encodeCall")
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | cons a rest => simp only [folded_to] at selected
      | nil =>
        simp only [folded_to] at selected
        obtain ⟨builtin, route⟩ := selected
        have original : RawExpr.call f [] = e := by
          rcases ElabHoist.foldConst_same_or_lit e (.call f []) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        funext st memo
        change knotF C _ (.hoist (.call f [])) sc st memo =
          knotF C _ (.hoist (.call f [])) sc st memo
        generalize knotWith μ C = k
        generalize ElabV2.cut μ (μ (.hoist (.call f [])) sc) k = cut
        rw [selector_entry_run _ _ _ _ _ _ route builtin,
          selector_entry_run _ _ _ _ _ _ route builtin]
        simp only [selectorPreparation, bind_assoc]
        apply bind_run sc st memo _ _ _ _ rfl
        intro Γ s m _
        have empty : encodeSelector? C Γ f [] = .ok none := by
          rcases route with rfl | rfl | rfl <;> rfl
        simp only [empty]
        change ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m =
          ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m
        simp only [pure_bind]
        exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A nonempty `abi.encodeCall` with a wrong argument count is refused by
actual selector preparation before function resolution or argument effects. -/
theorem selectorCallBadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (_ :: rest)) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧ rest.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        simp only [folded_to] at selected
        obtain ⟨builtin, rfl, bad⟩ := selected
        have original : RawExpr.call "abi.encodeCall" (a :: rest) = e := by
          rcases ElabHoist.foldConst_same_or_lit e
              (.call "abi.encodeCall" (a :: rest)) folded_to with same | lit
          · exact same
          · cases lit
        subst e
        funext st memo
        change knotF C _ (.hoist (.call "abi.encodeCall" (a :: rest))) sc st memo =
          knotF C _ (.hoist (.call "abi.encodeCall" (a :: rest))) sc st memo
        generalize knotWith μ C = k
        generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" (a :: rest))) sc) k = cut
        rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
          selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
        simp only [selectorPreparation, bind_assoc]
        apply bind_run sc st memo _ _ _ _ rfl
        intro Γ s m _
        have refused : encodeSelector? C Γ "abi.encodeCall" (a :: rest) = .ok none := by
          cases rest with
          | nil => rfl
          | cons b tail =>
            cases tail with
            | nil => exact (bad rfl).elim
            | cons c tail => rfl
        simp only [refused]
        change ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m =
          ((pure none >>= _) : ElabM (SProg C × RawExpr)) sc s m
        simp only [pure_bind]
        exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A two-argument `abi.encodeCall` whose callee is neither a name nor a
field is refused before function resolution, receiver handling or effects. -/
theorem selectorCallCalleeRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with | .name _ | .field _ _ => False | _ => True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons g rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons t tail =>
          cases tail with
          | cons a rest => simp only [folded_to] at selected
          | nil =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl, bad⟩ := selected
            have original : RawExpr.call "abi.encodeCall" [g, t] = e := by
              rcases ElabHoist.foldConst_same_or_lit e
                  (.call "abi.encodeCall" [g, t]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            funext st memo
            change knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo =
              knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo
            generalize knotWith μ C = k
            generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" [g, t])) sc) k = cut
            rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
              selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
            simp only [selectorPreparation, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro Γ s m _
            have refused : encodeSelector? C Γ "abi.encodeCall" [g, t] =
                .error "abi.encodeCall(f, …): f a function of the contract or a function value" := by
              cases g <;> first | exact bad.elim | rfl
            simp only [refused]
            change ((throw "abi.encodeCall(f, …): f a function of the contract or a function value"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m =
              ((throw "abi.encodeCall(f, …): f a function of the contract or a function value"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m
            exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A two-argument `abi.encodeCall` whose field receiver is boolean or tuple
is refused before receiver handling or effects. -/
theorem selectorCallFieldRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with
            | .field (.bool _) _ | .field (.tuple _) _ => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons g rest =>
        cases rest with
        | nil => simp only [folded_to] at selected
        | cons t tail =>
          cases tail with
          | cons a rest => simp only [folded_to] at selected
          | nil =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl, bad⟩ := selected
            have original : RawExpr.call "abi.encodeCall" [g, t] = e := by
              rcases ElabHoist.foldConst_same_or_lit e
                  (.call "abi.encodeCall" [g, t]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            funext st memo
            change knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo =
              knotF C _ (.hoist (.call "abi.encodeCall" [g, t])) sc st memo
            generalize knotWith μ C = k
            generalize ElabV2.cut μ (μ (.hoist (.call "abi.encodeCall" [g, t])) sc) k = cut
            rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin,
              selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inr rfl)) builtin]
            simp only [selectorPreparation, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro Γ s m _
            have member : extMember? C Γ g = none := by
              cases g with
              | field r f =>
                cases r <;> try contradiction
                all_goals
                  simp only [extMember?]
                  split
                  · simp only [extRecv?, synth, pure, Except.pure, Option.map]
                  · rfl
              | _ => contradiction
            have refused : encodeSelector? C Γ "abi.encodeCall" [g, t] =
                .error "abi.encodeCall: an external function member is required" := by
              cases g with
              | field r f =>
                unfold encodeSelector?
                split <;> simp_all
                obtain ⟨rfl, rfl⟩ := ‹r.field f = _ ∧ t = _›
                simp_all
                rfl
              | _ => contradiction
            simp only [refused]
            change ((throw "abi.encodeCall: an external function member is required"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m =
              ((throw "abi.encodeCall: an external function member is required"
              >>= _) : ElabM (SProg C × RawExpr)) sc s m
            exact ElabAgree.agree_throw_bind _ _ _ s m
    | _ => simp only [folded_to] at selected

/-- A builtin ERC-7201 call with the wrong argument count refuses before
literal recognition or the synthesized expression can invoke a callback. -/
theorem erc7201BadArity_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f = "erc7201" ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      simp only [folded_to] at selected
      obtain ⟨builtin, rfl, bad⟩ := selected
      have original : RawExpr.call "erc7201" args = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.call "erc7201" args) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      exact erc7201_entry_cut_run μ (μ (.hoist (.call "erc7201" args)) sc)
        (knotWith μ C) args sc st memo builtin (by
          intro a shape
          subst args
          exact (bad rfl).elim)
    | _ => simp only [folded_to] at selected

/-- Packed encoding and concatenation preserve a single tuple through their
actual preprocessing; its hoister refuses before encoding or contained effects. -/
theorem packedTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [.tuple _]) => sc.funs.all (·.1 != f) = true ∧
          (f = "abi.encodePacked" ∨ f = "string.concat" ∨ f = "bytes.concat")
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b tail => simp only [folded_to] at selected
        | nil =>
          cases a with
          | tuple ts =>
            simp only [folded_to] at selected
            obtain ⟨builtin, route⟩ := selected
            have original : RawExpr.call f [.tuple ts] = e := by
              rcases ElabHoist.foldConst_same_or_lit e (.call f [.tuple ts]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            have refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              funext scope st memo
              rw [structural_entry]
              change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
              unfold hoistWith
              rfl
            have args_refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoistArgs [.tuple ts] =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist [.tuple ts] = _
              rw [hoistArgsWith, refused]
              rfl
            have inputs : ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
                if a.bytesLit?.isSome then .num 0 else a) = [.tuple ts] := rfl
            funext st memo
            change knotF C _ (.hoist (.call f [.tuple ts])) sc st memo =
              knotF C _ (.hoist (.call f [.tuple ts])) sc st memo
            rw [packed_entry_run _ _ _ _ _ _ route builtin,
              packed_entry_run _ _ _ _ _ _ route builtin]
            simp only [packedEntry, inputs, bind_assoc]
            apply bind_run sc st memo _ _ _ _ rfl
            intro marks s m _
            rw [args_refused, args_refused]
            exact ElabAgree.agree_throw_bind _ _ _ s m
          | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- Standard encoding preserves a single tuple through its
actual preprocessing; its hoister refuses before encoding or contained effects. -/
theorem standardTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [.tuple _]) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encode"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases rest with
        | cons b tail => simp only [folded_to] at selected
        | nil =>
          cases a with
          | tuple ts =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl⟩ := selected
            have original : RawExpr.call "abi.encode" [.tuple ts] = e := by
              rcases ElabHoist.foldConst_same_or_lit e (.call "abi.encode" [.tuple ts]) folded_to with same | lit
              · exact same
              · cases lit
            subst e
            have refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              funext scope st memo
              rw [structural_entry]
              change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
              unfold hoistWith
              rfl
            have args_refused (K : ElabAgree.DecodeKnot C) :
                (ElabAgree.callBodyRec C K).hoistArgs [.tuple ts] =
                  throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
              change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist [.tuple ts] = _
              rw [hoistArgsWith, refused]
              rfl
            have inputs : ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
                if a.bytesLit?.isSome then .num 0 else a) = [.tuple ts] := rfl
            funext st memo
            change knotF C _ (.hoist (.call "abi.encode" [.tuple ts])) sc st memo =
              knotF C _ (.hoist (.call "abi.encode" [.tuple ts])) sc st memo
            change hoistWith C _ (.call "abi.encode" [.tuple ts]) sc st memo =
              hoistWith C _ (.call "abi.encode" [.tuple ts]) sc st memo
            have fold : (liftM (RawExpr.call "abi.encode" [.tuple ts]).foldConst : ElabM RawExpr) =
                pure (.call "abi.encode" [.tuple ts]) := rfl
            have read_at (F : ElabScope → ElabM (SProg C × RawExpr)) :
                (read >>= F) sc st memo = F sc sc st memo := rfl
            unfold hoistWith
            rw [fold]
            simp -zeta only [pure_bind]
            change ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
              ((read >>= _) : ElabM (SProg C × RawExpr)) sc st memo
            rw [read_at, read_at]
            have hp : "abi.encode".startsWith "#bytesPrefix" = false := by decide
            have he : ("abi.encode" == "erc7201") = false := by decide
            have hh : isHashName "abi.encode" = false := rfl
            have hs : ("abi.encode" == "abi.encodeWithSelector" ||
                "abi.encode" == "abi.encodeWithSignature" || "abi.encode" == "abi.encodeCall") = false := by decide
            have ha : ("abi.encode" == "abi.encode" || "abi.encode" == "abi.encodePacked" ||
                "abi.encode" == "string.concat" || "abi.encode" == "bytes.concat") = true := by decide
            simp -zeta only [builtin, hp, he, hh, hs, ha, Bool.true_and,
              Bool.false_eq_true, if_false, if_true, bind_pure]
            change ((abiMarks C [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc st memo =
              ((abiMarks C [.tuple ts] >>= _) : ElabM (SProg C × RawExpr)) sc st memo
            apply bind_run sc st memo _ _ _ _ rfl
            intro marks s m _
            change (((ElabAgree.callBodyRec C _).hoistArgs
                ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
                  if a.bytesLit?.isSome then .num 0 else a) >>= _) : ElabM (SProg C × RawExpr)) sc s m =
              (((ElabAgree.callBodyRec C _).hoistArgs
                ((encodeInputs [.tuple ts]).map fun (a : RawExpr) =>
                  if a.bytesLit?.isSome then .num 0 else a) >>= _) : ElabM (SProg C × RawExpr)) sc s m
            simp only [inputs]
            rw [args_refused, args_refused]
            exact ElabAgree.agree_throw_bind _ _ _ s m
          | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- A tuple selector is refused by the actual selector hoist before
remaining arguments, marks, encoding or contained effects are evaluated. -/
theorem selectorTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (.tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSelector"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a rest =>
        cases a with
        | tuple ts =>
          simp only [folded_to] at selected
          obtain ⟨builtin, rfl⟩ := selected
          have original : RawExpr.call "abi.encodeWithSelector" (.tuple ts :: rest) = e := by
            rcases ElabHoist.foldConst_same_or_lit e
                (.call "abi.encodeWithSelector" (.tuple ts :: rest)) folded_to with same | lit
            · exact same
            · cases lit
          subst e
          have refused (K : ElabAgree.DecodeKnot C) :
              (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
            funext scope st memo
            rw [structural_entry]
            change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
            unfold hoistWith
            rfl
          funext st memo
          change knotF C _ (.hoist (.call "abi.encodeWithSelector" (.tuple ts :: rest))) sc st memo =
            knotF C _ (.hoist (.call "abi.encodeWithSelector" (.tuple ts :: rest))) sc st memo
          rw [selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin,
            selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin]
          simp only [selectorPreparation, bind_assoc]
          apply bind_run sc st memo _ _ _ _ rfl
          intro Γ s m _
          have selection : encodeSelector? C Γ "abi.encodeWithSelector" (.tuple ts :: rest) =
              .ok (some (.tuple ts, rest)) := rfl
          simp only [selection]
          change ((pure (some (RawExpr.tuple ts, rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m =
            ((pure (some (RawExpr.tuple ts, rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m
          have receiver (K : ElabAgree.DecodeKnot C) :
              selectorReceiver K "abi.encodeWithSelector" (.tuple ts :: rest) = pure [] := by
            cases rest <;> rfl
          simp only [pure_bind, receiver, stripEncodeSelector, bind_assoc]
          rw [refused, refused]
          exact ElabAgree.agree_throw_bind _ _ _ s m
        | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- A numeric selector is hoisted before the shared marks computation.
The tuple payload then refuses before capture, tail effects or encoding. -/
theorem selectorPayloadTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (.num _ :: .tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSelector"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons a payload =>
        cases a with
        | num n =>
          cases payload with
          | nil => simp only [folded_to] at selected
          | cons a rest =>
            cases a with
            | tuple ts =>
              simp only [folded_to] at selected
              obtain ⟨builtin, rfl⟩ := selected
              have original : RawExpr.call "abi.encodeWithSelector" (.num n :: .tuple ts :: rest) = e := by
                rcases ElabHoist.foldConst_same_or_lit e
                    (.call "abi.encodeWithSelector" (.num n :: .tuple ts :: rest)) folded_to with same | lit
                · exact same
                · cases lit
              subst e
              have numeral (K : ElabAgree.DecodeKnot C) :
                  (ElabAgree.callBodyRec C K).hoist (.num n) = pure ([], .num n) :=
                ElabAgree.Arithmetic.closed_num_eq C K n
              have refused (K : ElabAgree.DecodeKnot C) :
                  (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                    throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
                funext scope st memo
                rw [structural_entry]
                change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
                unfold hoistWith
                rfl
              have args_refused (K : ElabAgree.DecodeKnot C) (tail : List RawExpr) :
                  (ElabAgree.callBodyRec C K).hoistArgs (.tuple ts :: tail) =
                    throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
                change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist (.tuple ts :: tail) = _
                rw [hoistArgsWith, refused]
                rfl
              have inputs : ((encodeInputs (.tuple ts :: rest)).map fun (a : RawExpr) =>
                  if a.bytesLit?.isSome then .num 0 else a) = .tuple ts ::
                    ((encodeInputs rest).map fun (a : RawExpr) =>
                      if a.bytesLit?.isSome then .num 0 else a) := rfl
              funext st memo
              change knotF C _ (.hoist (.call "abi.encodeWithSelector" (.num n :: .tuple ts :: rest))) sc st memo =
                knotF C _ (.hoist (.call "abi.encodeWithSelector" (.num n :: .tuple ts :: rest))) sc st memo
              rw [selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin,
                selector_entry_run _ _ _ _ _ _ (Or.inl rfl) builtin]
              simp only [selectorPreparation, bind_assoc]
              apply bind_run sc st memo _ _ _ _ rfl
              intro Γ s m _
              have selection : encodeSelector? C Γ "abi.encodeWithSelector" (.num n :: .tuple ts :: rest) =
                  .ok (some (.num n, .tuple ts :: rest)) := rfl
              simp only [selection]
              change ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m =
                ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m
              have receiver (K : ElabAgree.DecodeKnot C) :
                  selectorReceiver K "abi.encodeWithSelector" (.num n :: .tuple ts :: rest) = pure [] := by
                cases rest <;> rfl
              simp only [pure_bind, receiver, stripEncodeSelector, numeral, bind_assoc]
              apply bind_run sc s m _ _ _ _ rfl
              intro marks s' m' _
              simp only [inputs]
              rw [args_refused, args_refused]
              exact ElabAgree.agree_throw_bind _ _ _ s' m'
            | _ => simp only [folded_to] at selected
        | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

end Solidity.ElabKnotLaws.Hoist
