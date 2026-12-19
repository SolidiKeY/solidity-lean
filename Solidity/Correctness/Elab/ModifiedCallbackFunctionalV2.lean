import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.UncheckedPublicEntryV2
import Solidity.Correctness.Elab.KnotStable.Hoist

namespace Solidity.ModifiedCallbackClosureV2

variable [FreshNames]

/-- The selected guarded arm is a leaf: its entire action uses no recursive
callback. This is a local arm fact, not a closed public callback triple. -/
def negationLeaf (C : Contract) (width : Nat) (dst arg : String) : ElabM (SProg C) :=
  UncheckedNegationProducerV2.produceRaw C default width dst arg

/-- Index the actual public callback triple without changing any action. -/
def toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist e => k.hoistCall e
  | .stmt s => k.statement s
  | .callRet f args res w t c rn sf => k.callRet f args res w t c rn sf

/-- The modified functional expressed using the original three-entry body.
Only the existing guarded negation case is replaced by a callback-free leaf. -/
def modifiedKnotF (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt s => fun sc (Γ,n) memo =>
    (match s with
    | .assign (.name d) (.unop .neg (.name a)) =>
      match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
      | some (.val .int w _), some (.val .int _ _) =>
        if sc.unchecked then negationLeaf C w d a else knotF C k (.stmt s)
      | _, _ => knotF C k (.stmt s)
    | _ => knotF C k (.stmt s)) sc (Γ,n) memo
  | i => knotF C k i

/-- Exact, unconditional correspondence of all three complete actions. This
identifies the functional; it does not assert that a recursive knot exists. -/
theorem step_correspondence (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    toKnot C (UncheckedPublicEntryV2.step C k) = modifiedKnotF C (toKnot C k) := by
  have base (s : RawStmt) : knotF C (toKnot C k) (.stmt s) =
      elabStmtPClosedWith C (UncheckedPublicEntryV2.callbacks C k) s := by
    dsimp only [knotF, toKnot, UncheckedPublicEntryV2.callbacks]
  funext i
  cases i with
  | hoist e =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | callRet f args res w t c rn sf =>
    dsimp only [toKnot, modifiedKnotF, UncheckedPublicEntryV2.step,
      UncheckedPublicEntryV2.callbacks, knotF]
  | stmt s =>
    funext sc st memo
    rcases st with ⟨Γ,n⟩
    change UncheckedPublicEntryV2.statementWith C k s sc (Γ,n) memo = _
    rw [UncheckedPublicEntryV2.statementWith_dispatch]
    simp only [modifiedKnotF, base]
    split <;> (try simp_all only) <;> (try rfl)
    rename_i d a
    split <;> (try simp_all only) <;> (try rfl)
    rename_i unc
    cases ha : Semantics.lookupBy a Γ with
    | none => rfl
    | some ty =>
      cases ty <;> try (rfl)
      rename_i p w am
      cases p <;> try (rfl)
      cases hd : Semantics.lookupBy d Γ with
      | none => rfl
      | some ty =>
        cases ty <;> try (rfl)
        rename_i p dw dm
        cases p <;> try (rfl)
        dsimp only
        rw [UncheckedNegationProducerV2.withRawHook_run C _ Γ d a dw w n dm am sc memo unc hd ha]
        exact congrFun (congrFun (congrFun
          (UncheckedPublicEntryV2.producer_callback_independent C _ default w d a) sc)
            (Γ,n)) memo

/-- Reconstruct all public callbacks from their indexed complete actions. -/
def fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.Callbacks C where
  hoistCall := fun e => k (.hoist e)
  statement := fun s => k (.stmt s)
  callRet := fun f args res w t c rn sf => k (.callRet f args res w t c rn sf)

omit [FreshNames] in
/-- Indexing and reconstructing the public triple loses no callback. -/
theorem fromKnot_toKnot (C : Contract) (k : UncheckedPublicEntryV2.Callbacks C) :
    fromKnot C (toKnot C k) = k := by cases k; rfl

omit [FreshNames] in
/-- Reconstructing and indexing loses no complete indexed action. -/
theorem toKnot_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    toKnot C (fromKnot C k) = k := by funext i; cases i <;> rfl

/-- The correspondence also reconstructs the exact public functional.
This transports one application, without supplying a recursive fixed point. -/
theorem step_fromKnot (C : Contract) (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
    UncheckedPublicEntryV2.step C (fromKnot C k) = fromKnot C (modifiedKnotF C k) := by
  have h := congrArg (fromKnot C) (step_correspondence C (fromKnot C k))
  simpa only [fromKnot_toKnot, toKnot_fromKnot] using h

section Closure

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Stability of the original three-entry functional at any callback family
transfers to the modified functional: the only replaced arm is callback-free,
and every other complete action is the original one. -/
theorem modified_stable_of_stable (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : ElabV2.Stable μ (knotF C) K) : ElabV2.Stable μ (modifiedKnotF C) K := by
  intro i sc
  cases i with
  | hoist e => exact h (.hoist e) sc
  | callRet f args res w t c rn sf => exact h (.callRet f args res w t c rn sf) sc
  | stmt s =>
    funext st memo
    rcases st with ⟨Γ,n⟩
    have hs := congrFun (congrFun (h (.stmt s) sc) (Γ,n)) memo
    show modifiedKnotF C _ (.stmt s) sc (Γ,n) memo = modifiedKnotF C K (.stmt s) sc (Γ,n) memo
    simp only [ReaderT.run] at hs
    simp only [modifiedKnotF]
    split
    · rename_i d a
      split
      all_goals
        cases Semantics.lookupBy a Γ with
        | none => exact hs
        | some ty =>
          cases ty <;> try exact hs
          rename_i p _ _
          cases p <;> try exact hs
          cases Semantics.lookupBy d Γ with
          | none => exact hs
          | some ty =>
            cases ty <;> try exact hs
            rename_i p _ _
            cases p <;> first | exact hs | rfl
    · exact hs

/-- The public triple read off the modified knot under the computable cut of
`μ`. Closure is conditional on stability (`measuredPublic_closed`). -/
def measuredPublic (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    UncheckedPublicEntryV2.Callbacks C :=
  fromKnot C (ElabV2.fix μ (modifiedKnotF C))

/-- Conditional closure: stability of the modified functional at its own
measured knot makes the measured triple a fixed point of the public `step`,
for all three complete actions. This does not discharge stability. -/
theorem measuredPublic_closed (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (h : ElabV2.Stable μ (modifiedKnotF C) (ElabV2.fix μ (modifiedKnotF C))) :
    measuredPublic μ C = UncheckedPublicEntryV2.step C (measuredPublic μ C) := by
  unfold measuredPublic
  rw [step_fromKnot, ← ElabV2.fix_fixed h]

/-- Any closed public triple at which the modified functional is stable is
the measured one; closure plus stability determines every complete action. -/
theorem measuredPublic_unique (μ : ElabV2.Call → ElabScope → α) (C : Contract)
    (k : UncheckedPublicEntryV2.Callbacks C) (hk : k = UncheckedPublicEntryV2.step C k)
    (h : ElabV2.Stable μ (modifiedKnotF C) (toKnot C k)) : k = measuredPublic μ C := by
  have hK : toKnot C k = modifiedKnotF C (toKnot C k) := by
    rw [← step_correspondence, ← hk]
  rw [← fromKnot_toKnot C k, ElabV2.fix_unique hK h]
  rfl

/-- The state in which the modified functional selects its callback-free leaf. -/
def Guarded (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop :=
  ∃ d a w dw am dm, s = .assign (.name d) (.unop .neg (.name a)) ∧ sc.unchecked = true ∧
    Semantics.lookupBy a Γ = some (.val .int w am) ∧
    Semantics.lookupBy d Γ = some (.val .int dw dm)

/-- Arm decomposition at any callback family `K`: only the differing arm is
discharged here. Hoist and call arms are the original ones; the statement arm is
required of the original functional only outside the guarded leaf, at the exact
context, counter and memo. -/
theorem modified_stable_of_arms (C : Contract) (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (hoistArm : ∀ e sc, (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc)
    (stmtArm : ∀ s sc Γ n memo, ¬ Guarded s sc Γ →
      knotF C (ElabV2.cut μ (μ (.stmt s) sc) K) (.stmt s) sc (Γ,n) memo =
        knotF C K (.stmt s) sc (Γ,n) memo)
    (callArm : ∀ f args res w t c rn sf sc,
      (knotF C (ElabV2.cut μ (μ (.callRet f args res w t c rn sf) sc) K)
          (.callRet f args res w t c rn sf)).run sc =
        (knotF C K (.callRet f args res w t c rn sf)).run sc) :
    ElabV2.Stable μ (modifiedKnotF C) K := by
  intro i sc
  cases i with
  | hoist e => exact hoistArm e sc
  | callRet f args res w t c rn sf => exact callArm f args res w t c rn sf sc
  | stmt s =>
    funext st memo
    rcases st with ⟨Γ,n⟩
    show modifiedKnotF C _ (.stmt s) sc (Γ,n) memo = modifiedKnotF C K (.stmt s) sc (Γ,n) memo
    by_cases g : Guarded s sc Γ
    · obtain ⟨d, a, w, dw, am, dm, rfl, unc, ha, hd⟩ := g
      simp only [modifiedKnotF, ha, hd, unc, if_true]
    · have hs := stmtArm s sc Γ n memo g
      simp only [modifiedKnotF]
      split
      · rename_i d a
        split
        all_goals
          cases Semantics.lookupBy a Γ with
          | none => exact hs
          | some ty =>
            cases ty <;> try exact hs
            rename_i p _ _
            cases p <;> try exact hs
            cases Semantics.lookupBy d Γ with
            | none => exact hs
            | some ty =>
              cases ty <;> try exact hs
              rename_i p _ _
              cases p <;> first | exact hs | rfl
      · exact hs

end Closure

end Solidity.ModifiedCallbackClosureV2

/-! Generic hoist arm assemblies at an arbitrary callback family `K`. Statements
and proofs are those of `KnotStable/Hoist.lean` with the knot abstracted; the
fixed-knot statements there are their instances at `knotWith μ C`. -/
namespace Solidity.ModifiedCallbackClosureV2.Generic

open Semantics ElabAgree.HoistConditional ElabKnotLaws.Hoist

/-- Assemble the selected nonrecursive production cases at the measured knot
and its actual entry cutoff. Equality of `.run sc` retains every incoming
context, locals, counter and memo, and the complete success or error result.
No recursive callback or decrease premise is needed in these cases. -/
theorem nonrecursive_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : NonrecursiveDispatch e sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  funext st memo
  cases folded_to : e.foldConst with
  | error err =>
    exact foldError_cut_run μ (μ (.hoist e) sc) K
      e sc st memo err folded_to
  | ok folded =>
    cases folded with
    | num n =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.num n) sc st memo folded_to trivial
    | name x =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.name x) sc st memo folded_to trivial
    | bool b =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.bool b) sc st memo folded_to trivial
    | env key =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
        e (.env key) sc st memo folded_to trivial
    | tuple es =>
      exact leaf_cut_run μ (μ (.hoist e) sc) K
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
          K kind args sc st memo builtin bad
    | _ => simp only [NonrecursiveDispatch, folded_to] at selected

attribute [local irreducible] hoistWith

/-- The selected compound-assignment refusal reaches no callback. The guard
is read from the actual folded constructor; all other write cases remain open.
This applies the production write congruence without assuming callback agreement. -/
theorem opAssign_refusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.opAssign _ l _) => l.hasIncDec = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K))
        (.opAssign op l r) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.opAssign op l r) sc st memo
      exact ElabAgree.hoistWith_opAssign_agree C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) K))
        (ElabAgree.callBodyRec C K) sc op l r
        (fun pure_target => by simp only [selected, Bool.true_eq_false] at pure_target) st memo
    | _ => simp only [folded_to] at selected

/-- A unary arm with an actual folded numeric operand uses the closed
structural numeric producer. This includes negative constants produced by
folding a different source constructor, without a recursive cut obligation. -/
theorem numericUnary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ (.num _)) => True
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      cases a with
      | num n =>
        funext st memo
        change hoistWith C
          (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
          hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          (f == "abi.decode" || f == abiDecodeName) = true ∧
          args.length ≠ (if f = "abi.decode" then 2 else 4)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        K f args sc st memo name builtin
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = "erc7201" ∧
          match args with
          | [arg] => arg.bytesLit?.isSome = true
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
              K arg bs sc st memo builtin bytes
    | _ => simp only [folded_to] at selected

/-- A public decoder with a tuple type refuses before the generated internal
call. Its actual folded shape and builtin guard discharge the entry theorem
without a callback or rank-decrease premise. -/
theorem publicDecodeTuple_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [_, .tuple _]) =>
          sc.funs.all (·.1 != f) = true ∧ f = "abi.decode"
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
                K b (.tuple ts) sc st memo builtin (by intro impossible; cases impossible)
            | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

/-- The internal decoder refuses four arguments when the offset or length is
not a numeric constructor. The selected production shape supplies the refusal;
no callback observation or rank-decrease premise is needed. -/
theorem internalDecodeMalformed_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧ f = abiDecodeName ∧
          match args with
          | [_, _, .num _, .num _] => False
          | [_, _, _, _] => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        K abiDecodeName args sc st memo (Or.inr rfl) builtin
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.unop _ a) => match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | unop op a =>
      have child : ElabAgree.Agree sc
          ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
        cases a <;> simp only [folded_to] at selected
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
      exact ElabAgree.hoistWith_unop_agree C _ _ sc e a op folded_to child st memo
    | _ => simp only [folded_to] at selected

/-- Ordinary binary dispatch with actual leaf operands preserves both
production evaluation orders, capture/refusal and narrow conversion. Power
and short-circuit arms remain separate cases of the eventual full theorem. -/
theorem leafBinary_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => (op == .pow) = false ∧ op.shortCircuits = false ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
      ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
      ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)) e sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) e sc st memo
      apply ElabAgree.hoistWith_ordinaryBinop_agree C _ _ sc e a b op folded_to ordinary eager
      exact ElabAgree.hoistBinopWith_agree C _ _ sc op a b (child a left) (child b right)
    | _ => simp only [folded_to] at selected

/-- Actual short-circuit dispatch with a leaf left operand and a number, name,
boolean or environment expression on the right needs no generated statement callback: its reached effects test is false.
Other short-circuit inputs remain obligations of the universal Hoist theorem. -/
theorem leafShortCircuit_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.binop op a b) => op.shortCircuits = true ∧
          (match a with
            | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
            | _ => False) ∧
          (match b with
            | .num .. | .name .. | .bool .. | .env .. => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            (ElabV2.cut μ (μ (.hoist (.binop op a b)) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.binop op a b)) sc) K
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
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
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            (ElabV2.cut μ (μ (.hoist (.ternary c a b)) sc) K)).hoist c)
          ((ElabAgree.callBodyRec C K).hoist c) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.ternary c a b)) sc) K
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
          (ElabAgree.Conversion.select C sc f args).isSome = true ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
          (μ (.hoist (.call f args)) sc) K sc st memo f args arm chosen bad
    | _ => simp only [folded_to] at selected

/-- Actual field, index and array-allocation dispatch with leaf operands
uses the production basic congruences, including their capture, type checks
and refusals. Recursive operands and the distinct `#array` family remain open. -/
theorem leafAccess_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.field a _) => leaf a
      | .ok (.index a b) => leaf a ∧ leaf b
      | .ok (.newArr _ n) => leaf n
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
        ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.field a f)) sc) K))
        (.field a f) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.field a f) sc st memo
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.index a b)) sc) K))
        (.index a b) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.index a b) sc st memo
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.newArr T n)) sc) K))
        (.newArr T n) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.newArr T n) sc st memo
      exact ElabAgree.hoistWith_newArr_agree C _ _ sc T n (child n selected) st memo
    | _ => simp only [folded_to] at selected

/-- Actual builtin byte-prefix calls with an unparsed width, a width outside
1..32, or a wrong argument count refuse before reaching any callback. The
selector reads production guards, without assuming a dynamic-bytes observation. -/
theorem bytesPrefixRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match (f.drop 12).toNat? with
          | none => True
          | some n => if (0 < n && n ≤ 32) then args.length ≠ 1 else True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f args)) sc) K))
        (.call f args) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.call f args) sc st memo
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) =>
          (ElabAgree.Conversion.select C sc f [a]).isSome = true ∧
          (match a with
          | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
              (μ (.hoist (.call f [a])) sc) K sc st memo f [a] arm chosen
            intro arg singleton
            have same : a = arg := by injection singleton
            subst arg
            have leaf_run := leaf_cut_run μ (μ (.hoist (.call f [a])) sc)
              K a a sc st memo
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [a]) => sc.funs.all (·.1 != f) = true ∧
          f.startsWith "#bytesPrefix" = true ∧
          (match a with
          | .num .. | .bool .. | .env .. | .tuple .. => True
          | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.call f [a])) sc) K))
            (.call f [a]) sc st memo =
            hoistWith C (ElabAgree.callBodyRec C K) (.call f [a]) sc st memo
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : let leaf := fun a : RawExpr => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      match e.foldConst with
      | .ok (.modular _ a b k) => leaf a ∧ leaf b ∧ leaf k
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
  have child (a : RawExpr)
      (leaf : match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False) : ElabAgree.Agree sc
        ((ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist e) sc) K)).hoist a)
        ((ElabAgree.callBodyRec C K).hoist a) := by
    intro st memo
    have leaf_run := leaf_cut_run μ (μ (.hoist e) sc) K a a sc st memo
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
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.modular op a b k)) sc) K))
        (.modular op a b k) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.modular op a b k) sc st memo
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.incDec _ a) => match a with
        | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
        | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) K)).hoist a)
          ((ElabAgree.callBodyRec C K).hoist a) := by
        intro st memo
        have leaf_run := leaf_cut_run μ (μ (.hoist (.incDec op a)) sc)
          K a a sc st memo
        cases a <;> try contradiction
        case num n => simp only [ElabAgree.Arithmetic.closed_num_eq]
        all_goals
          simp only [structural_entry]
          exact leaf_run rfl trivial
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.incDec op a)) sc) K))
        (.incDec op a) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C K) (.incDec op a) sc st memo
      exact ElabAgree.hoistWith_incDec_agree C _ _ sc op a child st memo
    | _ => simp only [folded_to] at selected

/-- Actual named-initializer refusals reach no reordered callback. The selected
case reads the production field, name-list and effect guards; successful named
initializers and their transformed call remain obligations of the full arm. -/
theorem namedRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.named f ns args) =>
        let fs := (C.structFields f).map (·.1)
        fs.isEmpty = true ∨ (ns.length == fs.length && fs.all ns.contains) = false ∨
          (ns != fs && args.any (·.hasIncDec)) = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        K sc st memo f ns args (by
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) =>
        sc.funs.all (·.1 != f) = true ∧ isHashName f = true ∧
          f ≠ "ecrecover" ∧ ∃ ts, args = [.tuple ts]
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        let k := K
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f []) =>
        sc.funs.all (·.1 != f) = true ∧
          (f = "abi.encodeWithSelector" ∨ f = "abi.encodeWithSignature" ∨
            f = "abi.encodeCall")
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        generalize K = k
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (_ :: rest)) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧ rest.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        generalize K = k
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with | .name _ | .field _ _ => False | _ => True)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            generalize K = k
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f [g, _]) =>
        sc.funs.all (·.1 != f) = true ∧ f = "abi.encodeCall" ∧
          (match g with
            | .field (.bool _) _ | .field (.tuple _) _ => True
            | _ => False)
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
            generalize K = k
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
    (μ : ElabV2.Call → ElabScope → α)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f args) => sc.funs.all (·.1 != f) = true ∧
          f = "erc7201" ∧ args.length ≠ 1
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) K) (.hoist e)).run sc =
      (knotF C K (.hoist e)).run sc := by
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
        K args sc st memo builtin (by
          intro a shape
          subst args
          exact (bad rfl).elim)
    | _ => simp only [folded_to] at selected

/-- Instance at the measured modified knot: the selected nonrecursive hoist
cases discharge `modified_stable_of_arms`'s hoist premise there. -/
theorem modified_nonrecursive_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : NonrecursiveDispatch e sc) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (ElabV2.fix μ (modifiedKnotF C))) (.hoist e)).run sc =
      (knotF C (ElabV2.fix μ (modifiedKnotF C)) (.hoist e)).run sc :=
  nonrecursive_dispatch μ (ElabV2.fix μ (modifiedKnotF C)) e sc selected

end Solidity.ModifiedCallbackClosureV2.Generic
