import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLexLift
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.AnyHoist

/-!
# Statements whose own expressions generate statements, in any well-founded order

`StmtDecreases/AnyHoist.lean` bounds these statements for a potential in `Nat`, and the general
theorems of `StmtDecreases/BoundsV2.lean` ask that the prepared expressions are `quiet`. Here the
results of `AnyHoist` hold for a potential `p : Call → ElabScope → α` in any type with a
`WellFoundedRelation`, such as the nested product of the final rank. No proof assumes the order
transitive; the measured knot needs it decidable.

* `BranchBoundsV2`, `HoistBoundsV2`: the landed structures in the order of `α`, with the same
  guards, output relation `R` and selection `S`. At `Nat` they are the landed ones
  (`branchBoundsV2_iff`, `hoistBoundsV2_iff`).
* `anyDataV2`, `anyReasonV2`, `anyTransferArgsV2`, `anyTransferV2`, `anyLoopV2`, `anyHoistV2`: the
  landed theorems. `WithinV2`, that the hoisted values of the measured knot stay within `R`, is a
  hypothesis; the step `et3r-rank-open-discharge` supplies it.
* The theorems named like fields of `StatementCasesV2.StatementFamilies` have the statement of the
  field as conclusion. Seventeen follow from both structures, `WithinV2` and the selection of the
  family's statements. `transfer` takes `WithinV2` and its own inequality `low`; `loweredLoop` takes
  `BranchBoundsV2`, `WithinV2` and its own `low`. A `low` at a pair is `rel_iff` at each request.
  `pushIncDecChecked` and `pushOpAssignChecked` are the fields `pushIncDec` and `pushOpAssign` at
  checked scopes only, as `hoistOnly` selects them; they do not fill the fields.
* `branchBoundsV2_pair`, `hoistBoundsV2_pair`: at `StatementLexLift.pair d q` the two structures ask
  exactly `Falls` at each site, for `d` in any well-founded type, so also for
  `d := pair leading payment`.

**Conditional**: no bound is claimed at a concrete potential, and neither `R` nor `S` is chosen.
`RankPotential.own_conflict` refutes some bounds beside `MemberBounds` at `Within`, for potentials
in `Nat`, so a caller may have to select. This does not prove `Solidity.Goals.elabKernelTotal`.

## The fields of `StatementFamilies` not covered here

*General* is any well-founded order. Theorems are under `Solidity.ElabAgree`, those of
`StatementCasesV2` and `TryPushFamilies` beside this module. *rest* is the step
`et3r-stmt-decrease-bounds-rest`, which owns the family. A theorem named in a rest row is that
step's: it bounds one statement at one entry, for potentials in `Nat` only, from inequalities of its
own. `anyDecl` and `anyAssign` are in `StmtDecreases/Assign.lean`; the other three belong to that
step's modules `WrapAssign`, `PushWrap` and `ValueCall`. Every rest row lacks a general form.

| field | landed theorem or step | form |
|---|---|---|
| `inertStmt`, `returned`, `decl`, `declStorage`, `declMemory`, `revertReason` | the same names in `StatementCasesV2` | general, no bounds |
| `block`, `unchecked`, `checked`, `loop` | the same names in `StmtDecreases.V2` | general, from all of `StmtBoundsV2` |
| `tryCall` | `TryDecreases.tryCallV2`, `TryPushFamilies.tryCall` | general, from `TryBoundsV2` and `OutputsWithin`; the second at `pair d (potential C)` |
| `receiverPush` | `ReceiverPushDecreasesV2.receiverPushV2`, `TryPushFamilies.receiverPush` | general, from `ReceiverPushBoundsV2` and `OutputsWithin`; the second at `pair d (potential C)` |
| `pushIncDec`, `pushOpAssign` inside `unchecked` | rest, `anyWrappedPush` | `Nat`, per entry |
| `declInit` | rest, `anyDecl` | `Nat`, per entry |
| `declStorageInit`, `declMemoryInit`, `sliceBase` | rest | none named here |
| `assign`, `opAssignOther` | rest, `anyAssign`, `anyOpAssign` | `Nat`, per entry |
| `pushValue`, `pushEmpty`, `pushMany`, `pop` | rest | none named here |
| `callName`, `callMember`, `callValue` | rest | none named here |
| `sendAllGas` | rest, `anyValueSend` | `Nat`, per entry |
| `revertErr`, `requireErr` | rest | none named here |
| `tupleDecl`, `tupleDeclSlice`, `tupleAssign`, `tupleAssignSlice` | rest | none named here |

`TryPushPayment.try_family` and `push_family` give `tryCall` and `receiverPush` at
`pair (pair c payment) (potential C)`, from conditions on `c` and on the output relation.
The certificates in `StmtDecreases/Value.lean`, `Tuple.lean` and `Call.lean` (except `CallBelow.lift`)
serve parts of the rest rows; they name no potential, so they serve any order.
`StatementCases.OpenFamilies` also names the open families, but only for potentials in `Nat`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.AnyHoistV2
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open StatementCasesV2 (Always StatementFamilies)
open StatementLexLift (pair Falls rel_iff)

/-! ## The bounds -/

/-- `StmtDecreases.BranchBounds` for a potential in any well-founded order. -/
structure BranchBoundsV2 [FreshNames] {α : Type} [WellFoundedRelation α] (C : Contract)
    (p : Call → ElabScope → α) : Prop where
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    WellFoundedRelation.rel (p (.stmt s) {sc with top := false}) (p (.stmt (.ite c t e)) sc)
  body : ∀ a c ss sc, ∀ t ∈ ss,
    WellFoundedRelation.rel (p (.stmt t) {sc with top := false}) (p (.stmt (.loop a c ss)) sc)
  message : ∀ c m sc,
    WellFoundedRelation.rel (p (.stmt (.revertMsg m)) {sc with top := false}) (p (.stmt (.requireMsg c m)) sc)
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true →
    WellFoundedRelation.rel (p (.stmt (.revertReason m')) {sc with top := false}) (p (.stmt (.requireReason c m)) sc)

/-- `StmtDecreases.HoistBounds` for a potential in any well-founded order; the remarks there on
`R` and on what the fields range over apply here too. -/
structure HoistBoundsV2 [FreshNames] {α : Type} [WellFoundedRelation α] (C : Contract)
    (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) (S : RawStmt → Prop) : Prop where
  /-- Whatever hoisting an own expression requests, at the same reader. -/
  own : ∀ s s' Γ sc, S s → hoistOnly sc s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    ∀ i, Requests C R e i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
  /-- The holder of computed revert data. -/
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v →
    WellFoundedRelation.rel (p (.stmt (holder "bytes" x v)) sc) (p (.stmt (w m)) sc)
  /-- The holder of a computed reason of `require`. -/
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
    WellFoundedRelation.rel (p (.stmt (holder "string" x v)) sc) (p (.stmt (.requireReason c m)) sc)
  /-- The generated revert that reads the holder, at its branch reader. -/
  read : ∀ c m x sc, S (.requireReason c m) →
    WellFoundedRelation.rel (p (.stmt (.revertReason (.name x))) {sc with top := false})
      (p (.stmt (.requireReason c m)) sc)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}

/-- At `Nat`, `BranchBoundsV2` is the landed structure. -/
theorem branchBoundsV2_iff {p : Call → ElabScope → Nat} : BranchBoundsV2 C p ↔ BranchBounds C p :=
  ⟨fun b => ⟨b.branch, b.body, b.message, b.reason⟩, fun b => ⟨b.branch, b.body, b.message, b.reason⟩⟩

/-- At `Nat`, `HoistBoundsV2` is the landed structure. -/
theorem hoistBoundsV2_iff {p : Call → ElabScope → Nat} : HoistBoundsV2 C R p S ↔ HoistBounds C R p S :=
  ⟨fun h => ⟨h.own, h.data, h.held, h.read⟩, fun h => ⟨h.own, h.data, h.held, h.read⟩⟩

/-! ## The general theorems -/

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- The premise on the measured knot: what hoisting returns stays within `R`. -/
abbrev WithinV2 (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop :=
  OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)

/-- An expression whose requests are all below the statement. -/
theorem low_hoistsV2 (out : WithinV2 C R p) {s : RawStmt} {sc : ElabScope} {e : RawExpr}
    (low : ∀ i, Requests C R e i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    Hoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e := fun st memo =>
  let ⟨sites, trace, all⟩ := HoistCallTailDecreases.hoist_covered
    (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) e sc st memo
  ⟨sites, .ofV1 trace, fun ⟨i, _, _, _⟩ m => by
    obtain ⟨same, request⟩ := all _ m
    cases same; exact ReceiverPushDecreasesV2.underV2_request request (low i request)⟩

/-- An own expression of a covered statement. -/
theorem HoistBoundsV2.hoists (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p) {s s' : RawStmt}
    {sc : ElabScope} {Γ : ECtx} (chosen : S s) (one : hoistOnly sc s = true)
    (prep : Prepared C sc Γ s s') {e : RawExpr} (he : e ∈ s'.exprs) :
    Hoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e :=
  low_hoistsV2 out (h.own s s' Γ sc chosen one prep e he)

/-- `revert(s);` and raw revert data. -/
theorem anyDataV2 (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p) {w : RawExpr → RawStmt}
    (form : w = .revertReason ∨ w = .revertRaw) (m : RawExpr) (sc st memo) (chosen : S (w m)) :
    StmtSelectedDecreasesAt C p (w m) sc st memo :=
  revertData_below form m sc st memo fun m' prep =>
    ⟨h.hoists out chosen (by rcases form with rfl | rfl <;> rfl) prep
        (by rcases form with rfl | rfl <;> simp [RawStmt.exprs]),
      fun v _ _ _ _ run x _ _ => Prod.Lex.right _
        (h.data w form m m' _ x _ sc chosen prep (out m' sc v ⟨_, _, _, _, run⟩))⟩

/-- `require(c, s);`, with a literal or a computed reason. -/
theorem anyReasonV2 (b : BranchBoundsV2 C p) (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p)
    (c m : RawExpr) (sc st memo) (chosen : S (.requireReason c m)) :
    StmtSelectedDecreasesAt C p (.requireReason c m) sc st memo := by
  by_cases literal : ∃ c' m', Prepared C sc st.1 (.requireReason c m) (.requireReason c' m') ∧
      m'.bytesLit?.isSome = true
  · obtain ⟨c₀, m₀, prep₀, lit⟩ := literal
    refine requireReason_hoists c m sc st memo fun c' m' prep => ?_
    cases prepared_unique prep₀ prep
    exact ⟨lit, h.hoists out chosen rfl prep (by simp [RawStmt.exprs]), fun _ _ =>
      V2.under_branch rfl rfl rfl (b.reason c _ m _ st.1 sc prep lit)⟩
  · exact requireHeld_below c m sc st memo (fun c' m' prep =>
      ⟨Option.not_isSome_iff_eq_none.mp fun lit => literal ⟨c', m', prep, lit⟩,
        h.hoists out chosen rfl prep (by simp [RawStmt.exprs]),
        h.hoists out chosen rfl prep (by simp [RawStmt.exprs]), fun v _ _ _ _ run x _ _ =>
          Prod.Lex.right _ (h.held c c' m m' _ x _ sc chosen prep (out m' sc v ⟨_, _, _, _, run⟩))⟩)
      fun x _ _ => V2.under_branch rfl rfl rfl (h.read c m x sc chosen)

/-- `e.transfer(as);` for any argument list. -/
theorem anyTransferArgsV2 (out : WithinV2 C R p) (e : RawExpr) (as : List RawExpr) (sc st memo)
    (low : ∀ Γ e' as', Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.field e "transfer") as)) sc)) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") as) sc st memo :=
  transferArgs_below e as sc st memo fun e' as' prep =>
    ⟨low_hoistsV2 out fun i m => low _ e' as' prep i (.inl m),
      fun a ha => low_hoistsV2 out fun i m => low _ e' as' prep i (.inr ⟨a, ha, m⟩)⟩

/-- `e.transfer(a);`. -/
theorem anyTransferV2 (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p) (e a : RawExpr) (sc st memo)
    (chosen : S (.call (.field e "transfer") [a])) :
    StmtSelectedDecreasesAt C p (.call (.field e "transfer") [a]) sc st memo :=
  anyTransferArgsV2 out e [a] sc st memo fun Γ e' as' prep i request => by
    obtain ⟨a', rfl⟩ := prepared_one prep
    have own {x} (hx) := h.own _ _ Γ sc chosen rfl prep x hx i
    rcases request with request | ⟨_, ha, request⟩
    · exact own (x := .field e' "transfer") (by simp [RawStmt.exprs])
        (.operand (by simp [HoistCallTailDecreases.operands]) request)
    · cases List.mem_singleton.mp ha; exact own (by simp [RawStmt.exprs]) request

/-- **A lowered loop** with any condition, invariants, variant and quantified clauses. -/
theorem anyLoopV2 (b : BranchBoundsV2 C p) (out : WithinV2 C R p) (a : RawLoopSpec) (c : RawExpr)
    (ss : List RawStmt) (sc st memo)
    (low : ∀ Γ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c',
      ∀ i, Requests C R e i → WellFoundedRelation.rel (p i sc) (p (.stmt (.loop a c ss)) sc)) :
    StmtSelectedDecreasesAt C p (.loop a c ss) sc st memo :=
  loweredLoop_hoists a c ss sc st memo (fun a' c' prep e he => low_hoistsV2 out (low _ a' c' prep e he))
    fun t ht _ _ => V2.under_branch rfl rfl rfl (b.body a c ss sc t ht)

/-- **The decrease of each statement selected by `S` and `hoistOnly`**, in any well-founded order,
from the branch and hoist bounds and `WithinV2`. -/
theorem anyHoistV2 (b : BranchBoundsV2 C p) (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p)
    (s : RawStmt) (sc st memo) (chosen : S s) (one : hoistOnly sc s = true) :
    StmtSelectedDecreasesAt C p s sc st memo := by
  have own {s'} (prep : Prepared C sc st.1 s s') {e} (he : e ∈ s'.exprs) := h.hoists out chosen one prep he
  unfold hoistOnly at one
  split at one <;> try (cases one; done)
  case h_1 c t e =>
    exact ite_hoists c t e sc st memo (fun _ prep => own prep (by simp [RawStmt.exprs]))
      fun s hs _ _ => V2.under_branch rfl rfl rfl (b.branch c t e sc s hs)
  case h_2 c => exact require_hoists c sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_3 c => exact assert_hoists c sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_4 op e => exact incDec_hoists op e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_5 T x e => exact declPush_hoists T x e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_6 T x e =>
    exact declStoragePush_hoists T x e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_7 e => exact delete_hoists e sc st memo fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_8 x op e =>
    exact assignIncDec_hoists x op e sc st memo fun _ _ prep => own prep (by simp [RawStmt.exprs])
  case h_9 l e =>
    exact assignPush_hoists l e sc st memo fun _ _ prep _ ha => own prep (by simpa [RawStmt.exprs] using ha)
  case h_10 args => exact eval_hoists args sc st memo fun _ prep _ ha => own prep ha
  case h_11 T x r a =>
    exact send_hoists T x r a sc st memo fun _ _ _ prep _ he => own prep (by
      rcases he with rfl | rfl <;> cases T <;> simp [RawStmt.exprs])
  case h_12 e a => exact anyTransferV2 h out e a sc st memo chosen
  case h_13 c m =>
    exact requireMsg_hoists c m sc st memo (fun _ prep => own prep (by simp [RawStmt.exprs]))
      fun _ _ => V2.under_branch rfl rfl rfl (b.message c m sc)
  case h_14 c m => exact anyReasonV2 b h out c m sc st memo chosen
  case h_15 m => exact anyDataV2 h out (.inl rfl) m sc st memo chosen
  case h_16 m => exact anyDataV2 h out (.inr rfl) m sc st memo chosen
  case h_17 op l r =>
    exact opAssign_hoists op l r sc st memo one fun _ _ prep =>
      ⟨own prep (by simp [RawStmt.exprs]), own prep (by simp [RawStmt.exprs])⟩
  case h_18 op e =>
    exact pushIncDec_hoists op e sc st memo (by simpa using one)
      fun _ prep => own prep (by simp [RawStmt.exprs])
  case h_19 op e r =>
    exact pushOpAssign_hoists op e r sc st memo (by simpa using one)
      fun _ _ prep _ ha => own prep (by simpa [RawStmt.exprs] using ha)

/-! ## The fields of `StatementFamilies`

`chosen` selects the statements of the family; `HoistBoundsV2` asks nothing of the others. -/
section Fields
variable (b : BranchBoundsV2 C p) (h : HoistBoundsV2 C R p S) (out : WithinV2 C R p)
include b h out

/-- The field `conditional`. -/
theorem conditional (chosen : ∀ c t e, S (.ite c t e)) : ∀ c t e, Always C p (.ite c t e) :=
  fun c t e sc st memo => anyHoistV2 b h out _ sc st memo (chosen c t e) rfl

/-- The field `require`. -/
theorem require (chosen : ∀ c, S (.require c)) : ∀ c, Always C p (.require c) :=
  fun c sc st memo => anyHoistV2 b h out _ sc st memo (chosen c) rfl

/-- The field `assert`. -/
theorem assert (chosen : ∀ c, S (.assert c)) : ∀ c, Always C p (.assert c) :=
  fun c sc st memo => anyHoistV2 b h out _ sc st memo (chosen c) rfl

/-- The field `incDec`. -/
theorem incDec (chosen : ∀ op e, S (.incDec op e)) : ∀ op e, Always C p (.incDec op e) :=
  fun op e sc st memo => anyHoistV2 b h out _ sc st memo (chosen op e) rfl

/-- The field `delete`. -/
theorem delete (chosen : ∀ e, S (.delete e)) : ∀ e, Always C p (.delete e) :=
  fun e sc st memo => anyHoistV2 b h out _ sc st memo (chosen e) rfl

/-- The field `assignIncDec`. -/
theorem assignIncDec (chosen : ∀ x op e, S (.assignIncDec x op e)) :
    ∀ x op e, Always C p (.assignIncDec x op e) :=
  fun x op e sc st memo => anyHoistV2 b h out _ sc st memo (chosen x op e) rfl

/-- The field `assignPush`. -/
theorem assignPush (chosen : ∀ l e, S (.assignPush l e)) : ∀ l e, Always C p (.assignPush l e) :=
  fun l e sc st memo => anyHoistV2 b h out _ sc st memo (chosen l e) rfl

/-- The field `declPush`. -/
theorem declPush (chosen : ∀ T x e, S (.declPush T x e)) : ∀ T x e, Always C p (.declPush T x e) :=
  fun T x e sc st memo => anyHoistV2 b h out _ sc st memo (chosen T x e) rfl

/-- The field `declStoragePush`. -/
theorem declStoragePush (chosen : ∀ T x e, S (.declStoragePush T x e)) :
    ∀ T x e, Always C p (.declStoragePush T x e) :=
  fun T x e sc st memo => anyHoistV2 b h out _ sc st memo (chosen T x e) rfl

/-- The field `opAssign`: `l op= r;` for `+= -= *= /= %=`. -/
theorem opAssign (chosen : ∀ op l r, op.hasCompoundAssign = true → S (.opAssign op l r)) :
    ∀ op l r, op.hasCompoundAssign = true → Always C p (.opAssign op l r) :=
  fun op l r one sc st memo => anyHoistV2 b h out _ sc st memo (chosen op l r one) one

/-- The field `discarded`. -/
theorem discarded (chosen : ∀ args, S (.eval args)) : ∀ args, Always C p (.eval args) :=
  fun args sc st memo => anyHoistV2 b h out _ sc st memo (chosen args) rfl

/-- The field `send`: not forwarding all the gas. -/
theorem send (chosen : ∀ T x r a, S (.send T x r a false)) : ∀ T x r a, Always C p (.send T x r a false) :=
  fun T x r a sc st memo => anyHoistV2 b h out _ sc st memo (chosen T x r a) rfl

/-- The field `requireMsg`. -/
theorem requireMsg (chosen : ∀ c m, S (.requireMsg c m)) : ∀ c m, Always C p (.requireMsg c m) :=
  fun c m sc st memo => anyHoistV2 b h out _ sc st memo (chosen c m) rfl

/-- The field `requireReason`: a literal reason. -/
theorem requireReason (chosen : ∀ c m, m.bytesLit?.isSome = true → S (.requireReason c m)) :
    ∀ c m, m.bytesLit?.isSome = true → Always C p (.requireReason c m) :=
  fun c m lit sc st memo => anyHoistV2 b h out _ sc st memo (chosen c m lit) rfl

/-- The field `requireReasonComputed`: any other reason. -/
theorem requireReasonComputed (chosen : ∀ c m, m.bytesLit?.isSome = false → S (.requireReason c m)) :
    ∀ c m, m.bytesLit?.isSome = false → Always C p (.requireReason c m) :=
  fun c m lit sc st memo => anyHoistV2 b h out _ sc st memo (chosen c m lit) rfl

/-- The field `revertReasonComputed`: a reason that is no literal. -/
theorem revertReasonComputed (chosen : ∀ m, m.bytesLit?.isSome = false → S (.revertReason m)) :
    ∀ m, m.bytesLit?.isSome = false → Always C p (.revertReason m) :=
  fun m lit sc st memo => anyHoistV2 b h out _ sc st memo (chosen m lit) rfl

/-- The field `revertRaw`. -/
theorem revertRaw (chosen : ∀ d, S (.revertRaw d)) : ∀ d, Always C p (.revertRaw d) :=
  fun d sc st memo => anyHoistV2 b h out _ sc st memo (chosen d) rfl

/-- The field `pushIncDec` at **checked scopes only**: inside `unchecked` production generates a
push, which is not covered. -/
theorem pushIncDecChecked (chosen : ∀ op e, S (.pushIncDec op e)) : ∀ op e sc st memo,
    sc.unchecked = false → StmtSelectedDecreasesAt C p (.pushIncDec op e) sc st memo :=
  fun op e sc st memo checked => anyHoistV2 b h out _ sc st memo (chosen op e) (by simp [hoistOnly, checked])

/-- The field `pushOpAssign` at **checked scopes only**, likewise. -/
theorem pushOpAssignChecked (chosen : ∀ op e r, S (.pushOpAssign op e r)) : ∀ op e r sc st memo,
    sc.unchecked = false → StmtSelectedDecreasesAt C p (.pushOpAssign op e r) sc st memo :=
  fun op e r sc st memo checked =>
    anyHoistV2 b h out _ sc st memo (chosen op e r) (by simp [hoistOnly, checked])

omit b h in
/-- The field `transfer`, for any argument list. `HoistBoundsV2` speaks of one argument only, so
the inequality is the hypothesis `low`. -/
theorem transfer (low : ∀ e as Γ e' as' sc,
      Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.field e "transfer") as)) sc)) :
    ∀ e as, Always C p (.call (.field e "transfer") as) :=
  fun e as sc st memo => anyTransferArgsV2 out e as sc st memo fun Γ e' as' => low e as Γ e' as' sc

omit h in
/-- The field `loweredLoop`. `low` bounds the prepared condition and clauses. -/
theorem loweredLoop (low : ∀ a c ss Γ a' c' sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', ∀ i, Requests C R e i →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.loop a c ss)) sc)) :
    ∀ a c ss, Always C p (.loop a c ss) :=
  fun a c ss sc st memo => anyLoopV2 b out a c ss sc st memo fun Γ a' c' => low a c ss Γ a' c' sc

end Fields

/-! ## At a lexicographic pair -/
section Pair
variable {β : Type} [WellFoundedRelation β]

/-- `i` at `sc'` falls below the statement `s` at `sc`, at the pair `(d, q)`. -/
abbrev FallsUnder (d : Call → ElabScope → β) (q : Call → ElabScope → Nat) (i : Call) (sc' : ElabScope)
    (s : RawStmt) (sc : ElabScope) : Prop :=
  Falls d q i sc' (d (.stmt s) sc) (q (.stmt s) sc)

variable (C R S) (d : Call → ElabScope → β) (q : Call → ElabScope → Nat)

/-- What `BranchBoundsV2` asks at `pair d q`: `Falls` at each site. -/
structure BranchFalls : Prop where
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → FallsUnder d q (.stmt s) {sc with top := false} (.ite c t e) sc
  body : ∀ a c ss sc, ∀ t ∈ ss, FallsUnder d q (.stmt t) {sc with top := false} (.loop a c ss) sc
  message : ∀ c m sc, FallsUnder d q (.stmt (.revertMsg m)) {sc with top := false} (.requireMsg c m) sc
  reason : ∀ c c' m m' Γ sc, Prepared C sc Γ (.requireReason c m) (.requireReason c' m') →
    m'.bytesLit?.isSome = true →
    FallsUnder d q (.stmt (.revertReason m')) {sc with top := false} (.requireReason c m) sc

/-- What `HoistBoundsV2` asks at `pair d q`: `Falls` at each site. -/
structure HoistFalls : Prop where
  own : ∀ s s' Γ sc, S s → hoistOnly sc s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    ∀ i, Requests C R e i → FallsUnder d q i sc s sc
  data : ∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw → ∀ m m' v x Γ sc, S (w m) →
    Prepared C sc Γ (w m) (w m') → R m' v → FallsUnder d q (.stmt (holder "bytes" x v)) sc (w m) sc
  held : ∀ c c' m m' v x Γ sc, S (.requireReason c m) →
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → R m' v →
    FallsUnder d q (.stmt (holder "string" x v)) sc (.requireReason c m) sc
  read : ∀ c m x sc, S (.requireReason c m) →
    FallsUnder d q (.stmt (.revertReason (.name x))) {sc with top := false} (.requireReason c m) sc

variable {C R S d q}

/-- **`BranchBoundsV2` at the pair**, exactly. -/
theorem branchBoundsV2_pair : BranchBoundsV2 C (pair d q) ↔ BranchFalls C d q :=
  ⟨fun b => ⟨fun c t e sc s hs => rel_iff.mp (b.branch c t e sc s hs),
      fun a c ss sc t ht => rel_iff.mp (b.body a c ss sc t ht), fun c m sc => rel_iff.mp (b.message c m sc),
      fun c c' m m' Γ sc prep lit => rel_iff.mp (b.reason c c' m m' Γ sc prep lit)⟩,
    fun b => ⟨fun c t e sc s hs => rel_iff.mpr (b.branch c t e sc s hs),
      fun a c ss sc t ht => rel_iff.mpr (b.body a c ss sc t ht), fun c m sc => rel_iff.mpr (b.message c m sc),
      fun c c' m m' Γ sc prep lit => rel_iff.mpr (b.reason c c' m m' Γ sc prep lit)⟩⟩

/-- **`HoistBoundsV2` at the pair**, exactly. -/
theorem hoistBoundsV2_pair : HoistBoundsV2 C R (pair d q) S ↔ HoistFalls C R S d q :=
  ⟨fun h => ⟨fun s s' Γ sc hs one prep e he i hi => rel_iff.mp (h.own s s' Γ sc hs one prep e he i hi),
      fun w form m m' v x Γ sc hs prep hv => rel_iff.mp (h.data w form m m' v x Γ sc hs prep hv),
      fun c c' m m' v x Γ sc hs prep hv => rel_iff.mp (h.held c c' m m' v x Γ sc hs prep hv),
      fun c m x sc hs => rel_iff.mp (h.read c m x sc hs)⟩,
    fun h => ⟨fun s s' Γ sc hs one prep e he i hi => rel_iff.mpr (h.own s s' Γ sc hs one prep e he i hi),
      fun w form m m' v x Γ sc hs prep hv => rel_iff.mpr (h.data w form m m' v x Γ sc hs prep hv),
      fun c c' m m' v x Γ sc hs prep hv => rel_iff.mpr (h.held c c' m m' v x Γ sc hs prep hv),
      fun c m x sc hs => rel_iff.mpr (h.read c m x sc hs)⟩⟩

/-- `anyHoistV2` at the shape of the final rank: `d := pair leading payment`, both arbitrary. -/
example (leading : Call → ElabScope → β) (payment : Call → ElabScope → Nat)
    [DecidableRel (WellFoundedRelation.rel (α := (β × Nat) × Nat))]
    (b : BranchFalls C (pair leading payment) q) (h : HoistFalls C R S (pair leading payment) q)
    (out : WithinV2 C R (pair (pair leading payment) q)) (s : RawStmt) (sc st memo) (chosen : S s)
    (one : hoistOnly sc s = true) :
    StmtSelectedDecreasesAt C (pair (pair leading payment) q) s sc st memo :=
  anyHoistV2 (branchBoundsV2_pair.mpr b) (hoistBoundsV2_pair.mpr h) out s sc st memo chosen one

end Pair

/-! ## Checks -/

/-- The landed `anyHoist` is the instance at `Nat`. -/
example {p : Call → ElabScope → Nat} (b : BranchBounds C p) (h : HoistBounds C R p S)
    (out : Within C R p) (s : RawStmt) (sc st memo) (chosen : S s) (one : hoistOnly sc s = true) :
    StmtSelectedDecreasesAt C p s sc st memo :=
  anyHoistV2 (branchBoundsV2_iff.mpr b) (hoistBoundsV2_iff.mpr h) out s sc st memo chosen one

/-- Nineteen theorems above fill their fields; `rest` supplies the others. That every statement can
be selected is assumed, not claimed. -/
example (rest : StatementFamilies C p) (b : BranchBoundsV2 C p) (h : HoistBoundsV2 C R p S)
    (out : WithinV2 C R p) (all : ∀ s, S s)
    (lowTransfer : ∀ e as Γ e' as' sc,
      Prepared C sc Γ (.call (.field e "transfer") as) (.call (.field e' "transfer") as') →
      ∀ i, (Requests C R e' i ∨ ∃ a ∈ as', Requests C R a i) →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.call (.field e "transfer") as)) sc))
    (lowLoop : ∀ a c ss Γ a' c' sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', ∀ i, Requests C R e i →
        WellFoundedRelation.rel (p i sc) (p (.stmt (.loop a c ss)) sc)) : StatementFamilies C p :=
  { rest with
    conditional := conditional b h out fun _ _ _ => all _
    require := require b h out fun _ => all _
    assert := assert b h out fun _ => all _
    incDec := incDec b h out fun _ _ => all _
    delete := delete b h out fun _ => all _
    assignIncDec := assignIncDec b h out fun _ _ _ => all _
    assignPush := assignPush b h out fun _ _ => all _
    declPush := declPush b h out fun _ _ _ => all _
    declStoragePush := declStoragePush b h out fun _ _ _ => all _
    opAssign := opAssign b h out fun _ _ _ _ => all _
    discarded := discarded b h out fun _ => all _
    send := send b h out fun _ _ _ _ => all _
    requireMsg := requireMsg b h out fun _ _ => all _
    requireReason := requireReason b h out fun _ _ _ => all _
    requireReasonComputed := requireReasonComputed b h out fun _ _ _ => all _
    revertReasonComputed := revertReasonComputed b h out fun _ _ => all _
    revertRaw := revertRaw b h out fun _ => all _
    transfer := transfer out lowTransfer
    loweredLoop := loweredLoop b out lowLoop }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.branchBoundsV2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branchBoundsV2_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.hoistBoundsV2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistBoundsV2_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyDataV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyDataV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyReasonV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyReasonV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyTransferArgsV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyTransferArgsV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyTransferV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyTransferV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyLoopV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyLoopV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.anyHoistV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyHoistV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conditional
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.pushIncDecChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushIncDecChecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.pushOpAssignChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushOpAssignChecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.loweredLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweredLoop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.branchBoundsV2_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branchBoundsV2_pair
/-- info: 'Solidity.ElabKnotLaws.RankClosed.AnyHoistV2.hoistBoundsV2_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistBoundsV2_pair

end Solidity.ElabKnotLaws.RankClosed.AnyHoistV2
