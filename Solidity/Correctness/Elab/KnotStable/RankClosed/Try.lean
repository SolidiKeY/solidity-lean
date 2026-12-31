import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.KnotStable.TryDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-! The Stmt arm at `try`/`catch`, at the landed `RankPotential.potential`: each field of
`TryDecreases.TryBounds` at `Within C`, for every contract, entry and scope.

* `own_field`, `clause_field` and `binder_field` hold in full.
* `attempt` **fails** at `try this.g(1) {} catch {}` for a declared external `g` (`attempt_fails`,
  `attempt_fails_somewhere`). It is equivalent to one inequality, `AttemptRoom` (`attempt_field`).
* `check` **fails** at `try this.g() returns (T x) {} catch {}`, already for the check of a
  `uint8` (`check_fails`). It is equivalent to one inequality, `CheckRoom` (`check_field`).
* `operand` holds where the preprocessing raises no potential (`operand_kept`). Where it raises
  one, `OperandRoom` is assumed (`operand_field`). Both **fail** at the raw argument `x[y]`
  (`operand_fails`): they range over all typing contexts, and in one of them `x` is a `bytes32`.

`try_decreases` is therefore conditional. Its hypotheses hold together at least at `try x.g() …`
without returns (`try_decreases_plain`). The counterexamples refute the inequalities; that a run
of production makes those requests is not proved here. Nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankClosed.Try
open Semantics ElabV2 ElabAgree RankPotential
open ElabAgree.StmtDecreases (Prepared)
open ElabAgree.TryDecreases (SimpleRaw DecodeCheck TryBounds)
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.HoistCallTailDecreases (Requests)

variable {C : Contract} {sc : ElabScope} {e : RawExpr} {g : String} {args : List RawExpr}
  {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
  {pnc other : List RawStmt}

/-! ## Nested statements -/

/-- Any statement of a `try`, at any scope with the same declared names. -/
private theorem nested_lt {sc' : ElabScope} (same : sc'.funs = sc.funs) {t : RawStmt}
    (h : t ∈ ok ∨ t ∈ err ∨ t ∈ pnc ∨ t ∈ other) : potential C (.stmt t) sc' <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope sc sc' same t)) ?_
  rcases h with h | h | h | h <;> exact stmtCost_child (by simp [RawStmt.blocks]) h

/-- **`TryBounds.own`**: the success block and a `Panic` clause without data. -/
theorem own_field (t : RawStmt) (h : t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc) :
    potential C (.stmt t) sc <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  nested_lt rfl (h.imp_right fun h => .inr (.inl h.2))

/-- **`TryBounds.clause`**: the clauses, below the top. -/
theorem clause_field (t : RawStmt) (h : t ∈ err ∨ t ∈ pnc ∨ t ∈ other) :
    potential C (.stmt t) {sc with top := false} <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  nested_lt (sc := sc) (sc' := {sc with top := false}) rfl (.inr h)

/-- **`TryBounds.binder`**: a bare declaration costs no more than the initialized one it replaces. -/
theorem binder_field (T : RawTy) (x n : String)
    (h : .declMemory T x (some (.name n)) ∈ err ++ pnc ++ other) :
    potential C (.stmt (.declMemory T x none)) {sc with top := false} <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  refine Nat.lt_of_le_of_lt ?_ (clause_field (.declMemory T x (some (.name n))) (by simpa using h))
  simp only [potential, stmtCost, own, nested, ElabV3.statementCallExprs, RawStmt.exprs,
    Option.toList, charges]
  omega

/-! ## The attempted self call -/

/-- The costliest simple value: a negated literal. -/
abbrev costliest : RawExpr := .unop .neg (.num 0)

private theorem simple_weight {a : RawExpr} (h : SimpleRaw a) : weight C a ≤ weight C costliest := by
  unfold SimpleRaw at h
  split at h <;> first | (simp only [weight]; omega) | exact h.elim

private theorem callCost_mono {f : String} {as bs : List RawExpr} (len : as.length = bs.length)
    (h : weights C as ≤ weights C bs) : callCost C sc f as ≤ callCost C sc f bs := by
  simp only [callCost, call_weight, len]
  split <;> omega

/-- **What `attempt` needs**, exactly (`attempt_field`): the self call on as many negated literals
as there are arguments costs less than `bound`. -/
def AttemptRoom (C : Contract) (sc : ElabScope) (g : String) (args : List RawExpr) (bound : Nat) :
    Prop :=
  sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
    callCost C sc g (args.map fun _ => costliest) < bound

/-- **`TryBounds.attempt`** is `AttemptRoom`, whatever the bound. -/
theorem attempt_field {bound : Nat} :
    (sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        potential C (.callRet g raw none 256 targets false false true) sc < bound) ↔
      AttemptRoom C sc g args bound := by
  constructor
  · exact fun h declared entry => h declared entry _ false (by simp) (by simp [SimpleRaw])
  · intro room declared entry raw _ len simple
    refine Nat.lt_of_le_of_lt (callCost_mono (by simpa using len) (weights_le.mpr fun a ha => ?_))
      (room declared entry)
    refine Nat.le_trans (simple_weight (simple a ha)) (weight_le_weights ?_)
    cases args with
    | nil => cases List.length_eq_zero_iff.mp len; cases ha
    | cons => simp

/-- Every statement `try` costs at least two: its receiver is charged. -/
private theorem one_lt_try :
    1 < potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  Nat.lt_of_le_of_lt (hoistCost_pos e) (charge_lt_stmtCost (C := C) (sc := sc)
    (s := .tryCall e g args rets ok err code pnc other) List.mem_cons_self)

/-- Off the reserved name `#callValue`, `AttemptRoom` holds without arguments, and at a `try`
that costs more than three. -/
theorem attemptRoom_ordinary (ordinary : g ≠ callValueName)
    (h : args = [] ∨ 3 < potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc) :
    AttemptRoom C sc g args
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc) := by
  intro declared _
  simp only [callCost, ne_eq, ordinary, not_false_eq_true, declared, and_self, if_true]
  rcases h with rfl | h
  · exact one_lt_try
  · have : weights C (args.map fun _ => costliest) ≤ 2 := weights_le.mpr fun a ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.le_refl 2
    omega

/-- `try e.g(as) returns (rs) {} catch {}`. -/
abbrev bare (e : RawExpr) (g : String) (as : List RawExpr) (rs : List (RawTy × String)) : RawStmt :=
  .tryCall e g as rs [] [] none [] []

/-- **`attempt` fails** at `try this.g(1) {} catch {}`, for every declared external `g`: the call
costs at least two and the statement exactly two, because it is charged the maximum over its
operands and nothing for the call. -/
theorem attempt_fails (declared : sc.funs.any (·.1 == g) = true)
    (entry : fnExternalEntry C g = true) : ¬ AttemptRoom C sc g [.num 1]
      (potential C (.stmt (bare (.env .selfAddress) g [.num 1] [])) sc) := by
  intro room
  have low := attempt_field.mpr room declared entry [.num 1] false rfl (by simp [SimpleRaw])
  have statement : potential C (.stmt (bare (.env .selfAddress) g [.num 1] [])) sc = 2 := rfl
  have call : 2 ≤ callCost C sc g [.num 1] := by
    have := unit_le_reserve (C := C) g 1
    simp only [callCost, weights, weight, List.length_singleton, unit] at *
    split <;> omega
  rw [statement] at low
  exact Nat.not_lt.mpr call low

/-- Such a contract and scope exist, with `g` a function of one `uint`, so no `TryBounds` holds
there, whatever the relation. -/
theorem attempt_fails_somewhere [FreshNames] : ∃ (C : Contract) (sc : ElabScope), ∀ R,
    ¬ TryBounds C R (potential C) (.env .selfAddress) "g" [.num 1] [] [] [] none [] [] sc
      (potential C (.stmt (bare (.env .selfAddress) "g" [.num 1] [])) sc) :=
  let g : String × FunDecl := ("g", { params := [("a", .prim .uint)], body := [] })
  ⟨{ vars := [], funs := [g] }, { funs := [g] }, fun _ b =>
    attempt_fails (by decide) (by decide) (attempt_field.mp b.attempt)⟩

/-! ## The generated decode checks -/

/-- The costliest decode check: the range of a signed integer. -/
abbrev rangeCheck (x : String) : RawStmt := .require (inTyCond .int 256 (.name x))

/-- **What `check` needs**, exactly (`check_field`): with a declared return, the costliest decode
check costs less than `bound`. -/
def CheckRoom (C : Contract) (sc : ElabScope) (rets : List (RawTy × String)) (bound : Nat) : Prop :=
  ∀ r ∈ rets, potential C (.stmt (rangeCheck r.2)) sc < bound

private theorem check_le {t : RawStmt} (h : DecodeCheck rets t) :
    ∃ r ∈ rets, potential C (.stmt t) sc ≤ potential C (.stmt (rangeCheck r.2)) sc := by
  cases h with
  | width p n h =>
    refine ⟨_, h, ?_⟩
    by_cases signed : p = .int <;>
      simp only [inTyCond, signed, if_true, if_false, potential, stmtCost, own, nested,
        ElabV3.statementCallExprs, RawStmt.exprs, direct, charges, charge, hoistCost, weight,
        binary, BinOp.shortCircuits, Bool.false_eq_true] <;> omega
  | member m h =>
    refine ⟨_, h, ?_⟩
    simp only [inTyCond, if_true, potential, stmtCost, own, nested,
      ElabV3.statementCallExprs, RawStmt.exprs, direct, charges, charge, hoistCost, weight,
      binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
    omega

/-- **`TryBounds.check`** is `CheckRoom`, whatever the bound. -/
theorem check_field {bound : Nat} :
    (∀ t, DecodeCheck rets t → potential C (.stmt t) sc < bound) ↔ CheckRoom C sc rets bound :=
  ⟨fun h r hr => h _ (.width (T := r.1) .int 256 hr), fun room _ ht =>
    have ⟨r, hr, low⟩ := check_le ht
    Nat.lt_of_le_of_lt low (room r hr)⟩

/-- **`check` fails** at `try this.g() returns (T x) {} catch {}`, in every contract and scope:
no width check costs less than the statement, `require(x <= 255)` of a `uint8` included, so
neither `CheckRoom` nor `TryBounds` holds. A `try` is not charged for the checks it generates. -/
theorem check_fails (g x : String) (T : RawTy) :
    let bound := potential C (.stmt (bare (.env .selfAddress) g [] [(T, x)])) sc
    (∀ p n, ¬ potential C (.stmt (.require (inTyCond p n (.name x)))) sc < bound) ∧
      ¬ CheckRoom C sc [(T, x)] bound ∧ ∀ [FreshNames] R, ¬ TryBounds C R (potential C)
        (.env .selfAddress) g [] [(T, x)] [] [] none [] [] sc bound := by
  have statement : potential C (.stmt (bare (.env .selfAddress) g [] [(T, x)])) sc = 2 := rfl
  have fails (p n) : ¬ potential C (.stmt (.require (inTyCond p n (.name x)))) sc <
      potential C (.stmt (bare (.env .selfAddress) g [] [(T, x)])) sc := by
    have test := charge_lt_stmtCost (C := C) (sc := sc)
      (s := .require (inTyCond p n (.name x))) List.mem_cons_self
    have : 4 ≤ charge C sc false (inTyCond p n (.name x)) := by
      have := four_le_binary (C := C) .and
      have := four_le_binary (C := C) .le
      unfold inTyCond
      split <;> simp only [charge, hoistCost, weight] <;> omega
    have := Nat.lt_of_le_of_lt this test
    simp only [potential] at statement ⊢
    omega
  exact ⟨fails, fun room => fails _ _ (room _ List.mem_cons_self), fun _ b =>
    fails .uint 8 (b.check _ (.width (T := T) .uint 8 List.mem_cons_self))⟩

/-! ## The operands -/

/-- What hoisting an expression requests costs no more than hoisting it. -/
theorem request_le {a : RawExpr} {i : Call} (h : Requests C (Within C) a i) :
    potential C i sc ≤ potential C (.hoist a) sc := by
  have member := potential_memberBounds C
  induction h with
  | call => exact Nat.le_refl _
  | named f ns args =>
    exact Nat.le_of_lt (member.request sc _ _ (.namedCall C f ns args) (memberCount_named C f ns args))
  | @operand e a _ ha _ ih =>
    refine Nat.le_trans ih (Nat.le_of_lt (Nat.lt_of_le_of_lt (hoistCost_le a) ?_))
    show _ < hoistCost C e
    rw [hoistCost_eq (by rintro f args rfl; cases ha)]
    exact operand_weight ha
  | generated g =>
    refine Nat.le_of_lt ?_
    cases g with
    | @power a b a' b' s T r i ha hb hs =>
      have out {a a' : RawExpr} (h : HoistCallTailDecreases.Output (Within C) a a') :
          weight C a' ≤ weight C a := by
        rcases h with ⟨x, rfl⟩ | h
        · exact weight_pos a
        · exact h
      have := out ha
      have := out hb
      refine power_lt (m := max (weight C a) (weight C b)) (by omega) (by omega) ?_ hs
      show _ < weight C (.binop .pow a b)
      simp only [weight, binary]
      omega
    | @shortCircuit op a b a' s x short h hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact member.statement sc _ _ (.shortLeft b x short h)
      · exact member.statement sc _ _ (.shortRight a b x short)
    | @ternary c a b c' s T x h hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have pos := weight_pos (C := C) c
      rcases hs with rfl | rfl | rfl
      · show stmtCost C sc (.declMemory T x none) < weight C (.ternary c a b)
        simp only [weight]; statement_cost
      · show stmtCost C sc (.decl T x none) < weight C (.ternary c a b)
        simp only [weight]; statement_cost
      · exact member.statement sc _ _ (.conditional h (.copy x) List.mem_cons_self)
    | assign h =>
      rcases h with ⟨x, rfl⟩ | h
      · exact member.statement sc _ _ (.assign _ (Nat.le_refl _) (.inr (.inr ⟨x, rfl⟩)))
      · exact member.statement sc _ _ (.assign _ h (.inl rfl))
    | opAssign op l r => exact member.statement sc _ _ (.opAssign op l r)

/-- **`TryBounds.operand` where the preprocessing raises no potential**, in the form of
`OwnBounds`: at an operand no costlier than one the statement was written with. -/
theorem operand_kept {a : RawExpr}
    (low : ∃ e₀ ∈ (RawStmt.tryCall e g args rets ok err code pnc other).exprs,
      potential C (.hoist a) sc ≤ potential C (.hoist e₀) sc)
    {i : Call} (h : Requests C (Within C) a i) : potential C i sc <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc :=
  have ⟨_, h₀, low⟩ := low
  Nat.lt_of_le_of_lt (Nat.le_trans (request_le h) low) (hoist_descent h₀ nofun)

variable [FreshNames]

/-- **What is assumed of `operand`**: an operand of the `try` that the preprocessing made costlier
than every operand written costs less than `bound`. It speaks of the potential, the raw
statement and its pure preprocessing, of no knot and no run. It is asked at every typing context,
as `TryBounds.operand` is, and bounds the whole operand where the field bounds its requests, so
it is sufficient, not shown necessary. -/
def OperandRoom (C : Contract) (sc : ElabScope) (s : RawStmt) (bound : Nat) : Prop :=
  ∀ s' Γ, Prepared C sc Γ s s' → ∀ a ∈ s'.exprs,
    (∀ e₀ ∈ s.exprs, potential C (.hoist e₀) sc < potential C (.hoist a) sc) →
      potential C (.hoist a) sc < bound

/-- **`TryBounds.operand`**, from `OperandRoom` where the preprocessing raises the potential. -/
theorem operand_field (room : OperandRoom C sc (.tryCall e g args rets ok err code pnc other)
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (s' : RawStmt) (Γ : ECtx)
    (prep : Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s') (a : RawExpr)
    (ha : a ∈ s'.exprs) (i : Call) (h : Requests C (Within C) a i) : potential C i sc <
      potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc := by
  by_cases low : ∃ e₀ ∈ (RawStmt.tryCall e g args rets ok err code pnc other).exprs,
      potential C (.hoist a) sc ≤ potential C (.hoist e₀) sc
  · exact operand_kept low h
  · exact Nat.lt_of_le_of_lt (request_le h) (room s' Γ prep a ha fun e₀ h₀ =>
      Nat.lt_of_not_le fun le => low ⟨e₀, h₀, le⟩)

/-- The passes at `try r.g(x[y]) {} catch {}`, `x` a `bytes32`. -/
private theorem byte_prepared (r g : String) : Prepared C sc byteCtx
    (bare (.name r) g [.index (.name "x") (.name "y")] []) (bare (.name r) g [byteAt (.name "y")] []) := by
  have x : bytesOf? C byteCtx (.name "x") = some 32 := by
    rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have plain : (RawExpr.name "y").hasIncDec = false := by
    simp only [RawExpr.hasIncDec, RawExpr.any]; rfl
  have sym : bytesAt 32 (.name "x") (.name "y") = pure (byteAt (.name "y")) := rfl
  have byte : bytesPure C byteCtx (.index (.name "x") (.name "y")) = pure (byteAt (.name "y")) := by
    rw [bytesPure_index]
    simp only [(bytesPure_other C byteCtx).2.1, x, plain, sym, pure_bind]
    rfl
  refine ⟨bare (.name r) g [.index (.name "x") (.name "y")] [], bare (.name r) g [.index (.name "x") (.name "y")] [],
    bare (.name r) g [byteAt (.name "y")] [], ?_, ?_, ?_, ?_⟩
  · have index : (RawExpr.index (.name "x") (.name "y")).orderNamed sc.funs =
        pure (.index (.name "x") (.name "y")) := rfl
    simp only [bare, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil,
      (orderNamed_leaves sc.funs).2.1, index, pure_bind]; rfl
  · simp only [bare, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, fnPure_index,
      (fnPure_other C byteCtx).2.1, pure_bind]; rfl
  · simp only [bare, bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, byte,
      (bytesPure_other C byteCtx).2.1, pure_bind]; rfl
  · simp only [bare, RawStmt.mapExprsM, byteAt, narrowPure_call, List.mapM_cons, List.mapM_nil,
      (narrowPure_other C sc.unchecked byteCtx).1, (narrowPure_other C sc.unchecked byteCtx).2.1,
      pure_bind]; rfl

/-- **`operand` fails** at `try r.g(x[y]) {} catch {}`, in every contract and scope: at the typing
context where `x` is a `bytes32` the preprocessing writes `uint8(#bytesIndex(x, y, 32))`. Neither `OperandRoom` nor
`TryBounds` holds. -/
theorem operand_fails (r g : String) :
    let s := bare (.name r) g [.index (.name "x") (.name "y")] []
    ¬ OperandRoom C sc s (potential C (.stmt s) sc) ∧
      ¬ TryBounds C (Within C) (potential C) (.name r) g [.index (.name "x") (.name "y")]
        [] [] [] none [] [] sc (potential C (.stmt s) sc) := by
  have fails : ¬ potential C (.hoist (byteAt (.name "y"))) sc <
      potential C (.stmt (bare (.name r) g [.index (.name "x") (.name "y")] [])) sc := by
    have statement : potential C (.stmt (bare (.name r) g [.index (.name "x") (.name "y")] [])) sc = 3 := rfl
    have : 8 + weights C [.call bytesIndexName [.name "x", .name "y", .num 32]] ≤
        potential C (.hoist (byteAt (.name "y"))) sc := by
      simpa only [potential, byteAt] using weights_lt_hoistCost (C := C) "uint8" _
    omega
  have field (h : TryBounds C (Within C) (potential C) (.name r) g
      [.index (.name "x") (.name "y")] [] [] [] none [] [] sc
      (potential C (.stmt (bare (.name r) g [.index (.name "x") (.name "y")] [])) sc)) : False :=
    fails (h.operand _ _ (byte_prepared r g) _ (by simp [RawStmt.exprs, byteAt]) _ (.call _ _))
  refine ⟨fun room => fails ?_, field⟩
  exact operand_field room _ _ (byte_prepared r g) _ (by simp [RawStmt.exprs, byteAt]) _ (.call _ _)

/-! ## The arm -/

/-- **The Stmt arm's decreases at a `try` entry**, at the landed potential and `Within C`.

The result is **conditional**. Besides `outputs`, which `outputsWithin_knotWith` proves
(`try_decreases_measured`), three hypotheses remain, each an inequality on the potential:

* `attempt : AttemptRoom`, the self call on as many simple values as arguments; it fails at
  `try this.g(1) {} catch {}` (`attempt_fails`);
* `check : CheckRoom`, the generated decode checks; it fails at
  `try this.g() returns (T x) {} catch {}` (`check_fails`);
* `operand : OperandRoom`, the operands the preprocessing makes costlier; it fails at
  `try r.g(x[y]) {} catch {}` (`operand_fails`).

Where one fails the theorem says nothing. To hold at every entry, the potential of a `try` must
also charge for the self call, the decode checks and the preprocessed operands. -/
theorem try_decreases
    (outputs : OutputsWithin (Within C) (knotWith (ElabV3.weightedRank C (potential C)) C))
    (attempt : AttemptRoom C sc g args
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (check : CheckRoom C sc rets
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (operand : OperandRoom C sc (.tryCall e g args rets ok err code pnc other)
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc)) (st memo) :
    StmtSelectedDecreasesAt C (potential C) (.tryCall e g args rets ok err code pnc other)
      sc st memo :=
  TryDecreases.tryCall
    { operand := operand_field operand
      attempt := attempt_field.mpr attempt
      check := check_field.mpr check
      own := own_field
      clause := clause_field
      binder := binder_field } outputs st memo

/-- `try_decreases` with its premise on the hoisted outputs discharged: the three inequalities
`AttemptRoom`, `CheckRoom` and `OperandRoom` are all that is assumed. -/
theorem try_decreases_measured
    (attempt : AttemptRoom C sc g args
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (check : CheckRoom C sc rets
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc))
    (operand : OperandRoom C sc (.tryCall e g args rets ok err code pnc other)
      (potential C (.stmt (.tryCall e g args rets ok err code pnc other)) sc)) (st memo) :
    StmtSelectedDecreasesAt C (potential C) (.tryCall e g args rets ok err code pnc other)
      sc st memo :=
  try_decreases (outputsWithin_knotWith _ C) attempt check operand st memo

/-- The hypotheses hold together at `try x.g() {…} catch …` without returns, with any blocks:
there the decreases are unconditional. -/
theorem try_decreases_plain (x : String) (ordinary : g ≠ callValueName) (st memo) :
    StmtSelectedDecreasesAt C (potential C) (.tryCall (.name x) g [] [] ok err code pnc other)
      sc st memo := by
  refine try_decreases_measured (attemptRoom_ordinary ordinary (.inl rfl)) (by simp [CheckRoom]) ?_ st memo
  intro s' Γ prep a ha raised
  have same : s' = .tryCall (.name x) g [] [] ok err code pnc other := by
    obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := prep
    simp only [RawStmt.mapExprsM, List.mapM_nil, (orderNamed_leaves sc.funs).2.1, pure_bind] at h₁
    cases h₁
    simp only [RawStmt.mapExprsM, List.mapM_nil, (fnPure_other C Γ).2.1, pure_bind] at h₂
    cases h₂
    simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_nil, (bytesPure_other C Γ).2.1,
      pure_bind] at h₃
    cases h₃
    simp only [RawStmt.mapExprsM, List.mapM_nil, (narrowPure_other C sc.unchecked Γ).2.1,
      pure_bind] at h₄
    cases h₄
    rfl
  subst same
  exact absurd (raised a ha) (Nat.lt_irrefl _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.Try.try_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_decreases

/-- info: 'Solidity.ElabKnotLaws.RankClosed.Try.try_decreases_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms try_decreases_measured

end Solidity.ElabKnotLaws.RankClosed.Try
