import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Source loops at the raised rank, with the calls that statements make as a parameter

`DispatchReserve.value` charges a statement for its expressions, for its source loops and for the
calls that `roots` reads off call statements in it. `valueOn rt` has a function `rt` in place of
`roots`. This file compares, at one reader, a source loop with its prepared loop (`LoopPrepared`) and
with each statement that the prepared loop is lowered to (`Lowers`).

`LoopRoots` is all that is used of `rt`; its conditions are not shown to be necessary. `roots_loops`
proves them for `roots`, `LoopRoots.append` for two functions side by side.

* **Preparation.** The passes rewrite only the loop's own expressions and no nested statement, so they
  keep the calls read off it (`roots_prepared`). The component does not rise if they do not raise the
  largest charge of an expression (`value_prepared`).
* **Lowering.** Every call read off an emitted statement, at any depth, is read off the prepared loop
  (`lowers_roots`). It is membership, so a call may occur more often. `kernel_roots` follows
  `LowerKernel` through lists, branches, blocks, the clauses of `try` and nested loops;
  `rewrite_roots` treats a condition moved into the body, and `finish_roots` the initialisation and
  the update of `for` and the flag of `do … while`, whose body is emitted once. The component drops
  at least by the charge `unit` of a source loop (`value_lowers`), under `LoweringTerms`.
* **Both.** `value_loop` puts them together, under both premises. At the raised form, `raised_loop`:
  the leading count with a reserve of one does not rise, the payment with a reserve of three drops
  strictly. The names `K` whose calls are raised must include none of `TryPushCodings.Written`; that
  `K` holds `#callValue` is not needed. `callable_loop` is the case of `value` and `Callable`, and
  `raised_rank` has any last component.

No bound here assumes `OutputsKeep` or `RawOpens`. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases ElabLoopMeasure
open LoopCodings (most peak most_le LoweringTerms PassesKeep exprPotential_terms lowers_peak)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (pair rel_iff stays_nat_iff)
open PassPaymentCharges (passes_keep)
open DispatchReserve

/-! ## The component at a reading of calls -/

variable {rt rt' : RawStmt → List RawExpr} {S : ElabScope → Scheme} {K : String → Prop}

/-- `DispatchReserve.value` with the calls that `rt` reads off statements in place of `roots`. -/
def valueOn (rt : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => max (peak (exprPotential (S sc).w) s) (most (S sc).root (s.flatMapDeep rt)) +
      (S sc).unit * stmtCount s
  | i, sc => value S i sc

/-- The leading component of the raised rank: every head, and each call of a name in `K`, costs at
least one. -/
noncomputable abbrev raisedLeading (K : String → Prop) := raised K 1 LeadingCount.lead .leading
/-- The payment of the raised rank: they cost at least three. -/
noncomputable abbrev raisedPayment (K : String → Prop) :=
  raised K 3 (fun _ => sliced hoistWeights.call) .payment

/-- From `s` to `t`, the leading component does not rise and the payment drops strictly. -/
abbrev RaisedDrop (rt : RawStmt → List RawExpr) (K : String → Prop) (sc : ElabScope) (t s : RawStmt) :=
  valueOn rt (raisedLeading K) (.stmt t) sc ≤ valueOn rt (raisedLeading K) (.stmt s) sc ∧
    valueOn rt (raisedPayment K) (.stmt t) sc < valueOn rt (raisedPayment K) (.stmt s) sc

theorem valueOn_roots : valueOn roots S = value S := by funext i sc; cases i <;> rfl

/-- **What is used of `rt`** at the statements that the passes and the lowering of a loop write. -/
structure LoopRoots (rt : RawStmt → List RawExpr) : Prop where
  /-- Before and after the passes, and where a condition moves into the body. -/
  source : ∀ s, sourceLoop s = true → rt s = []
  loop : ∀ a c b, rt (.loop a c b) = []
  block : ∀ b, rt (.block b) = []
  unchecked : ∀ b, rt (.unchecked b) = []
  checked : ∀ o b, rt (.checked o b) = []
  ite : ∀ c t e, rt (.ite c t e) = []
  brk : rt .brk = []
  /-- Lowering writes no `return` with a value here; a source one is kept or refused. -/
  ret : rt (.ret none) = []
  /-- The declaration of a flag. -/
  decl : ∀ x b, rt (.declBool x b) = []
  /-- The assignment to a flag. -/
  set : ∀ x b, rt (.setBool x b) = []
  /-- Lowering rewrites the clauses of a `try`. -/
  tryCall : ∀ r g as rets ok err code pnc other ok' err' pnc' other',
    rt (.tryCall r g as rets ok' err' code pnc' other') ⊆
      rt (.tryCall r g as rets ok err code pnc other)

/-- **The calls of call statements meet the conditions.** -/
theorem roots_loops : LoopRoots roots := by
  constructor <;> intros <;> first | rfl | exact List.Subset.refl _ | skip
  rename_i s h; cases s <;> first | rfl | cases h

/-- Two readings side by side, such as `roots` and the self calls of a statement. -/
theorem LoopRoots.append (h : LoopRoots rt) (h' : LoopRoots rt') :
    LoopRoots fun s => rt s ++ rt' s := by
  constructor <;> intros
  case tryCall =>
    exact fun _ hx => List.mem_append.mpr <| (List.mem_append.mp hx).imp
      (fun m => h.tryCall _ _ _ _ _ _ _ _ _ _ _ _ _ m) fun m => h'.tryCall _ _ _ _ _ _ _ _ _ _ _ _ _ m
  case source s hs => simp only [h.source s hs, h'.source s hs, List.append_nil]
  all_goals simp only [h.loop, h.block, h.unchecked, h.checked, h.ite, h.brk, h.ret, h.decl, h.set,
    h'.loop, h'.block, h'.unchecked, h'.checked, h'.ite, h'.brk, h'.ret, h'.decl, h'.set,
    List.append_nil]

/-! ## Preparation -/

section Passes
variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt}

private theorem control_prepared (prep : LoopPrepared C sc Γ s s') : s'.control = s.control := by
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  exact (bytes_control bytes).trans ((mapExprs_control fns).trans (mapExprs_control named))

/-- The passes keep the count of source loops. -/
theorem count_prepared (prep : LoopPrepared C sc Γ s s') : stmtCount s' = stmtCount s := by
  rw [← controlCount_eq, control_prepared prep, controlCount_eq]

/-- The passes keep a source loop one. -/
theorem source_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    sourceLoop s' = true := by
  have control := control_prepared prep
  cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)

/-- **The passes keep the calls read off a source loop**, those of nested statements included. -/
theorem roots_prepared (none : ∀ s, sourceLoop s = true → rt s = []) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') : s'.flatMapDeep rt = s.flatMapDeep rt := by
  have own := (none s' (source_prepared source prep)).trans (none s source).symm
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  have blocks : s'.blocks = s.blocks := (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
    ((RawStmt.mapExprsM_blocks _ _ _ fns).trans (RawStmt.mapExprsM_blocks _ _ _ named))
  rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq, own, blocks]

/-- **Preparing a source loop does not raise the component**, if the passes do not raise the largest
charge of an expression. -/
theorem value_prepared (none : ∀ s, sourceLoop s = true → rt s = [])
    (keep : PassesKeep C (exprPotential (S sc).w) sc Γ s) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') : valueOn rt S (.stmt s') sc ≤ valueOn rt S (.stmt s) sc := by
  have := keep s' prep
  simp only [valueOn, roots_prepared none source prep, count_prepared prep]
  omega
end Passes

/-! ## The calls in a statement -/

variable {xs : List RawExpr}

/-- Every call that `rt` reads off the statement, or off the statements, is in `xs`. -/
private def Keep (rt : RawStmt → List RawExpr) (xs : List RawExpr) (s : RawStmt) : Prop :=
  ∀ r ∈ s.flatMapDeep rt, r ∈ xs
private def Keeps (rt : RawStmt → List RawExpr) (xs : List RawExpr) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, Keep rt xs s

private theorem keep_iff {s : RawStmt} :
    Keep rt xs s ↔ (∀ r ∈ rt s, r ∈ xs) ∧ ∀ b ∈ s.blocks, Keeps rt xs b := by
  rw [Keep, RawStmt.flatMapDeep_eq, List.forall_mem_append]
  simp only [Keeps, Keep, List.mem_flatMap]
  exact and_congr_right' ⟨fun h b hb t ht r hr => h r ⟨b, hb, t, ht, hr⟩,
    fun h r ⟨b, hb, t, ht, hr⟩ => h b hb t ht r hr⟩
private theorem keeps_nil : Keeps rt xs [] := nofun
private theorem keeps_cons {s : RawStmt} {ss : List RawStmt} :
    Keeps rt xs (s :: ss) ↔ Keep rt xs s ∧ Keeps rt xs ss := List.forall_mem_cons
private theorem keeps_append {ss ts : List RawStmt} :
    Keeps rt xs (ss ++ ts) ↔ Keeps rt xs ss ∧ Keeps rt xs ts := List.forall_mem_append

/-- Read `Keep` off a form that `none` says to have no call of its own. -/
local macro "shape " none:term : tactic => `(tactic| simp only [keep_iff, $none:term, RawStmt.blocks,
  List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and])

/-- The initialisation, the update and the body of a loop. -/
private theorem parts_roots {s : RawStmt} (hs : Keep rt xs s) :
    Keeps rt xs (LowerKernel.loopParts s).2.2.1 ∧ Keeps rt xs (LowerKernel.loopParts s).2.2.2.1 ∧
      Keeps rt xs (LowerKernel.loopBody s) := by
  have blocks := (keep_iff.mp hs).2
  cases s <;> simp_all only [LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.blocks, keeps_nil,
    List.forall_mem_cons, and_true]
private theorem try_blocks {r g as rets ok err code pnc other} :
    Keep rt xs (.tryCall r g as rets ok err code pnc other) ↔
      (∀ x ∈ rt (.tryCall r g as rets ok err code pnc other), x ∈ xs) ∧
      Keeps rt xs ok ∧ Keeps rt xs err ∧ Keeps rt xs pnc ∧ Keeps rt xs other := by
  rw [keep_iff]; simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]

/-! ## The lowering -/

/-- Read private names of `LoopCodings`, instead of copying them. -/
local elab "from_codings " ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore
      `Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
      (`Solidity.ElabKnotLaws.RankClosed.LoopCodings ++ id.getId))) ++ s.openDecls }
-- `Obs x Q`: every result that `x` returns, from any flags, scope, state and memo, satisfies `Q`.
from_codings Obs obs_pure obs_bind obs_any obs_throw obs_outside
/-- Every call that `rt` reads off a lowered statement is in `xs`. -/
private abbrev Fit (rt : RawStmt → List RawExpr) (xs : List RawExpr)
    (x : LowerM (RawStmt × List Abrupt)) : Prop := Obs x (fun out => Keep rt xs out.1)

section Lowering
variable (E : LoopRoots rt)
include E

private theorem keep_block {b} : Keep rt xs (.block b) ↔ Keeps rt xs b := by shape E.block
private theorem keep_unchecked {b} : Keep rt xs (.unchecked b) ↔ Keeps rt xs b := by shape E.unchecked
private theorem keep_checked {o b} : Keep rt xs (.checked o b) ↔ Keeps rt xs b := by shape E.checked
private theorem keep_loop {a c b} : Keep rt xs (.loop a c b) ↔ Keeps rt xs b := by shape E.loop
private theorem keep_ite {c t e} : Keep rt xs (.ite c t e) ↔ Keeps rt xs t ∧ Keeps rt xs e := by
  shape E.ite
private theorem keep_brk : Keep rt xs .brk := by shape E.brk
private theorem keep_ret : Keep rt xs (.ret none) := by shape E.ret
private theorem keep_decl {x b} : Keep rt xs (.declBool x b) := by
  rw [keep_iff, E.decl]; exact ⟨nofun, nofun⟩
private theorem keep_set {x b} : Keep rt xs (.setBool x b) := by
  rw [keep_iff, E.set]; exact ⟨nofun, nofun⟩
/-- A `try` with other clauses. -/
private theorem keep_try {r g as rets ok err code pnc other ok' err' pnc' other'}
    (h : Keep rt xs (.tryCall r g as rets ok err code pnc other))
    (h₁ : Keeps rt xs ok') (h₂ : Keeps rt xs err') (h₃ : Keeps rt xs pnc') (h₄ : Keeps rt xs other') :
    Keep rt xs (.tryCall r g as rets ok' err' code pnc' other') :=
  try_blocks.mpr ⟨fun _ hx => (try_blocks.mp h).1 _ (E.tryCall _ _ _ _ _ _ _ _ _ _ _ _ _ hx),
    h₁, h₂, h₃, h₄⟩

set_option hygiene false in
/-- A generated statement keeps the calls: it is made of flags and of parts of the loop. -/
local macro "fits" : tactic => `(tactic| simp only [keeps_append, keeps_cons, keeps_nil, keep_block E,
  keep_unchecked E, keep_checked E, keep_loop E, keep_ite E, keep_brk E, keep_ret E, keep_decl E,
  keep_set E, and_true, *])
set_option hygiene false in
/-- Follow a continuation to calls of the one that `h` treats. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> fits)
  | (with_reducible apply obs_pure; fits)
  | (with_reducible apply obs_any; intro x)
  | split
  | extract_lets)

/-- `loopFinish` puts flags, the initialisation and the update around a lowered body, and an `if`
around the update where an exit may skip it. The flags and the `if` add no call. -/
private theorem finish_roots [FreshNames] {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt}
    (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hi : Keeps rt xs init) (hu : Keeps rt xs upd) (hb : Obs bodyCall (fun out => Keeps rt xs out.1)) :
    Fit rt xs (LowerKernel.loopFinish spec c init upd isDo bodyCall) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun outer => obs_any fun unused => ?_
  with_reducible refine obs_bind hb fun out hbody => ?_
  split
  simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ before cond heads iter y, Keeps rt xs before → Keeps rt xs iter →
      Fit rt xs (j2 before cond heads iter y) := by
    intro before cond heads iter y hb hi
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, Keeps rt xs before → Fit rt xs (j3 before cond heads y) := by
      intro before cond heads y hb
      simp -zeta only [j3]
      with_reducible refine obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, Keeps rt xs before → Fit rt xs (j5 before heads y) := by
        intro before heads y hb
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : Keep rt xs w := (keep_loop E).mpr hi
        clear_value w
        have h7 : ∀ before y, Keeps rt xs before → Fit rt xs (j7 before y) := by
          intro before y hb
          simp -zeta only [j7]
          with_reducible refine obs_any fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Fit rt xs (j9 y) := fun y => obs_pure (by fits)
          clear_value j9
          have h8 : ∀ y, Fit rt xs (j8 y) := by
            intros; simp -zeta only [j8]; follow h9
          clear_value j8
          follow h8
        clear_value j7
        have h6 : ∀ before y, Keeps rt xs before → Fit rt xs (j6 before y) := by
          intros; simp -zeta only [j6]; follow h7
        clear_value j6
        follow h6
      clear_value j5
      have h4 : ∀ before heads y, Keeps rt xs before → Fit rt xs (j4 before heads y) := by
        intros; simp -zeta only [j4]; follow h5
      clear_value j4
      follow h4
    clear_value j3
    follow h3
  clear_value j2
  have h1 : ∀ before cond heads iter y, Keeps rt xs before → Keeps rt xs iter →
      Fit rt xs (j1 before cond heads iter y) := by
    intros; simp -zeta only [j1]; follow h2
  clear_value j1
  have h0 : ∀ before cond heads iter y, Keeps rt xs before → Keeps rt xs iter →
      Fit rt xs (j0 before cond heads iter y) := by
    intros; simp -zeta only [j0]; follow h1
  clear_value j0
  simp only [before, iter]
  follow h0

/-- A condition with an increment, moved into the body as `if (!c) break;`, adds no call. -/
private theorem rewrite_roots {s : RawStmt} (h : LowerKernel.loopGuard s = true)
    (hs : Keep rt xs s) : Keep rt xs (LowerKernel.loopRewrite s) := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and,
    Bool.false_eq_true] at h
  have body := (keep_iff.mp hs).2 _ List.mem_cons_self
  refine keep_iff.mpr ⟨by rw [E.source _ rfl]; nofun, fun b hb => List.mem_singleton.mp hb ▸ ?_⟩
  simp only [keeps_cons, keeps_nil, keep_ite E, keep_block E, keep_brk E, true_and, and_true]
  exact body

/-- The induction over the lowering kernel: lists, statements, loops. -/
private theorem kernel_roots [FreshNames] (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Keeps rt xs ss →
      Obs (lowerList none ss) (fun out => Keeps rt xs out.1)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Keep rt xs s →
      Fit rt xs (lowerStmt none s)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → Keep rt xs s →
      Fit rt xs (lowerLoop none s)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ss hm hn
      subst m
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact obs_pure keeps_nil
      | cons s ss =>
        obtain ⟨h₁, h₂⟩ := keeps_cons.mp hn
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl h₂
        simp only [LowerKernel.listStep]
        refine obs_bind ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl h₁) fun out h => ?_
        repeat' first
          | (with_reducible apply obs_pure; fits)
          | (with_reducible refine obs_bind ht fun out' h' => ?_)
          | (with_reducible apply obs_any; intro x)
          | split
    · intro s hm hn
      subst m
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s)
          (hb : Keeps rt xs b) : Obs (lowerList none b) (fun out => Keeps rt xs out.1) :=
        (ih _ h).1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        have whole := hn
        try simp only [keep_block E, keep_unchecked E, keep_checked E, keep_ite E, try_blocks] at hn
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure]
      all_goals repeat' first
        | contradiction
        | with_reducible exact obs_pure whole
        | exact hloop
        | with_reducible exact obs_throw
        | with_reducible exact obs_any fun _ => obs_throw
        | (with_reducible apply obs_pure; refine keep_try E whole ?_ ?_ ?_ ?_ <;> assumption; done)
        | (with_reducible apply obs_pure; fits; done)
        | (with_reducible refine obs_bind (recL _ (by
             simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]
             omega) (by simp only [hn])) fun out h => ?_)
        | with_reducible apply obs_outside
        | (with_reducible apply obs_any; intro x)
        | split
    · intro s hm hn
      subst m
      rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_roots E hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        obtain ⟨hi, hu, hb⟩ := parts_roots hn
        exact finish_roots E _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)

variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt} {ss : List RawStmt}

/-- **Lowering adds no call**: every call read off an emitted statement, at any depth, is read
off the statement that was lowered, a prepared source loop included. -/
theorem lowers_roots (low : Lowers sc s ss) :
    ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep rt, r ∈ s.flatMapDeep rt := by
  obtain ⟨st, m, st', m', h⟩ := low
  unfold lowerLoops at h
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, h, eq⟩ := StmtDecreases.bind_ok h
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := StmtDecreases.bind_ok h
  cases eq'; cases eq
  exact (kernel_roots E _).1 [s] rfl (keeps_cons.mpr ⟨fun _ h => h, keeps_nil⟩) _ _ _ _ _ run

/-- **The component drops by the unit of a source loop**, from the loop to every statement that it is
lowered to. At `unit = 0` this is `≤`. -/
theorem value_lowers (L : LoweringTerms (exprPotential (S sc).w)) (source : sourceLoop s = true)
    (low : Lowers sc s ss) : ∀ t ∈ ss,
      valueOn rt S (.stmt t) sc + (S sc).unit ≤ valueOn rt S (.stmt s) sc := fun t ht => by
  have own := lowers_peak L low t ht
  have calls : most (S sc).root (t.flatMapDeep rt) ≤ most (S sc).root (s.flatMapDeep rt) :=
    most_le.mpr fun r hr => most_le.mp (Nat.le_refl _) r (lowers_roots E low t ht r hr)
  obtain ⟨_, _, _, _, run⟩ := low
  have few := lowerLoops_single_count none s sc _ _ _ _ ss run
  have root : rootCount s = 1 := by cases s <;> first | rfl | cases source
  have := (mem_le ht).1
  have := Nat.mul_le_mul_left (S sc).unit (show stmtCount t + 1 ≤ stmtCount s by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  simp only [valueOn]
  omega

/-- **From a source loop to every statement that its prepared loop is lowered to**, under the
premises of the two steps. -/
theorem value_loop (L : LoweringTerms (exprPotential (S sc).w))
    (keep : PassesKeep C (exprPotential (S sc).w) sc Γ s) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      valueOn rt S (.stmt t) sc + (S sc).unit ≤ valueOn rt S (.stmt s) sc := fun t ht =>
  Nat.le_trans (value_lowers E L (source_prepared source prep) low t ht)
    (value_prepared E.source keep source prep)

/-! ## At the raised form -/

/-- **Preparation at the raised rank**: neither component rises. -/
theorem raised_prepared (out : ∀ f, TryPushCodings.Written f → ¬ K f) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') :
    valueOn rt (raisedLeading K) (.stmt s') sc ≤ valueOn rt (raisedLeading K) (.stmt s) sc ∧
      valueOn rt (raisedPayment K) (.stmt s') sc ≤ valueOn rt (raisedPayment K) (.stmt s) sc :=
  ⟨value_prepared E.source (PassCodings.passesKeep (reserved_passes out sc).2 sc s) source prep,
    value_prepared E.source (passes_keep (reserved_passes out sc).1 sc s) source prep⟩

/-- **Lowering at the raised rank**, at any names `K`: the leading component does not rise, and the
payment drops strictly. -/
theorem raised_lowers (source : sourceLoop s = true) (low : Lowers sc s ss) : ∀ t ∈ ss, RaisedDrop rt K sc t s := fun t ht =>
  ⟨value_lowers E (S := raisedLeading K) (exprPotential_terms rfl rfl rfl rfl) source low t ht,
    value_lowers E (S := raisedPayment K) (exprPotential_terms rfl rfl rfl rfl) source low t ht⟩

/-- **The source loop at the raised rank**: from a `while`, `for` or `do … while` loop to every
statement that its prepared loop is lowered to, the leading component does not rise and the payment
drops strictly. -/
theorem raised_loop (out : ∀ f, TryPushCodings.Written f → ¬ K f) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss, RaisedDrop rt K sc t s := fun t ht =>
  have after := raised_lowers E (K := K) (source_prepared source prep) low t ht
  have before := raised_prepared E out source prep
  ⟨Nat.le_trans after.1 before.1, Nat.lt_of_lt_of_le after.2 before.2⟩

/-- **The field `loop` of `StmtBoundsV2`** at the two components before any last one, `q`. -/
theorem raised_rank (out : ∀ f, TryPushCodings.Written f → ¬ K f) (q : Call → ElabScope → Nat)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    let rank := pair (pair (valueOn rt (raisedLeading K)) (valueOn rt (raisedPayment K))) q
    ∀ t ∈ ss, WellFoundedRelation.rel (rank (.stmt t) sc) (rank (.stmt s) sc) := fun t ht =>
  have both := raised_loop E out source prep low t ht
  rel_iff.mpr (.first (rel_iff.mpr (.of_stays (stays_nat_iff.mpr both.1) both.2)))

end Lowering

/-- **The source loop at `DispatchReserve.value` and `Callable`**, the working instance. -/
theorem callable_loop [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt}
    {ss : List RawStmt} (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (low : Lowers sc s' ss) : ∀ t ∈ ss,
    value (raisedLeading Callable) (.stmt t) sc ≤ value (raisedLeading Callable) (.stmt s) sc ∧
      value (raisedPayment Callable) (.stmt t) sc < value (raisedPayment Callable) (.stmt s) sc := by
  simpa only [valueOn_roots] using raised_loop roots_loops callable_written source prep low

/-! ## A run -/

/-- The calls of a `try` and of a send, which `roots` leaves out. -/
private def selfCalls : RawStmt → List RawExpr
  | .tryCall _ g as .. => [.call g as]
  | .send _ _ _ a true => [.call "receive" [a]]
  | _ => []
/-- A reading that also charges these calls meets the conditions. -/
example : LoopRoots fun s => roots s ++ selfCalls s := by
  refine roots_loops.append ?_
  constructor <;> intros <;> first | rfl | exact List.Subset.refl _ | skip
  rename_i s h; cases s <;> first | rfl | cases h

/-- `for (i(); ; u()) { do { if (b) { a(); break; } p().g(); } while (d); while (x++) { w(); }
if (e) break; try this.t() { v(); } catch {} }`: the update runs behind a guard. -/
private def sample : RawStmt :=
  let f (x : String) : RawStmt := .call (.name x) []
  .forLoop {} [f "i"] none [f "u"]
    [.doWhile {} [.ite (.name "b") [f "a", .brk] [], .call (.field (.call "p" []) "g") []] (.name "d"),
     .whileLoop {} (.incDec .postInc (.name "x")) [f "w"], .ite (.name "e") [.brk] [],
     .tryCall (.name "this") "t" [] [] [f "v"] [] none [] []]

-- `sample` is lowered: the heads of its seven calls are kept, and no other head occurs.
#guard match lowerLoops none [sample] {funs := []} ([], 0) {} with
  | .ok ((out, _), _) =>
    let heads (s : RawStmt) := (s.flatMapDeep fun s => roots s ++ selfCalls s).map fun
      | .call f _ => f | _ => ""
    (heads sample).length == 7 && (out.flatMap heads).all (heads sample).contains &&
      (heads sample).all (out.flatMap heads).contains
  | .error _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops.lowers_roots' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops.raised_loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops.raised_rank' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_rank
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops.callable_loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_loop

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementLoops
