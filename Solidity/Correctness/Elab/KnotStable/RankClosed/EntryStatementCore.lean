import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve

/-!
# Blocks and source loops at the rank where a head costs what its call costs

The comparisons of the fields `block`, `unchecked`, `checked` and `loop` of
`StatementCasesV2.StatementFamilies`, with the guards of the fields of these names in `StmtBoundsV2`,
at `rank a b q`: the leading count at the charges `a`, then the payment at `b`, both by
`DispatchReserve.value`, then `q`.

**The charges.** `Charges` has a charge of calls and one of heads, which may read the scope. The
statements in a block use only that both read no more of it than its functions (`Reads`). The loops use
only that the calls that the passes write (`TryPushCodings.Written`) are free in the scope at hand; for
the payment, `PassPaymentCharges.FreeWrites`, which leaves out `bytesLitName`. No comparison here uses
that a head costs what the call costs, or that the reserve bounds a charge. `charged K r u` charges both
alike: at least `r` at the names `K sc`, and `u sc` elsewhere. If `K` reads only the functions and has no
name in `Written`, it meets both conditions at reserve 1 over `DecodeDeclaredSlice.leadV2` (`leading_reads`,
`leading_free`) and at reserve 3 over `sliced hoistWeights.call` (`payment_reads`, `payment_free`).

**Children** (`block`, `body`, `checked`, `unchecked`). Neither component rises, by
`StatementStructuralReserve.structural`, which holds at any charges that the readers keep and bounds
the expressions, the calls of nested call statements and the loop units of a rewritten statement. Where
both tie, `RefinedPotential.refined_scopeBounds` gives the strict drop of `refined C`. `body` is about
the body of a lowered loop, not its condition or clauses.

**Source loops.** `loop_prepared`: the passes raise neither component. They keep the calls of nested
call statements, since they rewrite only the loop's own expressions. `loop_lowered`: from the prepared
loop to a lowered statement the leading count does not rise and the payment drops, by the unit of the
loop. Lowering adds no call of a call statement (`lowers_roots`). `loop` puts them together, before any
last component.

`entry_core` has the four at these reserves, for any such `K`; an example has a `K` that reads the scope.
Conditions, clauses and other requests of a statement are not treated, and
**`Solidity.Goals.elabKernelTotal` is not proved here**.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementCore
open Semantics ElabV2 ElabAgree StmtDecreases
open ElabLoopMeasure (stmtCount rootCount lowerLoops_single_count controlCount_eq)
open LoopCodings (most_le exprPotential_terms lowers_peak)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)
open TryPushCodings (Written count_conditions)
open PassPaymentCharges (FreeWrites)
open DecodeDeclaredSlice (leadV2)
open FreshCallValue (refined)
open StatementStructuralReserve (Kept structural)
open DispatchReserve

/-! ## The charges -/

/-- What a scope charges a call and a head. -/
structure Charges where
  call : ElabScope → String → Nat
  head : ElabScope → String → Nat

/-- The component at these charges. -/
abbrev Charges.value (a : Charges) (p : Part) : Call → ElabScope → Nat :=
  DispatchReserve.value fun sc => scheme (a.call sc) (a.head sc) p

/-- The charges read only the functions of the scope. -/
def Charges.Reads (a : Charges) : Prop := ∀ sc sc' : ElabScope, sc'.funs = sc.funs →
  a.call sc' = a.call sc ∧ a.head sc' = a.head sc

/-- **A head costs what the call costs**: at least `r` at the names `K sc`, and `u sc` elsewhere. -/
noncomputable def charged (K : ElabScope → String → Prop) (r : Nat) (u : ElabScope → String → Nat) :
    Charges := ⟨fun sc => charge (K sc) r (u sc), fun sc => charge (K sc) r (u sc)⟩

/-- **The rank**: the leading count at `a`, the payment at `b`, then `q`. -/
abbrev rank (a b : Charges) (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (a.value .leading) (b.value .payment)) q

variable {a b : Charges} {p : Part} {K : ElabScope → String → Prop}

theorem Charges.Reads.kept (h : a.Reads) : Kept fun sc => scheme (a.call sc) (a.head sc) p :=
  .of_funs fun sc sc' same => by simp only [h sc sc' same]

theorem reads_charged {r : Nat} {u : ElabScope → String → Nat}
    (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc)
    (reads : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → u sc' = u sc) : (charged K r u).Reads :=
  fun sc sc' h => by simp only [charged, names sc sc' h, reads sc sc' h, and_self]

theorem leading_reads (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc) :
    (charged K 1 leadV2).Reads := reads_charged names fun sc sc' h => by
  have : CallCodings.coding sc' = CallCodings.coding sc := by funext f; simp only [CallCodings.coding, h]
  funext f; simp only [leadV2, SliceCodings.settled, PassCodings.codingIn, this]

theorem payment_reads (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc) :
    (charged K 3 fun _ => sliced hoistWeights.call).Reads := reads_charged names fun _ _ _ => rfl

/-- In the leading count the calls that the passes write are free. -/
theorem leading_free {sc : ElabScope} (out : ∀ f, Written f → ¬ K sc f) (f : String)
    (h : Written f) : (charged K 1 leadV2).call sc f = 0 :=
  have uncoded := PassCodings.coding_unwritten h
  (if_neg (out f h)).trans <| (DecodeDeclaredSlice.leadV2_other fun hf => uncoded <|
    (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f hf).trans
    (LeadingCount.lead_other uncoded)

/-- They are free in the payment. -/
theorem payment_free {sc : ElabScope} (out : ∀ f, Written f → ¬ K sc f) :
    FreeWrites ((charged K 3 fun _ => sliced hoistWeights.call).call sc) :=
  ⟨fun f h other => (if_neg (out f h)).trans (PassPaymentCharges.sliced_free.free f h other)⟩

/-! ## The statements in a block -/

section Children
variable (ha : a.Reads) (hb : b.Reads) (C : Contract)

/-- Neither component rises and the last one drops. -/
private theorem falls {q : Call → ElabScope → Nat} {i j : Call} {sc sc' : ElabScope}
    (first : a.value .leading i sc' ≤ a.value .leading j sc)
    (second : b.value .payment i sc' ≤ b.value .payment j sc) (last : q i sc' < q j sc) :
    WellFoundedRelation.rel (rank a b q i sc') (rank a b q j sc) :=
  rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

include ha hb

/-- **The comparison of the field `block`.** -/
theorem block (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss, WellFoundedRelation.rel
    (rank a b (refined C) (.stmt t) {sc with top := false})
    (rank a b (refined C) (.stmt (.block ss)) sc) := fun t ht =>
  falls ((structural ha.kept).block ss sc t ht) ((structural hb.kept).block ss sc t ht)
    ((RefinedPotential.refined_scopeBounds C).1.block ss sc t ht)

/-- The statements in the body of a lowered loop. -/
theorem body (x : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) :
    ∀ t ∈ ss, WellFoundedRelation.rel (rank a b (refined C) (.stmt t) {sc with top := false})
      (rank a b (refined C) (.stmt (.loop x c ss)) sc) := fun t ht =>
  falls ((structural ha.kept).body x c ss sc t ht) ((structural hb.kept).body x c ss sc t ht)
    ((RefinedPotential.refined_scopeBounds C).2.1 x c ss sc t ht)

/-- **The comparison of the field `checked`**, with its overflow guard. -/
theorem checked (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (mode : sc.overflow = none ∨ sc.overflow = some o) : ∀ t ∈ ss, WellFoundedRelation.rel
      (rank a b (refined C) (.stmt t) {sc with overflow := some o, top := false})
      (rank a b (refined C) (.stmt (.checked o ss)) sc) := fun t ht =>
  falls ((structural ha.kept).checked o ss sc mode t ht) ((structural hb.kept).checked o ss sc mode t ht)
    ((RefinedPotential.refined_scopeBounds C).1.checked o ss sc mode t ht)

/-- **The comparison of the field `unchecked`**, at every statement of a successful rewrite. -/
theorem unchecked (ss out : List RawStmt) (sc : ElabScope) (run : uncheckStmts ss = .ok out) :
    ∀ t ∈ out, WellFoundedRelation.rel
      (rank a b (refined C) (.stmt t) {sc with unchecked := true, top := false})
      (rank a b (refined C) (.stmt (.unchecked ss)) sc) := fun t ht =>
  falls ((structural ha.kept).unchecked ss out sc run t ht)
    ((structural hb.kept).unchecked ss out sc run t ht)
    ((RefinedPotential.refined_scopeBounds C).1.unchecked ss out sc run t ht)
end Children

/-! ## The calls of call statements under lowering -/

variable {xs : List RawExpr}

/-- Every root in the statement is in `xs`. -/
private def Keep (xs : List RawExpr) (s : RawStmt) : Prop := ∀ r ∈ s.flatMapDeep roots, r ∈ xs
/-- Every root in the statements is in `xs`. -/
private def Keeps (xs : List RawExpr) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Keep xs s

private theorem keep_iff {s : RawStmt} :
    Keep xs s ↔ (∀ r ∈ roots s, r ∈ xs) ∧ ∀ b ∈ s.blocks, Keeps xs b := by
  rw [Keep, RawStmt.flatMapDeep_eq, List.forall_mem_append]
  simp only [Keeps, Keep, List.mem_flatMap]
  exact ⟨fun h => ⟨h.1, fun b hb t ht r hr => h.2 r ⟨b, hb, t, ht, hr⟩⟩,
    fun h => ⟨h.1, fun r ⟨b, hb, t, ht, hr⟩ => h.2 b hb t ht r hr⟩⟩
private theorem keeps_nil : Keeps xs [] := nofun
private theorem keeps_cons {s : RawStmt} {ss : List RawStmt} :
    Keeps xs (s :: ss) ↔ Keep xs s ∧ Keeps xs ss := List.forall_mem_cons
private theorem keeps_append {ss ts : List RawStmt} :
    Keeps xs (ss ++ ts) ↔ Keeps xs ss ∧ Keeps xs ts := List.forall_mem_append

set_option hygiene false in
/-- Read `Keep` off the constructor at hand: only a call statement has a root of its own. -/
local macro "shape" : tactic => `(tactic| simp only [keep_iff, roots, RawStmt.blocks,
  List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and])
private theorem keep_block {b : List RawStmt} : Keep xs (.block b) ↔ Keeps xs b := by shape
private theorem keep_unchecked {b : List RawStmt} : Keep xs (.unchecked b) ↔ Keeps xs b := by shape
private theorem keep_checked {o : OFMode} {b : List RawStmt} :
    Keep xs (.checked o b) ↔ Keeps xs b := by shape
private theorem keep_loop {a : RawLoopSpec} {c : RawExpr} {b : List RawStmt} :
    Keep xs (.loop a c b) ↔ Keeps xs b := by shape
private theorem keep_ite {c : RawExpr} {t e : List RawStmt} :
    Keep xs (.ite c t e) ↔ Keeps xs t ∧ Keeps xs e := by shape
private theorem keep_try {r : RawExpr} {g : String} {as : List RawExpr} {rets : List (RawTy × String)}
    {ok err pnc other : List RawStmt} {code : Option String} :
    Keep xs (.tryCall r g as rets ok err code pnc other) ↔
      Keeps xs ok ∧ Keeps xs err ∧ Keeps xs pnc ∧ Keeps xs other := by shape
private theorem keep_ret {e : Option RawExpr} : Keep xs (.ret e) := by shape
private theorem keep_decl {x : String} {b : Bool} : Keep xs (.declBool x b) := by
  unfold RawStmt.declBool; shape
private theorem keep_set {x : String} {b : Bool} : Keep xs (.setBool x b) := by
  unfold RawStmt.setBool; shape

/-- Read private names of `LoopCodings`, instead of copying them: its `Obs` under the name `Returns`. -/
local elab "from_codings " ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore
      `Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
      (`Solidity.ElabKnotLaws.RankClosed.LoopCodings ++
        if id.getId == `Returns then `Obs else id.getId))) ++ s.openDecls }
-- `Returns x Q`: every result of `x`, from any flags, scope, state and memo, satisfies `Q`.
from_codings Returns obs_pure obs_bind obs_any obs_throw obs_outside

set_option hygiene false in
/-- A generated statement keeps the roots: it is made of flags and of parts of the loop. -/
local macro "fits" : tactic => `(tactic| simp only [keeps_append, keeps_cons, keeps_nil, keep_block,
  keep_unchecked, keep_checked, keep_loop, keep_ite, keep_try, keep_ret, keep_decl, keep_set, and_true, *])
set_option hygiene false in
/-- Follow a continuation to calls of the one that `h` treats. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> fits)
  | (with_reducible apply obs_pure; fits)
  | (with_reducible apply obs_any; intro x)
  | split
  | extract_lets)

/-- `loopFinish` puts flags, the initialisation and the update around a lowered body, and an `if`
around the update where an exit may skip it. The flags and the `if` add no root. -/
private theorem finish_roots [FreshNames] {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt}
    (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hi : Keeps xs init) (hu : Keeps xs upd) (hb : Returns bodyCall (fun out => Keeps xs out.1)) :
    Returns (LowerKernel.loopFinish spec c init upd isDo bodyCall) (fun out => Keep xs out.1) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun outer => obs_any fun unused => ?_
  with_reducible refine obs_bind hb fun out hbody => ?_
  split
  simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Returns (j2 before cond heads iter y) (fun out => Keep xs out.1) := by
    intro before cond heads iter y hb hi
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, Keeps xs before →
        Returns (j3 before cond heads y) (fun out => Keep xs out.1) := by
      intro before cond heads y hb
      simp -zeta only [j3]
      with_reducible refine obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, Keeps xs before →
          Returns (j5 before heads y) (fun out => Keep xs out.1) := by
        intro before heads y hb
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : Keep xs w := keep_loop.mpr hi
        clear_value w
        have h7 : ∀ before y, Keeps xs before → Returns (j7 before y) (fun out => Keep xs out.1) := by
          intro before y hb
          simp -zeta only [j7]
          with_reducible refine obs_any fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Returns (j9 y) (fun out => Keep xs out.1) := fun y => obs_pure (by fits)
          clear_value j9
          have h8 : ∀ y, Returns (j8 y) (fun out => Keep xs out.1) := by
            intros; simp -zeta only [j8]; follow h9
          clear_value j8
          follow h8
        clear_value j7
        have h6 : ∀ before y, Keeps xs before → Returns (j6 before y) (fun out => Keep xs out.1) := by
          intros; simp -zeta only [j6]; follow h7
        clear_value j6
        follow h6
      clear_value j5
      have h4 : ∀ before heads y, Keeps xs before →
          Returns (j4 before heads y) (fun out => Keep xs out.1) := by
        intros; simp -zeta only [j4]; follow h5
      clear_value j4
      follow h4
    clear_value j3
    follow h3
  clear_value j2
  have h1 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Returns (j1 before cond heads iter y) (fun out => Keep xs out.1) := by
    intros; simp -zeta only [j1]; follow h2
  clear_value j1
  have h0 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Returns (j0 before cond heads iter y) (fun out => Keep xs out.1) := by
    intros; simp -zeta only [j0]; follow h1
  clear_value j0
  simp only [before, iter]
  follow h0

/-- A condition with an increment, moved into the body as `if (!c) break;`, adds no root. -/
private theorem rewrite_roots {s : RawStmt} (h : LowerKernel.loopGuard s = true) (hs : Keep xs s) :
    Keep xs (LowerKernel.loopRewrite s) := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and,
    Bool.false_eq_true] at h
  have body := (keep_iff.mp hs).2 _ List.mem_cons_self
  refine keep_iff.mpr ⟨nofun, fun b hb => List.mem_singleton.mp hb ▸ ?_⟩
  simp only [keeps_cons, keeps_nil, keep_ite, keep_block, and_true]
  exact ⟨keep_iff.mpr ⟨nofun, nofun⟩, body⟩

/-- The initialisation, the update and the body of a loop. -/
private theorem parts_roots {s : RawStmt} (hs : Keep xs s) : Keeps xs (LowerKernel.loopParts s).2.2.1 ∧
    Keeps xs (LowerKernel.loopParts s).2.2.2.1 ∧ Keeps xs (LowerKernel.loopBody s) := by
  have blocks := (keep_iff.mp hs).2
  cases s <;> simp_all only [LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.blocks, keeps_nil,
    List.forall_mem_cons, and_true]

/-- The induction over the lowering kernel: lists, statements, loops. -/
private theorem kernel_roots [FreshNames] (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Keeps xs ss →
      Returns (lowerList none ss) (fun out => Keeps xs out.1)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Keep xs s →
      Returns (lowerStmt none s) (fun out => Keep xs out.1)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → Keep xs s →
      Returns (lowerLoop none s) (fun out => Keep xs out.1)) := by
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
          (hb : Keeps xs b) : Returns (lowerList none b) (fun out => Keeps xs out.1) := (ih _ h).1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        have whole := hn
        try simp only [keep_block, keep_unchecked, keep_checked, keep_ite, keep_try] at hn
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure]
      all_goals repeat' first
        | contradiction
        | with_reducible exact obs_pure whole
        | exact hloop
        | with_reducible exact obs_throw
        | with_reducible exact obs_any fun _ => obs_throw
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
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_roots hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        obtain ⟨hi, hu, hb⟩ := parts_roots hn
        exact finish_roots _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)

/-- **Loop lowering adds no root**: every root in an emitted statement, at any depth,
is a root in the statement that was lowered, a prepared source loop included. -/
private theorem lowers_roots [FreshNames] {sc : ElabScope} {s : RawStmt} {ss : List RawStmt}
    (low : Lowers sc s ss) :
    ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep roots, r ∈ s.flatMapDeep roots := by
  obtain ⟨st, m, st', m', h⟩ := low
  unfold lowerLoops at h
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, h, eq⟩ := StmtDecreases.bind_ok h
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := StmtDecreases.bind_ok h
  cases eq'; cases eq
  exact (kernel_roots _).1 [s] rfl (keeps_cons.mpr ⟨fun _ h => h, keeps_nil⟩) _ _ _ _ _ run

/-! ## Source loops -/

section Loops
variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt} {ss : List RawStmt}

/-- The passes keep the constructor of a loop, its nested statements and the count of source loops. -/
private theorem shape_prepared (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    sourceLoop s' = true ∧ s'.flatMapDeep roots = s.flatMapDeep roots ∧ stmtCount s' = stmtCount s := by
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  have control := (bytes_control bytes).trans ((mapExprs_control fns).trans (mapExprs_control named))
  have blocks : s'.blocks = s.blocks := (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
    ((RawStmt.mapExprsM_blocks _ _ _ fns).trans (RawStmt.mapExprsM_blocks _ _ _ named))
  have own : sourceLoop s' = true ∧ roots s' = roots s := by
    cases s <;> cases s' <;> first | exact ⟨rfl, rfl⟩ | (cases control; done) | (cases source; done)
  exact ⟨own.1, by rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq, own.2, blocks],
    by rw [← controlCount_eq, control, controlCount_eq]⟩

/-- **From a source loop to its prepared loop** neither component rises. -/
theorem loop_prepared (ha : ∀ f, Written f → a.call sc f = 0) (hb : FreeWrites (b.call sc))
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    a.value .leading (.stmt s') sc ≤ a.value .leading (.stmt s) sc ∧
      b.value .payment (.stmt s') sc ≤ b.value .payment (.stmt s) sc := by
  have first := PassCodings.passesKeep (count_conditions ha) sc s s' prep
  have second := PassPaymentCharges.passes_keep hb sc s s' prep
  obtain ⟨-, calls, count⟩ := shape_prepared source prep
  simp only [Charges.value, DispatchReserve.value, Scheme.weight, calls, count]
  exact ⟨Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.le_trans first (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩) _,
    Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.le_trans second (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩) _⟩

/-- **From a source loop to each statement that it is lowered to** the leading count does not rise and
the payment drops, at any charges: the loop's own unit pays. -/
theorem loop_lowered (source : sourceLoop s = true) (low : Lowers sc s ss) : ∀ t ∈ ss,
    a.value .leading (.stmt t) sc ≤ a.value .leading (.stmt s) sc ∧
      b.value .payment (.stmt t) sc < b.value .payment (.stmt s) sc := fun t ht => by
  have weight (x : Charges) (p : Part) : (scheme (x.call sc) (x.head sc) p).weight t ≤
      (scheme (x.call sc) (x.head sc) p).weight s :=
    Nat.max_le.mpr ⟨Nat.le_trans (lowers_peak (by cases p <;> exact exprPotential_terms rfl rfl rfl rfl)
        low t ht) (Nat.le_max_left _ _),
      most_le.mpr fun r hr => Nat.le_trans (most_le.mp (Nat.le_refl _) r (lowers_roots low t ht r hr))
        (Nat.le_max_right _ _)⟩
  have first := weight a .leading
  have second := weight b .payment
  obtain ⟨_, _, _, _, run⟩ := low
  have few := lowerLoops_single_count none s sc _ _ _ _ ss run
  have unit : rootCount s = 1 := by cases s <;> first | rfl | cases source
  have := (mem_le ht).1
  simp only [Charges.value, DispatchReserve.value, scheme, Nat.zero_mul, Nat.add_zero,
    Nat.one_mul] at first second ⊢
  exact ⟨first, by omega⟩

/-- **The comparison of the field `loop`**: every statement that the prepared loop is lowered to is
below the source loop, whatever the last component `q` is. -/
theorem loop (ha : ∀ f, Written f → a.call sc f = 0) (hb : FreeWrites (b.call sc))
    (q : Call → ElabScope → Nat) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      WellFoundedRelation.rel (rank a b q (.stmt t) sc) (rank a b q (.stmt s) sc) := fun t ht =>
  have before := loop_prepared ha hb source prep
  have after := loop_lowered (a := a) (b := b) (shape_prepared source prep).1 low t ht
  rel_iff.mpr (.first (rel_iff.mpr (.of_le (Nat.le_trans after.1 before.1)
    (Nat.lt_of_lt_of_le after.2 before.2))))
end Loops

/-! ## At the entry reserves -/

/-- **The rank at the entry reserves**: `leadV2` with a reserve of one at the names `K sc`, then
`sliced hoistWeights.call` with a reserve of three there, for calls and heads alike, then `q`. -/
noncomputable abbrev entryRank (K : ElabScope → String → Prop) (q : Call → ElabScope → Nat) :=
  rank (charged K 1 leadV2) (charged K 3 fun _ => sliced hoistWeights.call) q

/-- **The four comparisons at the entry reserves**, with `refined C` last: for every `K` that reads
only the functions of the scope and has no name that the passes write. -/
theorem entry_core [FreshNames] (names : ∀ sc sc' : ElabScope, sc'.funs = sc.funs → K sc' = K sc)
    (out : ∀ sc f, Written f → ¬ K sc f) (C : Contract) :
    (∀ ss sc, ∀ t ∈ ss, WellFoundedRelation.rel
      (entryRank K (refined C) (.stmt t) {sc with top := false})
      (entryRank K (refined C) (.stmt (.block ss)) sc)) ∧
    (∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (entryRank K (refined C) (.stmt t) {sc with unchecked := true, top := false})
      (entryRank K (refined C) (.stmt (.unchecked ss)) sc)) ∧
    (∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (entryRank K (refined C) (.stmt t) {sc with overflow := some o, top := false})
      (entryRank K (refined C) (.stmt (.checked o ss)) sc)) ∧
    (∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (entryRank K (refined C) (.stmt t) sc)
        (entryRank K (refined C) (.stmt s) sc)) :=
  have ha := leading_reads names
  have hb := payment_reads names
  ⟨block ha hb C, unchecked ha hb C, checked ha hb C,
    fun _ _ _ sc _ => loop (leading_free (out sc)) (payment_free (out sc)) (refined C)⟩

/-- `entry_core` applies to names that depend on the scope: `#callValue`, and the names that the
scope does not declare and the passes do not write. -/
example [FreshNames] (C : Contract) := entry_core (K := fun sc f =>
    f = callValueName ∨ sc.funs.all (·.1 != f) = true ∧ ¬ Written f)
  (fun _ _ same => by simp only [same])
  (fun _ _ written => fun
    | .inl name => callable_written _ written (.inl name)
    | .inr h => h.2 written) C

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.body' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.loop' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementCore.entry_core' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_core

end Solidity.ElabKnotLaws.RankClosed.EntryStatementCore
