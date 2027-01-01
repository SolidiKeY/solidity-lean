import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve

/-!
# A source loop pays the error calls of what it is prepared and lowered to

`EntryStatementValue.entryValue r` adds the calls `errorRoots` of `revert e(as);` and `require(c, e(as));` to the value at base calls `r`.
It leaves open whether a source loop with such a statement in it pays for them (`Paid`) at the statements of `Lowers`. It does.

* **Preparation** keeps the calls that a `Reader` finds, at every depth (`prepared_calls`), so also their largest charge, with no
  condition on the scheme: the entry schemes are a case. `StatementLoopPrepareReserve.roots_prepared` is the case `roots`.
* **Lowering** adds none (`lowers_calls`): each one in a written statement is one of the loop. This holds for `while`, `for` and
  `do … while`, with the loops, blocks, updates and flags in them. `StatementLoopLowerReserve.lowers_roots` is the case `roots`,
  by an induction that is private there and for `roots` only. The `#guard` is a run, which is evidence, no proof.
* **Payment** (`loop_paid`): the loop pays for the prepared loop, and with a unit of the scheme to spare for each statement of `Lowers`, at
  every scheme and every `r`. `loop_transfer` carries a comparison at the value at `r` over to `entryValue r`: `≤` always, `<` where the unit
  is positive. That unit is the one to spare, and `<` needs it: without one, `spare_needed` has a loop whose value at `roots` drops, by a
  call behind a `break`, while the new value is equal. There can be no more to spare than the unit (`spare_exact`).
* **The values** (`loop_low`): for base calls that a `Reader` finds, the comparison at `r` holds too, if the passes keep the largest charge
  of an expression and the written expressions are free. `entry_low` and `loop_field`, the field `StmtBoundsV2.loop`, are at the entry
  schemes, for every contract and any fresh names; there only the payment is shown to drop strictly. `emitted_low` takes a bound on what is
  written to the statements nested in it through blocks, branches and loop bodies, if leaving the top keeps the scheme.

A `Reader` is, for one, an `r` that meets `Base` and does not look into the blocks of a `try` (`readers`). What `r` has to
hold for a `try` or a send is not treated, nor are the hoists of a lowered loop, and no final rank is chosen.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops
open ElabAgree.StmtDecreases ElabLoopMeasure
open DispatchReserve (roots Scheme scheme value)
open EntryStatementValue (Base Paid entryValue errorRoots transfer valueAt withErrors)
open LoopCodings (LoweringTerms PassesKeep lowers_peak most most_le)

/-! ## Readers of calls -/

/-- **What is asked of a reader `q` of calls**: it finds one only at calls, `try`, sends and the two error
statements, and at a `try` it does not look into the four blocks. -/
structure Reader (q : RawStmt → List RawExpr) : Prop where
  own : ∀ s, (s matches .call .. | .tryCall .. | .send .. | .revertErr .. | .requireErr ..) = false → q s = []
  tries : ∀ e g as rets ok err code pnc other,
    q (.tryCall e g as rets ok err code pnc other) = q (.tryCall e g as rets [] [] code [] [])

variable {q r : RawStmt → List RawExpr} {xs : List RawExpr}

/-- **Which are such readers**: the added calls; base calls that meet `Base` and do not look into the blocks of a `try`, the
landed `roots` among them; and `withErrors r` for every reader `r`. -/
theorem readers : Reader errorRoots ∧ Reader roots ∧
    (∀ r, Base r → (∀ e g as rets ok err code pnc other, r (.tryCall e g as rets ok err code pnc other) =
      r (.tryCall e g as rets [] [] code [] [])) → Reader r) ∧ ∀ r, Reader r → Reader (withErrors r) := by
  have errors : Reader errorRoots := ⟨fun s h => by (cases s <;> first | rfl | cases h), fun _ _ _ _ _ _ _ _ _ => rfl⟩
  have based (r) (base : Base r) (tries) : Reader r := ⟨fun s h => base s (by cases s <;> first | rfl | cases h), tries⟩
  exact ⟨errors, based _ EntryStatementValue.base_roots.2.1 fun _ _ _ _ _ _ _ _ _ => rfl, based, fun r H =>
    ⟨fun s h => by rw [withErrors, H.own s h, errors.own s h]; rfl, fun _ _ _ _ _ _ _ _ _ => congrArg (· ++ []) (H.tries ..)⟩⟩

/-- Every call that `q` reads in the statement, at any depth, is in `xs`. -/
private def Keep (q : RawStmt → List RawExpr) (xs : List RawExpr) (s : RawStmt) : Prop :=
  ∀ e ∈ s.flatMapDeep q, e ∈ xs
/-- `Keep` for each of the statements. -/
private def Keeps (q : RawStmt → List RawExpr) (xs : List RawExpr) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, Keep q xs s
private theorem keep_iff {s : RawStmt} :
    Keep q xs s ↔ (∀ e ∈ q s, e ∈ xs) ∧ ∀ b ∈ s.blocks, Keeps q xs b := by
  unfold Keeps Keep; rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_flatMap]; grind
private theorem keeps_nil : Keeps q xs [] := nofun
private theorem keeps_cons {s : RawStmt} {ss : List RawStmt} :
    Keeps q xs (s :: ss) ↔ Keep q xs s ∧ Keeps q xs ss := List.forall_mem_cons
private theorem keeps_append {ss ts : List RawStmt} :
    Keeps q xs (ss ++ ts) ↔ Keeps q xs ss ∧ Keeps q xs ts := List.forall_mem_append
private theorem Reader.node (H : Reader q) (s : RawStmt) (h : (s matches .call .. | .tryCall .. | .send .. |
    .revertErr .. | .requireErr ..) = false) : Keep q xs s ↔ ∀ b ∈ s.blocks, Keeps q xs b := by
  rw [keep_iff, H.own s h]; exact and_iff_right nofun

/-! ## The lowering -/

/-- Read private names of `LoopCodings`, instead of copying them. `Obs` is called `EachResult` here, as there is a `Solidity.Obs`. -/
local elab "from_codings " ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (if id.getId == `Obs then `EachResult else id.getId) (Lean.mkPrivateNameCore
      `Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
      (`Solidity.ElabKnotLaws.RankClosed.LoopCodings ++ id.getId))) ++ s.openDecls }
-- `EachResult x Q`: every result that `x` returns, from any flags, scope, state and memo, satisfies `Q`.
from_codings Obs obs_pure obs_bind obs_any obs_throw obs_outside

section Lowering
variable [FreshNames] (H : Reader q)
include H

set_option hygiene false in
/-- A statement that the lowering writes keeps the calls: it is made of flags and of parts that do. -/
local macro "fits" : tactic => `(tactic| simp only [keeps_append, keeps_cons, keeps_nil, List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, and_true, RawStmt.blocks, RawStmt.declBool, RawStmt.setBool, H.node (.block _) rfl,
  H.node (.unchecked _) rfl, H.node (.checked _ _) rfl, H.node (.loop _ _ _) rfl, H.node (.ite _ _ _) rfl,
  H.node (.ret _) rfl, H.node (.decl _ _ _) rfl, H.node (.assign _ _) rfl, H.node .brk rfl, *])
set_option hygiene false in
/-- Show that the continuation `j` keeps them, by the one after it, for which `h` does. -/
local macro "join " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> fits; done)
  | (with_reducible apply obs_pure; fits; done)
  | (with_reducible apply obs_any; intro _)
  | split
  | extract_lets)

/-- A finished loop: flags, the initialisation, the update, perhaps behind a guard, and the lowered body. -/
private theorem finish_keeps {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt} (isDo : Bool)
    {body : LowerM (List RawStmt × List Abrupt)} (hi : Keeps q xs init) (hu : Keeps q xs upd)
    (hb : EachResult body (Keeps q xs ·.1)) :
    EachResult (LowerKernel.loopFinish spec c init upd isDo body) (Keep q xs ·.1) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun _ => obs_any fun _ => obs_bind hb fun ⟨out, ab⟩ hb => ?_
  dsimp -zeta only at hb ⊢
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ a c h d y, Keeps q xs a → Keeps q xs d → EachResult (j2 a c h d y) (Keep q xs ·.1) := by
    intro a c h d y ha hd; simp -zeta only [j2]; extract_lets j3
    have h3 : ∀ a c h y, Keeps q xs a → EachResult (j3 a c h y) (Keep q xs ·.1) := by
      intro a c h y ha; simp -zeta only [j3]; with_reducible refine obs_any fun fl => ?_; extract_lets ret j5 j4
      have h5 : ∀ a h y, Keeps q xs a → EachResult (j5 a h y) (Keep q xs ·.1) := by
        intro a h y ha; simp -zeta only [j5]; extract_lets spec' w j7 j6
        have hw : Keep q xs w := by unfold w; fits
        clear_value w
        have h7 : ∀ a y, Keeps q xs a → EachResult (j7 a y) (Keep q xs ·.1) := by
          intro a y ha; simp -zeta only [j7]; join hw
        clear_value j7
        have h6 : ∀ a y, Keeps q xs a → EachResult (j6 a y) (Keep q xs ·.1) := by
          intros; simp -zeta only [j6]; join h7
        clear_value j6; join h6
      clear_value j5
      have h4 : ∀ a h y, Keeps q xs a → EachResult (j4 a h y) (Keep q xs ·.1) := by
        intros; simp -zeta only [j4]; join h5
      clear_value j4; join h4
    clear_value j3; join h3
  clear_value j2
  have h1 : ∀ a c h d y, Keeps q xs a → Keeps q xs d → EachResult (j1 a c h d y) (Keep q xs ·.1) := by
    intros; simp -zeta only [j1]; join h2
  clear_value j1
  have h0 : ∀ a c h d y, Keeps q xs a → Keeps q xs d → EachResult (j0 a c h d y) (Keep q xs ·.1) := by
    intros; simp -zeta only [j0]; join h1
  clear_value j0; simp only [before, iter]; join h0

omit [FreshNames] in
/-- The parts of a loop, and the loop whose condition with an increment moves into the body. -/
private theorem parts_keeps {s : RawStmt} (hs : Keep q xs s) :
    (Keeps q xs (LowerKernel.loopParts s).2.2.1 ∧ Keeps q xs (LowerKernel.loopParts s).2.2.2.1 ∧
      Keeps q xs (LowerKernel.loopBody s)) ∧ Keep q xs (LowerKernel.loopRewrite s) := by
  have parts : Keeps q xs (LowerKernel.loopParts s).2.2.1 ∧ Keeps q xs (LowerKernel.loopParts s).2.2.2.1 ∧
      Keeps q xs (LowerKernel.loopBody s) := by
    have blocks := (keep_iff.mp hs).2
    cases s <;> simp_all [keeps_nil, LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.blocks]
  have ⟨_, _, body⟩ := parts
  refine ⟨parts, (H.node (.whileLoop _ _ [.ite _ [.brk] [], .block (LowerKernel.loopBody s)]) rfl).mpr ?_⟩
  fits

/-- The three lowerers, by induction on the measure of the lowering. -/
private theorem kernel_keeps (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Keeps q xs ss → EachResult (lowerList none ss) (Keeps q xs ·.1)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Keep q xs s → EachResult (lowerStmt none s) (Keep q xs ·.1)) ∧
    ∀ s, LowerKernel.loopMeasure s = m → Keep q xs s → EachResult (lowerLoop none s) (Keep q xs ·.1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  refine ⟨?_, ?_, ?_⟩ <;> rintro s rfl hs
  · rw [LowerKernel.fixed.1]
    rcases s with _ | ⟨s, ss⟩
    · exact obs_pure nofun
    have ⟨head, tail⟩ := keeps_cons.mp hs
    refine obs_bind ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl head) fun out h => ?_
    have next := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl tail
    repeat' first
      | (with_reducible apply obs_pure; fits; done)
      | (with_reducible refine obs_bind next fun out' h' => ?_)
      | (with_reducible apply obs_any; intro _)
      | split
  · have inner (b) (hb : b ∈ s.blocks) (lt : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) :=
      (ih _ lt).1 b rfl ((keep_iff.mp hs).2 b hb)
    have loop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hs
    rw [LowerKernel.fixed.2.1]
    cases s
    all_goals simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
      pure_bind, bind_pure]
    all_goals repeat' first
      | with_reducible exact obs_pure hs
      | exact loop
      | with_reducible exact obs_throw
      | with_reducible exact obs_any fun _ => obs_throw
      | (with_reducible apply obs_pure; fits; done)
      | (with_reducible apply obs_pure; refine keep_iff.mpr ⟨?_, by simp [RawStmt.blocks, *]⟩
         rw [H.tries]; exact H.tries .. ▸ (keep_iff.mp hs).1)
      | (with_reducible refine obs_bind (inner _ (by simp [RawStmt.blocks]) (by
           simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]; omega)) fun out h => ?_)
      | with_reducible apply obs_outside
      | (with_reducible apply obs_any; intro _)
      | split
  · rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
    have ⟨⟨hi, hu, hb⟩, again⟩ := parts_keeps H hs
    unfold LowerKernel.factoredStep; dsimp only; split
    · next g => simpa only [bind_pure] using (ih _ (LowerKernel.loop_rewrite_lt s g)).2.2 _ rfl again
    · exact finish_keeps H _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)

variable {sc : ElabScope} {s : RawStmt} {ss : List RawStmt}

/-- **The lowering adds no call that a reader finds**: each one in a statement that it writes, at any depth, is one
of the statement that was lowered. -/
theorem lowers_calls (low : Lowers sc s ss) : ∀ t ∈ ss, ∀ e ∈ t.flatMapDeep q, e ∈ s.flatMapDeep q := by
  obtain ⟨st, m, st', m', run⟩ := low
  unfold lowerLoops at run
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, run, eq⟩ := bind_ok run
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, run, eq'⟩ := bind_ok run
  cases eq'; cases eq
  exact (kernel_keeps H _).1 [s] rfl (keeps_cons.mpr ⟨fun _ h => h, keeps_nil⟩) _ _ _ _ _ run
end Lowering

/-! ## What the loop pays -/

section Loop
open Semantics ElabV2 ElabV3 ElabAgree
variable [FreshNames] {C : Contract} {Γ : ECtx} {sc : ElabScope} {S : ElabScope → Scheme} {s s' t : RawStmt}
  {ss : List RawStmt}

/-- **The preparation of a source loop keeps the calls** that a reader finds, so also their largest charge, at every
scheme and with no condition on it: the loop has none of its own, and the passes keep its blocks. -/
theorem prepared_calls (H : Reader q) (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    s'.flatMapDeep q = s.flatMapDeep q := by
  have none {s} (h : sourceLoop s = true) : q s = [] := H.own s (by cases s <;> first | rfl | cases h)
  rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq q s, none source,
    none (StatementLoopLowerReserve.prepared_loop source prep)]
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  rw [RawStmt.bytesStmt_blocks C Γ _ _ bytes, RawStmt.mapExprsM_blocks _ _ _ fns, RawStmt.mapExprsM_blocks _ _ _ named]

private theorem loop_count (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss)
    (ht : t ∈ ss) : stmtCount t + 1 ≤ stmtCount s := by
  have root : rootCount s' = 1 := by
    have := StatementLoopLowerReserve.prepared_loop source prep; cases s' <;> first | rfl | cases this
  obtain ⟨_, _, _, _, run⟩ := low
  have := lowerLoops_single_count none s' sc _ _ _ _ ss run
  have := (mem_le ht).1; have := StatementLoopPrepareReserve.count_prepared prep; omega

/-- **A source loop pays for the error calls of the loop that it is prepared to**, and with one unit of the scheme
to spare for those of each statement that this one is lowered to. Nothing is asked of the scheme or of `r`. -/
theorem loop_paid (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    Paid S (.stmt s') sc (entryValue r S (.stmt s) sc) ∧ ∀ ss, Lowers sc s' ss → ∀ t ∈ ss,
      ∃ n, entryValue r S (.stmt s) sc = n + (S sc).unit ∧ Paid S (.stmt t) sc n := by
  have own := (EntryStatementValue.entryValue_le_iff.mp (Nat.le_refl (entryValue r S (.stmt s) sc))).2 s rfl
  have kept := prepared_calls readers.1 source prep
  refine ⟨?_, fun ss low t ht => ?_⟩
  · rintro _ ⟨⟩ e he
    rw [StatementLoopPrepareReserve.count_prepared prep]; exact own e (kept ▸ he)
  · have count := Nat.mul_le_mul_left (S sc).unit (loop_count source prep low ht)
    rw [Nat.mul_succ] at count
    have : (S sc).unit * stmtCount s ≤ entryValue r S (.stmt s) sc := Nat.le_add_left _ _
    refine ⟨entryValue r S (.stmt s) sc - (S sc).unit, by omega, ?_⟩
    rintro _ ⟨⟩ e he
    have := own e (kept ▸ lowers_calls readers.1 low t ht e he); omega

/-- **Transfer to a loop**, for any base calls `r`. A comparison `≤` at the value at `r` carries over to the new value,
for the prepared loop and for what it is lowered to; `<` does for the latter where source loops count, as the loop's own
unit is the one to spare. -/
theorem loop_transfer (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    (valueAt r S (.stmt s') sc ≤ valueAt r S (.stmt s) sc →
      entryValue r S (.stmt s') sc ≤ entryValue r S (.stmt s) sc) ∧
    ∀ ss, Lowers sc s' ss → ∀ t ∈ ss,
      (valueAt r S (.stmt t) sc ≤ valueAt r S (.stmt s) sc →
        entryValue r S (.stmt t) sc ≤ entryValue r S (.stmt s) sc) ∧
      (0 < (S sc).unit → valueAt r S (.stmt t) sc < valueAt r S (.stmt s) sc →
        entryValue r S (.stmt t) sc < entryValue r S (.stmt s) sc) := by
  have ⟨own, paid⟩ := loop_paid (r := r) (S := S) source prep
  refine ⟨transfer.1 own, fun ss low t ht => ?_⟩
  obtain ⟨n, eq, paid⟩ := paid ss low t ht
  exact ⟨transfer.1 fun s h e he => Nat.le_trans (paid s h e he) (by omega),
    fun unit => transfer.2 n (by omega) paid⟩

/-- So the landed comparisons at `roots`, of the preparation and the lowering, give a strict drop of the new payment. -/
example (c h : ElabScope → String → Nat) (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    (keep : PassesKeep C (exprPotential (scheme (c sc) (h sc) .payment).w) sc Γ s) (low : Lowers sc s' ss) (ht : t ∈ ss) :
    let S := fun sc => scheme (c sc) (h sc) .payment
    entryValue roots S (.stmt t) sc < entryValue roots S (.stmt s) sc :=
  ((loop_transfer source prep).2 ss low t ht).2 Nat.one_pos <| by
    rw [EntryStatementValue.base_roots.2.2]
    exact Nat.lt_of_lt_of_le (StatementLoopLowerReserve.lowers_payment c h
      (StatementLoopLowerReserve.prepared_loop source prep) low t ht) (StatementLoopPrepareReserve.value_prepared source keep prep)

/-- **The value at base calls that are read so**: a prepared source loop costs no more than the loop, and each
statement that it is lowered to costs less by a unit of the scheme, if the passes do not raise the
largest charge of an expression and what the lowering writes is free. At `withErrors r` this is `entryValue r`. -/
theorem loop_low (H : Reader r) (keep : PassesKeep C (exprPotential (S sc).w) sc Γ s)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    valueAt r S (.stmt s') sc ≤ valueAt r S (.stmt s) sc ∧ (LoweringTerms (exprPotential (S sc).w) →
      ∀ ss, Lowers sc s' ss → ∀ t ∈ ss, valueAt r S (.stmt t) sc + (S sc).unit ≤ valueAt r S (.stmt s) sc) := by
  have high := keep s' prep
  have kept := prepared_calls H source prep
  refine ⟨?_, fun L ss low t ht => ?_⟩
  · simp only [valueAt, kept, StatementLoopPrepareReserve.count_prepared prep]; omega
  · have := lowers_peak L low t ht
    have : most (S sc).root (t.flatMapDeep r) ≤ most (S sc).root (s.flatMapDeep r) :=
      most_le.mpr fun e he => most_le.mp (Nat.le_refl _) e (kept ▸ lowers_calls H low t ht e he)
    have := Nat.mul_le_mul_left (S sc).unit (loop_count source prep low ht)
    rw [Nat.mul_succ] at this
    simp only [valueAt]; omega

omit [FreshNames] in
/-- **The same for nested statements**, through blocks, branches and loop bodies, where the update of a `for` loop stands: a bound
on what the loop is lowered to bounds each of them, if leaving the top keeps the scheme. -/
theorem emitted_low (top : ∀ sc, S {sc with top := false} = S sc) {root : ElabScope} {n : Nat}
    (low : ∀ t ∈ ss, entryValue r S (.stmt t) root ≤ n) (path : StatementLoopNested.EmittedAt ss root t sc) :
    entryValue r S (.stmt t) sc ≤ n := by
  have step {p t : RawStmt} {b : List RawStmt} {sc} (hb : b ∈ p.blocks) (ht : t ∈ b) :=
    Nat.le_trans (EntryStatementValue.nested (r := r) (S := S) hb ht (top sc)).1 (k := n)
  induction path with
  | entry mem => exact low _ mem
  | block _ mem ih => exact step (.head _) mem ih
  | branch _ mem ih => exact mem.elim (step (.head _) · ih) (step (.tail _ (.head _)) · ih)
  | body _ mem ih => exact step (.head _) mem ih

/-! ## At the entry schemes -/

/-- **At the entry schemes**, in every contract and with any fresh names: the loop costs no less than the prepared one in both
parts, nor than a statement that it is lowered to in the leading part; the payment of the latter is less by one or more. -/
theorem entry_low (H : Reader r) (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    (entryValue r EntryRank.leading (.stmt s') sc ≤ entryValue r EntryRank.leading (.stmt s) sc ∧
      entryValue r RaisedEntry.payment (.stmt s') sc ≤ entryValue r RaisedEntry.payment (.stmt s) sc) ∧
    ∀ ss, Lowers sc s' ss → ∀ t ∈ ss,
      entryValue r EntryRank.leading (.stmt t) sc ≤ entryValue r EntryRank.leading (.stmt s) sc ∧
      entryValue r RaisedEntry.payment (.stmt t) sc < entryValue r RaisedEntry.payment (.stmt s) sc := by
  replace H := readers.2.2.2 r H
  have ⟨a, b⟩ := loop_low (S := EntryRank.leading) H (PassCodings.passesKeep (EntryRank.conditions sc) sc s) source prep
  have ⟨c, d⟩ := loop_low (S := RaisedEntry.payment) H
    (PassPaymentCharges.passes_keep (RaisedEntry.final_conditions sc).1 sc s) source prep
  exact ⟨⟨a, c⟩, fun ss low t ht => ⟨b (StatementLoopLowerReserve.scheme_terms ..) ss low t ht,
    d (StatementLoopLowerReserve.scheme_terms ..) ss low t ht⟩⟩

/-- **The field `StmtBoundsV2.loop`** at the entry rank over the new values, before any last component `p`. -/
theorem loop_field (H : Reader r)
    (p : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (ss : List RawStmt)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    let rank := StatementLexLift.pair (StatementLexLift.pair (entryValue r EntryRank.leading)
      (entryValue r RaisedEntry.payment)) p
    ∀ t ∈ ss, WellFoundedRelation.rel (rank (.stmt t) sc) (rank (.stmt s) sc) := fun t ht => by
  have ⟨first, second⟩ := (entry_low H source prep).2 ss low t ht
  exact StatementLexLift.rel_iff.mpr (.inl (StatementLexLift.rel_iff.mpr (.of_stays
    (StatementLexLift.stays_nat_iff.mpr first) second)))

/-! ## The unit to spare -/

/-- **The unit is all there is to spare**: `while (true) { revert f(as); }`, which the passes keep, is lowered to a loop that
costs exactly one unit less, at every scheme. So the leading part, where source loops do not count, is equal and does not drop. -/
theorem spare_exact (base : Base r) (C : Contract) (Γ : ECtx) (f : String) (as : List RawExpr) (sc : ElabScope) :
    let b := [RawStmt.revertErr f as]
    LoopPrepared C sc Γ (.whileLoop {} (.bool true) b) (.whileLoop {} (.bool true) b) ∧
    Lowers sc (.whileLoop {} (.bool true) b) [.loop {} (.bool true) b] ∧ ∀ S : ElabScope → Scheme,
      entryValue r S (.stmt (.whileLoop {} (.bool true) b)) sc =
        entryValue r S (.stmt (.loop {} (.bool true) b)) sc + (S sc).unit := by
  refine ⟨⟨_, .whileLoop {} (.bool true) [.revertErr f as], rfl, by simp [RawStmt.mapExprsM, RawLoopSpec.mapM, fnPure]; rfl,
    by simp [bytesStmt, RawStmt.mapExprsM, bytesPure]; rfl⟩, ⟨([], 0), {}, ([], 0), {}, ?_⟩, fun S => ?_⟩
  · simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2, LowerKernel.listStep,
      LowerKernel.stmtStep, LowerKernel.stmtInside, LowerKernel.loopStep, LowerKernel.loopFinish, RawExpr.hasIncDec, RawExpr.any]
    rfl
  · have own (a c b) : withErrors r (.whileLoop a c b) = [] ∧ withErrors r (.loop a c b) = [] := by
      simp [withErrors, base (.whileLoop a c b) rfl, base (.loop a c b) rfl, errorRoots]
    simp only [EntryStatementValue.entryValue, valueAt, RawStmt.flatMapDeep_eq _ (.whileLoop ..), RawStmt.flatMapDeep_eq _ (.loop ..), own,
      RawStmt.blocks, LoopCodings.peak, stmtCount, listCount]
    omega
/-- **Without a unit, `<` does not carry over**, already at `roots`: in `while (true) { revert f(); break; g(); }` the lowering drops the
call of `g` behind the `break`. Where heads cost one, calls nothing and source loops nothing, the value at `roots` drops, but the
error call of `f` keeps the new value equal. -/
theorem spare_needed (C : Contract) (Γ : ECtx) (sc : ElabScope) :
    let s := RawStmt.whileLoop {} (.bool true) [.revertErr "f" [], .brk, .call (.name "g") []]
    let S : ElabScope → Scheme := fun _ => scheme (fun _ => 0) (fun _ => 1) .leading
    LoopPrepared C sc Γ s s ∧ ∃ t, Lowers sc s [t] ∧ valueAt roots S (.stmt t) sc < valueAt roots S (.stmt s) sc ∧
      EntryStatementValue.entryValue roots S (.stmt t) sc = EntryStatementValue.entryValue roots S (.stmt s) sc := by
  refine ⟨⟨_, .whileLoop {} (.bool true) [.revertErr "f" [], .brk, .call (.name "g") []], rfl,
    by simp [RawStmt.mapExprsM, RawLoopSpec.mapM, fnPure]; rfl, by simp [bytesStmt, RawStmt.mapExprsM, bytesPure]; rfl⟩,
    .block [.declBool (FreshNames.name "brk" 0) false, .loop {} (.binop .and (.unop .not (.name (FreshNames.name "brk" 0))) (.bool true))
      [.revertErr "f" [], .setBool (FreshNames.name "brk" 0) true]], ⟨([], 0), {}, ([], 1), {}, ?_⟩, ?_, ?_⟩
  · simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2, LowerKernel.listStep,
      LowerKernel.stmtStep, LowerKernel.stmtInside, LowerKernel.loopStep, LowerKernel.loopFinish, RawExpr.hasIncDec, RawExpr.any]
    rfl
  all_goals simp [EntryStatementValue.entryValue, valueAt, withErrors, roots, errorRoots, RawStmt.flatMapDeep_eq, RawStmt.blocks,
    RawStmt.declBool, RawStmt.setBool, LoopCodings.peak, LoopCodings.peaks, most, RawStmt.exprs, RawLoopSpec.exprs, scheme,
    Scheme.root, exprPotential, exprPotentials, OutputCodings.callWeights]
end Loop

/-- `for (revert A(); ; revert B();) { do { if (b) { require(c, C()); break; } unchecked { revert D(); } } while (d);
while (x++) { revert E(); } if (e) break; }`: the update runs behind a guard, and the condition `x++` moves into its body. -/
private def sample : RawStmt :=
  let err (f : String) : RawStmt := .revertErr f [.name "a"]
  .forLoop {} [err "A"] none [err "B"]
    [.doWhile {} [.ite (.name "b") [.requireErr (.name "c") "C" [], .brk] [], .unchecked [err "D"]] (.name "d"),
     .whileLoop {} (.incDec .postInc (.name "x")) [err "E"], .ite (.name "e") [.brk] []]
-- `sample` is lowered, and has the same error calls after it: none is added, and here none is lost.
#guard match lowerLoops none [sample] {funs := []} ([], 0) {} with
  | .ok ((out, _), _) =>
    let names (s : RawStmt) := (s.flatMapDeep errorRoots).map fun | .call f _ => f | _ => ""
    names sample == ["A", "C", "D", "E", "B"] && (out.flatMap names).length == 5 &&
      (out.flatMap names).all (names sample).contains && (names sample).all (out.flatMap names).contains
  | .error _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.readers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms readers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.prepared_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prepared_calls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.lowers_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_calls
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.loop_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_paid
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.loop_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.loop_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.emitted_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitted_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.entry_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.loop_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.spare_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spare_needed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops.spare_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spare_exact
end Solidity.ElabKnotLaws.RankClosed.EntryErrorLoops
