import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve

/-!
# Loop lowering at the components that charge the head of a call statement

`DispatchReserve.value` charges a statement for its expressions and, by `DispatchReserve.roots`, for
the calls that call statements in it make. `LoopCodings.lowers_peak` bounds the first part across
loop lowering. This file bounds the second, and with it the whole component, at the same reader:

* `lowers_roots`: every root in a statement that `Lowers` emits is a root in the statement that was
  lowered. It is membership, so a root may occur more often. `kernel_roots` follows `LowerKernel`
  through `lowerList` (with the rest of a block behind a guard), `lowerStmt` (with the branches of
  `if`, blocks and the clauses of `try`) and `lowerLoop` (with a condition that has an increment,
  moved into the body); `finish_roots` follows `loopFinish` (the initialisation and the update of
  `for`, and the flag `first` by which `do … while` runs its first round: the body is emitted once).
  A `return` in a loop is refused, as `Lowers` has no return variables.
* `lowers_weight`: the charge of the expressions and roots does not rise, at any scheme whose
  expression weights meet `LoweringTerms`.
* `lowers_leading` and `lowers_payment`: at `DispatchReserve.scheme`, for any charges of calls and of
  heads that may read the scope, the leading count does not rise and the payment drops strictly. The
  payment needs `sourceLoop`: the loop's own unit is what drops, by `lowerLoops_single_count`.
  `reserved_leading` and `reserved_payment` are the instances `DispatchReserve.leading` and
  `DispatchReserve.payment`.

All of this compares the statements with the loop **after** the passes that prepare it. That the
passes keep the component is not proved here; `prepared_loop` only carries the guard `sourceLoop`
over them. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases ElabLoopMeasure
open LoopCodings (most_le LoweringTerms exprPotential_terms lowers_peak)
open DispatchReserve (roots Scheme scheme value)

/-! ## The roots in a statement -/

variable {xs : List RawExpr}

/-- Every root in the statement is in `xs`. -/
private def Keep (xs : List RawExpr) (s : RawStmt) : Prop := ∀ r ∈ s.flatMapDeep roots, r ∈ xs
/-- Every root in the statements is in `xs`. -/
private def Keeps (xs : List RawExpr) (ss : List RawStmt) : Prop := ∀ s ∈ ss, Keep xs s

private theorem keep_iff {s : RawStmt} :
    Keep xs s ↔ (∀ r ∈ roots s, r ∈ xs) ∧ ∀ b ∈ s.blocks, Keeps xs b := by
  rw [Keep, RawStmt.flatMapDeep_eq, List.forall_mem_append]
  simp only [Keeps, Keep, List.mem_flatMap]
  exact and_congr_right' ⟨fun h b hb t ht r hr => h r ⟨b, hb, t, ht, hr⟩,
    fun h r ⟨b, hb, t, ht, hr⟩ => h b hb t ht r hr⟩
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

/-! ## Outcomes of a lowering -/

/-- Every result that `x` returns, from any flags, scope, state and memo, satisfies `Q`. The same
notion is private to `LoopCodings`. -/
private def Obs {α : Type} (x : LowerM α) (Q : α → Prop) : Prop :=
  ∀ fl sc st m r, x fl sc st m = .ok r → Q r.1.1.1
private theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Obs (pure a) Q :=
  fun _ _ _ _ _ run => by cases run; exact h
private theorem obs_bind {α β : Type} {x : LowerM α} {f : α → LowerM β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P) (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q := by
  intro fl sc st m r h
  obtain ⟨_, run, h⟩ := StmtDecreases.bind_ok (x := x fl sc st m) h
  exact hf _ (hx _ _ _ _ _ run) _ _ _ _ _ h
private theorem obs_any {α β : Type} {x : LowerM α} {f : α → LowerM β}
    {Q : β → Prop} (hf : ∀ a, Obs (f a) Q) : Obs (x >>= f) Q :=
  obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ => trivial) fun a _ => hf a
private theorem obs_throw {α : Type} {err : String} {Q : α → Prop} : Obs (throw err : LowerM α) Q :=
  fun _ _ _ _ _ h => nomatch h

/-! ## The lowering -/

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
around the update where an exit may skip it. None of these makes a call of its own. -/
private theorem finish_roots [FreshNames] {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt}
    (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hi : Keeps xs init) (hu : Keeps xs upd) (hb : Obs bodyCall (fun out => Keeps xs out.1)) :
    Obs (LowerKernel.loopFinish spec c init upd isDo bodyCall) (fun out => Keep xs out.1) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun outer => obs_any fun unused => ?_
  with_reducible refine obs_bind hb fun out hbody => ?_
  split
  simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Obs (j2 before cond heads iter y) (fun out => Keep xs out.1) := by
    intro before cond heads iter y hb hi
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, Keeps xs before →
        Obs (j3 before cond heads y) (fun out => Keep xs out.1) := by
      intro before cond heads y hb
      simp -zeta only [j3]
      with_reducible refine obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, Keeps xs before →
          Obs (j5 before heads y) (fun out => Keep xs out.1) := by
        intro before heads y hb
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : Keep xs w := keep_loop.mpr hi
        clear_value w
        have h7 : ∀ before y, Keeps xs before → Obs (j7 before y) (fun out => Keep xs out.1) := by
          intro before y hb
          simp -zeta only [j7]
          with_reducible refine obs_any fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Obs (j9 y) (fun out => Keep xs out.1) := fun y => obs_pure (by fits)
          clear_value j9
          have h8 : ∀ y, Obs (j8 y) (fun out => Keep xs out.1) := by
            intros; simp -zeta only [j8]; follow h9
          clear_value j8
          follow h8
        clear_value j7
        have h6 : ∀ before y, Keeps xs before → Obs (j6 before y) (fun out => Keep xs out.1) := by
          intros; simp -zeta only [j6]; follow h7
        clear_value j6
        follow h6
      clear_value j5
      have h4 : ∀ before heads y, Keeps xs before →
          Obs (j4 before heads y) (fun out => Keep xs out.1) := by
        intros; simp -zeta only [j4]; follow h5
      clear_value j4
      follow h4
    clear_value j3
    follow h3
  clear_value j2
  have h1 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Obs (j1 before cond heads iter y) (fun out => Keep xs out.1) := by
    intros; simp -zeta only [j1]; follow h2
  clear_value j1
  have h0 : ∀ before cond heads iter y, Keeps xs before → Keeps xs iter →
      Obs (j0 before cond heads iter y) (fun out => Keep xs out.1) := by
    intros; simp -zeta only [j0]; follow h1
  clear_value j0
  simp only [before, iter]
  follow h0

/-- A condition with an increment, moved into the body as `if (!c) break;`, calls nothing. -/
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
      Obs (lowerList none ss) (fun out => Keeps xs out.1)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Keep xs s →
      Obs (lowerStmt none s) (fun out => Keep xs out.1)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → Keep xs s →
      Obs (lowerLoop none s) (fun out => Keep xs out.1)) := by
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
          (hb : Keeps xs b) : Obs (lowerList none b) (fun out => Keeps xs out.1) := (ih _ h).1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        have whole := hn
        try simp only [keep_block, keep_unchecked, keep_checked, keep_ite, keep_try] at hn
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure, LowerM.outside]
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

variable [FreshNames] {sc : ElabScope} {s : RawStmt} {ss : List RawStmt}

/-- **Loop lowering makes no new call statement**: every root in an emitted statement, at any depth,
is a root in the statement that was lowered, a prepared source loop included. -/
theorem lowers_roots (low : Lowers sc s ss) :
    ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep roots, r ∈ s.flatMapDeep roots := by
  obtain ⟨st, m, st', m', h⟩ := low
  unfold lowerLoops at h
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, h, eq⟩ := StmtDecreases.bind_ok h
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := StmtDecreases.bind_ok h
  cases eq'; cases eq
  exact (kernel_roots _).1 [s] rfl (keeps_cons.mpr ⟨fun _ h => h, keeps_nil⟩) _ _ _ _ _ run

/-! ## The component -/

/-- **The charge of expressions and roots does not rise**, at any charge of heads. -/
theorem lowers_weight {R : Scheme} (L : LoweringTerms (exprPotential R.w)) (low : Lowers sc s ss) :
    ∀ t ∈ ss, R.weight t ≤ R.weight s := fun t ht =>
  Nat.max_le.mpr ⟨Nat.le_trans (lowers_peak L low t ht) (Nat.le_max_left _ _),
    most_le.mpr fun r hr => Nat.le_trans (most_le.mp (Nat.le_refl _) r (lowers_roots low t ht r hr))
      (Nat.le_max_right _ _)⟩

omit [FreshNames] in
/-- The weights of both components are free at what lowering generates. -/
theorem scheme_terms (c h : String → Nat) (p : DispatchReserve.Part) :
    LoweringTerms (exprPotential (scheme c h p).w) := by
  cases p <;> exact exprPotential_terms rfl rfl rfl rfl

variable (c h : ElabScope → String → Nat)

/-- **The leading count does not rise** from a prepared loop to a statement it is lowered to, at any
charges of calls and of heads. -/
theorem lowers_leading (low : Lowers sc s ss) : ∀ t ∈ ss,
    value (fun sc => scheme (c sc) (h sc) .leading) (.stmt t) sc ≤
      value (fun sc => scheme (c sc) (h sc) .leading) (.stmt s) sc := fun t ht => by
  have := lowers_weight (scheme_terms (c sc) (h sc) .leading) low t ht
  simpa only [value, scheme, Nat.zero_mul, Nat.add_zero] using this

/-- **The payment drops strictly** from a prepared source loop to every statement it is lowered to,
at any charges of calls and of heads. -/
theorem lowers_payment (source : sourceLoop s = true) (low : Lowers sc s ss) : ∀ t ∈ ss,
    value (fun sc => scheme (c sc) (h sc) .payment) (.stmt t) sc <
      value (fun sc => scheme (c sc) (h sc) .payment) (.stmt s) sc := fun t ht => by
  have weight := lowers_weight (scheme_terms (c sc) (h sc) .payment) low t ht
  obtain ⟨_, _, _, _, run⟩ := low
  have few := lowerLoops_single_count none s sc _ _ _ _ ss run
  have root : rootCount s = 1 := by cases s <;> first | rfl | cases source
  have := (mem_le ht).1
  simp only [value, scheme, Nat.one_mul] at weight ⊢
  omega

/-- `lowers_leading` at the leading count with a reserve of one at `#callValue`. -/
theorem reserved_leading (low : Lowers sc s ss) : ∀ t ∈ ss,
    value DispatchReserve.leading (.stmt t) sc ≤ value DispatchReserve.leading (.stmt s) sc :=
  lowers_leading _ _ low

/-- `lowers_payment` at the payment with a reserve of three at `#callValue`. -/
theorem reserved_payment (source : sourceLoop s = true) (low : Lowers sc s ss) : ∀ t ∈ ss,
    value DispatchReserve.payment (.stmt t) sc < value DispatchReserve.payment (.stmt s) sc :=
  lowers_payment _ _ source low

/-- The passes that prepare a loop keep it a source loop, which `lowers_payment` asks for. -/
theorem prepared_loop {C : Contract} {Γ : ECtx} {s' : RawStmt} (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') : sourceLoop s' = true := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
  have control := (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
  cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)

/-! ## A run -/

/-- `for (i(); ; u()) { do { if (b) { a(); break; } p.g(); } while (d); while (x++) { w(); } }`, with
`break` in the outer body too, so that its update runs behind a guard. -/
private def sample : RawStmt :=
  let f (x : String) : RawStmt := .call (.name x) []
  .forLoop {} [f "i"] none [f "u"]
    [.doWhile {} [.ite (.name "b") [f "a", .brk] [], .call (.field (.call "p" []) "g") []] (.name "d"),
     .whileLoop {} (.incDec .postInc (.name "x")) [f "w"], .ite (.name "e") [.brk] []]

-- `sample` is lowered: its five roots are kept, and no other occurs.
#guard match lowerLoops none [sample] {funs := []} ([], 0) {} with
  | .ok ((out, _), _) =>
    let heads (s : RawStmt) := (s.flatMapDeep roots).map fun | .call f _ => f | _ => ""
    (heads sample).length == 5 && (out.flatMap heads).all (heads sample).contains &&
      (heads sample).all (out.flatMap heads).contains
  | .error _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve.lowers_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve.lowers_leading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_leading
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve.lowers_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve.reserved_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_payment

end Solidity.ElabKnotLaws.RankClosed.StatementLoopLowerReserve
