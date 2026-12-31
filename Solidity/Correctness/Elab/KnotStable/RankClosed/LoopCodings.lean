import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoopWeight
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.SourceLoop

/-!
# Loop lowering does not raise a maximum over expressions

For an arbitrary `g : RawExpr → Nat`, `peak g s` is the largest value of `g` at an expression of
the statement `s` or of a statement nested in it. A rank may put it before the component that
pays for a loop, because the lowering of a loop never raises it:

* `LoweringTerms g` states what is needed of `g`, at the expressions that lowering generates.
* `lowerLoops_peak`: `lowerLoops` does not raise the maximum of a list of statements; in a body
  with return variables `g` must also meet `SplitsTuples`, as a count of calls does
  (`calls_tuples`). The induction follows `LowerKernel`, as `StmtDecreases.lowerLoops_lighter`
  does. `finish_le` treats the flags of `break`, `continue` and `return`, the update of `for` and
  the first round of `do … while`; `rewrite_le` a condition with an increment; nested loops are
  the induction hypothesis of `kernel_le`.
* `lowers_peak`: the same for `Lowers`, at each statement of the result. `Lowers` has no return
  variables, so a `return` that lowering reaches in a loop's body is refused there.
* `calls_terms`: a count of calls, summed over subexpressions, meets the conditions for any set
  of names. `exprPotential_terms`: so does the landed maximum `ElabV3.exprPotential` where it
  charges nothing for atoms, unary operators, `&&` and `||`.
* `loop_step`: the pair of `peak g` and `loopWeight` drops, in lexicographic order, from a source
  loop to each statement it is lowered to. That the passes before lowering do not raise the
  maximum is a hypothesis, `PassesKeep`.

Under these conditions no loop form raises the maximum. No potential is defined here, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LoopCodings
open Semantics ElabAgree StmtDecreases

/-! ## The maximum over a statement -/

/-- The largest value of `g` in a list. -/
def most (g : RawExpr → Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (g e) (most g es)

mutual
/-- The largest value of `g` at an expression of `s` or of a statement nested in `s`. The
expressions are those of `RawStmt.exprs`: the call that a statement `f(a);` makes is not among
them, and nothing is charged for the statement itself. -/
def peak (g : RawExpr → Nat) : RawStmt → Nat
  | .ite c t e => max (g c) (max (peaks g t) (peaks g e))
  | .unchecked b | .checked _ b | .block b => peaks g b
  | .tryCall r _ as _ ok err _ pnc other =>
    max (most g (r :: as)) (max (peaks g ok) (max (peaks g err) (max (peaks g pnc) (peaks g other))))
  | .whileLoop a c b | .doWhile a b c | .loop a c b => max (most g (a.exprs ++ [c])) (peaks g b)
  | .forLoop a i c u b =>
    max (most g (a.exprs ++ c.toList)) (max (peaks g i) (max (peaks g b) (peaks g u)))
  | s => most g s.exprs
termination_by structural s => s
/-- The largest `peak` in a list of statements. -/
def peaks (g : RawExpr → Nat) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (peak g s) (peaks g ss)
termination_by structural ss => ss
end

variable {g : RawExpr → Nat} {n : Nat}

theorem most_le {es : List RawExpr} : most g es ≤ n ↔ ∀ e ∈ es, g e ≤ n := by
  induction es <;> simp_all [most, Nat.max_le]

theorem peaks_le {ss : List RawStmt} : peaks g ss ≤ n ↔ ∀ s ∈ ss, peak g s ≤ n := by
  induction ss <;> simp_all [peaks, Nat.max_le]

/-- `peak` bounds the statement's own expressions and its blocks, and nothing else. -/
theorem peak_le {s : RawStmt} :
    peak g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧ ∀ b ∈ s.blocks, peaks g b ≤ n := by
  cases s <;> simp only [peak, RawStmt.exprs, RawStmt.blocks, Nat.max_le, most_le,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]

theorem peaks_append {xs ys : List RawStmt} : peaks g (xs ++ ys) ≤ n ↔ peaks g xs ≤ n ∧ peaks g ys ≤ n := by
  simp only [peaks_le, List.forall_mem_append]

/-! ## What lowering needs of `g` -/

/-- The conditions on `g` that loop lowering needs, at the expressions it generates. -/
structure LoweringTerms (g : RawExpr → Nat) : Prop where
  /-- A flag, read or written. -/
  name : ∀ x, g (.name x) = 0
  /-- A value written to a flag, and the condition `true`. -/
  bool : ∀ b, g (.bool b) = 0
  /-- `!c`, for a condition with an increment that moves into the body, and `!f` for a flag. -/
  neg : ∀ e, g (.unop .not e) ≤ g e
  /-- `!f && c`: a condition or a guard behind a flag. -/
  guard : ∀ f c, g (.binop .and (.unop .not (.name f)) c) ≤ g c
  /-- `f || c`: the condition of `do … while` behind its first round, and the
  clause `f || !f` that is conjoined to a loop's invariant. -/
  first : ∀ f c, g (.binop .or (.name f) c) ≤ g c

/-- The parts of a tuple are below it. Only `return (a, b);` needs this, in a body that has
return variables. -/
def SplitsTuples (g : RawExpr → Nat) : Prop := ∀ es, ∀ e ∈ es, g e ≤ g (.tuple es)

/-! ## Outcomes of a lowering -/

/-- Every result that `x` returns, from any flags, scope, state and memo, satisfies `Q`. -/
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
private theorem obs_outside {α : Type} {x : LowerM α} {Q : α → Prop} (h : Obs x Q) :
    Obs (LowerM.outside x) Q :=
  obs_any fun _ => obs_any fun _ => obs_bind h fun _ ha => obs_any fun _ => obs_pure ha
private theorem obs_lift {α : Type} {x : Except String α} {Q : α → Prop} (h : ∀ a, x = .ok a → Q a) :
    Obs (liftM (ElabM.lift x) : LowerM α) Q :=
  fun _ _ _ _ _ run => by cases x <;> cases run; exact h _ rfl

/-! ## The generated expressions -/

section Lowering
variable (L : LoweringTerms g)
include L

private theorem guards_le {gs : List RawExpr} (hg : ∀ e ∈ gs, ∃ f, e = .unop .not (.name f))
    {c : RawExpr} (hc : g c ≤ n) : g (RawExpr.andAll gs c) ≤ n := by
  induction gs with
  | nil => exact hc
  | cons e gs ih =>
    obtain ⟨f, rfl⟩ := hg e List.mem_cons_self
    exact Nat.le_trans (L.guard f _) (ih fun e he => hg e (List.mem_cons_of_mem _ he))

private theorem flag_zero (f : String) : g (.unop .not (.name f)) ≤ n :=
  Nat.le_trans (L.neg _) (L.name f ▸ Nat.zero_le _)

/-- A guard over flags costs no more than the condition behind it. -/
private theorem notAny_le [FreshNames] (ks : List Abrupt) (c : Option RawExpr)
    (hc : ∀ e ∈ c, g e ≤ n) : Obs (notAny ks c) (g · ≤ n) := by
  have names : Obs (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))))
      (fun gs => ∀ e ∈ gs, ∃ f, e = .unop .not (.name f)) := by
    induction ks with
    | nil => exact obs_pure (by simp)
    | cons k ks ih =>
      rw [List.mapM_cons]
      exact obs_bind (P := fun e => ∃ f, e = .unop .not (.name f)) (obs_any fun f => obs_pure ⟨f, rfl⟩)
        fun e he => obs_bind ih fun es hes => obs_pure (List.forall_mem_cons.mpr ⟨he, hes⟩)
  refine obs_bind names fun gs hg => ?_
  split
  · exact obs_pure (guards_le L hg (hc _ rfl))
  · rename_i e rest eq
    have mem : ∀ e' ∈ e :: rest, ∃ f, e' = .unop .not (.name f) := fun e' he =>
      hg e' (List.mem_reverse.mp (eq ▸ he))
    obtain ⟨f, rfl⟩ := mem e List.mem_cons_self
    exact obs_pure (guards_le L (fun e' he => mem e' (List.mem_cons_of_mem _ (List.mem_reverse.mp he)))
      (flag_zero L f))
  · exact obs_pure (L.bool _ ▸ Nat.zero_le _)

/-- The clause `f || !f` of each flag, conjoined to a loop's invariant. -/
private theorem heads_le {spec : RawLoopSpec} (h : ∀ e ∈ spec.exprs, g e ≤ n) (heads : List String)
    (b : Bool) : ∀ e ∈ (if spec.inv.isEmpty && spec.qinv.isEmpty then spec else
      { spec with inv := spec.inv ++ heads.map fun f => .binop .or (.name f) (.unop .not (.name f)),
                  brk := spec.brk || b }).exprs, g e ≤ n := by
  split
  · exact h
  · intro e he
    simp only [RawLoopSpec.exprs, List.mem_append, List.mem_map] at he h
    rcases he with ((he | ⟨f, _, rfl⟩) | he) | he
    all_goals first
      | exact h e (by simp [he])
      | exact Nat.le_trans (L.first _ _) (flag_zero L f)

/-- The assignments that `return e;` becomes. -/
private theorem return_le (T : SplitsTuples g) {rs : List String} {e : RawExpr} {out : List RawStmt}
    (he : g e ≤ n) (h : lowerReturn rs e = .ok out) : peaks g out ≤ n := by
  have tuple : peaks g [.tupleAssign (rs.map fun x => some (.name x)) e] ≤ n := by
    refine peaks_le.mpr fun s hs => List.mem_singleton.mp hs ▸ ?_
    refine peak_le.mpr ⟨fun e' he' => ?_, by simp [RawStmt.blocks]⟩
    simp only [RawStmt.exprs, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_singleton,
      id_eq] at he'
    rcases he' with ⟨_, ⟨x, _, rfl⟩, eq⟩ | rfl
    · cases eq; exact L.name x ▸ Nat.zero_le _
    · exact he
  have one (x : String) {e : RawExpr} (he : g e ≤ n) : peak g (.assign (.name x) e) ≤ n := by
    simp only [peak, RawStmt.exprs, most, L.name]; omega
  unfold lowerReturn at h
  split at h
  all_goals try cases h
  · exact peaks_le.mpr fun s hs => List.mem_singleton.mp hs ▸ one _ he
  · split at h
    · cases h
    split at h <;> cases h
    · exact tuple
    · refine peaks_le.mpr fun s hs => ?_
      obtain ⟨⟨x, e'⟩, mem, rfl⟩ := List.mem_map.mp hs
      exact one x (Nat.le_trans (T _ _ (List.of_mem_zip mem).2) he)
  all_goals exact tuple

/-! ## The loop itself -/

set_option hygiene false in
/-- A generated statement is bounded: its expressions are flags, literals or parts of the loop. -/
local macro "fits" : tactic => `(tactic| simp only [peaks_append, peaks, peak, most, RawStmt.exprs,
  RawStmt.declBool, RawStmt.setBool, Option.toList, L.name, L.bool, Nat.max_le, Nat.zero_le, and_true, true_and, *])
set_option hygiene false in
/-- Follow a continuation to calls of the one that `h` bounds. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | (with_reducible apply $h <;> fits)
  | (with_reducible apply obs_pure; fits)
  | (with_reducible refine obs_bind (notAny_le (n := n) L _ _ (by simp [*])) fun e he => ?_)
  | (with_reducible apply obs_any; intro x)
  | split
  | extract_lets)

private abbrev Fits (g : RawExpr → Nat) (n : Nat) (x : LowerM (RawStmt × List Abrupt)) : Prop :=
  Obs x (fun r => peak g r.1 ≤ n)
/-- A continuation of `loopFinish`, given what precedes the loop, its condition and its body. -/
private abbrev Continues (g : RawExpr → Nat) (n : Nat) (j : List RawStmt → RawExpr → List String →
    List RawStmt → PUnit → LowerM (RawStmt × List Abrupt)) : Prop :=
  ∀ before cond heads iter y, peaks g before ≤ n → g cond ≤ n → peaks g iter ≤ n →
    Fits g n (j before cond heads iter y)
/-- What `loopFinish` puts around a lowered body: the flags of `break`, `continue` and `return`,
the initialisation and the update of `for`, and the first round of `do … while`. -/
private theorem finish_le [FreshNames] {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt}
    (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hs : ∀ e ∈ spec.exprs, g e ≤ n) (hc : g c ≤ n) (hi : peaks g init ≤ n) (hu : peaks g upd ≤ n)
    (hb : Obs bodyCall (fun out => peaks g out.1 ≤ n)) :
    Fits g n (LowerKernel.loopFinish spec c init upd isDo bodyCall) := by
  unfold LowerKernel.loopFinish
  with_reducible refine obs_any fun outer => obs_any fun unused => ?_
  with_reducible refine obs_bind hb fun out hbody => ?_
  split
  simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : Continues g n j2 := by
    intro before cond heads iter y hb hc hi
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, peaks g before ≤ n → g cond ≤ n → Fits g n (j3 before cond heads y) := by
      intro before cond heads y hb hc
      simp -zeta only [j3]
      with_reducible refine obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, peaks g before ≤ n → Fits g n (j5 before heads y) := by
        intro before heads y hb
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : peak g w ≤ n := by
          refine peak_le.mpr ⟨fun e he => ?_, by simpa [w, RawStmt.blocks] using hi⟩
          rcases List.mem_append.mp he with he | he
          · exact heads_le L hs heads (exits.contains .brk) e he
          · exact List.mem_singleton.mp he ▸ hc
        clear_value w
        have h7 : ∀ before y, peaks g before ≤ n → Fits g n (j7 before y) := by
          intro before y hb
          simp -zeta only [j7]
          with_reducible refine obs_any fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Fits g n (j9 y) := fun y => obs_pure (by fits)
          clear_value j9
          have h8 : ∀ y, Fits g n (j8 y) := by
            intros; simp -zeta only [j8]; follow h9
          clear_value j8
          follow h8
        clear_value j7
        have h6 : ∀ before y, peaks g before ≤ n → Fits g n (j6 before y) := by
          intros; simp -zeta only [j6]; follow h7
        clear_value j6
        follow h6
      clear_value j5
      have h4 : ∀ before heads y, peaks g before ≤ n → Fits g n (j4 before heads y) := by
        intros; simp -zeta only [j4]; follow h5
      clear_value j4
      follow h4
    clear_value j3
    follow h3
  clear_value j2
  have h1 : Continues g n j1 := by
    intro _ _ _ _ _ _ _ _; simp -zeta only [j1]; follow h2
  clear_value j1
  have h0 : Continues g n j0 := by
    intro _ _ _ _ _ _ _ _; simp -zeta only [j0]; follow h1
  clear_value j0
  have first (x) := Nat.le_trans (L.first x c) hc
  simp only [before, iter, cond]
  follow h0

/-- The condition with an increment, moved into the body as `if (!c) break;`. -/
private theorem rewrite_le {s : RawStmt} (h : LowerKernel.loopGuard s = true) (hs : peak g s ≤ n) :
    peak g (LowerKernel.loopRewrite s) ≤ n := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and,
    Bool.false_eq_true] at h
  rename_i a c b
  obtain ⟨own, body⟩ := peak_le.mp hs
  have neg : g (.unop .not c) ≤ n := Nat.le_trans (L.neg c) (own c (by simp [RawStmt.exprs]))
  have body : peaks g b ≤ n := body b (by simp [RawStmt.blocks])
  refine peak_le.mpr ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact own e (List.mem_append_left _ he)
    · exact List.mem_singleton.mp he ▸ L.bool true ▸ Nat.zero_le _
  · simp [LowerKernel.loopRewrite, RawStmt.blocks, LowerKernel.loopParts, peaks, peak, most,
      RawStmt.exprs, Nat.max_le, neg, body]

/-- The induction over the lowering kernel, with one bound throughout: lists, statements, loops. -/
private theorem kernel_le [FreshNames] (rs : Option (List String))
    (T : rs ≠ none → SplitsTuples g) (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → peaks g ss ≤ n →
      Obs (lowerList rs ss) (fun out => peaks g out.1 ≤ n)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → peak g s ≤ n →
      Obs (lowerStmt rs s) (fun out => peak g out.1 ≤ n)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → peak g s ≤ n →
      Obs (lowerLoop rs s) (fun out => peak g out.1 ≤ n)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ss hm hn
      subst m
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact obs_pure (Nat.zero_le _)
      | cons s ss =>
        obtain ⟨h₁, h₂⟩ := Nat.max_le.mp hn
        have hs := (ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl h₁
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl h₂
        simp only [LowerKernel.listStep]
        refine obs_bind hs fun out h => ?_
        repeat' first
          | (with_reducible apply obs_pure; fits)
          | (with_reducible refine obs_bind ht fun out' h' => ?_)
          | (with_reducible refine obs_bind (notAny_le (n := n) L _ _ (by simp)) fun e he => ?_)
          | split
    · intro s hm hn
      subst m
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s)
          (hb : peaks g b ≤ n) : Obs (lowerList rs b) (fun out => peaks g out.1 ≤ n) :=
        (ih _ h).1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        have whole := hn
        simp only [peak, most, Nat.max_le] at hn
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
        | (refine obs_bind (obs_lift fun out run => return_le L (T (by simp))
             (by simpa [peak, most, RawStmt.exprs] using whole) run) fun out h => ?_)
        | with_reducible apply obs_outside
        | (with_reducible apply obs_any; intro x)
        | split
    · intro s hm hn
      subst m
      rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_le L hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        have parts : (∀ e ∈ (LowerKernel.loopParts s).1.exprs, g e ≤ n) ∧
            g (LowerKernel.loopParts s).2.1 ≤ n ∧ peaks g (LowerKernel.loopParts s).2.2.1 ≤ n ∧
            peaks g (LowerKernel.loopParts s).2.2.2.1 ≤ n ∧ peaks g (LowerKernel.loopBody s) ≤ n := by
          obtain ⟨own, blocks⟩ := peak_le.mp hn
          have empty : ({} : RawLoopSpec).exprs = [] := rfl
          have := L.bool true
          cases s
          case forLoop c _ _ => cases c <;> simp_all [LowerKernel.loopParts, LowerKernel.loopBody,
            RawStmt.exprs, RawStmt.blocks]
          all_goals simp_all [LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.exprs,
            RawStmt.blocks, peaks]
        obtain ⟨hs, hc, hi, hu, hb⟩ := parts
        exact finish_le L _ hs hc hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)

/-- **Loop lowering never raises the maximum**, whatever return variables the body has. A
`return` of several values is split into assignments, which needs `SplitsTuples`. -/
theorem lowerLoops_peak [FreshNames] (rs : Option (List String)) (T : rs ≠ none → SplitsTuples g)
    (ss : List RawStmt) (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : List RawStmt)
    (h : lowerLoops rs ss sc st m = .ok ((out, st'), m')) : peaks g out ≤ peaks g ss := by
  unfold lowerLoops at h
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, h, eq⟩ := StmtDecreases.bind_ok h
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := StmtDecreases.bind_ok h
  cases eq'; cases eq
  exact (kernel_le L rs T _).1 ss rfl (Nat.le_refl _) _ _ _ _ _ run

/-- **The loop step**: no statement that a loop is lowered to has a larger maximum than the
loop. It holds for any statement `s`, source loops included. -/
theorem lowers_peak [FreshNames] {sc : ElabScope} {s : RawStmt} {ss : List RawStmt}
    (h : Lowers sc s ss) : ∀ t ∈ ss, peak g t ≤ peak g s := by
  obtain ⟨st, m, st', m', run⟩ := h
  have := lowerLoops_peak L none (absurd rfl) [s] sc st st' m m' ss run
  exact peaks_le.mp (by simpa [peaks] using this)

end Lowering

/-! ## Counts of calls -/

mutual
/-- The calls in `e` of a name that `p` selects, over all subexpressions. -/
def calls (p : String → Bool) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => calls p a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => calls p a + calls p b
  | .ternary a b c | .modular _ a b c => calls p a + calls p b + calls p c
  | .call f as | .named f _ as => (if p f then 1 else 0) + callsList p as
  | .tuple as => callsList p as
termination_by structural e => e
/-- The calls in a list. -/
def callsList (p : String → Bool) : List RawExpr → Nat
  | [] => 0
  | a :: as => calls p a + callsList p as
termination_by structural as => as
end

/-- **A count of calls meets the conditions**, whichever names it counts. -/
theorem calls_terms (p : String → Bool) : LoweringTerms (calls p) := by
  constructor <;> intros <;> simp only [calls, Nat.zero_add, Nat.le_refl]

/-- A count of calls also splits over tuples. -/
theorem calls_tuples (p : String → Bool) : SplitsTuples (calls p) := by
  intro es e he
  simp only [calls]
  induction es <;> grind [callsList, List.not_mem_nil]

/-- **The landed maximum meets the conditions** at weights that charge nothing for atoms, unary
operators, `&&` and `||`. -/
theorem exprPotential_terms {w : ElabV3.ExprWeights} (atom : w.atom = 0) (unary : w.unary = 0)
    (and : w.binary .and = 0) (or : w.binary .or = 0) : LoweringTerms (ElabV3.exprPotential w) := by
  constructor <;> intros <;>
    simp only [ElabV3.exprPotential, atom, unary, and, or, Nat.zero_add, Nat.zero_max, Nat.le_refl]

/-! ## The lexicographic step -/

section Step
variable [FreshNames]

/-- The passes before lowering do not raise the maximum at the loop `s`. This is assumed here,
not proved: `et3r-rank-closed-stmt` discharges it at the final potential. -/
def PassesKeep (C : Contract) (g : RawExpr → Nat) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  ∀ s', LoopPrepared C sc Γ s s' → peak g s' ≤ peak g s

/-- **The loop step of the lexicographic pair**: every statement that a prepared source loop is
lowered to is below the loop, by its maximum or, at an equal one, by `loopWeight`. The passes
that prepare the loop are not covered: `keep` is their hypothesis, which `et3r-rank-closed-stmt`
discharges at the final potential. -/
theorem loop_step {C : Contract} (L : LoweringTerms g) {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    {ss : List RawStmt} (source : sourceLoop s = true) (keep : PassesKeep C g sc Γ s)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, Prod.Lex (· < ·) (· < ·) (peak g t, loopWeight t) (peak g s, loopWeight s) := by
  intro t ht
  have high := Nat.le_trans (lowers_peak L low t ht) (keep s' prep)
  obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
  obtain ⟨_, _, _, _, run⟩ := low
  have control : s'.control = s.control :=
    (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
  have loop : sourceLoop s' = true := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  have light := Nat.lt_of_le_of_lt (loopWeight_mem ht) (lowerLoops_lighter s' loop _ _ _ _ _ ss run)
  rw [loopWeight_control control] at light
  rcases Nat.lt_or_eq_of_le high with less | same
  · exact .left _ _ less
  · exact same ▸ .right _ light

end Step

/-- `for (; f(); f(f())) { do { if (f()) continue; if (f(f())) break; return f(); } while (f());
while (x++) {} }`. -/
private def sample : RawStmt :=
  let f (as : List RawExpr) : RawExpr := .call "f" as
  .forLoop {} [] (some (f [])) [.eval [f [f []]]]
    [.doWhile {} [.ite (f []) [.cont] [], .ite (f [f []]) [.brk] [], .ret (some (f []))] (f []),
     .whileLoop {} (.incDec .postInc (.name "x")) []]

-- `sample` is lowered in a body with one return variable, and its maximum is kept.
#guard match lowerLoops (some ["r"]) [sample] {funs := []} ([], 0) {} with
  | .ok ((out, _), _) => peaks (calls (· == "f")) out == 2 && peak (calls (· == "f")) sample == 2
  | .error _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopCodings.lowerLoops_peak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerLoops_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopCodings.lowers_peak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowers_peak
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopCodings.calls_terms' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms calls_terms
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopCodings.loop_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_step

end Solidity.ElabKnotLaws.RankClosed.LoopCodings
