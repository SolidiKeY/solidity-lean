import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-!
# The loop fields of `StmtBounds` at the concrete potential

For every contract `C`, at `potential C`:

* `body` holds in full (`potential_body`).
* `clause` fails (`clause_fails`): on a `bytes32` named `x`, the passes turn the condition
  `x[y] == b` into one whose hoist requests `uint8(#bytesIndex(x, y, 32))`, which costs more
  than the loop (`clause_obstruction`).
* `loop` fails (`loop_fails`): `while (y) {}` is lowered to a loop of the same cost
  (`loopPays_empty`), and a statement after an `if (y) continue;` moves under an `if (!cnt)`, so
  a lowered loop can cost more than its source by any given number (`loop_obstruction`).

What suffices instead is stated for `surcharged C x`, which adds `x sc s` to the cost of each
statement and leaves the other calls as they are; `x = 0` is `potential C` (`surcharged_zero`).
`ClausePays` and `LoopPays` are the inequalities of `clause` and `loop` at one loop. Each is
equivalent to its field there (`clause_iff`, `loop_iff`), and `loopBounds_iff` puts the three
fields together, so among the potentials `surcharged C x` nothing weaker suffices. `LoopPays` at
every source loop forces an unbounded `x` (`loop_surcharge_unbounded`): no constant surcharge is
enough. No `x` that pays at every loop is given here.

For the Stmt arm it is enough to have the inequalities at the loop entered:
`loweredLoop_decreases`, whose prepared expressions must be `quiet`, and `sourceLoop_decreases`,
both at `surcharged C x`. `clausePays_of_kept` gives `ClausePays` where the passes raise no cost.

Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.Loops
open Semantics ElabV2 ElabAgree StmtDecreases RankPotential

variable {C : Contract} {sc : ElabScope}

/-- The fields of `StmtBounds` at loops. -/
structure LoopBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop where
  body : ∀ a c ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.loop a c ss)) sc
  clause : ∀ a a' c c' ss Γ sc, Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      p (.hoist r) sc < p (.stmt (.loop a c ss)) sc
  loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, p (.stmt t) sc < p (.stmt s) sc

/-- `potential` with a surcharge `x` on statements; the other calls cost what they did. -/
def surcharged (C : Contract) (x : ElabScope → RawStmt → Nat) : Call → ElabScope → Nat
  | .stmt s, sc => stmtCost C sc s + x sc s
  | .hoist e, _ => hoistCost C e
  | .callRet f args .., sc => callCost C sc f args

/-- Without a surcharge it is `potential`. -/
theorem surcharged_zero (C : Contract) : surcharged C (fun _ _ => 0) = potential C := by
  funext c sc; cases c <;> rfl

/-- **The field `body` at `potential`**, in full. -/
theorem potential_body (C : Contract) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt)
    (sc : ElabScope) (t : RawStmt) (ht : t ∈ ss) :
    potential C (.stmt t) {sc with top := false} < potential C (.stmt (.loop a c ss)) sc :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq (stmtCost_scope sc {sc with top := false} rfl t))
    (stmtCost_child (s := .loop a c ss) List.mem_cons_self ht)

section Clause
variable [FreshNames]

/-- **The inequality `clause` needs at one lowered loop**: a call requested by the hoist of a
prepared `quiet` clause costs no more than the loop's written expressions and body, up to
the surcharge. -/
def ClausePays (C : Contract) (x : ElabScope → RawStmt → Nat) (Γ : ECtx) (sc : ElabScope)
    (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) : Prop :=
  ∀ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      hoistCost C r ≤ max (charges C sc false (a.exprs ++ [c])) (nestedList C sc ss) +
        x sc (.loop a c ss)

/-- `ClausePays` is the field `clause` at that loop, so nothing weaker suffices. -/
theorem clause_iff {x : ElabScope → RawStmt → Nat} {Γ : ECtx} {a : RawLoopSpec} {c : RawExpr}
    {ss : List RawStmt} :
    ClausePays C x Γ sc a c ss ↔
      ∀ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
        ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
          surcharged C x (.hoist r) sc < surcharged C x (.stmt (.loop a c ss)) sc := by
  have cost : stmtCost C sc (.loop a c ss) =
    1 + max (charges C sc false (a.exprs ++ [c])) (nestedList C sc ss) := rfl
  simp only [ClausePays, surcharged, cost]
  constructor <;> intro h a' c' prep e he hq r hr <;> have := h a' c' prep e he hq r hr <;> omega

omit [FreshNames] in
private theorem andAll_requests (es : List RawExpr) (last : RawExpr) :
    ∀ r ∈ requests C (RawExpr.andAll es last), ∃ e ∈ es ++ [last], r ∈ requests C e := by
  induction es with
  | nil => intro r hr; exact ⟨last, by simp, hr⟩
  | cons e es ih =>
    intro r hr
    change r ∈ requests C e ++ requests C (RawExpr.andAll es last) at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨e, by simp, hr⟩
    · obtain ⟨e', he, hr⟩ := ih r hr
      exact ⟨e', List.mem_cons_of_mem _ he, hr⟩

omit [FreshNames] in
/-- What a lowered loop's hoists request costs no more than one of the loop's own expressions:
conjoining invariants and splitting a variant's tuple raise nothing. -/
theorem clause_requests {a : RawLoopSpec} {c e r : RawExpr} (he : e ∈ loopHoists a c)
    (hr : r ∈ requests C e) : ∃ e₀ ∈ a.exprs ++ [c], hoistCost C r ≤ hoistCost C e₀ := by
  have at_part {e₀} (h : e₀ ∈ a.exprs ++ [c]) (hr : r ∈ requests C e₀) :
      ∃ e₀ ∈ a.exprs ++ [c], hoistCost C r ≤ hoistCost C e₀ := ⟨e₀, h, requests_cost hr⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact at_part (by simp) hr
  have dec : (loopNormal a).dec = a.dec := by unfold loopNormal; split <;> rfl
  have qinv : (loopNormal a).qinv = a.qinv := by unfold loopNormal; split <;> rfl
  simp only [clauseHoists, dec, qinv, List.mem_append] at he
  rcases he with he | he | he
  · have inv : (loopNormal a).inv = a.inv ∨ (loopNormal a).inv = [.bool true] := by
      unfold loopNormal; split <;> simp
    rcases inv with inv | inv
    · rw [inv] at he
      cases h : a.inv with
      | nil => rw [h] at he; cases he
      | cons i is =>
        rw [h] at he
        cases List.mem_singleton.mp he
        obtain ⟨e₀, h₀, hr⟩ := andAll_requests _ _ r hr
        refine at_part ?_ hr
        have last : ((i :: is).getLast?.getD i) = (i :: is).getLast (by simp) := by
          rw [List.getLast?_eq_getLast (by simp)]; rfl
        rw [last, List.dropLast_concat_getLast] at h₀
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (h ▸ h₀)))
    · rw [inv] at he
      cases List.mem_singleton.mp he
      cases hr
  · cases h : a.dec with
    | none => rw [h] at he; cases he
    | some d =>
      rw [h] at he
      have hd : d ∈ a.exprs ++ [c] := by simp [RawLoopSpec.exprs, h]
      by_cases tuple : ∃ ds, d = .tuple ds
      · obtain ⟨ds, rfl⟩ := tuple
        refine ⟨_, hd, Nat.le_trans (requests_cost hr) (Nat.le_trans (hoistCost_le e) ?_)⟩
        have := weight_le_weights (C := C) (args := ds) he
        show _ ≤ weight C (.tuple ds)
        simp only [weight]; omega
      · have : e = d := by
          cases d <;> first | exact absurd ⟨_, rfl⟩ tuple | simpa using he
        subst this
        exact at_part hd hr
  · exact at_part (by simp [RawLoopSpec.exprs, List.mem_flatMap.mp he]) hr

/-- `ClausePays` holds, at any surcharge, where the passes leave no expression of the loop
costlier than one it was written with. -/
theorem clausePays_of_kept {x : ElabScope → RawStmt → Nat} {Γ : ECtx} {a : RawLoopSpec}
    {c : RawExpr} {ss : List RawStmt}
    (kept : ∀ a' c', Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ a'.exprs ++ [c'], ∃ e₀ ∈ a.exprs ++ [c], hoistCost C e ≤ hoistCost C e₀) :
    ClausePays C x Γ sc a c ss := by
  intro a' c' prep e he _ r hr
  obtain ⟨e₁, h₁, low⟩ := clause_requests he hr
  obtain ⟨e₀, h₀, low'⟩ := kept a' c' prep e₁ h₁
  have : charge C sc false e₀ ≤ _ := charge_le_charges h₀
  have : charge C sc false e₀ = hoistCost C e₀ := rfl
  omega

/-- The passes read a lowered loop's condition as they read a conditional's. -/
private theorem prepared_loop {Γ : ECtx} {c c' : RawExpr} {t e : List RawStmt} (ss : List RawStmt)
    (h : Prepared C sc Γ (.ite c t e) (.ite c' t e)) :
    Prepared C sc Γ (.loop {} c ss) (.loop {} c' ss) := by
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨c₁, e₁, h₁⟩ := StmtDecreases.bind_ok h₁; cases h₁
  obtain ⟨c₂, e₂, h₂⟩ := StmtDecreases.bind_ok h₂; cases h₂
  obtain ⟨_, h₃, out⟩ := StmtDecreases.bind_ok h₃
  obtain ⟨c₃, e₃, h₃⟩ := StmtDecreases.bind_ok h₃; cases h₃; cases out
  obtain ⟨c₄, e₄, h₄⟩ := StmtDecreases.bind_ok h₄; cases h₄
  refine ⟨.loop {} c₁ ss, .loop {} c₂ ss, .loop {} c₃ ss, ?_, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, e₁]; rfl
  · simp only [RawStmt.mapExprsM, e₂]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, e₃]; rfl
  · simp only [RawStmt.mapExprsM, e₄]; rfl

/-- **The obstruction to `clause`**, in every scope: for `while (x[y] == b) {}` as a lowered loop,
with `x` a `bytes32`, the prepared condition is `quiet` and requests a hoist above the loop. -/
theorem clause_obstruction (C : Contract) (sc : ElabScope) :
    ∃ a' c', Prepared C sc byteCtx (.loop {} (byteTest (.name "y")) []) (.loop a' c' []) ∧
      ∃ e ∈ loopHoists a' c', quiet e = true ∧ ∃ r ∈ requests C e,
        potential C (.stmt (.loop {} (byteTest (.name "y")) [])) sc < potential C (.hoist r) sc := by
  refine ⟨{}, _, prepared_loop [] (byteTest_prepared (j := .name "y") (k := .name "y") [] [] ?_ ?_ ?_ ?_ ?_ ?_),
    _, List.mem_cons_self, ?_, byteAt (.name "y"), List.mem_cons_self, ?_⟩
  · rfl
  · exact (fnPure_other C byteCtx).2.1 "y"
  · exact (bytesPure_other C byteCtx).2.1 "y"
  · simp only [RawExpr.hasIncDec, RawExpr.any]; rfl
  · rfl
  · exact (narrowPure_other C sc.unchecked byteCtx).2.1 "y"
  · rfl
  · have := sixteen_le_unit (C := C)
    have h : weight C (byteAt (.name "y")) = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
    have h' : hoistCost C (byteAt (.name "y")) = weight C (byteAt (.name "y")) := rfl
    have low : potential C (.stmt (.loop {} (byteTest (.name "y")) [])) sc = 7 := rfl
    rw [low]
    show 7 < hoistCost C (byteAt (.name "y"))
    omega

end Clause

section Loop
variable [FreshNames]

/-- **The inequality `loop` needs at one source loop**: the one statement that the prepared
loop is lowered to costs less than the loop, surcharges included. -/
def LoopPays (C : Contract) (x : ElabScope → RawStmt → Nat) (Γ : ECtx) (sc : ElabScope)
    (s : RawStmt) : Prop :=
  ∀ s' t, LoopPrepared C sc Γ s s' → Lowers sc s' [t] →
    stmtCost C sc t + x sc t < stmtCost C sc s + x sc s

/-- One statement is lowered to one statement. -/
theorem lowers_single {s : RawStmt} {ss : List RawStmt} (h : Lowers sc s ss) : ∃ t, ss = [t] := by
  obtain ⟨st, memo, st', memo', run⟩ := h
  obtain ⟨⟨⟨⟨⟨out, ab⟩, fl⟩, st₁⟩, m₁⟩, list, eq⟩ : ∃ r, lowerList none [s] {} sc st memo = .ok r ∧
      r.1.1.1.1 = ss := by
    unfold lowerLoops at run
    cases he : lowerList none [s] {} sc st memo with
    | error err =>
      simp only [StateT.run', Functor.map, StateT.map, bind, ReaderT.bind, StateT.bind, he,
        Except.bind] at run
      cases run
    | ok r =>
      simp only [StateT.run', Functor.map, StateT.map, bind, ReaderT.bind, StateT.bind, pure,
        ReaderT.pure, StateT.pure, he, Except.bind] at run
      cases run
      exact ⟨r, rfl, rfl⟩
  cases eq
  rw [LowerKernel.fixed.1] at list
  simp only [LowerKernel.listStep, lowerList.eq_def none [], pure_bind] at list
  obtain ⟨⟨⟨⟨⟨s', ab'⟩, fl'⟩, st₂⟩, m₂⟩, _, list⟩ := StmtDecreases.bind_ok list
  dsimp only at list
  repeat' split at list
  all_goals first | (cases list; exact ⟨_, rfl⟩) | (rename_i h; exact absurd rfl h)

/-- `LoopPays` is the field `loop` at that loop, so nothing weaker suffices. -/
theorem loop_iff {x : ElabScope → RawStmt → Nat} {Γ : ECtx} {s : RawStmt} :
    LoopPays C x Γ sc s ↔ ∀ s' ss, LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, surcharged C x (.stmt t) sc < surcharged C x (.stmt s) sc := by
  constructor
  · intro h s' ss prep low t ht
    obtain ⟨t', rfl⟩ := lowers_single low
    cases List.mem_singleton.mp ht
    exact h s' t prep low
  · exact fun h s' t prep low => h s' [t] prep low t List.mem_cons_self

/-- `if (y) continue;` -/
private def skip : RawStmt := .ite (.name "y") [.cont] []

/-- Inside a loop it is lowered to `if (y) f = true;`, with `f` the loop's `continue` flag. -/
private theorem skip_run (fl : LoopFlags) (inside : fl.inLoop = true) (st : ECtx × Nat) (m : CallMemo) :
    ∃ f st', lowerStmt none skip fl sc st m =
      .ok ((((.ite (.name "y") [.setBool f true] [], [.cnt]), {fl with cnt := some f}), st'), m) := by
  obtain ⟨brk, cnt, ret, inLoop⟩ := fl
  cases inside
  rw [LowerKernel.fixed.2.1]
  simp only [skip, LowerKernel.stmtStep, LowerKernel.stmtInside]
  rw [LowerKernel.fixed.1, LowerKernel.fixed.1]
  simp only [LowerKernel.listStep, LowerKernel.fixed.2.1 none .cont, LowerKernel.stmtStep,
    LowerKernel.stmtInside]
  cases cnt <;> exact ⟨_, _, rfl⟩

/-- `n + 1` of them are lowered to statements that cost at least `n + 1`. -/
private theorem skips_run (n : Nat) (fl : LoopFlags) (inside : fl.inLoop = true) (st : ECtx × Nat)
    (m : CallMemo) : ∃ out f st', lowerList none (List.replicate (n + 1) skip) fl sc st m =
      .ok ((((out, [.cnt]), {fl with cnt := some f}), st'), m) ∧ out.isEmpty = false ∧
        n + 1 ≤ nestedList C sc out := by
  induction n generalizing fl st with
  | zero =>
    obtain ⟨f, st', run⟩ := skip_run (sc := sc) fl inside st m
    refine ⟨[.ite (.name "y") [.setBool f true] []], f, st', ?_, rfl, ?_⟩
    · rw [List.replicate_succ, List.replicate_zero, LowerKernel.fixed.1]
      simp only [LowerKernel.listStep, lowerList.eq_def none []]
      simp only [bind, StateT.bind, ReaderT.bind, run]
      rfl
    · simp only [nestedList]; omega
  | succ n ih =>
    obtain ⟨f, st₁, one⟩ := skip_run (sc := sc) fl inside st m
    obtain ⟨out, f', st₂, rest, some, deep⟩ := ih {fl with cnt := some f} inside st₁
    refine ⟨[.ite (.name "y") [.setBool f true] [], .ite (.unop .not (.name f')) out []], f', st₂,
      ?_, rfl, ?_⟩
    · rw [List.replicate_succ, LowerKernel.fixed.1]
      simp only [LowerKernel.listStep]
      simp only [bind, StateT.bind, ReaderT.bind, one, Except.bind, List.isEmpty_cons,
        show skip.isJump = false from rfl, Bool.false_eq_true, if_false, rest, some]
      rfl
    · simp only [nestedList, nested]; omega

/-- What lowering makes of a `while` whose body may end by `continue` only. -/
private theorem finish_run (c : RawExpr) (call : LowerM (List RawStmt × List Abrupt))
    {st st' : ECtx × Nat} {m : CallMemo} {out : List RawStmt} {f : String}
    (run : call {inLoop := true} sc st m =
      .ok ((((out, [.cnt]), {cnt := some f, inLoop := true}), st'), m)) :
    LowerKernel.loopFinish {} c [] [] false call {} sc st m =
      .ok ((((.loop {} c (.declBool f false :: out), []), {}), st'), m) := by
  refine (show _ = Except.bind (call {inLoop := true} sc st m) _ from rfl).trans ?_
  rw [run]
  rfl

/-- The lowering of `while (y) b`, from what `loopFinish` makes of it. -/
private theorem while_run {b : List RawStmt} {st st' : ECtx × Nat} {m : CallMemo} {t : RawStmt}
    (run : LowerKernel.loopFinish {} (.name "y") [] [] false (lowerList none b) {} sc st m =
      .ok ((((t, []), {}), st'), m)) :
    lowerLoops none [.whileLoop {} (.name "y") b] sc st m = .ok (([t], st'), m) := by
  unfold lowerLoops
  rw [LowerKernel.fixed.1]
  simp only [LowerKernel.listStep, lowerList.eq_def none []]
  rw [LowerKernel.fixed.2.1]
  simp only [LowerKernel.stmtStep, ↓reduceIte]
  rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
  have plain : (RawExpr.name "y").hasIncDec = false := by simp [RawExpr.hasIncDec, RawExpr.any]
  simp only [LowerKernel.factoredStep, LowerKernel.loopGuard, LowerKernel.loopParts, plain,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
  simp only [pure_bind, bind_pure]
  simp only [StateT.run', Functor.map, StateT.map, bind, StateT.bind, ReaderT.bind, run]
  rfl

private theorem skips_lower (n : Nat) : ∃ t,
    Lowers sc (.whileLoop {} (.name "y") (List.replicate (n + 1) skip)) [t] ∧
      n + 2 ≤ stmtCost C sc t := by
  obtain ⟨out, f, st', run, _, deep⟩ :=
    skips_run (C := C) (sc := sc) n {inLoop := true} rfl ([], 0) {}
  refine ⟨.loop {} (.name "y") (.declBool f false :: out),
    ⟨([], 0), {}, st', {}, while_run (finish_run _ _ run)⟩, ?_⟩
  have : nested C sc (.loop {} (.name "y") (.declBool f false :: out)) =
    nestedList C sc (.declBool f false :: out) := rfl
  have : nestedList C sc out ≤ nestedList C sc (.declBool f false :: out) := by
    rw [nestedList]; omega
  unfold stmtCost
  omega

private theorem skips_prepared (Γ : ECtx) (ss : List RawStmt) :
    LoopPrepared C sc Γ (.whileLoop {} (.name "y") ss) (.whileLoop {} (.name "y") ss) := by
  refine ⟨.whileLoop {} (.name "y") ss, .whileLoop {} (.name "y") ss, rfl, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, (fnPure_other C Γ).2.1]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C Γ).2.1]; rfl

omit [FreshNames] in
private theorem skips_cost (n : Nat) :
    stmtCost C sc (.whileLoop {} (.name "y") (List.replicate (n + 1) skip)) = 3 := by
  have low : nestedList C sc (List.replicate (n + 1) skip) = 2 := by
    refine Nat.le_antisymm (nestedList_le.mpr fun s hs => ?_) ?_
    · rw [List.eq_of_mem_replicate hs]; exact Nat.le_refl 2
    · exact nestedList_le.mp (Nat.le_refl _) skip (by simp [List.replicate_succ])
  show 1 + max 1 (nestedList C sc _) = 3
  rw [low]; rfl

/-- `while (y) {}` costs what its lowered loop costs, so `loop` holds there exactly where the
surcharge decreases. -/
theorem loopPays_empty {x : ElabScope → RawStmt → Nat} {Γ : ECtx} :
    LoopPays C x Γ sc (.whileLoop {} (.name "y") []) ↔
      x sc (.loop {} (.name "y") []) < x sc (.whileLoop {} (.name "y") []) := by
  have run (st m) : lowerLoops none [.whileLoop {} (.name "y") []] sc st m =
      .ok (([.loop {} (.name "y") []], st), m) := while_run (by
    rw [LowerKernel.fixed.1]; rfl)
  have same : stmtCost C sc (.loop {} (.name "y") []) =
    stmtCost C sc (.whileLoop {} (.name "y") []) := rfl
  constructor
  · intro h
    have := h _ _ (skips_prepared Γ []) ⟨([], 0), {}, _, _, run _ _⟩
    omega
  · rintro less s' t ⟨s₁, s₂, h₁, h₂, h₃⟩ ⟨st, m, st', m', low⟩
    cases h₁
    simp only [RawStmt.mapExprsM, (fnPure_other C Γ).2.1] at h₂
    cases h₂
    simp only [bytesStmt, RawStmt.mapExprsM, (bytesPure_other C Γ).2.1] at h₃
    cases h₃
    cases (run st m).symm.trans low
    omega

/-- **The obstruction to `loop`**, in every scope and typing context: for every `n` there is a
source loop, unchanged by the passes, that is lowered to a statement costing at least `n` more. The
loop is `while (y) { if (y) continue; … }` with `n + 2` equal statements. -/
theorem loop_obstruction (C : Contract) (sc : ElabScope) (Γ : ECtx) (n : Nat) :
    ∃ s t, sourceLoop s = true ∧ LoopPrepared C sc Γ s s ∧ Lowers sc s [t] ∧
      potential C (.stmt s) sc + n ≤ potential C (.stmt t) sc := by
  obtain ⟨t, low, high⟩ := skips_lower (C := C) (sc := sc) (n + 1)
  refine ⟨_, t, rfl, skips_prepared Γ _, low, ?_⟩
  show stmtCost C sc _ + n ≤ stmtCost C sc t
  rw [skips_cost]; omega

/-- A surcharge that pays for `loop` at every source loop is unbounded, in any one scope. -/
theorem loop_surcharge_unbounded {x : ElabScope → RawStmt → Nat} {Γ : ECtx}
    (h : ∀ s, sourceLoop s = true → LoopPays C x Γ sc s) (n : Nat) :
    ∃ s, sourceLoop s = true ∧ n < x sc s := by
  obtain ⟨s, t, source, prep, low, high⟩ := loop_obstruction C sc Γ n
  have := h s source s t prep low
  change stmtCost C sc s + n ≤ stmtCost C sc t at high
  exact ⟨s, source, by omega⟩

end Loop

section Fields
variable [FreshNames]

/-- The field `clause` of `StmtBounds` is false at `potential`. -/
theorem clause_fails (C : Contract) : ¬ ∀ a a' c c' ss Γ sc,
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c', quiet e = true →
      ∀ r ∈ requests C e, potential C (.hoist r) sc < potential C (.stmt (.loop a c ss)) sc := by
  intro h
  obtain ⟨a', c', prep, e, he, hq, r, hr, high⟩ := clause_obstruction C {funs := []}
  exact Nat.lt_asymm high (h _ _ _ _ _ _ _ prep e he hq r hr)

/-- The field `loop` of `StmtBounds` is false at `potential`. -/
theorem loop_fails (C : Contract) : ¬ ∀ s s' Γ sc ss, sourceLoop s = true →
    LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, potential C (.stmt t) sc < potential C (.stmt s) sc := by
  intro h
  obtain ⟨s, t, source, prep, low, high⟩ := loop_obstruction C {funs := []} [] 0
  have := h _ _ _ _ _ source prep low t List.mem_cons_self
  omega

/-- **The three fields from the inequalities on the surcharge**, and conversely. -/
theorem loopBounds_iff {x : ElabScope → RawStmt → Nat} :
    LoopBounds C (surcharged C x) ↔
      (∀ a c ss sc, ∀ t ∈ ss, stmtCost C sc t + x {sc with top := false} t <
        stmtCost C sc (.loop a c ss) + x sc (.loop a c ss)) ∧
      (∀ Γ sc a c ss, ClausePays C x Γ sc a c ss) ∧
      ∀ Γ sc s, sourceLoop s = true → LoopPays C x Γ sc s := by
  have scope (sc : ElabScope) (t : RawStmt) : surcharged C x (.stmt t) {sc with top := false} =
      stmtCost C sc t + x {sc with top := false} t :=
    congrArg (· + _) (stmtCost_scope sc {sc with top := false} rfl t)
  constructor
  · intro b
    refine ⟨fun a c ss sc t ht => ?_, fun Γ sc a c ss => clause_iff.mpr fun a' c' =>
      b.clause a a' c c' ss Γ sc, fun Γ sc s source => loop_iff.mpr fun s' ss =>
        b.loop s s' Γ sc ss source⟩
    have := b.body a c ss sc t ht
    rwa [scope] at this
  · rintro ⟨body, clause, loop⟩
    refine ⟨fun a c ss sc t ht => ?_, fun a a' c c' ss Γ sc => clause_iff.mp (clause Γ sc a c ss) a' c',
      fun s s' Γ sc ss source => loop_iff.mp (loop Γ sc s source) s' ss⟩
    rw [scope]
    exact body a c ss sc t ht

/-- **The Stmt arm at a lowered loop**, where the surcharge pays for the loop's clauses and its
body and the prepared expressions are `quiet`. At `x = 0`, `body` holds by reflexivity. -/
theorem loweredLoop_decreases {x : ElabScope → RawStmt → Nat} (a : RawLoopSpec) (c : RawExpr)
    (ss : List RawStmt) (sc : ElabScope) (st memo)
    (body : ∀ t ∈ ss, x {sc with top := false} t ≤ x sc (.loop a c ss))
    (pays : ClausePays C x st.1 sc a c ss)
    (calm : ∀ a' c', Prepared C sc st.1 (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true) :
    StmtArmConditional.StmtSelectedDecreasesAt C (surcharged C x) (.loop a c ss) sc st memo :=
  loweredLoop_below a c ss sc st memo
    (fun a' c' prep e he => ⟨calm a' c' prep e he, fun r hr _ _ =>
      Prod.Lex.right _ (clause_iff.mp pays a' c' prep e he (calm a' c' prep e he) r hr)⟩)
    fun t ht _ _ => under_branch rfl rfl rfl
      (Nat.add_lt_add_of_lt_of_le (potential_body C a c ss sc t ht) (body t ht))

/-- **The Stmt arm at `while`, `do … while` and `for`**, at a surcharge that pays there. -/
theorem sourceLoop_decreases {x : ElabScope → RawStmt → Nat} (s : RawStmt) (sc : ElabScope) (st memo)
    (source : sourceLoop s = true) (pays : LoopPays C x st.1 sc s) :
    StmtArmConditional.StmtSelectedDecreasesAt C (surcharged C x) s sc st memo :=
  sourceLoop_below s source sc st memo fun s' ss prep low t ht _ _ =>
    Prod.Lex.right _ (loop_iff.mp pays s' ss prep low t ht)

end Fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loopBounds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loopBounds_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.clausePays_of_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clausePays_of_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.clause_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loop_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loop_surcharge_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_surcharge_unbounded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loweredLoop_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweredLoop_decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.sourceLoop_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sourceLoop_decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.potential_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms potential_body
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.clause_obstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms clause_obstruction
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loop_obstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_obstruction
/-- info: 'Solidity.ElabKnotLaws.RankClosed.Loops.loopPays_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loopPays_empty

end Solidity.ElabKnotLaws.RankClosed.Loops
