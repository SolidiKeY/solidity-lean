import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve

/-!
# The structural children of a statement at the raised rank

`StatementStructuralReserve.raised_reserved` bounds the two raised components of
`DispatchReserve.value` at the children of the fields `block`, `branch`, `body`, `checked` and
`unchecked` of `StmtBoundsV2`. This file adds two things.

* **The strict fields.** `raised_decreases` is `StatementStructuralCharges.Decreases` with the
  leading count at reserve 1, the payment at reserve 3 and `potential C` last, for every `K`. An
  example has `K := Callable`. Neither `#callValue` in `K` nor `UncheckedStays` is a premise.
* **More roots.** `Adds q S x` says that `q` is `value S` with a list `x` of the calls that a
  statement makes added to `DispatchReserve.roots`; the list does not read the scope.
  `adds_structural` is `Structural` for such a `q`, where the rewrite of one statement does not
  raise the charge of its own list (`Keeps`). `keeps_self` is `Keeps` for the list with the call of
  a `tryCall` and the `receive` call of a send of all the gas. No component with that list is
  defined here.

Loops as sources, the requests of own expressions and the arms of `try` are not treated, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore
open Semantics ElabV2 ElabV3 ElabAgree
open RankPotential (bind_ok)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most most_le)
open LoopPayment (hoistWeights)
open SlicePayment (sliced)
open StatementStructuralCharges (Decreases)
open StatementStructuralReserve (Kept Structural structural raised_reserved)
open DispatchReserve

variable {R : Scheme} {S : ElabScope → Scheme} {q : Call → ElabScope → Nat}
  {x : RawStmt → List RawExpr} {g : RawExpr → Nat} {n : Nat} {p : Part}
  {c k : ElabScope → String → Nat}

/-! ## The strict fields -/

/-- **Two components that do not rise make the five strict fields** before `potential C`. -/
theorem structural_decreases {leading payment : Call → ElabScope → Nat}
    (first : Structural leading) (second : Structural payment) (C : Contract) :
    Decreases leading payment C := by
  have stays {i : Call} {sc : ElabScope} {a b : Nat} (h : leading i sc ≤ a)
      (h' : payment i sc ≤ b) :
      StatementLexLift.Stays (StatementLexLift.pair leading payment) i sc (a, b) :=
    NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨h, h'⟩)
  open StatementLexLift.Potential in
  exact ⟨fun ss sc => block C ss sc fun t ht =>
      stays (first.block ss sc t ht) (second.block ss sc t ht),
    fun c t e sc => branch C c t e sc fun s hs =>
      stays (first.branch c t e sc s hs) (second.branch c t e sc s hs),
    fun a c ss sc => body C a c ss sc fun t ht =>
      stays (first.body a c ss sc t ht) (second.body a c ss sc t ht),
    fun o ss sc => checked C o ss sc fun mode t ht =>
      stays (first.checked o ss sc mode t ht) (second.checked o ss sc mode t ht),
    fun ss body sc => unchecked C ss body sc fun run t ht =>
      stays (first.unchecked ss body sc run t ht) (second.unchecked ss body sc run t ht)⟩

/-- **The five structural fields at the raised rank**, for every `K`. -/
theorem raised_decreases (K : String → Prop) (C : Contract) :
    Decreases (value (raised K 1 LeadingCount.lead .leading))
      (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment)) C :=
  structural_decreases (raised_reserved K).1 (raised_reserved K).2 C

/-- The working instance. -/
example (C : Contract) : Decreases (value (raised Callable 1 LeadingCount.lead .leading))
    (value (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment)) C :=
  raised_decreases Callable C

/-! ## The rewrite of one statement of an `unchecked` block -/

/-- The stages of a successful rewrite; a refused statement has none. -/
local macro "stages " run:ident : tactic => `(tactic| (
  rw [uncheckStmts.eq_def] at $run:ident
  simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at $run:ident
  first
    | (cases $run:ident; done)
    | (repeat' (obtain ⟨_, _, next⟩ := bind_ok $run
                clear $run; have $run := next; clear next)
       cases $run:ident)))

private theorem uncheck_nil : uncheckStmts [] = .ok [] := by rw [uncheckStmts.eq_def]; rfl

attribute [local irreducible] RawExpr.uncheck in
/-- A successful rewrite of a list rewrites its first statement alone, then the others. -/
private theorem uncheck_cons {s : RawStmt} {ss out : List RawStmt}
    (run : uncheckStmts (s :: ss) = .ok out) :
    ∃ s' ss', out = s' :: ss' ∧ uncheckStmts [s] = .ok [s'] ∧ uncheckStmts ss = .ok ss' := by
  cases s <;> try cases ‹OFMode›
  all_goals
    stages run <;> (
      refine ⟨_, _, rfl, ?_, ‹uncheckStmts ss = _›⟩
      rw [uncheckStmts.eq_def]
      simp only [RawStmt.mapExprsM, pure_bind, uncheck_nil, *]
      rfl)

attribute [local irreducible] RawExpr.uncheck in
/-- **The blocks of a rewritten statement** are blocks of the source, kept or rewritten. -/
private theorem uncheck_blocks {s s' : RawStmt} (run : uncheckStmts [s] = .ok [s']) :
    ∀ b' ∈ s'.blocks, ∃ b ∈ s.blocks, b' = b ∨ uncheckStmts b = .ok b' := by
  cases s <;> try cases ‹OFMode›
  all_goals stages run <;> simp_all [RawStmt.blocks]

/-! ## Any list of roots -/

/-- A maximum over a statement: its own list and its blocks. -/
private theorem deep_le {s : RawStmt} : most g (s.flatMapDeep x) ≤ n ↔
    most g (x s) ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, most g (t.flatMapDeep x) ≤ n := by
  rw [RawStmt.flatMapDeep_eq]
  simp only [most_le, List.forall_mem_append, List.mem_flatMap]
  grind

/-- **The largest root does not rise to a statement of a block**, for any list. -/
theorem nested_deep {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    most g (t.flatMapDeep x) ≤ most g (s.flatMapDeep x) :=
  (deep_le.mp (Nat.le_refl _)).2 b hb t ht

/-- **The rewrite of one statement does not raise the charge of its own list** `x`. -/
def Keeps (g : RawExpr → Nat) (x : RawStmt → List RawExpr) : Prop :=
  ∀ s s', uncheckStmts [s] = .ok [s'] → most g (x s') ≤ most g (x s)

/-- **A successful `uncheckStmts` does not raise the largest root at any depth**, for any list
whose own charge the rewrite of one statement keeps. -/
theorem uncheck_deep (keep : Keeps g x) (ss out : List RawStmt) (run : uncheckStmts ss = .ok out)
    (low : ∀ s ∈ ss, most g (s.flatMapDeep x) ≤ n) : ∀ t ∈ out, most g (t.flatMapDeep x) ≤ n := by
  generalize size : CalleeKernel.listWeight ss = k
  induction k using Nat.strongRecOn generalizing ss out with
  | ind k ih =>
    subst size
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; exact low
    | cons s ss =>
      obtain ⟨s', ss', rfl, head, tail⟩ := uncheck_cons run
      obtain ⟨hs, rest⟩ := List.forall_mem_cons.mp low
      obtain ⟨own, blocks⟩ := deep_le.mp hs
      have pos := CalleeKernel.stmtWeight_pos s
      refine List.forall_mem_cons.mpr ⟨deep_le.mpr ⟨Nat.le_trans (keep s s' head) own, ?_⟩,
        ih _ (by simp only [CalleeKernel.listWeight]; omega) ss ss' tail rest rfl⟩
      intro b' hb'
      obtain ⟨b, hb, rfl | run⟩ := uncheck_blocks head b' hb'
      · exact blocks b' hb
      · have := (block_le hb).2.2
        exact ih _ (by simp only [CalleeKernel.listWeight]; omega) b b' run (blocks b hb) rfl

attribute [local irreducible] RawExpr.uncheck in
/-- **The self calls are such a list**: that of a `tryCall`, and that of `receive` at a send of all
the gas, where the rewrite of an expression does not raise its charge. -/
theorem keeps_self (low : ∀ a b : RawExpr, a.uncheck = .ok b →
    exprPotential R.w b ≤ exprPotential R.w a) : Keeps R.root fun
    | .tryCall _ g args .. => [.call g args]
    | .send _ _ _ a true => [.call "receive" [a]]
    | _ => [] := by
  intro s s' run
  cases s
  case tryCall e g as _ _ _ _ _ _ =>
    stages run
    have := mapM_potentials R.w RawExpr.uncheck low as _ ‹as.mapM _ = _›
    simp only [most, Scheme.root]; omega
  case send _ _ _ a all =>
    stages run
    have := low a _ ‹a.uncheck = _›
    cases all <;> simp only [most, Scheme.root, exprPotentials] <;> omega
  all_goals
    try cases ‹OFMode›
    all_goals stages run <;> exact Nat.zero_le _

/-! ## The comparison with more roots -/

/-- `q` is `value S` with the roots `x` added to those of a statement. -/
def Adds (q : Call → ElabScope → Nat) (S : ElabScope → Scheme) (x : RawStmt → List RawExpr) :
    Prop := ∀ s sc n, q (.stmt s) sc ≤ n ↔ value S (.stmt s) sc ≤ n ∧
  most (S sc).root (s.flatMapDeep x) + (S sc).unit * stmtCount s ≤ n

/-- **No structural child has a larger value with roots added**, at any charges of calls and heads
that the readers keep, where the rewrite keeps the added roots. -/
theorem adds_structural (adds : Adds q (fun sc => scheme (c sc) (k sc) p) x)
    (kept : Kept fun sc => scheme (c sc) (k sc) p)
    (keep : ∀ sc, Keeps (scheme (c sc) (k sc) p).root x) : Structural q := by
  have base := structural kept
  have join {s t : RawStmt} {sc sc' : ElabScope}
      (same : scheme (c sc') (k sc') p = scheme (c sc) (k sc) p)
      (low : value (fun sc => scheme (c sc) (k sc) p) (.stmt t) sc' ≤
        value (fun sc => scheme (c sc) (k sc) p) (.stmt s) sc)
      (count : stmtCount t ≤ stmtCount s)
      (deep : most (scheme (c sc) (k sc) p).root (t.flatMapDeep x) ≤
        most (scheme (c sc) (k sc) p).root (s.flatMapDeep x)) :
      q (.stmt t) sc' ≤ q (.stmt s) sc := by
    obtain ⟨own, more⟩ := (adds s sc _).mp (Nat.le_refl _)
    refine (adds t sc' _).mpr ⟨Nat.le_trans low own, ?_⟩
    simp only [same]
    exact Nat.le_trans (Nat.add_le_add deep (Nat.mul_le_mul_left _ count)) more
  have nested {s t : RawStmt} {b : List RawStmt} {sc sc' : ElabScope} (hb : b ∈ s.blocks)
      (ht : t ∈ b) (same : scheme (c sc') (k sc') p = scheme (c sc) (k sc) p)
      (low : value (fun sc => scheme (c sc) (k sc) p) (.stmt t) sc' ≤
        value (fun sc => scheme (c sc) (k sc) p) (.stmt s) sc) :
      q (.stmt t) sc' ≤ q (.stmt s) sc :=
    join same low (Nat.le_trans (mem_le ht).1 (block_le hb).1) (nested_deep hb ht)
  exact {
    block := fun ss sc t ht =>
      nested (s := .block ss) (.head _) ht (kept.top sc) (base.block ss sc t ht)
    branch := fun e ys ns sc s hs => hs.elim
      (fun h => nested (s := .ite e ys ns) (.head _) h (kept.top sc)
        (base.branch e ys ns sc s hs))
      (fun h => nested (s := .ite e ys ns) (.tail _ (.head _)) h (kept.top sc)
        (base.branch e ys ns sc s hs))
    body := fun a e ss sc t ht =>
      nested (s := .loop a e ss) (.head _) ht (kept.top sc) (base.body a e ss sc t ht)
    checked := fun o ss sc mode t ht =>
      nested (s := .checked o ss) (.head _) ht (kept.checked o sc)
        (base.checked o ss sc mode t ht)
    unchecked := fun ss body sc run t ht =>
      join (s := .unchecked ss) (kept.unchecked sc) (base.unchecked ss body sc run t ht)
        (Nat.le_trans (mem_le ht).1 (Nat.le_of_eq (uncheckStmts_loopCount ss body run)))
        (uncheck_deep (keep sc) ss body run
          (fun s hs => nested_deep (s := .unchecked ss) (.head _) hs) t ht) }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.raised_decreases' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_decreases
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.keeps_self' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_self
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore.adds_structural' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms adds_structural

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementCore
