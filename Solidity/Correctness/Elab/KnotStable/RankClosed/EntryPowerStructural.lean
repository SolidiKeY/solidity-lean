import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore

/-!
# The power charge at structural statement requests

`keeps_power` bounds the added root of a single successful unchecked rewrite. The push
keeps its operator and rewrites its two operands independently. `root_bounds` uses that
local fact to bound the maximum added root at the five structural readers of
`StmtBoundsV2`, with the recursive transport supplied as `RootTransport`.
`structural` uses the landed added-root assembly for the expression and source-loop charges
at the value used by `EntryWritesCharge.loops`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve
open ElabLoopMeasure (stmtCount)
open LoopCodings (most most_le)
open RankPotential (bind_ok)
open EntryStatementValue (valueAt)
open RaisedStatementCore (Adds Keeps nested_deep)
open StatementStructuralReserve (Kept Structural uncheck_scheme)

variable {rs : RawStmt → List RawExpr} {p : Part} {c k : ElabScope → String → Nat}

/-- The equations of `EntryWritesCharge.powerRoots`. -/
def PowerRoots (rs : RawStmt → List RawExpr) : Prop :=
  ∀ s, rs s = match s with
    | .pushOpAssign .pow b r => [.call "uint" [.binop .pow b r]]
    | _ => []

attribute [local irreducible] RawExpr.uncheck in
/-- A successful wrapping rewrite bounds the added root using the two rewritten operands. -/
theorem keeps_power (eqs : PowerRoots rs) (c k : String → Nat) (p : Part) :
    Keeps (scheme c k p).root rs := by
  unfold PowerRoots at eqs
  intro s t run
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  case pushOpAssign op b r =>
    simp only [pure_bind] at run
    obtain ⟨b', hb, run⟩ := bind_ok run
    obtain ⟨r', hr, run⟩ := bind_ok run
    obtain ⟨_, _, finish⟩ := bind_ok run
    cases finish
    cases op <;> simp only [eqs, most, Nat.zero_le]
    have base := uncheck_scheme c k p b b' hb
    have rhs := uncheck_scheme c k p r r' hr
    simp only [Scheme.root, exprPotentials, exprPotential, Nat.max_zero]
    omega
  all_goals
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    first
      | (cases run; done)
      | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run
                  clear run; have run := next; clear next)
         cases run)
    all_goals simp only [eqs, most, Nat.zero_le]

/-- The structural transport from the charge of a single unchecked rewrite to its descendants.
The interface matches `RaisedStatementStructural.uncheck_roots`. -/
def RootTransport (rs : RawStmt → List RawExpr) : Prop :=
  ∀ g, Keeps g rs → ∀ {ss body}, uncheckStmts ss = .ok body → ∀ n,
    (∀ s ∈ ss, most g (s.flatMapDeep rs) ≤ n) →
    ∀ t ∈ body, most g (t.flatMapDeep rs) ≤ n

/-- The transport already available from the raised structural core. -/
theorem core_transport : RootTransport rs :=
  fun _ keep {ss body} run _ low => RaisedStatementCore.uncheck_deep keep ss body run low

/-- The maximum added root charge at a statement. -/
def rootCharge (rs : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt s, sc => most (S sc).root (s.flatMapDeep rs)
  | _, _ => 0

/-- The added root maximum does not rise at any of the five structural readers. -/
theorem root_bounds (eqs : PowerRoots rs) (transport : RootTransport rs)
    (kept : Kept fun sc => scheme (c sc) (k sc) p) :
    Structural (rootCharge rs fun sc => scheme (c sc) (k sc) p) := by
  let S := fun sc => scheme (c sc) (k sc) p
  have nested {s t : RawStmt} {b : List RawStmt} {sc sc' : ElabScope}
      (hb : b ∈ s.blocks) (ht : t ∈ b) (same : S sc' = S sc) :
      rootCharge rs S (.stmt t) sc' ≤ rootCharge rs S (.stmt s) sc := by
    simpa only [rootCharge, same] using (nested_deep (x := rs) (g := (S sc).root) hb ht)
  exact {
    block := fun ss sc t ht => nested (s := .block ss) (.head _) ht (kept.top sc)
    branch := fun e yes no sc t ht => ht.elim
      (fun h => nested (s := .ite e yes no) (.head _) h (kept.top sc))
      (fun h => nested (s := .ite e yes no) (.tail _ (.head _)) h (kept.top sc))
    body := fun a e ss sc t ht => nested (s := .loop a e ss) (.head _) ht (kept.top sc)
    checked := fun o ss sc _ t ht => nested (s := .checked o ss) (.head _) ht (kept.checked o sc)
    unchecked := fun ss body sc run t ht => by
      simp only [rootCharge, kept.unchecked sc]
      exact transport _ (keeps_power eqs (c sc) (k sc) p) run _
        (fun s hs => nested_deep (s := .unchecked ss) (.head _) hs) t ht }

private theorem mem_deep_append (a b : RawStmt → List RawExpr) (x : RawExpr) (s : RawStmt) :
    x ∈ s.flatMapDeep (fun t => a t ++ b t) ↔ x ∈ s.flatMapDeep a ∨ x ∈ s.flatMapDeep b := by
  rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq a, RawStmt.flatMapDeep_eq b]
  simp only [List.mem_append, List.mem_flatMap]
  have child (xs : List RawStmt) (hx : xs ∈ s.blocks) (t : RawStmt) (ht : t ∈ xs) :=
    mem_deep_append a b x t
  grind
termination_by CalleeKernel.stmtWeight s
decreasing_by
  have := (ElabV2.block_le hx).2.2
  have := (ElabV2.mem_le ht).2.2
  omega

/-- Appending the roots charges the maximum of the original value and the
added root maximum with its source-loop cost. -/
theorem adds (S : ElabScope → Scheme) :
    Adds (valueAt (fun s => roots s ++ rs s) S) S rs := by
  intro s sc n
  simp only [valueAt, value, Scheme.weight]
  have split (m : Nat) :
      most (S sc).root (s.flatMapDeep (fun t => roots t ++ rs t)) ≤ m ↔
        most (S sc).root (s.flatMapDeep roots) ≤ m ∧ most (S sc).root (s.flatMapDeep rs) ≤ m := by
    simp only [most_le, mem_deep_append]
    grind
  have eq : most (S sc).root (s.flatMapDeep (fun t => roots t ++ rs t)) =
      max (most (S sc).root (s.flatMapDeep roots)) (most (S sc).root (s.flatMapDeep rs)) :=
    Nat.le_antisymm ((split _).mpr ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩)
      (Nat.max_le.mpr ((split _).mp (Nat.le_refl _)))
  rw [eq]
  omega

/-- The value with the added power roots does not rise at a structural reader. -/
theorem structural (eqs : PowerRoots rs) (kept : Kept fun sc => scheme (c sc) (k sc) p) :
    Structural (valueAt (fun s => roots s ++ rs s) (fun sc => scheme (c sc) (k sc) p)) :=
  RaisedStatementCore.adds_structural (adds _) kept
    (fun sc => keeps_power eqs (c sc) (k sc) p)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural.keeps_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_power
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural.root_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms root_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural.structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structural

end Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural
