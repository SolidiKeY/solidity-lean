import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Congr
import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoopWeight

/-! # Intermediate five-coordinate rank

`layered C` ranks an entry of the knot by five numbers, compared from the left:

1. the nesting of codec calls (`codec` at `codecRanks`);
2. the nesting of checked powers and source loops (`codec` at `powerRanks`);
3. the nesting of indices, assignment forms, outer operators and selected calls (`nest`);
4. the weight of the deepest such level (`layer`), for a statement 64 times that, or more where production
   elaborates a statement built from the prepared expressions (`factor`);
5. the size of a statement (`loopWeight`).

For statements, depth includes the loop charge, and height and factor-weighted layer use maxima over
substatements. The last coordinate is `loopWeight`. The additive `Nat × Nat` potential remains open. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree StmtDecreases

/-- A call that a dispatch writes, or a literal of bytes, read as its arguments: production runs the
body of a declared function or answers the literal, so the call itself reserves nothing. -/
def bare (sc : ElabScope) : RawExpr → RawExpr
  | .call f args => if f = bytesLitName ∨ sc.funs.any (·.1 == f) = true then .tuple args else .call f args
  | e => e

/-- The expressions a statement is charged for. `l op= r` is charged as the operation it stands for. -/
def reads (sc : ElabScope) : RawStmt → List RawExpr
  | .opAssign op l r => [.binop op l r]
  | .assign l r => [l, bare sc r]
  | .call (.name f) args => [bare sc (.call f args)]
  | s => s.exprs

/-- The factor of a statement over its expressions: more than the passes add (`prepared_origin`), and
more again where a statement written from the prepared expressions is elaborated. `unchecked { x++; }`
is rewritten to `x +%= 1`. -/
def factor : RawStmt → Nat
  | .opAssign .. | .requireReason .. | .requireErr .. => 4096
  | .incDec .. => 16384
  | _ => 64

mutual
/-- The maximum of `f` over a statement and those nested in it, with `k` for every source loop
around one. -/
def most (k : Nat) (f : RawStmt → Nat) : RawStmt → Nat
  | .block b => max (f (.block b)) (mosts k f b)
  | .unchecked b => max (f (.unchecked b)) (mosts k f b)
  | .checked o b => max (f (.checked o b)) (mosts k f b)
  | .ite c t e => max (f (.ite c t e)) (max (mosts k f t) (mosts k f e))
  | .tryCall r g as rets ok err code pnc other => max (f (.tryCall r g as rets ok err code pnc other))
      (max (mosts k f ok) (max (mosts k f err) (max (mosts k f pnc) (mosts k f other))))
  | .loop a c b => max (f (.loop a c b)) (mosts k f b)
  | .whileLoop a c b => k + max (f (.whileLoop a c b)) (mosts k f b)
  | .doWhile a b c => k + max (f (.doWhile a b c)) (mosts k f b)
  | .forLoop a i c u b =>
      k + max (f (.forLoop a i c u b)) (max (mosts k f i) (max (mosts k f b) (mosts k f u)))
  | s => f s
/-- The maximum of a block. -/
def mosts (k : Nat) (f : RawStmt → Nat) : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (most k f s) (mosts k f ss)
end

/-- `codec` of a statement. -/
def depth [Ranks] (sc : ElabScope) : RawStmt → Nat := most Ranks.loop fun s => codecs (reads sc s)
/-- `nest` of a statement. -/
def height (sc : ElabScope) : RawStmt → Nat := most 0 fun s => nests (reads sc s)
/-- `layer` of a statement. -/
def heavy (C : Contract) (sc : ElabScope) (N : Nat) : RawStmt → Nat :=
  most 0 fun s => factor s * layers C N (reads sc s)

/-- Five numbers, compared lexicographically from the left. -/
abbrev Rank := Nat × Nat × Nat × Nat × Nat

/-- What a call that is not of a declared function reserves when it is entered. -/
def reserve (C : Contract) (f : String) (args : Nat) : Nat :=
  unit C * 4096 ^ (ElabCallHeight.cost f + 2) + if f = callValueName then args else 0

/-- **The potential.** A call entered is charged for its arguments alone where it runs the body of a
declared function. -/
def layered (C : Contract) : ElabV2.Call → ElabScope → Rank
  | .hoist e, _ => (@codec codecRanks e, @codec powerRanks e, nest e, layer C (nest e) e, 1)
  | .stmt s, sc => (@depth codecRanks sc s, @depth powerRanks sc s, height sc s,
      heavy C sc (height sc s) s, loopWeight s)
  | .callRet f args .., sc =>
      if f ≠ callValueName ∧ sc.funs.any (·.1 == f) = true then
        (@codecs codecRanks args, @codecs powerRanks args, nests args, 1 + layers C (nests args) args, 0)
      else (@codecs codecRanks args, @codecs powerRanks args, 1 + nests args,
        reserve C f args.length, 0)

/-- **The output relation.** An output raises neither count nor the nesting, and at the levels no
shallower than the input's it weighs no more. That
the production knot's outputs are `Kept` is not proved. -/
def Kept (C : Contract) (e e' : RawExpr) : Prop := @Pass codecRanks C 1 e e' ∧ @Pass powerRanks C 1 e e'

variable {C : Contract} {sc : ElabScope} {k : Nat} {f : RawStmt → Nat}

theorem Kept.refl (e : RawExpr) : Kept C e e := ⟨@Pass.refl codecRanks C e, @Pass.refl powerRanks C e⟩

/-- A later component decides only where the earlier ones agree. -/
theorem rank_lt {a b n w z a' b' n' w' z' : Nat} (ha : a ≤ a') (hb : b ≤ b') (hn : n ≤ n')
    (hw : a = a' → b = b' → n = n' → w < w' ∨ w = w' ∧ z < z') :
    WellFoundedRelation.rel ((a, b, n, w, z) : Rank) (a', b', n', w', z') := by
  rcases Nat.lt_or_eq_of_le ha with ha | rfl
  · exact .left _ _ ha
  rcases Nat.lt_or_eq_of_le hb with hb | rfl
  · exact .right _ (.left _ _ hb)
  rcases Nat.lt_or_eq_of_le hn with hn | rfl
  · exact .right _ (.right _ (.left _ _ hn))
  rcases hw rfl rfl rfl with hw | ⟨rfl, hz⟩
  · exact .right _ (.right _ (.right _ (.left _ _ hw)))
  · exact .right _ (.right _ (.right _ (.right _ hz)))

theorem rank_trans {a b c : Rank} (h : WellFoundedRelation.rel a b) (l : WellFoundedRelation.rel b c) :
    WellFoundedRelation.rel a c := by
  have t {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β]
      (ta : ∀ {a b c : α}, WellFoundedRelation.rel a b → WellFoundedRelation.rel b c →
        WellFoundedRelation.rel a c)
      (tb : ∀ {a b c : β}, WellFoundedRelation.rel a b → WellFoundedRelation.rel b c →
        WellFoundedRelation.rel a c)
      {a b c : α × β} (h : WellFoundedRelation.rel a b) (l : WellFoundedRelation.rel b c) :
      WellFoundedRelation.rel a c := by
    cases h with
    | left _ _ h => cases l with
      | left _ _ l => exact .left _ _ (ta h l)
      | right _ l => exact .left _ _ h
    | right _ h => cases l with
      | left _ _ l => exact .left _ _ l
      | right _ l => exact .right _ (tb h l)
  have n {a b c : Nat} (h : WellFoundedRelation.rel a b) (l : WellFoundedRelation.rel b c) :
      WellFoundedRelation.rel a c := Nat.lt_trans h l
  exact t n (t n (t n (t n n))) h l

theorem mosts_le {ss : List RawStmt} {n : Nat} : mosts k f ss ≤ n ↔ ∀ s ∈ ss, most k f s ≤ n := by
  induction ss with
  | nil => simp [mosts]
  | cons s ss ih => simp only [mosts, Nat.max_le, ih, List.forall_mem_cons]

theorem mosts_mem {ss : List RawStmt} {s : RawStmt} (h : s ∈ ss) : most k f s ≤ mosts k f ss :=
  mosts_le.mp (Nat.le_refl _) s h

/-- What bounds a statement: its own value and those of its blocks. -/
theorem most_le {s : RawStmt} {n : Nat} : most k f s ≤ n ↔
    (if sourceLoop s then k else 0) + f s ≤ n ∧
      ∀ b ∈ s.blocks, (if sourceLoop s then k else 0) + mosts k f b ≤ n := by
  cases s <;> simp only [most, sourceLoop, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Bool.false_eq_true, if_false, if_true, Nat.zero_add] <;> omega

/-- A nested statement is bounded by the one around it, less `k` where that is a source loop. -/
theorem most_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    (if sourceLoop s then k else 0) + most k f t ≤ most k f s := by
  have := (most_le.mp (Nat.le_refl (most k f s))).2 b hb
  have := mosts_mem (k := k) (f := f) ht
  omega

theorem most_own (s : RawStmt) : f s ≤ most k f s := by
  have := (most_le.mp (Nat.le_refl (most k f s))).1; omega

/-- A nested statement is smaller. -/
theorem size_child {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    loopWeight t < loopWeight s := by
  have := loopWeight_mem ht
  cases s <;> simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  all_goals first
    | (subst hb; simp only [loopWeight]; omega)
    | (rcases hb with rfl | rfl <;> simp only [loopWeight] <;> omega)
    | (rcases hb with rfl | rfl | rfl <;> simp only [loopWeight] <;> omega)
    | (rcases hb with rfl | rfl | rfl | rfl <;> simp only [loopWeight] <;> omega)

/-- **A nested statement is below the one around it**, at every reader that declares the same names. -/
theorem layered_child (C : Contract) {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    WellFoundedRelation.rel (layered C (.stmt t) sc) (layered C (.stmt s) sc) := by
  refine rank_lt (Nat.le_trans (Nat.le_add_left ..) (most_child hb ht))
    (Nat.le_trans (Nat.le_add_left ..) (most_child hb ht))
    (Nat.le_trans (Nat.le_add_left ..) (most_child hb ht)) fun _ _ same => ?_
  have : heavy C sc (height sc t) t ≤ heavy C sc (height sc s) s := by
    rw [show height sc t = height sc s from same]
    exact Nat.le_trans (Nat.le_add_left ..) (most_child hb ht)
  have := size_child hb ht
  omega

/-- Only the declared names of a scope matter. -/
theorem layered_scope (C : Contract) (i : ElabV2.Call) {sc sc' : ElabScope} (h : sc'.funs = sc.funs) :
    layered C i sc' = layered C i sc := by
  have b : bare sc' = bare sc := by funext e; cases e <;> simp only [bare, h]
  have r : reads sc' = reads sc := by funext s; unfold reads; rw [b]
  cases i <;> simp only [layered, depth, height, heavy, r, h]
end Solidity.ElabKnotLaws.RankPotential
