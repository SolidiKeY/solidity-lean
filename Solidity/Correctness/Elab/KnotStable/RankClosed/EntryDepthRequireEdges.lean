import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-!
# Opened-slice comparisons for the require-error statement requests

At `EntryTailDispatch.comp` with a scope-independent expression measure and floor one,
`branch`, `literal`, `holder`, and `read` give non-rise on the corresponding `OwnEdge`
fields. `TryPushCodings.Conditions` supplies the operand and toll comparisons for the
passes and literals. The holder uses the floor bound on successful outputs, supplied
by the zero-cost outputs of the repaired opened-slice measure.

Branch membership is tested in the blocks left by the recorded passes. The literal,
branch, and read requests use the non-top scope from their edges.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases (Widened bind_ok widen_ok)
open EntryTailDispatch (comp weigh weigh_le)
open LoopCodings (most most_le)
open StatementAnyRank (NoRise OwnEdge)
open StatementRequireErrorGeneralOrder (Lowered)
open StatementRequireErrorGeneralOrder renaming Prepared → Rest
open TryPushCodings (Conditions le_most orderNamed_le)

variable {g : RawExpr → Nat}

private theorem leaf {s : RawStmt} {n : Nat} (roots : DispatchReserve.roots s = [])
    (blocks : s.blocks = []) (low : ∀ a ∈ s.exprs, g a ≤ n) : weigh g s ≤ n := by
  refine weigh_le.mpr ⟨low, ?_, ?_⟩
  · rw [roots]; nofun
  · rw [blocks]; nofun

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}

private theorem widened_le (h : Conditions g) {Γ : ECtx} {f : String} {as bs : List RawExpr}
    (wide : Widened C Γ f as bs) : most g bs ≤ most g as := by
  have casts : LoopPreparationPeak.ByteCasts g := by
    refine ⟨fun _ _ => h.node_le rfl nofun, ?_⟩
    intro m n a _
    unfold widenBytes
    refine h.node_le rfl ?_
    intro operand mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.written_le (.type _ _) (by simp)
    · cases List.mem_singleton.mp mem
      exact h.node_le rfl nofun
  unfold Widened at wide
  split at wide
  · cases wide; exact Nat.le_refl _
  · rename_i d _
    have input : ∀ p ∈ d.params.zip as, g p.2 ≤ most g as :=
      fun p hp => le_most (List.of_mem_zip hp).2
    generalize d.params.zip as = pairs at input wide
    induction pairs generalizing bs with
    | nil => cases wide; exact Nat.zero_le _
    | cons p pairs ih =>
      rw [List.mapM_cons] at wide
      obtain ⟨b, hb, wide⟩ := bind_ok wide
      obtain ⟨rest, hr, ⟨⟩⟩ := bind_ok wide
      exact Nat.max_le.mpr ⟨Nat.le_trans
        (LoopPreparationPeak.toBytesAt_keep casts _ _ _ _ hb) (input _ (.head _)),
        ih (fun p hp => input p (.tail _ hp)) hr⟩

private theorem branch_child (h : Conditions g) {c : RawExpr} {f : String}
    {as : List RawExpr} {sc : ElabScope} {st : ECtx × Nat} {s t : RawStmt}
    (lowered : Lowered C sc st c f as s) (member : ∃ b ∈ s.blocks, t ∈ b) :
    weigh g t ≤ weigh g (.requireErr c f as) := by
  obtain ⟨c', ordered, widened, _, _, order, wide, shape⟩ := lowered
  have operands : most g widened ≤ weigh g (.requireErr c f as) := by
    have orderLow := (PassCodings.mapExprsM_kept (orderNamed_le h sc.funs) order).2
    have parent : most g (c :: as) ≤ weigh g (.requireErr c f as) :=
      most_le.mpr ((weigh_le (g := g) (s := .requireErr c f as)).mp (Nat.le_refl _)).1
    exact Nat.le_trans (widened_le h (widen_ok wide).1)
      (Nat.le_trans (Nat.le_max_right (g c') _) (Nat.le_trans orderLow parent))
  have children : t = .eval widened ∨ t = .revertErr f widened ∨ t = .revert := by
    rcases shape with ⟨_, rfl⟩ | ⟨_, total, _, _, _, rfl⟩
    · simp only [RawStmt.blocks, List.not_mem_nil, false_and, exists_false] at member
    · unfold RawStmt.requireWith at member
      repeat' split at member
      all_goals simp_all [RawStmt.blocks]
      all_goals rcases member with rfl | rfl <;> simp
  rcases children with rfl | rfl | rfl
  · exact leaf rfl rfl (most_le.mp operands)
  · exact leaf rfl rfl (most_le.mp operands)
  · exact leaf rfl rfl nofun

/-- Generated branch statements keep the bound on the ordered and widened operands. -/
theorem branch (h : Conditions g) :
    NoRise (OwnEdge C R .requireErrBranch) (comp (fun _ => g) 1) := by
  intro i childScope parent parentScope edge
  cases edge with
  | @requireErrBranch c f as sc st s c' yes no t lowered prep member =>
    obtain ⟨_, _, fn, bytes, narrow⟩ := prep
    have blocks : (RawStmt.ite c' yes no).blocks = s.blocks :=
      (RawStmt.mapExprsM_blocks _ _ _ narrow).trans
        ((RawStmt.bytesStmt_blocks C _ _ _ bytes).trans (RawStmt.mapExprsM_blocks _ _ _ fn))
    have child : ∃ b ∈ s.blocks, t ∈ b :=
      member.elim (fun ht => ⟨yes, blocks ▸ List.Mem.head _, ht⟩)
        (fun ht => ⟨no, blocks ▸ List.Mem.tail _ (List.Mem.head _), ht⟩)
    exact Nat.sub_le_sub_right (branch_child h lowered child) 1

/-- The selected byte literal has only numeric operands and uses a written head. -/
theorem literal (h : Conditions g) :
    NoRise (OwnEdge C R .requireErrLiteral) (comp (fun _ => g) 1) := by
  intro i childScope parent parentScope edge
  cases edge with
  | @requireErrLiteral c f as sc st s c' m lowered prep literal =>
    obtain ⟨bs, recognized⟩ := Option.isSome_iff_exists.mp literal
    have low : g m ≤ 0 := by
      rw [bytesLit_shape m bs recognized]
      refine h.written_le (.fixed (by decide)) ?_
      intro a ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      exact h.node_le rfl nofun
    have bound : weigh g (.revertReason m) ≤ 0 :=
      leaf rfl rfl (List.forall_mem_singleton.mpr low)
    exact Nat.sub_le_sub_right (Nat.le_trans bound (Nat.zero_le _)) 1

/-- The holder's successful input costs at most the dispatch floor. -/
theorem holder (output : ∀ m v, R m v → g v ≤ 1) :
    NoRise (OwnEdge C R .requireErrHolder) (comp (fun _ => g) 1) := by
  intro i childScope parent parentScope edge
  cases edge with
  | @requireErrHolder c f as sc st s c' m v x lowered prep noLiteral hv =>
    have bound : weigh g (StmtDecreases.holder "string" x v) ≤ 1 :=
      leaf rfl rfl (List.forall_mem_singleton.mpr (output _ _ hv))
    exact Nat.le_trans (Nat.sub_le_sub_right bound 1) (Nat.zero_le _)

/-- The generated read is a name, which costs zero. -/
theorem read (h : Conditions g) :
    NoRise (OwnEdge C R .requireErrRead) (comp (fun _ => g) 1) := by
  intro i childScope parent parentScope edge
  cases edge with
  | @requireErrRead c f as sc st s c' m x lowered prep noLiteral =>
    have bound : weigh g (.revertReason (.name x)) ≤ 0 :=
      leaf rfl rfl (List.forall_mem_singleton.mpr (h.node_le rfl nofun))
    exact Nat.sub_le_sub_right (Nat.le_trans bound (Nat.zero_le _)) 1

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms branch

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges.literal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms literal

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges.holder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holder

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms read

end Solidity.ElabKnotLaws.RankClosed.EntryDepthRequireEdges
