import Solidity.Correctness.Lowering.Total.Decode.FullDomain
import Solidity.Syntax.Elab.MeasureV2

/-!
Finite positional coverage of the published raw-body lookup. This is structural
coverage only: it supplies no decoding or Source-association claim.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths

/-- Every tagged edge, including both checked-mode identities. -/
def edges : List BodyEdge :=
  [.ifThen, .ifElse, .block, .unchecked, .checked .checking, .checked .ignoring,
   .whileBody, .doBody, .loopBody, .forInit, .forUpdate, .forBody,
   .tryOk, .tryError, .tryPanic, .tryOther]

theorem mem_edges (edge : BodyEdge) : edge ∈ edges := by
  cases edge <;> first | decide | (rename_i mode; cases mode <;> decide)

/-- Successful immediate children retain their edge even when bodies are equal. -/
def children (stmt : RawStmt) : List (BodyEdge × List RawStmt) :=
  edges.flatMap fun edge => (bodyChild edge stmt).toList.map (edge, ·)

theorem mem_children_iff (stmt : RawStmt) (edge : BodyEdge) (body : List RawStmt) :
    (edge, body) ∈ children stmt ↔ bodyChild edge stmt = some body := by
  simp only [children, List.mem_flatMap, mem_edges, List.mem_map, Option.mem_toList,
    Prod.mk.injEq, exists_eq_right_right, true_and, exists_eq_right]

/-- The existing lookup selects only one of the existing syntax blocks. -/
theorem child_mem_blocks {stmt : RawStmt} {edge : BodyEdge} {body : List RawStmt}
    (h : bodyChild edge stmt = some body) : body ∈ stmt.blocks := by
  unfold bodyChild at h
  split at h <;> (try split at h) <;>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
  all_goals exact List.mem_of_getElem? h

/-- Preorder body occurrences, rooted at the empty path. No deduplication occurs. -/
def enumerate (raw : List RawStmt) : List (List (Nat × BodyEdge) × List RawStmt) :=
  ([], raw) :: raw.zipIdx.attach.flatMap (fun stmt =>
    (children stmt.val.1).attach.flatMap (fun child =>
      (enumerate child.val.2).map (fun occurrence =>
        ((stmt.val.2, child.val.1) :: occurrence.1, occurrence.2))))
termination_by CalleeKernel.listWeight raw
decreasing_by
  have hc := child_mem_blocks ((mem_children_iff _ _ _).mp child.property)
  exact Nat.lt_of_lt_of_le (ElabV2.block_le hc).2.2
    (ElabV2.mem_le (List.fst_mem_of_mem_zipIdx stmt.property)).2.2

/-- Exact coverage of the published lookup, for arbitrary bodies and path lengths. -/
theorem mem_enumerate_iff (raw : List RawStmt) (path : List (Nat × BodyEdge))
    (body : List RawStmt) :
    (path, body) ∈ enumerate raw ↔ bodyAt raw path = some body := by
  induction path generalizing raw with
  | nil =>
    constructor
    · intro h
      rw [enumerate] at h
      obtain h | h := List.mem_cons.mp h
      · exact congrArg some (congrArg Prod.snd h).symm
      obtain ⟨stmt, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨child, _, hc⟩ := List.mem_flatMap.mp hs
      obtain ⟨⟨p, b⟩, _, heq⟩ := List.mem_map.mp hc
      cases heq
    · intro h
      have hb : raw = body := Option.some.inj h
      subst body
      rw [enumerate]
      exact List.mem_cons_self
  | cons step path ih =>
    rcases step with ⟨slot, edge⟩
    constructor
    · intro h
      rw [enumerate] at h
      obtain h | h := List.mem_cons.mp h
      · cases h
      obtain ⟨stmt, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨child, _, hc⟩ := List.mem_flatMap.mp hs
      obtain ⟨⟨p, b⟩, hp, heq⟩ := List.mem_map.mp hc
      dsimp only at heq
      have heq' := Prod.mk.inj heq
      have hstep := List.cons.inj heq'.1
      have hpair := Prod.mk.inj hstep.1
      have hs := List.mem_zipIdx_iff_getElem?.mp stmt.property
      have hc := (mem_children_iff _ _ _).mp child.property
      rw [hstep.2, heq'.2] at hp
      have hp := (ih child.val.2).mp hp
      simp only [bodyAt, ← hpair.1, ← hpair.2, hs, hc,
        Option.bind_eq_bind, Option.bind_some]
      exact hp
    · intro h
      obtain ⟨stmt, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨child, hc, hp⟩ := Option.bind_eq_some_iff.mp h
      have hm := List.mk_mem_zipIdx_iff_getElem?.mpr hs
      have hn := (mem_children_iff stmt edge child).mpr hc
      rw [enumerate]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨⟨(stmt, slot), hm⟩, List.mem_attach _ _, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨⟨(edge, child), hn⟩, List.mem_attach _ _, ?_⟩
      exact List.mem_map.mpr ⟨(path, body), (ih child).mpr hp, rfl⟩

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths
