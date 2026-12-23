import Solidity.Calculus.SpecCollections.Maps
import Solidity.Calculus.SpecCollections.Sequence

/-!
# The laws of sequences and maps, used

A rule rewrites a whole term; a condition it rewrites still holds.
-/

namespace Solidity.Examples.SpecCollections.Laws

open Solidity.SpecCollections

variable {C : Contract} {Γ : Ctx} {Δ : List CSrt} {p k : PrimTy} {σ : State C Γ} {ρ : CEnv Δ}
  (s t : CTm C Γ Δ (.seq p)) (i j l : CTm C Γ Δ .int) (v w : CTm C Γ Δ (.val p))
  (m n : CTm C Γ Δ (.map k p)) (a b : CTm C Γ Δ (.val k))

/-! ## Sequences -/

/-- Empty parts disappear. -/
example : dl{cterm seqEmpty ++ (s ++ seqEmpty) ⇝ s} := fun σ ρ _ h =>
  seqConcatWithSeqEmpty1 _ σ ρ _ (seqConcatWithSeqEmpty2 _ σ ρ _ h)

/-- A slice of a full slice: its elements and its length. -/
example : dl{cterm s[0 .. |s|][i .. j][l] ⇝ s[0 .. |s|][i + l]} ∧
    dl{cterm |s[0 .. |s|][i .. j]| ⇝ j - i} ∧ dl{cterm s[0 .. |s|] ⇝ s} :=
  ⟨getOfSeqSub _ _ _ _, lenOfSeqSub _ _ _, subSeqComplete s⟩

/-- An element put in front: length, first element and the rest. -/
example : dl{cterm |[v] ++ s| ⇝ |[v]| + |s|} ∧ dl{cterm |[v]| ⇝ 1} ∧
    dl{cterm ([v] ++ s)[i] ⇝ (i < |[v]|) ? [v][i] : s[i - |[v]|]} ∧ dl{cterm [v][i] ⇝ v} :=
  ⟨lenOfSeqConcat _ _, lenOfSeqSingleton v, getOfSeqConcat _ _ _, getOfSeqSingleton v i⟩

/-- Two updates: the later one is read first, and the length is that of the start. -/
example : dl{cterm s[i := v][j := w][l] ⇝ (j == l) ? w : s[i := v][l]} ∧
    dl{cterm |s[i := v][j := w]| ⇝ |s|} :=
  ⟨getOfSeqUpd _ _ _ _, fun σ ρ _ h => lenOfSeqUpd s i v σ ρ _ (lenOfSeqUpd _ j w σ ρ _ h)⟩

/-- A loop over `s`: nothing read at the start, one element more at each step, `s` at the end. -/
example : dl{cterm s[0 .. 0] ⇝ seqEmpty} ∧ dl{cterm s[0 .. i] ++ [s[i]] ⇝ s[0 .. i + 1]} ∧
    dl{cterm s[0 .. i] ++ s[i .. |s|] ⇝ s} := ⟨subSeqEmpty s _, subSeqSnoc s i, subSeqSplit s i⟩

/-- The empty sequence has length 0, and no defined collection a negative one. -/
example (h : (CFml.wd m).sat σ ρ) :
    dl{cterm |‹(.app0 .seqEmpty : CTm C Γ Δ (.seq p))›| ⇝ 0} ∧ (dl{cfml 0 <= |m|}).sat σ ρ :=
  ⟨lenOfSeqEmpty, (lenNonNegative .map m σ ρ).2 h⟩

/-- Equal sequences are equally long. -/
example (h : (dl{cfml s == t}).sat σ ρ) : (dl{cfml |s| == |t|}).sat σ ρ :=
  ((equalityToSeqGetAndSeqLen s t σ ρ).1 h).1

/-- A member of a concatenation is one of a part; a member has an index. -/
example (h : (dl{cfml v ∈ (s ++ t)}).sat σ ρ) : (dl{cfml (v ∈ s) ∨ (v ∈ t)}).sat σ ρ ∧
    ∃ x : Int, (dl{cfml ‹(s.app2 .seqConcat t).upL›[%0] == ‹v.upL›}).sat σ ((x, ρ) : CEnv (.int :: Δ)) :=
  ⟨memOfSeqConcat _ _ _ σ ρ _ h,
    let ⟨x, h⟩ := Classical.not_forall.1 ((memToSeqGet _ _ σ ρ).1 h); ⟨x, Classical.not_not.1 h⟩⟩

/-! ## Maps -/

/-- A map of one key. -/
example : dl{cterm a ∈ mapUpdate(mapEmpty, b, v) ⇝ (a == b) ∨ (a ∈ ‹(.app0 .mapEmpty : CTm C Γ Δ (.map k p))›)} ∧
    dl{cterm a ∈ ‹(.app0 .mapEmpty : CTm C Γ Δ (.map k p))› ⇝ false} :=
  ⟨inDomainOfMapUpdate _ _ _ _, inDomainOfMapEmpty a⟩

/-- A key left after a removal was a key before, with the same value. -/
example (h : (dl{cfml a ∈ mapRemove(m, b)}).sat σ ρ) : (dl{cfml a ∈ m}).sat σ ρ ∧
    dl{cterm mapGet(mapRemove(m, b), a) ⇝ mapGet(m, a)} :=
  have h : (dl{cfml (a ∈[.map] m) ∧ ¬(a == b)}).sat σ ρ := inDomainOfMapRemove m b a σ ρ _ h
  ⟨(sat_and.1 h).1, getOfMapRemove m b a⟩

/-- What is written last is read first. -/
example : dl{cterm mapGet(mapUpdate(m, b, v), a) ⇝ (a == b) ? v : mapGet(m, a)} ∧
    dl{cterm mapGet(mapOverride(m, n), a) ⇝ (a ∈ n) ? mapGet(n, a) : mapGet(m, a)} ∧
    dl{cterm a ∈ mapOverride(m, n) ⇝ (a ∈ m) ∨ (a ∈ n)} :=
  ⟨getOfMapUpdate _ _ _ _, getOfMapOverride _ _ _, inDomainOfMapOverride _ _ _⟩

/-- Equal maps have one domain; a restriction reads as the map. -/
example (g : CTm C (.val k :: Γ) Δ (.val .bool)) (h : (dl{cfml m == n}).sat σ ρ) :
    (dl{cfml set(m) == set(n)}).sat σ ρ ∧ dl{cterm mapGet({x ∈ m | g}, a) ⇝ mapGet(m, a)} :=
  ⟨((defMapEquality m n σ ρ).1 h).1, getOfMapFilter _ m g a⟩

end Solidity.Examples.SpecCollections.Laws
