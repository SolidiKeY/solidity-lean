import Solidity.Yul.Views.DynamicUintMemory
import Solidity.Yul.Views.PointerMemory

/-! Constructive simultaneous ordinary struct-member decoding over ACTUAL
Source.DataList, declared types and owned pointer candidates. Canonical bool,
full-width uint256 and memory-reference members are supported components.
None is unsupported preparation, never a Yul refusal/no-op/dirty-bit policy.
Recursion is on the ordinary list of declared member types, not an indexed
source data matcher. No duplicate state/IR or assumed inverse/safety laws. -/
namespace Solidity.Yul.Views

def decodeMemoryMember {D : Source.Layout} {h : Source.Heap D} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (word : Roadmap.Word) : Option (Source.Val D τ) :=
  if loc : τ.loc? = some .memory then decodeMemoryPointer p es τ loc word else
    match τ with
    | .bool => if word = 0 then some (.bool false) else if word = 1 then some (.bool true) else none
    | .int t => if eq : t = Source.IntTy.u256 then some (eq.symm ▸ uintValueOfWord D word) else none
    | _ => none

theorem decodeMemoryMember_sound {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (word : Roadmap.Word) (v : Source.Val E.layout τ)
    (decoded : decodeMemoryMember p es τ word = some v) : Source.Val.RefOK E h.ty v ∧ MemoryElement p v word := by
  unfold decodeMemoryMember at decoded
  split at decoded
  · have sound := decodeMemoryPointer_sound p es τ _ word v decoded
    obtain ⟨e, member, raw, same⟩ := sound.2
    subst v
    have owned := heap_ty_of_get h e.id e.ty e.data e.found
    have shape : e.ty.memShape = τ.memShape := by
      obtain ⟨σ, eq, shape⟩ := sound.1
      have same := Option.some.inj (owned.symm.trans eq)
      subst σ
      exact shape
    have bits : ownedPointerWord p e.id e.ty owned = word := Fin.ext raw
    rw [← bits]
    exact ⟨sound.1, .pointer _ e.id e.ty owned shape⟩
  · cases τ <;> try cases decoded
    case bool =>
      dsimp only at decoded
      split at decoded
      · subst word; cases decoded; exact ⟨trivial, .scalar _ _ rfl⟩
      · split at decoded
        · subst word; cases decoded; exact ⟨trivial, .scalar _ _ rfl⟩
        · cases decoded
    case int =>
      rename_i t noLoc
      dsimp only at decoded
      split at decoded
      · subst t; cases decoded; exact ⟨trivial, .scalar _ _ (uintValueOfWord_word _ _)⟩
      · cases decoded
























end Solidity.Yul.Views
