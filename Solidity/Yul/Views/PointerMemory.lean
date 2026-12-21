import Solidity.Yul.Views.MixedMemoryMemOK

/-! Decode pointer WORDS against a finite collection of actual typed owned
heap entries. Coverage makes the candidate set complete for that supported heap;
there is no artificial address/length cap, guessed gap or hash injectivity.
None means unsupported preparation, not Yul refusal/no-op/shared-zero semantics. -/
namespace Solidity.Yul.Views

def pointerCandidate {D : Source.Layout} {h : Source.Heap D} {p : Placement h}
    (τ : Source.STy) (word : Roadmap.Word) (e : MixedHeapEntry p) : Bool :=
  decide (e.ty.memShape = τ.memShape ∧ p.address e.id = word.val)

def decodeMemoryPointer {D : Source.Layout} {h : Source.Heap D} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (loc : τ.loc? = some .memory)
    (word : Roadmap.Word) : Option (Source.Val D τ) :=
  (es.find? (pointerCandidate τ word)).map (fun e => .memRef loc e.id)

theorem decodeMemoryPointer_sound {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (loc : τ.loc? = some .memory)
    (word : Roadmap.Word) (v : Source.Val E.layout τ) (decoded : decodeMemoryPointer p es τ loc word = some v) :
    Source.Val.RefOK E h.ty v ∧ ∃ e ∈ es, p.address e.id = word.val ∧ v = .memRef loc e.id := by
  obtain ⟨e, found, same⟩ := Option.map_eq_some_iff.mp decoded
  have flag := List.find?_some found
  change decide (e.ty.memShape = τ.memShape ∧ p.address e.id = word.val) = true at flag
  have pred : e.ty.memShape = τ.memShape ∧ p.address e.id = word.val := of_decide_eq_true flag
  subst v
  exact ⟨⟨e.ty, heap_ty_of_get h e.id e.ty e.data e.found, pred.1⟩,
    e, List.mem_of_find?_eq_some found, pred.2, rfl⟩







end Solidity.Yul.Views
