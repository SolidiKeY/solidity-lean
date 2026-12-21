import Solidity.Yul.Views.MemoryScalarCodec
import Solidity.Yul.Views.MemberArray

/-! Canonical scalar extension ADAPTER. The original memory decoder/arrays/
struct APIs stay unchanged. Concrete scalar inversion composes with existing
pointer ownership, actual Data/Heap.write/heapPut, Placement and retained laws.
No assumed inverse/read/safety/result fields or new source state/IR. -/
namespace Solidity.Yul.Views




def decodeExtendedMemoryMember {D : Source.Layout} {h : Source.Heap D} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (word : Roadmap.Word) : Option (Source.Val D τ) :=
  match decodeCanonicalScalar D τ word with
  | some v => some v
  | none => decodeMemoryMember p es τ word

theorem decodeExtendedMemoryMember_sound {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (word : Roadmap.Word) (v : Source.Val E.layout τ)
    (decoded : decodeExtendedMemoryMember p es τ word = some v) : Source.Val.RefOK E h.ty v ∧ MemoryElement p v word := by
  unfold decodeExtendedMemoryMember at decoded
  cases scalar : decodeCanonicalScalar E.layout τ word with
  | none => rw [scalar] at decoded; exact decodeMemoryMember_sound p es τ word v decoded
  | some x =>
    rw [scalar] at decoded
    cases decoded
    exact ⟨decodeCanonicalScalar_refOK E h.ty τ word v scalar, .scalar v word (decodeCanonicalScalar_word E.layout τ word v scalar)⟩


def decodeArrayWith {D : Source.Layout} {τ : Source.STy} (decode : Roadmap.Word → Option (Source.Val D τ)) :
    (n : Nat) → ByteView → Nat → Option (Fin n → Source.Val D τ)
  | 0, _, _ => some Fin.elim0
  | n + 1, m, base => do
    let head ← decode (mload m base)
    let tail ← decodeArrayWith decode n m (base + 32)
    pure (Fin.cases head tail)


theorem decodeArrayWith_of_decodes {D : Source.Layout} {τ : Source.STy} (decode : Roadmap.Word → Option (Source.Val D τ))
    (n : Nat) (m : ByteView) (base : Nat) (values : Fin n → Source.Val D τ)
    (decodes : ∀ i, decode (mload m (base + i.val * 32)) = some (values i)) : decodeArrayWith decode n m base = some values := by
  induction n generalizing base with
  | zero =>
    have same : values = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [same]; rfl
  | succ n ih =>
    have head : decode (mload m base) = some (values 0) := decodes 0
    have tail := ih (base + 32) (fun i => values i.succ) (by
      intro i
      have eq : base + i.succ.val * 32 = base + 32 + i.val * 32 := by simp only [Fin.val_succ]; omega
      simpa only [eq] using decodes i.succ)
    have same : Fin.cases (values 0) (fun i => values i.succ) = values := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [decodeArrayWith, head, tail]
    exact congrArg some same

def decodeCanonicalArray {D : Source.Layout} {h : Source.Heap D} (p : Placement h) (es : List (MixedHeapEntry p)) (τ : Source.STy) :=
  decodeArrayWith (decodeExtendedMemoryMember p es τ)

theorem decodeCanonicalArray_sound {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h) (es : List (MixedHeapEntry p))
    (τ : Source.STy) (n : Nat) (m : ByteView) (base : Nat) (values : Fin n → Source.Val E.layout τ)
    (decoded : decodeCanonicalArray p es τ n m base = some values) : ∀ i, MemoryElement p (values i) (mload m (base + i.val * 32)) := by
  induction n generalizing base with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    change (do let head ← decodeExtendedMemoryMember p es τ (mload m base); let tail ← decodeCanonicalArray p es τ n m (base + 32); pure (Fin.cases head tail)) = some values at decoded
    cases dh : decodeExtendedMemoryMember p es τ (mload m base) with
    | none => rw [dh] at decoded; cases decoded
    | some head =>
      cases dt : decodeCanonicalArray p es τ n m (base + 32) with
      | none => rw [dh, dt] at decoded; cases decoded
      | some tail =>
        rw [dh, dt] at decoded
        cases decoded
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cases_zero, Fin.val_zero, Nat.zero_mul, Nat.add_zero] using (decodeExtendedMemoryMember_sound p es τ _ head dh).2
        · have eq : base + j.succ.val * 32 = base + 32 + j.val * 32 := by simp only [Fin.val_succ]; omega
          simpa only [Fin.cases_succ, eq] using ih _ tail dt j

def decodeFieldsWith {D : Source.Layout} (decode : (τ : Source.STy) → Roadmap.Word → Option (Source.Val D τ)) :
    (τs : List Source.STy) → ByteView → Nat → Option (Source.DataList D τs)
  | [], _, _ => some .nil
  | τ :: τs, m, base => do
    let head ← decode τ (mload m base)
    let tail ← decodeFieldsWith decode τs m (base + 32)
    pure (Source.DataList.cons (Source.Data.val head) tail)


def decodeCanonicalFields {D : Source.Layout} {h : Source.Heap D} (p : Placement h) (es : List (MixedHeapEntry p)) :=
  decodeFieldsWith (decodeExtendedMemoryMember p es)

theorem decodeCanonicalFields_representation {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h) (es : List (MixedHeapEntry p))
    (τs : List Source.STy) (m : ByteView) (base : Nat) (fs : Source.DataList E.layout τs)
    (decoded : decodeCanonicalFields p es τs m base = some fs) :
    ∃ ws, MemoryFields p fs ws ∧ ∀ i w, ws[i]? = some w → mload m (base + i * 32) = w := by
  induction τs generalizing base with
  | nil => cases decoded; exact ⟨[], .nil, fun i w found => by cases i <;> cases found⟩
  | cons τ τs ih =>
    change (do let head ← decodeExtendedMemoryMember p es τ (mload m base); let tail ← decodeCanonicalFields p es τs m (base + 32); pure (Source.DataList.cons (Source.Data.val head) tail)) = some fs at decoded
    cases dh : decodeExtendedMemoryMember p es τ (mload m base) with
    | none => rw [dh] at decoded; cases decoded
    | some head =>
      cases dt : decodeCanonicalFields p es τs m (base + 32) with
      | none => rw [dh, dt] at decoded; cases decoded
      | some tail =>
        rw [dh, dt] at decoded
        cases decoded
        obtain ⟨ws, fields, reads⟩ := ih _ tail dt
        refine ⟨mload m base :: ws, .cons head _ (decodeExtendedMemoryMember_sound p es τ _ head dh).2 tail ws fields, ?_⟩
        intro i w found
        cases i with
        | zero => simpa only [Nat.zero_mul, Nat.add_zero] using Option.some.inj found
        | succ i =>
          have eq : base + (i + 1) * 32 = base + 32 + i * 32 := by omega
          rw [eq]; exact reads i w found

















end Solidity.Yul.Views
