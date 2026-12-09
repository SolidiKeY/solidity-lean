import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapUpdates
import Solidity.Source.Eval
import Solidity.Source.Hoare

/-! Heap-local aggregate reads of already evaluated addresses and indices. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- Expose only an original aggregate's outer constructor; retain each child verbatim. -/
def SData.outer : SData D σ → SData D σ
  | .original (.array len hl xs) => .array len hl (fun i => embedData (xs i))
  | .original (.struct fs) => .struct (embedDataList fs)
  | x => x

/-- Bounds precede array element type checking; scalar extraction follows both. -/
def SData.element (x : SData D σ) (i : Nat) (τ : Source.STy) : Source.R (SVal D τ) :=
  match x.outer with
  | .array (τ := ρ) len _ xs =>
    if h : i < len then
      if e : ρ = τ then (e ▸ xs ⟨i, h⟩).asVal
      else Source.stuck "element type"
    else Source.panic .index
  | .struct fs => do (← fs.nth i τ).asVal
  | _ => Source.stuck "not an aggregate"

def HeapView.element (s : HeapView E) (a i : Nat) (τ : Source.STy) :
    Source.R (SVal E.layout τ) :=
  match s.get a with
  | none => Source.stuck "dangling memory reference"
  | some ⟨_, x⟩ => x.element i τ

theorem element_missing (s : HeapView E) (a i : Nat) (τ : Source.STy)
    (h : s.get a = none) :
    s.element a i τ = .error (.stuck "dangling memory reference") := by
  simp only [HeapView.element, h, Source.stuck]

theorem element_found (s : HeapView E) (a i : Nat) (τ : Source.STy)
    (x : SData E.layout σ) (h : s.get a = some ⟨σ, x⟩) :
    s.element a i τ = x.element i τ := by
  simp only [HeapView.element, h]

theorem element_array_bounds {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (τ : Source.STy) (h : ¬ i < len) :
    (SData.array (l := l) len hl xs).element i τ = Source.panic .index := by
  simp only [SData.element, SData.outer, dif_neg h]

theorem element_array_type {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (τ : Source.STy)
    (h : i < len) (ht : ρ ≠ τ) :
    (SData.array (l := l) len hl xs).element i τ = .error (.stuck "element type") := by
  simp only [SData.element, SData.outer, dif_pos h, dif_neg ht, Source.stuck]

theorem element_array_value {l ρ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D ρ) (i : Nat) (h : i < len) :
    (SData.array (l := l) len hl xs).element i ρ = (xs ⟨i, h⟩).asVal := by
  simp only [SData.element, SData.outer, dif_pos h, dite_true]

/-- Compatibility with the actual Source helper, including every returned state and error.
This does not establish recursive annotation association. -/
theorem element_original_run {E : Source.Env} {Γ : Source.RCtx}
    (s : Source.EMState E Γ) (a i : Nat) (τ : Source.STy) :
    let r := (Source.memElem a i τ : Source.EM E Γ _).run s
    (r.1.map embed, r.2) = ((HeapView.ofHeap s.2.heap).element a i τ, s) := by
  simp only [Source.memElem, Source.Hoare.run_bind]
  have hh : (Source.heapObj a : Source.EM E Γ _).run s =
      (match s.2.heap.get a with
       | none => .error (.stuck "dangling memory reference")
       | some x => .ok x, s) := by
    simp only [Source.heapObj, Source.Hoare.run_bind]
    change (match s.2.heap.get a with
      | some x => (pure x : Source.EM E Γ _)
      | none => Source.EM.halt (.stuck "dangling memory reference")).run s = _
    cases s.2.heap.get a <;> rfl
  rw [hh]
  simp only [HeapView.element, HeapView.ofHeap, HeapView.get, lookupObject]
  cases hg : s.2.heap.get a with
  | none => rfl
  | some obj =>
    rcases obj with ⟨σ, x⟩
    cases x with
    | val v =>
      simp only [Option.map_some, SData.element, SData.outer, embedData]
      cases v <;> rfl
    | bytes bs => rfl
    | string bs => rfl
    | mapping m => rfl
    | array len hl xs =>
      simp only [Option.map_some, SData.element, SData.outer, embedData]
      split <;> rename_i h
      · split <;> rename_i ht
        · cases ht
          simp only [SData.asVal]
          cases hx : (xs ⟨i, h⟩).asVal <;> rfl
        · rfl
      · rfl
    | struct fs =>
      simp only [Option.map_some, SData.element, SData.outer, embedData,
        nth_embedDataList, Source.Hoare.run_bind]
      cases hn : fs.nth i τ with
      | error e => rfl
      | ok v =>
        change (((Source.EM.lift v.asVal : Source.EM E Γ _).run s).1.map embed,
          ((Source.EM.lift v.asVal : Source.EM E Γ _).run s).2) =
          (v.asVal.map embed, s)
        cases hv : v.asVal <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
