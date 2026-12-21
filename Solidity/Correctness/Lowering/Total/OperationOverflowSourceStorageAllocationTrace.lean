import Solidity.Backend.MemoryCopies.SourceStorageFrames

/-! Concrete ordinary-Source allocation witnesses, including failed traversals.
These witnesses describe actual runs; they are not staged execution inputs. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowAllocation
open Solidity.Backend.MemoryCopies

abbrev Objects (D : Source.Layout) := List (Σ τ, Source.Data D τ)

/-- Replay ordered, typed objects using the original allocation primitive. -/
def replay (heap : Source.Heap D) : Objects D → Source.Heap D
  | [] => heap
  | object :: rest => replay (heap.alloc object).1 rest

theorem replay_append (heap : Source.Heap D) (xs ys : Objects D) :
    replay heap (xs ++ ys) = replay (replay heap xs) ys := by
  induction xs generalizing heap with
  | nil => rfl
  | cons x xs ih => exact ih (heap.alloc x).1

theorem replay_next (heap : Source.Heap D) (xs : Objects D) :
    (replay heap xs).next = heap.next + xs.length := by
  induction xs generalizing heap with
  | nil => rfl
  | cons x xs ih =>
    rw [replay, ih]
    change heap.next + 1 + xs.length = heap.next + (xs.length + 1)
    omega

/-- No success premise: the witness is for the actual reached heap. -/
def Traced {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (operation : Source.EM E Γ α) : Prop :=
  ∀ before, ∃ objects, replay before.2.heap objects = (operation.run before).2.2.heap

namespace Traced
variable {E : Source.Env} {Γ : Source.RCtx} {α β : Type}

theorem pure' (value : α) : Traced (pure value : Source.EM E Γ α) :=
  fun _ => ⟨[], rfl⟩

theorem halt (reason : Source.Halt) : Traced (Source.EM.halt reason : Source.EM E Γ α) :=
  fun _ => ⟨[], rfl⟩

theorem bind {operation : Source.EM E Γ α} {next : α → Source.EM E Γ β}
    (first : Traced operation) (rest : ∀ value, Traced (next value)) :
    Traced (operation >>= next) := by
  intro before
  rw [Source.Hoare.run_bind]
  obtain ⟨xs, hx⟩ := first before
  rcases execution : operation.run before with ⟨outcome, reached⟩
  rw [execution] at hx
  cases outcome with
  | error reason => exact ⟨xs, hx⟩
  | ok value =>
    obtain ⟨ys, hy⟩ := rest value reached
    exact ⟨xs ++ ys, by rw [replay_append, hx]; exact hy⟩

theorem st : Traced (Source.EM.st : Source.EM E Γ (Source.St E)) :=
  fun _ => ⟨[], rfl⟩

theorem alloc {τ : Source.STy} (data : Source.Data E.layout τ) :
    Traced (Source.alloc (E := E) (Γ := Γ) data) :=
  fun _ => ⟨[⟨τ, data⟩], rfl⟩

theorem allocRef {τ : Source.STy} (data : Source.Data E.layout τ) :
    Traced (Source.allocRef (E := E) (Γ := Γ) data) := by
  unfold Source.allocRef
  apply bind (alloc data)
  intro address
  split
  · exact pure' _
  · exact halt _

theorem readCell (frame : Source.Fr) (path : Source.SPath) :
    Traced (Source.readCell (E := E) (Γ := Γ) frame path) := by
  unfold Source.readCell
  apply bind st
  intro state
  split
  · dsimp only
    split
    · exact pure' _
    · exact halt _
  · dsimp only
    split
    · exact pure' _
    · exact halt _

theorem readAt (frame : Source.Fr) (path : Source.SPath) (τ : Source.STy) :
    Traced (Source.readAt (E := E) (Γ := Γ) frame path τ) := by
  unfold Source.readAt
  apply bind (readCell frame path)
  intro value
  split
  · exact pure' _
  · exact halt _

theorem readLen (frame : Source.Fr) (path : Source.SPath) :
    Traced (Source.readLen (E := E) (Γ := Γ) frame path) := by
  unfold Source.readLen
  apply bind (readAt frame path (.int .u256))
  intro value
  cases value with
  | int integer bound => exact pure' _
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

end Traced

open Traced
variable {E : Source.Env} {Γ : Source.RCtx}

mutual

theorem loadMem_traced (frame : Source.Fr) : ∀ (fuel : Nat) (τ : Source.STy) (path : Source.SPath),
    Traced (Source.loadMem (E := E) (Γ := Γ) frame fuel τ path)
  | 0, _, _ => halt _
  | fuel + 1, τ, path => by
    simp only [Source.loadMem]
    split
    · exact bind (readLen frame path) (fun length =>
        bind (loadBytes_traced frame fuel path 0 length) (fun _ => pure' _))
    · exact bind (readLen frame path) (fun length =>
        bind (loadBytes_traced frame fuel path 0 length) (fun _ => pure' _))
    · exact bind (readLen frame path) (fun length =>
        bind (loadElems_traced frame fuel _ path 0 length) (fun _ => pure' _))
    · exact bind (loadElems_traced frame fuel _ path 0 _) (fun _ => pure' _)
    · exact bind (loadFields_traced frame fuel _ path 0) (fun _ => pure' _)
    · exact halt _
    · exact bind (readAt frame path _) (fun _ => pure' _)

theorem loadElem_traced (frame : Source.Fr) : ∀ (fuel : Nat) (τ : Source.STy) (path : Source.SPath),
    Traced (Source.loadElem (E := E) (Γ := Γ) frame fuel τ path)
  | 0, _, _ => halt _
  | fuel + 1, τ, path => by
    simp only [Source.loadElem]
    split
    · exact bind (loadMem_traced frame fuel τ path) (fun data => allocRef data)
    · exact readAt frame path τ

theorem loadElems_traced (frame : Source.Fr) :
    ∀ (fuel : Nat) (τ : Source.STy) (path : Source.SPath) (index length : Nat),
    Traced (Source.loadElems (E := E) (Γ := Γ) frame fuel τ path index length)
  | 0, _, _, _, length => by cases length <;> exact halt _
  | _ + 1, _, _, _, 0 => pure' _
  | fuel + 1, τ, path, index, length + 1 =>
    bind (loadElem_traced frame fuel τ _) (fun _ =>
      bind (loadElems_traced frame fuel τ path (index + 1) length) (fun _ => pure' _))

theorem loadFields_traced (frame : Source.Fr) :
    ∀ (fuel : Nat) (types : List Source.STy) (path : Source.SPath) (index : Nat),
    Traced (Source.loadFields (E := E) (Γ := Γ) frame fuel types path index)
  | 0, types, _, _ => by cases types <;> exact halt _
  | _ + 1, [], _, _ => pure' _
  | fuel + 1, τ :: types, path, index =>
    bind (loadElem_traced frame fuel τ _) (fun _ =>
      bind (loadFields_traced frame fuel types path (index + 1)) (fun _ => pure' _))

theorem loadBytes_traced (frame : Source.Fr) :
    ∀ (fuel : Nat) (path : Source.SPath) (index length : Nat),
    Traced (Source.loadBytes (E := E) (Γ := Γ) frame fuel path index length)
  | 0, _, _, length => by cases length <;> exact halt _
  | _ + 1, _, _, 0 => pure' _
  | fuel + 1, path, index, length + 1 => by
    apply bind (readAt frame (path.go (.index index)) (.fixedBytes 1 (by decide)))
    intro value
    cases value with
    | fixedBytes bytes bound =>
      exact bind (loadBytes_traced frame fuel path (index + 1) length) (fun _ => pure' _)
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

end


end Solidity.Correctness.Lowering.Total.OperationOverflowAllocation
