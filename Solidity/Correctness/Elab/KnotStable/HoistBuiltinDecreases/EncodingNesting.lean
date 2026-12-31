import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Bounds

/-!
# Encoded types nest loops without bound

The encoder of a value at an ABI type writes one loop per array level. The type
is read from the context, so the call `abi.encode(x)` and its scope stay fixed
while the loops deepen. No potential on natural numbers that also descends into
loop bodies is therefore below one cutoff for the encoder of every type
(`encoding_unbounded`). The production reading of a type, `AbiTy.of`, is
`partial`: the kernel cannot restrict the types it returns, and this file does
not claim which state returns a given one. The descent into a loop body is a
hypothesis on the potential: production first lowers the loop (`lowerLoops`),
a step not modelled here. It defines no `rankV3` and proves no
part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics

variable [FreshNames]

/-- `x` succeeds from every state, with a value satisfying `Q`. -/
def Always {β : Type} (x : ElabM β) (Q : β → Prop) : Prop :=
  ∀ sc st m, ∃ v st' m', x sc st m = .ok ((v, st'), m') ∧ Q v

omit [FreshNames] in
theorem Always.pure {β : Type} {Q : β → Prop} {v : β} (h : Q v) :
    Always (Pure.pure v : ElabM β) Q := fun _ st m => ⟨v, st, m, rfl, h⟩

omit [FreshNames] in
theorem Always.bind {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {Q : β → Prop}
    {S : γ → Prop} (hx : Always x Q) (hf : ∀ v, Q v → Always (f v) S) :
    Always (x >>= f) S := by
  intro sc st m
  obtain ⟨v, st', m', h, q⟩ := hx sc st m
  obtain ⟨w, st'', m'', h', s⟩ := hf v q sc st' m'
  refine ⟨w, st'', m'', ?_, s⟩
  change (x sc st m >>= fun r => f r.1.1 sc r.1.2 r.2) = _
  rw [h]
  exact h'

theorem fresh_always : Always abiFresh fun _ => True :=
  fun _ st m => ⟨_, (st.1, st.2 + 1), m, rfl, trivial⟩

/-- `uint256` under `n` dynamic arrays. -/
def nestedArray : Nat → AbiTy
  | 0 => .val (.uint 256)
  | n + 1 => .arr (nestedArray n)

/-- A statement holding `n` loops, each in the body of the one before. -/
inductive LoopNest : Nat → RawStmt → Prop
  | zero (s : RawStmt) : LoopNest 0 s
  | succ {n : Nat} {s : RawStmt} {body : List RawStmt} (a : RawLoopSpec) (c : RawExpr)
      (hs : s ∈ body) (h : LoopNest n s) : LoopNest (n + 1) (.whileLoop a c body)

omit [FreshNames] in
theorem Always.done {β : Type} (v : β) : Always (Pure.pure v : ElabM β) fun _ => True :=
  .pure trivial

theorem size_always (n : Nat) (v : RawExpr) :
    Always (abiSizeGen (nestedArray n) v) fun _ => True := by
  induction n generalizing v with
  | zero =>
    rw [nestedArray, abiSizeGen.eq_def]
    dsimp only
    split <;> exact .done _
  | succ n ih =>
    rw [nestedArray, abiSizeGen.eq_def]
    dsimp only
    split
    · exact .done _
    split
    · exact .done _
    rw [abiSeqSizeGen.eq_def]
    refine (Always.done PUnit.unit).bind fun _ _ => ?_
    refine .bind (Q := fun _ => True) ?_ fun _ _ => .done _
    exact fresh_always.bind fun _ _ => fresh_always.bind fun _ _ =>
      (ih _).bind fun _ _ => .done _

/-- Writing a value under `n` arrays emits a statement with `n` nested loops. -/
theorem write_nest (r : String) (n : Nat) (v : RawExpr) (p : String) :
    Always (abiWriteGen r (nestedArray n) v p) fun ss => ∃ s ∈ ss, LoopNest n s := by
  induction n generalizing v p with
  | zero =>
    rw [nestedArray, abiWriteGen_eq]
    exact fresh_always.bind fun _ _ => .pure ⟨_, List.mem_cons_self, .zero _⟩
  | succ n ih =>
    rw [nestedArray, abiWriteGen_eq]
    refine fresh_always.bind fun _ _ => fresh_always.bind fun _ _ => ?_
    refine .bind (Q := fun ss => ∃ s ∈ ss, LoopNest (n + 1) s) ?_ fun _ ⟨s, hs, h⟩ =>
      .pure ⟨s, List.mem_append_right _ hs, h⟩
    rw [abiSeqWriteGen_eq]
    refine fresh_always.bind fun _ _ => fresh_always.bind fun _ _ => ?_
    dsimp only
    split
    · exact (ih _ _).bind fun _ ⟨s, hs, h⟩ => .pure
        ⟨_, .tail _ (.head _), .succ _ _ (s := s) (by simp [hs]) h⟩
    · exact (Always.done PUnit.unit).bind fun _ _ => fresh_always.bind fun _ _ =>
        fresh_always.bind fun _ _ => (ih _ _).bind fun _ ⟨s, hs, h⟩ =>
          (size_always n _).bind fun _ _ => .pure
            ⟨_, .tail _ (.tail _ (.head _)), .succ _ _ (s := s) (by simp [hs]) h⟩

/-- The argument tuple `(x)` of an encoding, at `x`'s type under `n` arrays. -/
theorem tuple_nest (r : String) (n : Nat) (v : RawExpr) (p : String) :
    Always (abiTupleWriteGen r [(nestedArray n, v)] p) fun ss => ∃ s ∈ ss, LoopNest n s := by
  rw [abiTupleWriteGen.eq_def]
  refine fresh_always.bind fun _ _ => ?_
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc]
  refine fresh_always.bind fun _ _ => ?_
  split
  · simp only [bind_assoc]
    exact fresh_always.bind fun _ _ => (size_always n v).bind fun _ _ =>
      (write_nest r n v _).bind fun _ ⟨s, hs, h⟩ => .pure ⟨s, by simp [hs], h⟩
  · simp only [bind_assoc]
    exact (write_nest r n v _).bind fun _ ⟨s, hs, h⟩ => .pure ⟨s, by simp [hs], h⟩

omit [FreshNames] in
theorem nest_le {p : Potential} {sc : ElabScope}
    (loop : ∀ a c body, ∀ s ∈ body, p (.stmt s) sc < p (.stmt (.whileLoop a c body)) sc)
    {n : Nat} {s : RawStmt} (h : LoopNest n s) : n ≤ p (.stmt s) sc := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ a c hs _ ih => exact Nat.lt_of_le_of_lt ih (loop a c _ _ hs)

/-- No natural-number potential that descends from every loop to its body (`loop`,
which the bounds do not ask) puts the statements encoding `v` below one cutoff at
every type, whatever the cutoff, such as the call's own. This is about the encoder's
writer over all `AbiTy`, not the types `AbiTy.of` returns. -/
theorem encoding_unbounded {p : Potential} {sc : ElabScope}
    (loop : ∀ a c body, ∀ s ∈ body, p (.stmt s) sc < p (.stmt (.whileLoop a c body)) sc)
    (r q : String) (v : RawExpr) (cutoff : Nat) :
    ¬∀ (t : AbiTy) st m ss st' m',
      abiTupleWriteGen r [(t, v)] q sc st m = .ok ((ss, st'), m') →
      ∀ s ∈ ss, p (.stmt s) sc < cutoff := fun below => by
  obtain ⟨ss, st', m', run, s, hs, nest⟩ := tuple_nest r cutoff v q sc ([], 0) {}
  exact Nat.lt_irrefl _
    (Nat.lt_of_le_of_lt (nest_le loop nest) (below _ _ _ _ _ _ run s hs))

end Solidity.ElabAgree.HoistBuiltinDecreases
