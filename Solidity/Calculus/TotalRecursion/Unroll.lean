import Solidity.Calculus.TotalRecursion.Basic

/-!
# Induction over a group's unrolling

A tuple smaller in the lexicographic order is smaller in `weight`, so a
property indexed by the frames left (`P i m`: "with `m` frames left") passes
from the bottom frame to a call of a group (`RecGroup.unroll_induct`).  It is
stated of two unrollings on different bottom frames at once.
-/

namespace Solidity.TotalRecursion

open LoopMetrics (NatTuple)

variable {C : Contract}

theorem weight_lt_size : {n : Nat} → {b v : NatTuple n} → InBox b v → weight b v < size b
  | 0, _, _, _ => Nat.one_pos
  | n + 1, b, v, h => by
    have ih := weight_lt_size h.2
    have hm : (v.1 + 1) * size b.2 ≤ b.1 * size b.2 := Nat.mul_le_mul_right _ h.1
    simp only [weight, size]
    rw [Nat.add_mul] at hm
    omega

/-- The order of the tuples within the bound is their weights'. -/
theorem weight_lt : {n : Nat} → {b v w : NatTuple n} → InBox b v → NatTuple.Lt v w →
    weight b v < weight b w
  | 0, _, _, _, _, h => h.elim
  | n + 1, b, (v, vs), (w, ws), hv, h => by
    simp only [weight]
    cases h with
    | left _ _ h =>
      have ih : weight b.2 vs < size b.2 := weight_lt_size hv.2
      have hm : (v + 1) * size b.2 ≤ w * size b.2 := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul] at hm
      omega
    | right _ h => exact Nat.add_lt_add_left (weight_lt hv.2 h) _

namespace RecGroup

variable {ι : Type} {n : Nat} {F : RecGroup C ι n} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Two open functions' frames below, related: as many frames left, and `P`. -/
def OpenRel (F : RecGroup C ι n) (P : (i : ι) → F.Body i → F.Body i → Prop) (i : ι) :
    Option (Nat × (Unit → F.Body i)) → Option (Nat × (Unit → F.Body i)) → Prop
  | none, none => True
  | some r, some r' => r.1 = r'.1 ∧ P i (r.2 ()) (r'.2 ())
  | _, _ => False

/-- **Induction over the unrolling of a group**, on two bottom frames: `P i m`
of a frame of `i` with `m` frames left above the bottom one. -/
theorem unroll_induct {base base' : (j : ι) → F.Body j} {D : Nat}
    (P : (i : ι) → Nat → F.Body i → F.Body i → Prop)
    (h0 : ∀ i, P i 0 (base i) (base' i))
    (mono : ∀ {i m m' b b'}, m ≤ m' → P i m' b b' → P i m b b')
    (step : ∀ i m d (t t' : (j : ι) → Unit → F.Body j), (∀ j, P j m (t j ()) (t' j ())) →
      P i (m + 1) (F.body i d t) (F.body i d t')) (i : ι) :
    P i D (F.bodyOn base D i ()) (F.bodyOn base' D i ()) := by
  have key : ∀ (k : Nat) (op op' : F.Open) (m : Nat) (closed : List ι), closed.length ≤ k →
      (∀ j, op j = none → j ∈ closed) → m ≤ D →
      (∀ j, F.OpenRel (fun j => P j m) j (op j) (op' j)) →
      ∀ j, (F.unroll base D k op j).1 = (F.unroll base' D k op' j).1 ∧
        P j m ((F.unroll base D k op j).2 ()) ((F.unroll base' D k op' j).2 ()) := by
    intro k
    induction k with
    | zero =>
      intro op op' m closed hk hc _ hr j
      have hj := hr j
      cases h : op j with
      | none =>
        have := hc j h
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)] at this
        cases this
      | some r =>
        cases h' : op' j with
        | none => rw [h, h'] at hj; exact hj.elim
        | some r' => rw [h, h'] at hj; simpa only [unroll, h, h', Option.getD_some] using hj
    | succ k ih =>
      intro op op' m closed hk hc hm hr j
      have hj := hr j
      cases h : op j with
      | some r =>
        cases h' : op' j with
        | none => rw [h, h'] at hj; exact hj.elim
        | some r' => rw [h, h'] at hj; simpa only [unroll, h, h', Option.getD_some] using hj
      | none =>
        cases h' : op' j with
        | some r' => rw [h, h'] at hj; exact hj.elim
        | none =>
          simp only [unroll, h, h', Option.getD_none, true_and]
          have frames : ∀ e, P j (min e m)
              (recUnroll (base j) (fun n t => F.body j
                (fun i => (F.unroll base D k (F.push op j (n, t)) i).1)
                (fun i => (F.unroll base D k (F.push op j (n, t)) i).2)) e)
              (recUnroll (base' j) (fun n t => F.body j
                (fun i => (F.unroll base' D k (F.push op' j (n, t)) i).1)
                (fun i => (F.unroll base' D k (F.push op' j (n, t)) i).2)) e) := by
            intro e
            induction e with
            | zero => exact mono (Nat.min_le_left _ _) (h0 j)
            | succ e ihe =>
              have hin := hc j h
              have hopen := ih (F.push op j (e, fun _ => recUnroll (base j) (fun n t => F.body j
                  (fun i => (F.unroll base D k (F.push op j (n, t)) i).1)
                  (fun i => (F.unroll base D k (F.push op j (n, t)) i).2)) e))
                (F.push op' j (e, fun _ => recUnroll (base' j) (fun n t => F.body j
                  (fun i => (F.unroll base' D k (F.push op' j (n, t)) i).1)
                  (fun i => (F.unroll base' D k (F.push op' j (n, t)) i).2)) e))
                (min e m) (closed.erase j)
                (by rw [List.length_erase_of_mem hin]; omega)
                (fun l hl => by
                  unfold RecGroup.push at hl
                  split at hl
                  · cases hl
                  · rename_i hne
                    exact (List.mem_erase_of_ne (Ne.symm hne)).2 (hc l hl))
                (by omega)
                (fun l => by
                  unfold RecGroup.push
                  by_cases hl : j = l
                  · subst hl
                    simp only [dite_true]
                    exact ⟨rfl, ihe⟩
                  · simp only [hl, dite_false]
                    have hlr := hr l
                    revert hlr
                    cases op l <;> cases op' l <;> intro hlr
                    · trivial
                    · exact hlr.elim
                    · exact hlr.elim
                    · exact ⟨hlr.1, mono (Nat.min_le_right _ _) hlr.2⟩)
              have hd := funext fun l => (hopen l).1
              have := fun d => step j (min e m) d _ _ fun l => (hopen l).2
              refine mono (m' := min e m + 1) (by omega) ?_
              simp only [recUnroll]
              rw [← hd]
              exact this _
          have := frames D
          rwa [Nat.min_eq_right hm] at this
  exact (key F.funs.length (fun _ => none) (fun _ => none) D F.funs (Nat.le_refl _)
    (fun j _ => F.complete j) (Nat.le_refl _) (fun _ => trivial) i).2

end RecGroup

end Solidity.TotalRecursion
