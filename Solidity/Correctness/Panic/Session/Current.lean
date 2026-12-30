import Solidity.Correctness.Panic.Session.Iterate

/-!
# The iteration is the current one

`iterate` with the current step and deployment gives the current `runOf` (`iterate_current`): the
same prefix, worlds and frames at every bound. So the run of `Session/Machine.lean` differs from
the current one only in its step and its deployment. This says nothing of preimages, nor of
`Boundary`, which is stated through `At` and not through the current `Stands`.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession
open Solidity.ContractWorld (World)

variable {contracts : List Contract}
  {entry : (k : Fin contracts.length) → Bytes → Option (ContractWorld.Entry contracts[k] Bytes)}
  {F : Fixed} {wire : Wire} {r : Bound} {e : SessionEnv} {deploy : StepOut (catalog contracts)}
  {start : SessionWorld contracts}

/-- From a boundary on, the iteration of the current step is `go`. -/
theorem At.go : ∀ (j : Nat) {h : List Event} {n : Nat} {w : World (catalog contracts)},
    At e (step entry F wire r e) deploy start h n w →
    let ρ := (iterate e (step entry F wire r e) deploy start n).run
    let rest := go entry F wire r e h n w j
    (iterate e (step entry F wire r e) deploy start (n + j)).run =
      ⟨rest.pfx, ρ.worlds ++ rest.worlds, ρ.frames ++ rest.frames⟩
  | 0, h, n, w, b => by
    have final := (iterate_final (e := e) (step := step entry F wire r e) (deploy := deploy)
      (start := start) n).2 (by rw [b.1]; exact Option.some_ne_none _)
    rw [go_zero, Nat.add_zero, ← b.2, ← final]; simp only [List.append_nil]
  | j + 1, h, n, w, b => by
    have lt : n < n + (j + 1) := by omega
    cases next : e.requests h n with
    | none => rw [b.idle next lt, go_idle next]; simp only [List.append_nil]
    | some a =>
      cases stop : (step entry F wire r e h n w a).stops with
      | true => rw [b.stops next stop lt, go_stops next stop]; simp only [List.append_nil]
      | false =>
        rw [show n + (j + 1) = n + 1 + j by omega, At.go j (b.next next stop).1, b.succ next,
          extend, stop, go_step next stop]
        simp only [Bool.false_eq_true, if_false, Run.after, List.append_assoc, List.singleton_append]

/-- **The iteration of the current step and deployment is the current run**, at every bound. -/
theorem iterate_current (x : Start) :
    (iterate e (step x.code.entry F Semantics.IntrinsicSession.wire r e)
      (Semantics.IntrinsicSession.deploy x.code.main x.code.roles x.code.ctor F
        Semantics.IntrinsicSession.wire r e) x.world r.horizon).run = runOf F x e r := by
  obtain ⟨code, _ | w⟩ := x
  · rw [runOf]
    cases stop : (Semantics.IntrinsicSession.deploy code.main code.roles code.ctor F
        Semantics.IntrinsicSession.wire r e).stops with
    | true =>
      rw [run_fresh_stops stop, iterate_ended (k := 0) _ (Nat.zero_le _)] <;>
        simp only [iterate, extend, stop, if_true, List.nil_append]
    | false =>
      have b : At e (step code.entry F Semantics.IntrinsicSession.wire r e)
          (Semantics.IntrinsicSession.deploy code.main code.roles code.ctor F
            Semantics.IntrinsicSession.wire r e) .fresh _ 0 _ :=
        ⟨by simp only [iterate, extend, stop, Bool.false_eq_true, if_false]; rfl, rfl⟩
      have run := b.go r.horizon
      rw [Nat.zero_add] at run
      rw [run_fresh stop, run]
      simp only [iterate, extend, stop, Bool.false_eq_true, if_false, List.nil_append, Run.after,
        List.singleton_append]
  · have run := At.go (deploy := Semantics.IntrinsicSession.deploy code.main code.roles code.ctor F
      Semantics.IntrinsicSession.wire r e) r.horizon (start := .boundary w)
      (entry := code.entry) (F := F) (wire := Semantics.IntrinsicSession.wire) (e := e) (r := r)
      (h := []) (n := 0) (w := w) ⟨rfl, rfl⟩
    rw [Nat.zero_add] at run
    exact run

end Solidity.Correctness.Panic.Session
