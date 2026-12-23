import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Reached sites lie on every trace, and a compositional bound on one trace.
`DecodeReached` quantifies over all traces of a producer; `reached_mem` reduces
it to a single trace, which `Sat` builds with a site bound and an output bound. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof
variable {C : Contract} {β γ : Type}

private theorem bind_apply (x : ElabM β) (f : β → ElabM γ) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (x >>= f) sc st memo = (x sc st memo).bind fun r => f r.1.1 sc r.1.2 r.2 := rfl

open Classical in
/-- `k`, failing with `err` at exactly the recorded invocation `site`. -/
private noncomputable def failAt (k : DecodeKnot C) (site : DecodeSite) (err : String) :
    DecodeKnot C := fun i sc st memo =>
  if (⟨i, sc, st, memo⟩ : DecodeSite) = site then .error err else k i sc st memo

/-- Off its trace a failing invocation changes nothing; on it, without handlers,
the failure is the producer's result. -/
private theorem failAt_run {k : DecodeKnot C} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : DecodeTrace C k F sc st memo sites) (site : DecodeSite) (err : String) :
    (site ∉ sites → F (failAt k site err) sc st memo = F k sc st memo) ∧
      (site ∈ sites → F (failAt k site err) sc st memo = .error err) := by
  induction trace with
  | constant => exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | call i sc st memo =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact if_neg fun same => h (List.mem_singleton.mpr same.symm)
    · exact if_pos (List.mem_singleton.mp h).symm
  | @bindError β γ F G sc st memo es e prior failed ih =>
    dsimp only
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [bind_apply, bind_apply, ih.1 h, failed]; rfl
    · rw [bind_apply, ih.2 h]; rfl
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
    dsimp only
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [bind_apply, bind_apply, ihPrefix.1 fun m => h (List.mem_append_left _ m), returned]
      exact ihSuffix.1 fun m => h (List.mem_append_right _ m)
    · by_cases early : site ∈ es
      · rw [bind_apply, ihPrefix.2 early]; rfl
      · rw [bind_apply, ihPrefix.1 early, returned]
        exact ihSuffix.2 ((List.mem_append.mp h).resolve_left early)
  | reader f inner ih => exact ih

/-- All traces of one producer from one complete state visit the same sites. -/
theorem reached_mem {k : DecodeKnot C} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : DecodeTrace C k F sc st memo sites) {site : DecodeSite}
    (reached : DecodeReached k F sc st memo site) : site ∈ sites := by
  obtain ⟨others, other, mem⟩ := reached
  apply Classical.byContradiction
  intro off
  have same (err : String) : F k sc st memo = .error err :=
    ((failAt_run trace site err).1 off).symm.trans ((failAt_run other site err).2 mem)
  have absurd := Except.error.inj ((same "a").symm.trans (same "b"))
  exact (by decide : ("a" : String) ≠ "b") absurd

/-- From every state, `F` has a trace whose sites meet `Q`, and every successful
result meets `P`. The reader stays fixed, as it does in the structural arms. -/
def Sat (k : DecodeKnot C) (sc : ElabScope) (Q : DecodeSite → Prop)
    (F : DecodeKnot C → ElabM β) (P : β → Prop) : Prop :=
  ∀ st memo, ∃ sites, DecodeTrace C k F sc st memo sites ∧ (∀ site ∈ sites, Q site) ∧
    ∀ out st' memo', F k sc st memo = .ok ((out, st'), memo') → P out

namespace Sat
variable {k : DecodeKnot C} {sc : ElabScope} {Q : DecodeSite → Prop}

theorem const {op : ElabM β} {P : β → Prop} (h : Obs op P) : Sat k sc Q (fun _ => op) P :=
  fun st memo => ⟨[], .constant op sc st memo, by simp, h sc st memo⟩

theorem call {i : ElabV2.Call} {P : ElabV2.Call.Res C i → Prop}
    (site : ∀ st memo, Q ⟨i, sc, st, memo⟩)
    (result : ∀ st memo out st' memo', k i sc st memo = .ok ((out, st'), memo') → P out) :
    Sat k sc Q (fun K => K i) P :=
  fun st memo => ⟨_, .call i sc st memo,
    fun _ h => List.mem_singleton.mp h ▸ site st memo, result st memo⟩

theorem bind {F : DecodeKnot C → ElabM β} {G : DecodeKnot C → β → ElabM γ}
    {P : β → Prop} {R : γ → Prop} (first : Sat k sc Q F P)
    (next : ∀ v, P v → Sat k sc Q (fun K => G K v) R) :
    Sat k sc Q (fun K => F K >>= G K) R := by
  intro st memo
  obtain ⟨es, traced, sites, post⟩ := first st memo
  have run (out st' memo') (h : (F k >>= G k) sc st memo = .ok ((out, st'), memo')) :
      ∃ v s m, F k sc st memo = .ok ((v, s), m) ∧ G k v sc s m = .ok ((out, st'), memo') := by
    rw [bind_apply] at h
    cases hf : F k sc st memo with
    | error err => rw [hf] at h; cases h
    | ok r => rw [hf] at h; exact ⟨r.1.1, r.1.2, r.2, rfl, h⟩
  cases hf : F k sc st memo with
  | error err =>
    refine ⟨es, .bindError traced hf, sites, fun out st' memo' h => ?_⟩
    obtain ⟨v, s, m, hv, _⟩ := run out st' memo' h
    cases hf.symm.trans hv
  | ok r =>
    obtain ⟨⟨v, s⟩, m⟩ := r
    obtain ⟨fs, traced', sites', post'⟩ := next v (post v s m hf) s m
    refine ⟨es ++ fs, .bindOk traced hf traced', fun site h => ?_, fun out st' memo' h => ?_⟩
    · exact (List.mem_append.mp h).elim (sites site) (sites' site)
    · obtain ⟨v', s', m', hv, hg⟩ := run out st' memo' h
      cases hf.symm.trans hv
      exact post' out st' memo' hg

/-- A stage without callbacks whose result needs no bound. -/
theorem skip {op : ElabM β} {G : DecodeKnot C → β → ElabM γ} {R : γ → Prop}
    (next : ∀ v, Sat k sc Q (fun K => G K v) R) : Sat k sc Q (fun K => op >>= G K) R :=
  bind (P := fun _ => True) (const fun _ _ _ _ _ _ _ => trivial) fun v _ => next v

theorem mono {F : DecodeKnot C → ElabM β} {Q' : DecodeSite → Prop} {P P' : β → Prop}
    (h : Sat k sc Q F P) (sites : ∀ site, Q site → Q' site) (post : ∀ v, P v → P' v) :
    Sat k sc Q' F P' := fun st memo =>
  let ⟨es, traced, hs, hp⟩ := h st memo
  ⟨es, traced, fun s m => sites s (hs s m), fun o s m r => post o (hp o s m r)⟩

/-- Split the outer guard only, keeping matches inside its condition closed. -/
theorem cond {p : Prop} [Decidable p] {F G : DecodeKnot C → ElabM β} {P : β → Prop}
    (yes : p → Sat k sc Q F P) (no : ¬p → Sat k sc Q G P) :
    Sat k sc Q (fun K => if p then F K else G K) P := by
  by_cases h : p
  · simpa only [if_pos h] using yes h
  · simpa only [if_neg h] using no h

theorem stmts {ss : List RawStmt} (site : ∀ s ∈ ss, ∀ st memo, Q ⟨.stmt s, sc, st, memo⟩) :
    Sat k sc Q (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) (fun _ => True) := by
  induction ss with
  | nil => exact const fun _ _ _ _ _ _ _ => trivial
  | cons s ss ih =>
    exact bind (P := fun _ => True) (call (site s List.mem_cons_self) fun _ _ _ _ _ _ => trivial)
      fun _ _ => bind (ih fun t h => site t (List.mem_cons_of_mem _ h))
        fun _ _ => const fun _ _ _ _ _ _ _ => trivial

/-- A bounded canonical trace bounds every reached site. -/
theorem reached {F : DecodeKnot C → ElabM β} {P : β → Prop} (h : Sat k sc Q F P)
    {st memo} {site : DecodeSite} (at_site : DecodeReached k F sc st memo site) : Q site :=
  let ⟨_, traced, sites, _⟩ := h st memo
  sites site (reached_mem traced at_site)

end Sat
end Solidity.ElabAgree.HoistStructuralDecreases
