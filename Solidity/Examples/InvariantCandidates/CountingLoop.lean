import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-! The invariant of a counting loop, found by the candidate filter:

```solidity
i = 0; twice = 0; n = 3;
while (i < n) { i = i + 1; twice = twice + 2; }
```

Of the candidates `i <= n`, `twice == 2 * i`, `twice == i` and `i == 0` the
filter keeps the first two (`kept_two`). All four hold at entry; the last two
fail after the first turn (`third_fails`, `fourth_fails`). The kept conjunction
is inductive by the plan goal (`kept_inductive`), and the soundness of
`whileInvariantBox` takes it from there to `twice == 2 * n` at exit (`exit`).
Without `i <= n` the entry and body parts still hold (`weak_inductive`), the
exit part is false (`weak_exit_refuted`).

Overflow: `+` and `*` are checked. The box needs no bound on `n`: a turn that
overflows reverts, and an equation holds only where `2 * i` is defined.
Under the guard and `twice == 2 * i`, `2 * n < 2 ^ 256` suffices for a turn to
end normally (`body_ends`); without it `J` and the guard admit a revert
(`body_overflows`). -/
namespace Solidity.Examples.InvariantCandidates.CountingLoop

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def Counting : Contract := contract!{ uint i; uint n; uint twice; }

local instance : InContract := ⟨Counting⟩

/-! ### Candidates and system -/

def sv (r : String) (h : Counting.rootType r = some (.prim .uint) := by rfl) :
    Tm Counting [] (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root r h))

def lit (n : Nat) (h : PrimTy.uint.inRange (n : Int) = true := by decide) :
    Tm Counting [] (.val .uint) :=
  .app0 (.lit ⟨n, h⟩)

/-- `a op b` holds, for a comparison `op`. -/
def cmp (op : BinOp) (a b : Tm Counting [] (.val .uint)) (h : op.accepts .uint = true := by rfl)
    (hr : op.ret .uint = .bool := by rfl) : Spec Counting [] :=
  .eq (p := .bool) (hr ▸ .app2 (.binop op h) a b) (.app0 (.lit (p := .bool) true))

/-- `2 * a`, checked. -/
def dbl (a : Tm Counting [] (.val .uint)) : Tm Counting [] (.val .uint) :=
  .app2 (.binop .mul (p := .uint) rfl) (lit 2) a

def guard : Spec Counting [] := cmp .lt (sv "i") (sv "n")

def cs : List (Spec Counting []) :=
  [cmp .le (sv "i") (sv "n"), .eq (sv "twice") (dbl (sv "i")), .eq (sv "twice") (sv "i"),
   .eq (sv "i") (lit 0)]

def entry : Prog Counting [] [] := sol{ i = 0; twice = 0; n = 3; }

def body : Prog Counting [] [] := sol{ i = i + 1; twice = twice + 2; }

def S : System Counting := .ofLoop entry body guard

/-! ### The oracle: six derivations, the other obligations by weakening -/

local macro "obligation" : tactic => `(tactic| (
  apply Proves.valid (R := .all)
  simp only [cs, cand, List.getD, sv, lit, cmp, dbl, guard, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

/-- `i = 0; twice = 0; n = 3;` establishes each candidate. -/
theorem entry_le : Spec.Valid (.box entry (cand cs 0)) := by obligation
theorem entry_dbl : Spec.Valid (.box entry (cand cs 1)) := by obligation
theorem entry_same : Spec.Valid (.box entry (cand cs 2)) := by obligation
theorem entry_zero : Spec.Valid (.box entry (cand cs 3)) := by obligation

/-- The guard alone gives `i + 1 <= n`. -/
theorem body_le : Spec.Valid (.imp guard (.box body (cand cs 0))) := by obligation

/-- `twice == 2 * i` is kept with no bound on `i`: an overflow reverts. -/
theorem body_dbl : Spec.Valid (.imp (cand cs 1) (.box body (cand cs 1))) := by obligation

/-- A stronger precondition. -/
theorem weaken {p q φ : Spec Counting []} (h : Spec.Valid (.imp q φ)) (hpq : ∀ σ, p.sat σ → q.sat σ) :
    Spec.Valid (.imp p φ) :=
  fun σ hp => h σ (hpq σ hp)

/-- The first two candidates at entry and in rounds 1 and 2, the last two at
entry only. -/
def proved : List Ob :=
  [.establish 0 0, .establish 0 1, .establish 0 2, .establish 0 3,
   .preserve 0 [0, 1, 2, 3] 0, .preserve 0 [0, 1, 2, 3] 1,
   .preserve 0 [0, 1] 0, .preserve 0 [0, 1] 1]

def O : Oracle Spec.Valid S cs :=
  .certified proved (by
    intro o ho
    simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun σ _ => entry_le σ
    · exact fun σ _ => entry_dbl σ
    · exact fun σ _ => entry_same σ
    · exact fun σ _ => entry_zero σ
    · exact weaken body_le fun _ h => h.1
    · exact weaken body_dbl fun _ h => h.2.2.1
    · exact weaken body_le fun _ h => h.1
    · exact weaken body_dbl fun _ h => h.2.2)

example : failures O [0, 1, 2, 3] = [.preserve 0 [0, 1, 2, 3] 2, .preserve 0 [0, 1, 2, 3] 3] := by
  decide +kernel
example : failures O [0, 1] = [] := by decide +kernel

theorem kept_two : filter O 2 = some [0, 1] := by decide +kernel

/-! ### The two dropped candidates are false after the first turn -/

/-- The state with the given `i`, `n` and `twice`, the rest as at deployment. -/
def st (i n twice : Nat) : State Counting [] :=
  (State.init Counting).withStorage
    (.cons (.prim (uintOfNat i)) (.cons (.prim (uintOfNat n)) (.cons (.prim (uintOfNat twice)) .nil)))

example : (sv "i").eval (st 4 3 8) = some (uintOfNat 4) := by decide +kernel
example : (sv "n").eval (st 4 3 8) = some (uintOfNat 3) := by decide +kernel
example : (sv "twice").eval (st 4 3 8) = some (uintOfNat 8) := by decide +kernel

/-- An equation of evaluated sides, by computation. -/
theorem sat_eq {p : PrimTy} {a b : Tm Counting [] (.val p)} {σ : State Counting []}
    (h : (a.eval σ).isSome && decide (a.eval σ = b.eval σ) = true) : Spec.sat σ (.eq a b) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨v, hv⟩, he⟩ := h
  exact ⟨v, hv, he ▸ hv⟩

theorem not_sat_eq {p : PrimTy} {a b : Tm Counting [] (.val p)} {σ : State Counting []}
    (h : a.eval σ ≠ b.eval σ) : ¬ Spec.sat σ (.eq a b) :=
  fun ⟨_, ha, hb⟩ => h (ha.trans hb.symm)

/-- All four candidates and the guard hold at `i = 0, n = 3, twice = 0`. -/
theorem round_one_start : Spec.sat (st 0 3 0) (.and guard (conjAt cs [0, 1, 2, 3])) :=
  ⟨sat_eq (by decide +kernel), sat_eq (by decide +kernel), sat_eq (by decide +kernel),
    sat_eq (by decide +kernel), sat_eq (by decide +kernel)⟩

/-- `twice == i` is false after the first turn, from all four candidates. -/
theorem third_fails : ¬ Spec.Valid (Ob.spec S cs (.preserve 0 [0, 1, 2, 3] 2)) := fun h =>
  not_sat_eq (by decide +kernel) (h (st 0 3 0) round_one_start)

/-- `i == 0` is false after the first turn, from all four candidates. -/
theorem fourth_fails : ¬ Spec.Valid (Ob.spec S cs (.preserve 0 [0, 1, 2, 3] 3)) := fun h =>
  not_sat_eq (by decide +kernel) (h (st 0 3 0) round_one_start)

/-! ### The kept conjunction, and the loop -/

/-- The kept conjunction `i <= n && twice == 2 * i`. -/
def J : Spec Counting [] := conj (kept cs [0, 1])

/-- By the plan goal, from the filter's result alone. -/
theorem kept_inductive : Inductive Spec.Valid S J :=
  (invariant_candidates_filtered.1 _ S cs O 2 [0, 1] kept_two (List.cons_ne_nil _ _)).2

/-- `whileInvariantBox` for this body, by its soundness theorem: `K`, which the
annotation `I` reads as, holds first; the body keeps it under the guard (what
`Inductive` states); and with the guard false it gives `φ`. The last two are
asked in every state, which suffices for the rule's premises: those assume the
loop's frame too. -/
theorem loop_rule {I c : Val Counting [] .bool} {K : Spec Counting []} {φ : Fml Counting []}
    (hI : ∀ σ, holds σ (invFml I []) ↔ K.sat σ)
    (hc : ∀ σ, holds σ (.isBool c.lower true) ↔ guard.sat σ)
    (hbody : Spec.Valid (.imp (.and guard K) (.box body K)))
    (hexit : ∀ σ, K.sat σ → ¬ guard.sat σ → holds σ φ) {σ : State Counting []} (h0 : K.sat σ) :
    holds σ (.modal .box (.cons (.loop (.inv I none false []) c body) .nil) .nil φ) := by
  refine Premise.sound_whileInvBox 0 I c none false [] body (xs := []) (hv := some ["i", "twice"])
    rfl σ .nil .nil φ ⟨(hI σ).2 h0, ?_⟩
  refine Hyps.wrap_valid (((Hyps.nil.anon []).bind .box anonStorage .old).upd .box
    (Upd.anonSt ["i", "twice"])) rfl (fun τ => ?_) σ
  intro hK
  refine Upd.afterT_intro (fun _ => trivial) fun g τ' hL => ?_
  cases hv : c.lower.eval τ with
  | none =>
    have hg := hL.1
    change (some _).bind (fun g => (c.lower.eval τ).bind fun _ => some g) = _ at hg
    simp only [hv, Option.bind_none, Option.bind_some, reduceCtorEq] at hg
  | some v =>
    obtain rfl := Upd.Lands.eq (Upd.lands_decl (Upd.lands_nil τ) (t := .val .bool) (v := v)
      (r := .val c.lower) (fse 0) hv) hL
    have hcv (b : Bool) : holds τ (.isBool c.lower b) ↔ v = b := holds_eq_of_eval hv rfl
    refine ⟨fun ht => (holds_upd_popNil .box (.push .refl) _ _).2 ?_,
      fun hf => (holds_upd_popNil .box (.push .refl) _ _).2 ?_⟩
    · have hg := (hc τ).1 ((hcv true).2 ((holds_isBool_pvV _ _ _).1 ht))
      have hb := hbody τ ⟨hg, (hI τ).1 hK⟩
      refine (holds_modal_iff τ body (.pop .block body.ext .nil) (invFml I [])).2 ?_
      simp only [Spec.sat_iff_holds, Spec.toFml, holds_modal_iff] at hb
      cases hr : Prog.runSt τ body with
      | error e => rw [hr] at hb; exact hb
      | ok o =>
        rw [hr] at hb
        exact ⟨(hI o).2 ((Spec.sat_iff_holds K o).2 hb.1), nofun⟩
    · have hf := (holds_isBool_pvV _ _ _).1 hf
      refine hexit τ ((hI τ).1 hK) fun hg => ?_
      have ht := (hcv true).1 ((hc τ).2 hg)
      exact Bool.noConfusion (ht.symm.trans hf)

/-- A defined Boolean term, as a formula and as a candidate. -/
theorem holds_true_iff {t : Tm Counting [] (.val .bool)} {σ : State Counting []} {v : Bool}
    (hv : t.eval σ = some v) :
    holds σ (.isBool t true) ↔ Spec.sat σ (.eq t (.app0 (.lit (p := .bool) true))) :=
  (holds_eq_of_eval hv rfl).trans
    ⟨fun h => ⟨_, h ▸ hv, rfl⟩, fun ⟨_, ha, hb⟩ => Option.some.inj ((hv.symm.trans ha).trans hb.symm)⟩

theorem iff_of_valid {A B : Fml Counting []} (h : ⊨ᶠ (.and (.imp A B) (.imp B A) : Fml Counting []))
    (σ : State Counting []) : holds σ A ↔ holds σ B :=
  ⟨(h σ).1, (h σ).2⟩

/-- `[a b d Q]` from `[a b d]` and `[Q]`, for a prefix of three statements. -/
theorem box_entry {a b d : Stmt Counting [] []} {Q : Prog Counting [] []}
    {K : Spec Counting []} {φ : Fml Counting []} {σ : State Counting []}
    (h : Spec.sat σ (.box (.cons a (.cons b (.cons d .nil))) K))
    (hQ : ∀ τ, K.sat τ → holds τ (.modal .box Q .nil φ)) :
    holds σ (.modal .box (.cons a (.cons b (.cons d Q))) .nil φ) := by
  simp only [Spec.sat_iff_holds, Spec.toFml, holds_modal_cons_iff] at h hQ ⊢
  exact Modality.afterRunTR_imp h fun _ h => Modality.afterRunTR_imp h fun _ h =>
    Modality.afterRunTR_imp h fun τ h => hQ τ ((holds_modal_iff ..).1 h).1

def program : Prog Counting [] [] := sol{
  i = 0; twice = 0; n = 3;
  /// @custom:key invariant i <= n && twice == 2 * i
  while (i < n) { i = i + 1; twice = twice + 2; } }

/-- `J` and a false guard give `twice == 2 * n`. -/
theorem exit_part : ⊨ (.imp (.and J (.not guard)) (.eq (sv "twice") (dbl (sv "n"))) :
    Spec Counting []) := by
  unfold J; simp only [conj, kept, List.map]
  obligation

theorem exit_of {φ : Fml Counting []} (h : ∀ σ, J.sat σ → ¬ guard.sat σ → holds σ φ) :
    ⊨ᶠ (.modal .box program .nil φ : Fml Counting []) := by
  intro σ
  refine box_entry (kept_inductive.1 _ (List.mem_singleton_self _) σ trivial) fun τ hJ =>
    loop_rule (K := J) ?_ ?_ (kept_inductive.2 _ (List.mem_singleton_self _)) h hJ
  · intro σ
    refine (iff_of_valid ?_ σ).trans (Spec.sat_iff_holds J σ).symm
    apply Proves.fmlValid (R := .all)
    simp only [J, conj, kept, List.map, cs, cand, List.getD, sv, lit, cmp, dbl, Spec.toFml]
    sol_prove
    all_goals sol_leaf
    all_goals sol_close
  · exact fun σ => holds_true_iff rfl

/-- **At exit `twice == 2 * n`**, both sides defined, from the filter's result. -/
theorem exit : ⊨ (.box program (.eq (sv "twice") (dbl (sv "n"))) : Spec Counting []) :=
  (Spec.valid_iff _).2 (exit_of fun σ hJ hg => (Spec.sat_iff_holds _ σ).1 (exit_part σ ⟨hJ, hg⟩))

/-- `exit` in the calculus's notation. -/
theorem exit_dl :
    ⊨ᶠ dl!{ [ i = 0; twice = 0; n = 3;
             /// @custom:key invariant i <= n && twice == 2 * i
             while (i < n) { i = i + 1; twice = twice + 2; }; ] twice = 2 * n } :=
  exit_of fun σ hJ hg => by
    obtain ⟨_, ha, hb⟩ := exit_part σ ⟨hJ, hg⟩
    exact (holds_eq_of_eval ha hb).2 rfl

/-! ### Control: without `i <= n` -/

/-- The candidates without `i <= n`. -/
def weakCs : List (Spec Counting []) := cs.eraseIdx 0

def weakO : Oracle Spec.Valid S weakCs :=
  .certified [.establish 0 0, .preserve 0 [0, 1, 2] 0, .preserve 0 [0] 0] (by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact fun σ _ => entry_dbl σ
    · exact weaken body_dbl fun _ h => h.2.1
    · exact weaken body_dbl fun _ h => h.2)

/-- The entry and body parts still hold: `twice == 2 * i` alone is inductive. -/
theorem weak_inductive : Inductive Spec.Valid S (cand cs 1) :=
  (invariant_candidates_filtered.1 _ S weakCs weakO 2 [0] (by decide +kernel)
    (List.cons_ne_nil _ _)).2

/-- The exit part, `hexit` of `loop_rule`, fails: `i = 4, n = 3, twice = 8`
satisfies `twice == 2 * i` and leaves the loop, with `twice` not `2 * n`. -/
theorem weak_exit_refuted :
    ¬ Spec.Valid (.imp (.and (cand cs 1) (.not guard)) (.eq (sv "twice") (dbl (sv "n")))) :=
  fun h => not_sat_eq (by decide +kernel)
    (h (st 4 3 8) ⟨sat_eq (by decide +kernel), not_sat_eq (by decide +kernel)⟩)

/-- The program's claim is still true with the weak annotation, since a run
ignores it; what fails is the exit part (`weak_exit_refuted`). -/
theorem weak_annotation_exit :
    ⊨ᶠ dl!{ [ i = 0; twice = 0; n = 3;
             /// @custom:key invariant twice == 2 * i
             while (i < n) { i = i + 1; twice = twice + 2; }; ] twice = 2 * n } :=
  exit_dl

/-! ### Overflow -/

/-- The body, two assignments, halts only by a revert, never by exhaustion. -/
theorem body_revertOnly (σ : State Counting []) : (Prog.run σ body).RevertOnly := by
  have ha {T : Ty} (l : Loc Counting [] T) (r : Src Counting [] T) (σ : State Counting []) :
      (TRun.assign l r σ).RevertOnly :=
    (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
      (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _
  intro e he
  change TRun.seq (TRun.assign _ _) (TRun.seq (TRun.assign _ _) TRun.nil) σ = _ at he
  unfold TRun.seq at he
  split at he
  · split at he
    · cases he
    · rename_i h; cases he; exact ha _ _ _ _ h
  · rename_i h; cases he; exact ha _ _ _ _ h

/-- With `2 * n` in range, and `twice == 2 * i`, a guarded turn ends normally:
the run returns a state. The diamond alone would also admit exhaustion, which
`body_revertOnly` excludes. -/
theorem body_ends {σ : State Counting []} (hg : guard.sat σ) (ht : (cand cs 1).sat σ)
    (hn : Spec.sat σ (.eq (dbl (sv "n")) (dbl (sv "n")))) : ∃ o, Prog.run σ body = .ok o := by
  have hd : Spec.Valid (.imp (.and guard (.and (cand cs 1)
      (.eq (dbl (sv "n")) (dbl (sv "n"))))) (.diamond body .tt)) := by obligation
  have h := hd σ ⟨hg, ht, hn⟩
  cases hr : Prog.run σ body with
  | ok o => exact ⟨o, rfl⟩
  | error e =>
    simp only [Spec.sat, hr] at h
    have he := body_revertOnly σ e hr
    subst h
    cases he

/-- The bound cannot be dropped: at `i = 2 ^ 255 - 1, n = 2 ^ 255, twice = 2 * i`
the guard and `J` hold and the turn reverts, which the box accepts. -/
theorem body_overflows :
    ∃ σ : State Counting [], guard.sat σ ∧ J.sat σ ∧ Prog.run σ body = .error .revert := by
  refine ⟨st (2 ^ 255 - 1) (2 ^ 255) (2 ^ 256 - 2), sat_eq (by decide +kernel),
    ⟨sat_eq (by decide +kernel), sat_eq (by decide +kernel)⟩, ?_⟩
  have hr : (match Prog.run (st (2 ^ 255 - 1) (2 ^ 255) (2 ^ 256 - 2)) body with
      | .error .revert => true | _ => false) = true := by decide +kernel
  split at hr
  · assumption
  · cases hr

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.kept_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_inductive

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.exit_dl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_dl

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.third_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms third_fails

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.fourth_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fourth_fails

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.weak_inductive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weak_inductive

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.weak_exit_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weak_exit_refuted

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.body_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_ends

/-- info: 'Solidity.Examples.InvariantCandidates.CountingLoop.body_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_overflows

end Solidity.Examples.InvariantCandidates.CountingLoop
