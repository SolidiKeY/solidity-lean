import Solidity.Automation.Certificate.Tracked
import Solidity.Calculus.Notation

/-!
# Mutation kills: the certificate checker

Each theorem states a property of a definition of `Automation/Certificate/Basic.lean`,
`Tracked.lean`, `TrackedRead.lean` or `TrackedLand.lean` that fails under a one-change
mutant of that definition, although the modules using the definition still checked under
it (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
The docstrings name the change.
-/

namespace Solidity.Examples.MutationKills.CertificateCheck

open Solidity Solidity.Automation.Certificate Decide

variable {C : Contract} {Γ : Ctx}

/-! ## The certificate's walk -/

/-- The four kinds of premise that resemble another keep their own rule name: two updates in
turn, a `send`'s cases, a call inlined and a guarded pair of updates.
Mutants: `Premise.rule` gives them `update`, `branches`, `unfold` and `updates`. -/
theorem premise_rule_own_name {Γ' Γ'' : Ctx} (U : Upd C Γ Γ') (V : Upd C Γ' Γ) (c : Fml C Γ)
    (fs : List (Fml C Γ)) (us : List (Upd C Γ Γ)) (P : Prog C Γ Γ'') (h : Thin Γ' Γ'') :
    (Premise.updates U V).rule = .updates ∧ (Premise.cases fs us).rule = .cases ∧
      (Premise.inline P h).rule = .inline ∧
      (Premise.guardedUpdates c U V).rule = .guardedUpdates :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `(b ? m : n) != 0` for the bound `b`. -/
def pickNonzero (m n : PrimTy.uint.Denote) : Fml C [.val .bool] :=
  .not (.eq (.app3 .ite (.pvV .here) (.app0 (.lit m)) (.app0 (.lit n)))
    (.app0 (.lit (uintOfNat 0))))

/-- `∀ bool b; P && … && P → (b ? 4 : 3) != 0`, `P` being `(b ? 2 : 1) != 0` six times: with its
premise, one conditional more than a leaf's closer lifts. -/
def premiseLeaf : Fml C [] :=
  let P := pickNonzero (uintOfNat 2) (uintOfNat 1)
  .all (.user "b") .bool (.imp (.and P (.and P (.and P (.and P (.and P P)))))
    (pickNonzero (uintOfNat 4) (uintOfNat 3)))

/-- The two reflected witnesses differ: `reflectAll` closes a leaf without reading its premise,
`reflectTrue` keeps a premise that is not literally `true`, and here its size keeps the leaf open.
Mutant: `Witness.decide` drops every premise at `reflectTrue` too. -/
theorem reflectTrue_keeps_premise :
    ({ goal := premiseLeaf, steps := [.closeHolds .reflectAll] } : Cert StandardExample).check = true ∧
      ({ goal := premiseLeaf, steps := [.closeHolds .reflectTrue] } : Cert StandardExample).check =
        false := by
  decide +kernel

/-- The certificate that proves `true` is `closeTrue` and nothing after it: an entry left over
refuses it.  Mutant: `Cert.check` accepts whatever the walk leaves unread. -/
theorem check_true_no_entry_left (cs : List Step) :
    ({ goal := .tt, steps := .rule .closeTrue :: cs } : Cert C).check = cs.isEmpty := by
  cases cs <;> rfl

/-- The goal `true` is closed by the rule `closeTrue` and by no other rule name.
Mutant: `walk` closes `true` whatever rule the entry names. -/
theorem check_true_rule (r : RuleName) :
    ({ goal := .tt, steps := [.rule r] } : Cert C).check = (r == .closeTrue) := by
  cases r <;> rfl

/-! ## The tracked walk -/

/-- An update under a box owes no landing: it is fine at every state.
Mutant: `Track.updOk` answers `false` under a box. -/
theorem box_update_ok {Δ : Ctx} (ρ : SymS C Γ) (U : Upd C Γ Δ) : Track.updOk ρ .box U = true := rfl

/-- Of a lost state nothing is known to land.  Mutant: `Track.lands` answers `true` there. -/
theorem lost_state_not_lands : Track.lands (none : Track C Γ) = false := rfl

/-- A conjunction's second goal reads the certificate from where the first stopped: `true ∧ true`
is closed by its rule and one `closeTrue` per goal.
Mutant: `tboth` hands the second goal the entries the first has read. -/
theorem and_goals_in_turn (R : RuleSet) (ρ : Track C []) (k : Nat) :
    segment R ⟨[], .nil, ρ, k, .and .tt .tt⟩
      [.rule .andIntro, .rule .closeTrue, .rule .closeTrue] = some [] := rfl

/-- `stop` leaves the sequent it is reached at, and an entry after it is still to be read: with
one left over the segment is refused.  Mutant: `twalk` at `stop` drops the entries after it. -/
theorem stop_reads_one_entry (R : RuleSet) (s : TSeq C) (cs : List TEntry) :
    segment R s (.stop :: cs) = if cs.isEmpty then some [s] else none := by
  cases cs <;> rfl

/-- The rule a goal of six shapes asks for; `none` at any other shape. -/
def shapeRule : {Γ : Ctx} → Fml C Γ → Option RuleName
  | _, .and _ _ => some .andIntro
  | _, .imp _ _ => some .intro
  | _, .upd _ _ _ => some .updIntro
  | _, .modal _ .nil _ _ => some .empty
  | _, .all _ _ _ => some .allIntro
  | _, .bind _ _ _ _ => some .bindIntro
  | _, _ => none

/-- **A segment that names another rule than its goal's is refused**: a conjunction takes
`andIntro` only, an implication `intro`, an update `updIntro`, a finished program `empty`, a
quantifier `allIntro`, a hidden binder `bindIntro`.
Mutants: `twalk` takes any entry at one of these six shapes. -/
theorem wrong_rule_refused (R : RuleSet) (s : TSeq C) (cs : List TEntry) {r r' : RuleName}
    (hs : shapeRule s.φ = some r) (h : r' ≠ r) : segment R s (.rule r' :: cs) = none := by
  obtain ⟨Γ, H, ρ, k, φ⟩ := s
  have hb : (TEntry.rule r' == .rule r) = false :=
    beq_eq_false_iff_ne.2 fun e => h (TEntry.rule.inj e)
  cases φ with
  | and | imp | upd | all | bind => cases hs; simp only [segment, twalk, hb, cond_false]
  | modal m P κ ψ => cases P with
    | nil => cases hs; simp only [segment, twalk, hb, cond_false]
    | cons => cases hs
  | _ => cases hs

/-- A storage alias declared without a value lands at every state.
Mutant: `rhsLands` answers `false` at `unset`. -/
theorem unset_lands (ρ : SymS C Γ) {R : RefTy} : rhsLands ρ (.unset : Rhs C Γ (.alias R)) = true :=
  rfl

/-- A term that halts reads no variable.  Mutant: `noVar` answers `false` at `err`. -/
theorem halting_noVar {s : Srt} : noVar (.err : LTm C s) = true := rfl

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.premise_rule_own_name' depends on axioms: [propext] -/
#guard_msgs in #print axioms premise_rule_own_name
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.reflectTrue_keeps_premise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms reflectTrue_keeps_premise
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.check_true_no_entry_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms check_true_no_entry_left
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.check_true_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms check_true_rule
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.box_update_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms box_update_ok
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.lost_state_not_lands' depends on axioms: [propext] -/
#guard_msgs in #print axioms lost_state_not_lands
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.and_goals_in_turn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms and_goals_in_turn
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.stop_reads_one_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms stop_reads_one_entry
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.wrong_rule_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms wrong_rule_refused
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.unset_lands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unset_lands
/-- info: 'Solidity.Examples.MutationKills.CertificateCheck.halting_noVar' depends on axioms: [propext] -/
#guard_msgs in #print axioms halting_noVar

end Solidity.Examples.MutationKills.CertificateCheck
