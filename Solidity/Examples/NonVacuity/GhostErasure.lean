import Solidity.Calculus.GhostState.Goal
import Solidity.Calculus.SyntaxSize
import Solidity.Examples.GhostState.History
import Solidity.Source.SemanticsExamples

/-!
# The ghost erasure goal speaks about ghost code that does something

`Goals.ghostErasure` has one hypothesis, `P.erase = .nil`, in its part 3 (a
program of ghost code alone).  `noted` below, which writes, cannot meet it
(`noted_not_ghostOnly`), so part 3 is instantiated at the ghost statement of
`noted` alone (`note_ends`).  Parts 1, 2, 4 and 5
have no hypothesis.

The instances that existed: `Examples/GhostState/History.lean` (a call whose
ghost line reads the parameter, before the writes), `Examples/GhostState/Run.lean`
(ghost code that reads what was written, in a branch, a loop and a `try`, with
the ghost state it leaves; parts 1 and 2 at the loop, part 3 at one ghost
statement), `Examples/GhostState/Source.lean` (a Source loop with no runtime
write).  New here: one program with a write, ghost code that reads it and a
branch, with both its states at the end, on `History`'s contract:

```solidity
total += v;
// ghost history := history + [total];
if (total == 7) { /* ghost history := history + [1]; */ paid = true; }
```

and on the contract of `Source/SemanticsExamples.lean`, with a log:

```solidity
x = 5;
// ghost history := history + [x];
if (x > 4) { /* ghost history := history + [1]; */ emit Noted(); x = 6; }
```

* the parts of the conclusion at these programs: `noted_erases` (1, 2),
  `note_ends` (3), `body_erases` (4, 5);
* the ghost state changes, the real state is the erased program's:
  `noted_seven`, `noted_three`, `body_run`; the erased program is shorter:
  `noted_shorter`;
* an erasure that also drops the write violates each part: `dropWrites_run`,
  `dropWrites_sat`, `dropWrites_ghostOnly`, `dropWritesSrc_exec`,
  `dropWritesSrc_hoare`, for the goal's own statement with the erasure a
  parameter (`goal_eq`);
* programs at which the hypothesis and the conclusion of part 3 both fail:
  `write_not_ghostOnly` and `revert_not_ghostOnly`.  That the statements of parts 2 and 5 name no ghost
  variable is in their types; without it they fail: `noted_names_ghost`,
  `body_names_ghost`.
-/

namespace Solidity.Examples.NonVacuity.GhostErasure

open Solidity.GhostState
open Solidity.Examples.GhostState.History (MatchedVault Fields history total paid notPaid addV
  atSeven payout)

/-! ## The hypothesis of part 3 -/

/-- A program that starts with a runtime statement does not erase to nothing. -/
theorem erase_stmt_ne_nil {C : Contract} {F Δ Δ' : GCtx} {Γ Γ₁ : Ctx} (s : GStmt C F Γ Δ Γ₁)
    (P : GProg C F Γ₁ Δ Γ Δ') : (GProg.stmt s P).erase ≠ .nil := by
  unfold GProg.erase; exact nofun

/-! ## The program -/

/-- `ghost history := history + [total];` -/
abbrev note : GhostStmt (Read MatchedVault [.val .uint]) Fields [] [] :=
  .set history (.snoc (.var history) (.toInt (.read (.val total))))

/-- `paid = true;` -/
abbrev pay : Stmt MatchedVault [.val .uint] [.val .uint] :=
  .assign (.root "paid" rfl) (.val (.simple (.bool true)))

/-- `total += v; ghost history := history + [total];`
`if (total == 7) { ghost history := history + [1]; paid = true; }` -/
def noted : GProg MatchedVault Fields [.val .uint] [] [.val .uint] [] :=
  .stmt (.code addV) (.ghost note
    (.stmt (.ite atSeven
      (.ghost (.set history (.snoc (.var history) (.num 1))) (.stmt (.code pay) .nil)) .nil) .nil))

/-- `total += v; if (total == 7) { paid = true; }` -/
def plain : Prog MatchedVault [.val .uint] [.val .uint] := .cons addV (.cons payout .nil)

theorem noted_erase : noted.erase = plain := rfl

/-- `noted` does not meet the hypothesis of part 3. -/
theorem noted_not_ghostOnly : noted.erase ≠ .nil := erase_stmt_ne_nil _ _

/-- **Parts 1 and 2 at `noted`**, from the goal. -/
theorem noted_erases (σ : State MatchedVault [.val .uint]) (g : GSt Fields []) :
    (noted.run σ g).map Prod.fst = Prog.run σ plain ∧
    ∀ (m : Modality) (φ : Spec MatchedVault [.val .uint]),
      (GSpec.modal m noted (.base φ)).sat σ g ↔ (Solidity.GhostState.specModal m plain φ).sat σ :=
  ghost_erasure.1 noted σ g

/-- **Part 3 at the ghost statement of `noted`**, from the goal, with the
ghost state it ends in: a history longer by the runtime `total`. -/
theorem note_ends (σ : State MatchedVault [.val .uint]) (g : GSt Fields []) :
    (∃ g', (GProg.ghost note .nil).run σ g = .ok (⟨σ, List.prefix_refl _⟩, g')) ∧
    ∀ o g', (GProg.ghost note .nil).run σ g = .ok (o, g') →
      g'.fields.1 = g.fields.1 ++ [((total.eval σ).getD (PrimTy.dflt .uint)).val] := by
  refine ⟨ghost_erasure.2.1 _ rfl σ g, fun o g' h => ?_⟩
  cases h
  rfl

/-! ## Its runs -/

/-- `total == 0` and `!paid`, the parameter `v`. -/
def start (v : PrimTy.uint.Denote) : State MatchedVault [.val .uint] :=
  (State.init MatchedVault).push (t := .val .uint) v

/-- The ghost state `history == l`. -/
def hist (l : List Int) : GSt Fields [] := ⟨(l, ()), ()⟩

/-- `total`, `paid` and the history where a run ends. -/
def ends {H : HTy} (r : TRes (Out MatchedVault H [.val .uint] × GSt Fields [])) :
    Option (Option Int × Option Bool × List Int) :=
  r.toOption.map fun o => ((total.eval o.1.st).map (·.val), paid.eval o.1.st, o.2.fields.1)

/-- `noted` and `plain` end in one runtime state, `noted` with a changed history. -/
def Ends (v : PrimTy.uint.Denote) (l : List Int) (t : Int) (p : Bool) (l' : List Int) : Prop :=
  ∃ o g', noted.run (start v) (hist l) = .ok (o, g') ∧ Prog.run (start v) plain = .ok o ∧
    (total.eval o.st).map (·.val) = some t ∧ paid.eval o.st = some p ∧
    g'.fields.1 = l' ∧ g'.fields.1 ≠ (hist l).fields.1

theorem ends_of {v : PrimTy.uint.Denote} {l l' : List Int} {t : Int} {p : Bool}
    (h : ends (noted.run (start v) (hist l)) = some (some t, some p, l')) (hl : l' ≠ l) :
    Ends v l t p l' := by
  have he := (noted_erases (start v) (hist l)).1
  cases hr : noted.run (start v) (hist l) with
  | error e => rw [hr] at h; exact nomatch h
  | ok o =>
    rw [hr] at h he
    have h := Option.some.inj h
    exact ⟨o.1, o.2, hr, he.symm, congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h,
      fun e => hl ((congrArg (·.2.2) h).symm.trans e)⟩

/-- **The branch taken**: `v == 7` pays out, and the history notes the total
written and the branch. -/
theorem noted_seven : Ends ⟨7, rfl⟩ [] 7 true [7, 1] := ends_of (by rfl) (by decide)

/-- **The branch not taken**: `v == 3`. -/
theorem noted_three (l : List Int) : Ends ⟨3, rfl⟩ l 3 false (l ++ [3]) :=
  ends_of (by rfl) (by simp)

/-! ## The erased program is shorter -/

mutual

/-- `Stmt.size`, and one for each ghost statement in a branch or a block; those
in other bodies are not counted. -/
def stmtSize {C : Contract} {F : GCtx} : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} →
    GStmt C F Γ Δ Γ' → Nat
  | _, _, _, .ite c thn els => 1 + c.size + progSize thn + progSize els
  | _, _, _, .block body => 1 + progSize body
  | _, _, _, s => s.erase.size

/-- `Prog.size`, and one for each ghost statement. -/
def progSize {C : Contract} {F : GCtx} : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → {Δ' : GCtx} →
    GProg C F Γ Δ Γ' Δ' → Nat
  | _, _, _, _, .nil => 0
  | _, _, _, _, .stmt s P => stmtSize s + progSize P
  | _, _, _, _, .ghost _ P => 1 + progSize P

end

/-- The erasure of `noted` is shorter by its two ghost statements. -/
theorem noted_shorter : noted.erase.size + 2 = progSize noted := by rfl

/-! ## The goal with the erasure a parameter -/

/-- What takes an annotated program to a plain one. -/
abbrev Eraser : Type := ∀ {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx},
  GProg C F Γ Δ Γ' Δ' → Prog C Γ Γ'

/-- What takes an annotated Source body to a plain one. -/
abbrev SrcEraser : Type := ∀ {E : Source.Env} {F : GCtx} {R : List Source.STy} {M : Bool}
  {k : Source.SCtx} {Γ Γ' : Source.RCtx} {Δ Δ' : GCtx},
  Src.GItems E F R M k Γ Δ Γ' Δ' → Source.RItems E R M k Γ Γ'

/-- Parts 1 and 2 of the goal. -/
def Runs (er : Eraser) : Prop :=
  ∀ {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} (P : GProg C F Γ Δ Γ' Δ')
    (σ : State C Γ) (g : GSt F Δ),
    (P.run σ g).map Prod.fst = Prog.run σ (er P) ∧
    (∀ (m : Modality) (φ : Spec C Γ'),
      (GSpec.modal m P (.base φ)).sat σ g ↔ (Solidity.GhostState.specModal m (er P) φ).sat σ)

/-- Part 3 of the goal. -/
def GhostOnly (er : Eraser) : Prop :=
  ∀ {C : Contract} {F : GCtx} {Γ : Ctx} {Δ Δ' : GCtx} (P : GProg C F Γ Δ Γ Δ'),
    er P = .nil → ∀ (σ : State C Γ) (g : GSt F Δ),
      ∃ g', P.run σ g = .ok (⟨σ, List.prefix_refl _⟩, g')

/-- Parts 4 and 5 of the goal. -/
def Execs (er : SrcEraser) : Prop :=
  ∀ {E : Source.Env} {F : GCtx} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {Γ Γ' : Source.RCtx} {Δ Δ' : GCtx} (b : Src.GItems E F R M k Γ Δ Γ' Δ')
    (G : Source.Glob E) (Fr₀ : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (l : Source.Locals E.layout Γ) (g : GSt F Δ) (plan : Source.FailureExecution.RuntimePlan)
    (cd : Bool),
    Src.GOut.rt <$> b.exec G Fr₀ n nps ph l g plan cd =
      Source.execItems G Fr₀ n nps ph (er b) l plan cd ∧
    ∀ (pre : Source.EMState E [] → Prop)
      (post : Source.Out E.layout Γ Γ' → Source.EMState E [] → Prop)
      (halted : Source.Halt → Source.EMState E [] → Prop),
      Source.Hoare pre (b.exec G Fr₀ n nps ph l g plan cd) (fun o => post o.rt) halted ↔
        Source.Hoare pre (Source.execItems G Fr₀ n nps ph (er b) l plan cd) post halted

/-- With the goal's own erasures, that is the goal. -/
theorem goal_eq :
    (Runs GProg.erase ∧ GhostOnly GProg.erase ∧ Execs Src.GItems.erase) = Goals.ghostErasure := rfl

/-! ## A wrong erasure -/

/-- The erasure that also drops the compound assignments to storage at the top
of the program. -/
def dropWrites {C : Contract} {F : GCtx} : {Γ Γ' : Ctx} → {Δ Δ' : GCtx} →
    GProg C F Γ Δ Γ' Δ' → Prog C Γ Γ'
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .ghost _ P => dropWrites P
  | _, _, _, _, .stmt (.code (.opAssign ..)) P => dropWrites P
  | _, _, _, _, .stmt s P => .cons s.erase (dropWrites P)
termination_by structural _ _ _ _ P => P

/-- It keeps the branch and loses `total += v;`. -/
theorem dropWrites_noted : dropWrites noted = .cons payout .nil := rfl

/-- Where the wrongly erased program ends from `v == 7`: nothing written. -/
theorem dropped_seven : (Prog.run (start ⟨7, rfl⟩) (dropWrites noted)).toOption.map
    (fun o => ((total.eval o.st).map (·.val), paid.eval o.st)) = some (some 0, some false) := by rfl

/-- **Part 1 fails**: the two runs end in different states. -/
theorem dropWrites_run (g : GSt Fields []) :
    (noted.run (start ⟨7, rfl⟩) g).map Prod.fst ≠ Prog.run (start ⟨7, rfl⟩) (dropWrites noted) := by
  intro h
  have hd := dropped_seven
  obtain ⟨o, _, _, hp, ht, _⟩ := noted_seven
  rw [← h, (noted_erases _ g).1, hp] at hd
  exact absurd (ht.symm.trans (congrArg (·.1) (Option.some.inj hd))) (by decide)

/-- **Part 2 fails**, under both modalities: `!paid` holds after the wrongly
erased program alone. -/
theorem dropWrites_sat (m : Modality) (g : GSt Fields []) :
    ¬ ((GSpec.modal m noted (.base notPaid)).sat (start ⟨7, rfl⟩) g ↔
      (Solidity.GhostState.specModal m (dropWrites noted) notPaid).sat (start ⟨7, rfl⟩)) := by
  intro h
  obtain ⟨o, _, _, hp, _, hpaid, _⟩ := noted_seven
  have hw : (Solidity.GhostState.specModal m (dropWrites noted) notPaid).sat (start ⟨7, rfl⟩) := by
    refine (specModal_sat ..).mpr ?_
    cases hr : Prog.run (start ⟨7, rfl⟩) (dropWrites noted) with
    | error e => have hd := dropped_seven; rw [hr] at hd; exact nomatch hd
    | ok q =>
      have hd := dropped_seven
      rw [hr] at hd
      exact ⟨⟨false, congrArg (·.2) (Option.some.inj hd), rfl⟩, nofun⟩
  have hn := (specModal_sat m plain notPaid (start ⟨7, rfl⟩)).mp
    (((noted_erases _ g).2 m notPaid).mp (h.mpr hw))
  rw [hp] at hn
  obtain ⟨v, h₁, h₂⟩ := hn.1
  exact absurd (Option.some.inj (hpaid.symm.trans (h₁.trans h₂.symm))) (by decide)

/-! ## Programs at which the hypothesis and the conclusion fail -/

/-- `total += v;` -/
abbrev write : GProg MatchedVault Fields [.val .uint] [] [.val .uint] [] := .stmt (.code addV) .nil

/-- **`P.erase = .nil` fails and so does the conclusion**: the write ends, in
another runtime state. -/
theorem write_not_ghostOnly : write.erase ≠ .nil ∧
    (∀ g, (write.run (start ⟨7, rfl⟩) g).toOption.isSome) ∧
    ∀ g, ¬ ∃ g', write.run (start ⟨7, rfl⟩) g = .ok (⟨start ⟨7, rfl⟩, List.prefix_refl _⟩, g') := by
  refine ⟨erase_stmt_ne_nil _ _, fun g => by rfl, fun g ⟨g', h⟩ => ?_⟩
  have ht : (write.run (start ⟨7, rfl⟩) g).toOption.map
      (fun o => (total.eval o.1.st).map (·.val)) = some (some 7) := by rfl
  rw [h] at ht
  exact absurd (show some (0 : Int) = some 7 from Option.some.inj ht) (by decide)

/-- `revert();` fails both too: it does not end normally. -/
theorem revert_not_ghostOnly (σ : State MatchedVault [.val .uint]) (g : GSt Fields []) :
    let P : GProg MatchedVault Fields [.val .uint] [] [.val .uint] [] := .stmt (.code .revert) .nil
    P.erase ≠ .nil ∧ ¬ ∃ g', P.run σ g = .ok (⟨σ, List.prefix_refl _⟩, g') :=
  ⟨erase_stmt_ne_nil _ _, fun ⟨_, h⟩ => nomatch h⟩

/-- **Part 3 fails** for the wrong erasure: `total += v;` erases to nothing. -/
theorem dropWrites_ghostOnly : ¬ GhostOnly dropWrites := fun h =>
  write_not_ghostOnly.2.2 (hist []) (h write rfl _ _)

/-- Part 2 needs its statement to name no ghost variable: after `noted`,
`len(history) == 1` depends on the history before it, which no statement about
the erased program does. -/
theorem noted_names_ghost (m : Modality) (ψ : Spec MatchedVault [.val .uint]) :
    ¬ ∀ g, (GSpec.modal m noted (.eq (.len (.var history)) (.num 1))).sat (start ⟨3, rfl⟩) g ↔
      ψ.sat (start ⟨3, rfl⟩) := by
  intro h
  obtain ⟨_, _, h₀, _, _, _, l₀, _⟩ := noted_three []
  obtain ⟨_, _, h₁, _, _, _, l₁, _⟩ := noted_three [0]
  have a : (GSpec.modal m noted (.eq (.len (.var history)) (.num 1))).sat (start ⟨3, rfl⟩)
      (hist []) := by
    show m.afterRunTR _ (noted.run _ _)
    rw [h₀]
    exact ⟨congrArg (fun l => (List.length (α := Int) l : Int)) l₀, nofun⟩
  have b := (h (hist [0])).mpr ((h (hist [])).mp a)
  change m.afterRunTR _ (noted.run _ _) at b
  rw [h₁] at b
  exact absurd (show (2 : Int) = 1 from
    (congrArg (fun l => (List.length (α := Int) l : Int)) l₁).symm.trans b.1) (by decide)

/-! ## A Source body -/

section Source

open Solidity.Source
open Solidity.Source.SemanticsExamples (EB dX dX_ty lit setX sB GB FC readX answerOnly)

/-- `event Noted();` -/
def notedEvent : Source.Decl := ⟨.event, "Noted", none, true, .event "Noted" .nil false⟩

/-- `ghost history := history + [x];` -/
abbrev noteX : GhostStmt (Src.SrcRead EB []) Fields [] [] :=
  .set history (.snoc (.var history) (.read fun _ _ s => (readX s).getD 0))

/-- `x = 5; ghost history := history + [x];`
`if (x > 4) { ghost history := history + [1]; emit Noted(); x = 6; }` -/
def body : Src.GItems EB Fields [] false .body [] [] [] [] :=
  .stmt .nil (.code (setX (lit 5)))
    (.stmt (.cons noteX .nil)
      (.ifThen (.compare .gt (.state dX dX_ty) (lit 4))
        (.block (.stmt (.cons (.set history (.snoc (.var history) (.num 1))) .nil)
          (.code (.emit notedEvent rfl .nil)) (.stmt .nil (.code (setX (lit 6))) (.nil .nil)))))
      (.nil .nil))

/-- `if (x > 4) { emit Noted(); x = 6; }` -/
def branch : RStmt EB [] false .body [] [] :=
  .ifThen (.compare .gt (.state dX dX_ty) (lit 4))
    (.block (.stmt (.emit notedEvent rfl .nil) (.stmt (setX (lit 6)) .nil)))

/-- `x = 5; if (x > 4) { emit Noted(); x = 6; }` -/
def plainBody : RItems EB [] false .body [] [] := .stmt (setX (lit 5)) (.stmt branch .nil)

theorem body_erase : body.erase = plainBody := rfl

/-- **Parts 4 and 5 at `body`**, from the goal. -/
theorem body_erases (G : Glob EB) (Fr₀ : Fr) (n nps : Nat) (ph : Option (Ph EB))
    (g : GSt Fields []) (plan : FailureExecution.RuntimePlan) (cd : Bool) :
    Src.GOut.rt <$> body.exec G Fr₀ n nps ph .nil g plan cd =
      execItems G Fr₀ n nps ph plainBody .nil plan cd ∧
    ∀ pre post halted,
      Hoare pre (body.exec G Fr₀ n nps ph .nil g plan cd) (fun o => post o.rt) halted ↔
        Hoare pre (execItems G Fr₀ n nps ph plainBody .nil plan cd) post halted :=
  ghost_erasure.2.2 body G Fr₀ n nps ph .nil g plan cd

/-- The annotated run from `x == 3`, `history == l`. -/
abbrev bodyRun (l : List Int) := (body.exec (GB answerOnly) FC 12 0 none .nil (hist l) none true)

/-- A plain run from `x == 3`. -/
abbrev plainRun (b : RItems EB [] false .body [] []) :=
  (execItems (GB answerOnly) FC 12 0 none b .nil none true)

/-- The history a normal end leaves. -/
def left : Src.GOut EB.layout Fields [] [] [] [] → Option (List Int)
  | .normal _ g => some g.fields.1
  | _ => none

/-- `x` and the number of logs. -/
def seen (y : EMState EB []) : Option Int × Nat := (readX y.2, y.2.logs.length)

/-- `x == 3`, no logs. -/
abbrev atThree : EMState EB [] := (.nil, sB)

/-- How a run from `atThree` ends, with what is seen there. -/
def endsAt {α β : Type} (f : α → β) (m : EM EB [] α) : Option β × Option Int × Nat :=
  ((m.run atThree).1.toOption.map f, seen (m.run atThree).2)

theorem exists_of_endsAt {α β : Type} {f : α → β} {m : EM EB [] α} {b : β} {s : Option Int × Nat}
    (h : endsAt f m = (some b, s)) : ∃ a y, m.run atThree = (.ok a, y) ∧ f a = b ∧ seen y = s := by
  unfold endsAt at h
  generalize m.run atThree = r at h ⊢
  match r, h with
  | (.ok a, y), h => exact ⟨a, y, rfl, Option.some.inj (congrArg (·.1) h), congrArg (·.2) h⟩
  | (.error _, _), h => exact nomatch congrArg (·.1) h

/-- A triple at `atThree` whose program must end normally. -/
theorem hoare_atThree {α : Type} {m : EM EB [] α} {Q : α → EMState EB [] → Prop} {a : α}
    {y : EMState EB []} (h : m.run atThree = (.ok a, y)) :
    Hoare (· = atThree) m Q (fun _ _ => False) ↔ Q a y := by
  constructor
  · intro hm; have := hm _ rfl; rwa [h] at this
  · rintro hq _ rfl; rwa [h]

theorem run_map_state {α β : Type} (f : α → β) (m : EM EB [] α) (x : EMState EB []) :
    ((f <$> m).run x).2 = (m.run x).2 := by
  rw [← bind_pure_comp, Hoare.run_bind]
  rcases m.run x with ⟨_ | _, _⟩ <;> rfl

theorem body_ends : endsAt left (bodyRun []) = (some (some [5, 1]), some 6, 1) ∧
    endsAt left (bodyRun [4]) = (some (some [4, 5, 1]), some 6, 1) := by decide +kernel

/-- **The run of `body`**: `x` goes from 3 to 6, with one log, and the history
from `[]` to `[5, 1]`; the erased body ends normally in the same state, all of
it (accounts, journal, memory, events, logs). -/
theorem body_run : seen atThree = (some 3, 0) ∧
    ∃ o y, (bodyRun []).run atThree = (.ok o, y) ∧ left o = some [5, 1] ∧
      (plainRun plainBody).run atThree = (.ok o.rt, y) ∧ seen y = (some 6, 1) := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨o, y, h, hl, hs⟩ := exists_of_endsAt body_ends.1
  refine ⟨o, y, h, hl, ?_, hs⟩
  have he := (body_erases (GB answerOnly) FC 12 0 none (hist []) none true).1
  rw [← bind_pure_comp] at he
  rw [show plainRun plainBody = _ from he.symm, Hoare.run_bind, h]
  rfl

/-- The Source erasure that also drops the assignments to state variables at
the top of the body. -/
def dropWritesSrc {E : Env} {F : GCtx} {R : List STy} {M : Bool} : {k : SCtx} → {Γ Γ' : RCtx} →
    {Δ Δ' : GCtx} → Src.GItems E F R M k Γ Δ Γ' Δ' → RItems E R M k Γ Γ'
  | _, _, _, _, _, .nil _ => .nil
  | _, _, _, _, _, .stmt _ (.code (.expr (.assign (.state ..) _))) rest => dropWritesSrc rest
  | _, _, _, _, _, .stmt _ s rest => .stmt s.erase (dropWritesSrc rest)
  | _, _, _, _, _, .unchecked _ b rest => .unchecked b.erase (dropWritesSrc rest)
termination_by structural _ _ _ _ _ b => b

/-- It keeps the branch and loses `x = 5;`. -/
theorem dropWritesSrc_body : dropWritesSrc body = .stmt branch .nil := rfl

/-- The wrongly erased body ends normally too, with nothing written or logged. -/
theorem dropped_ends : endsAt (fun o => o matches .normal _) (plainRun (dropWritesSrc body)) =
    (some true, some 3, 0) := by
  decide +kernel

/-- **Part 4 fails** for the wrong erasure. -/
theorem dropWritesSrc_exec :
    Src.GOut.rt <$> bodyRun [] ≠ plainRun (dropWritesSrc body) := by
  intro h
  have hs := congrArg (fun m : EM EB [] _ => seen (m.run atThree).2) h
  simp only [run_map_state] at hs
  exact absurd ((congrArg (·.2) body_ends.1).symm.trans (hs.trans (congrArg (·.2) dropped_ends)))
    (by decide)

/-- **Part 5 fails**: `x == 6` afterwards, which names no ghost variable, holds
of the annotated body and not of the wrongly erased one. -/
theorem dropWritesSrc_hoare :
    Hoare (· = atThree) (bodyRun []) (fun _ y => readX y.2 = some 6) (fun _ _ => False) ∧
    ¬ Hoare (· = atThree) (plainRun (dropWritesSrc body)) (fun _ y => readX y.2 = some 6)
      (fun _ _ => False) := by
  obtain ⟨_, _, h, _, hs⟩ := exists_of_endsAt body_ends.1
  obtain ⟨_, _, h', _, hs'⟩ := exists_of_endsAt dropped_ends
  exact ⟨(hoare_atThree h).mpr (congrArg (·.1) hs), fun ht =>
    absurd ((congrArg (·.1) hs').symm.trans ((hoare_atThree h').mp ht)) (by decide)⟩

/-- Part 5 needs its statement to name no ghost variable: `history == [5, 1]`
afterwards depends on the history before, which no triple on the erased body does. -/
theorem body_names_ghost (pre' : EMState EB [] → Prop)
    (post : Source.Out EB.layout [] [] → EMState EB [] → Prop)
    (halted : Halt → EMState EB [] → Prop) :
    ¬ ∀ l, Hoare (· = atThree) (bodyRun l) (fun o _ => left o = some [5, 1]) (fun _ _ => False) ↔
      Hoare pre' (plainRun plainBody) post halted := by
  intro h
  obtain ⟨_, _, h₀, l₀, _⟩ := exists_of_endsAt body_ends.1
  obtain ⟨_, _, h₁, l₁, _⟩ := exists_of_endsAt body_ends.2
  have := (hoare_atThree h₁).mp ((h [4]).mpr ((h []).mp ((hoare_atThree h₀).mpr l₀)))
  exact absurd (l₁.symm.trans this) (by decide)

end Source

/-! ## The wrong erasures against the goal's own statement -/

/-- **With erasures that drop the real write too, each conjunct of the goal is
false**: at parts 1, 3 and 4; for 2 and 5 see `dropWrites_sat` and
`dropWritesSrc_hoare`. -/
theorem wrong_erasure : ¬ Runs dropWrites ∧ ¬ GhostOnly dropWrites ∧ ¬ Execs @dropWritesSrc :=
  ⟨fun h => dropWrites_run (hist []) (h noted _ _).1, dropWrites_ghostOnly,
    fun h => dropWritesSrc_exec (h body ..).1⟩

-- whitespace := lax: the axiom list wraps by the length of the name.
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.noted_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noted_erases
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.body_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_erases
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.noted_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noted_seven
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.body_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_run
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.wrong_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrong_erasure
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.dropWritesSrc_hoare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dropWritesSrc_hoare
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.noted_names_ghost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noted_names_ghost
/-- info: 'Solidity.Examples.NonVacuity.GhostErasure.body_names_ghost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms body_names_ghost

end Solidity.Examples.NonVacuity.GhostErasure
