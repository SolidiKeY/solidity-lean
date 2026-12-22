import Solidity.Calculus.FunContract
import Solidity.Calculus.MemHoist

/-!
# Labelled programs: snapshots named along the way

Dafny's `label L:` and `old@L(e)`.  A labelled program (`Labelled`) is a program
with ghost marks between its statements: a label captures the storage and the
ledger under a name, a claim (`Claim`) is a formula reading the current state
and the states at the labels it names.  Claims stand at assertions, at loop
heads (invariants) and at the end (postconditions).

* `Labelled.erase` is the program without its marks, an ordinary `Prog`.
* `Labelled.run` runs it with the history of the captures (`History`); it
  is the erased program's run (`Labelled.run_erase`).
* `Arrives P s A t`: the run of `P` from `s` comes to the claim `A` in `t`.
* `Reaches P ls Ls ls'`: some control path of `P`, past the labels `ls`,
  comes to a claim that reads `Ls`, past the labels `ls'`; `Exits`: to the end.

The snapshots are the ones `\old` reads today: a pair of locals `Olds`, the
storage `find(old, p)` reads and the ledger `net(oldNet, a)` reads
(`Calculus/FunContract.lean`).  The label `entry` names today's pair.
-/

namespace Solidity.LabelledOld

open Solidity.Decide (Ren)

variable {C : Contract}

/-- The name of a captured state: `entry`, what `\old` without a label reads,
or a label the program declares. -/
inductive Label where
  | entry
  | named (L : Name)
  deriving DecidableEq, Repr

/-- The snapshot locals of the labels `Ls`, the first innermost, each a pair
`Olds`: `{old@L := storage ‖ oldNet@L := net}`. -/
def Snaps : List Label → Ctx → Ctx
  | [], Γ => Γ
  | _ :: Ls, Γ => Olds ++ Snaps Ls Γ

/-- **A claim over labelled states**: a formula of the current state `Γ` and
the states at `labels`.  A two-state predicate is one with one label. -/
structure Claim (C : Contract) (Γ : Ctx) where
  labels : List Label
  body : Fml C (Snaps labels Γ)

/-- A formula of the current state alone: `total == 5`. -/
def Claim.now {Γ : Ctx} (φ : Fml C Γ) : Claim C Γ := ⟨[], φ⟩

/-- **A two-state predicate**: a formula of an earlier state, read as `\old`
is today, and the current one (`total == \old(total) + 1`). -/
abbrev TwoState (C : Contract) (Γ : Ctx) := Fml C (Olds ++ Γ)

/-- The two-state predicate since the label `L`: `total == \old@L(total) + 1`. -/
def TwoState.since {Γ : Ctx} (φ : TwoState C Γ) (L : Label) : Claim C Γ := ⟨[L], φ⟩

/-- What a label captures: the storage and the ledger. -/
abbrev Snapshot (C : Contract) := Storage C × Ledger

/-- The last capture of each label so far. -/
abbrev History (C : Contract) := Label → Option (Snapshot C)

/-- The history with the state `σ` captured at `L`. -/
def History.capture {Γ : Ctx} (h : History C) (L : Label) (σ : State C Γ) : History C :=
  fun M => if M = L then some (σ.storage, σ.net) else h M

/-- A function's history where it is entered: the entry label alone. -/
def History.entry {Γ : Ctx} (σ : State C Γ) : History C :=
  History.capture (fun _ => none) .entry σ

/-- A state and the captures that led to it. -/
abbrev Config (C : Contract) (Γ : Ctx) := State C Γ × History C

/-- The state with the snapshots of `Ls` declared from the history; `none`
when one was never captured. -/
def recall {Γ : Ctx} (h : History C) (σ : State C Γ) : (Ls : List Label) → Option (State C (Snaps Ls Γ))
  | [] => some σ
  | L :: Ls => (h L).bind fun s => (recall h σ Ls).map fun τ =>
      τ.withEnv (TEnv.olds s.2 s.1 τ.env)

/-- **Whether a claim holds**: every label it reads was captured, and its
formula holds of the current state and what they captured. -/
def Claim.Holds {Γ : Ctx} (A : Claim C Γ) (s : Config C Γ) : Prop :=
  ∃ τ, recall s.2 s.1 A.labels = some τ ∧ holds τ A.body

/-- **A program with labels, assertions and loop invariants** among its
statements.  `label` takes a name, so no program captures `entry` again. -/
inductive Labelled (C : Contract) : Ctx → Ctx → Type where
  | nil {Γ : Ctx} : Labelled C Γ Γ
  /-- Statements without marks. -/
  | code {Γ Γ₁ Γ' : Ctx} (P : Prog C Γ Γ₁) (Q : Labelled C Γ₁ Γ') : Labelled C Γ Γ'
  /-- `label L:` -/
  | label {Γ Γ' : Ctx} (L : Name) (Q : Labelled C Γ Γ') : Labelled C Γ Γ'
  /-- A ghost assertion, erased. -/
  | assert {Γ Γ' : Ctx} (A : Claim C Γ) (Q : Labelled C Γ Γ') : Labelled C Γ Γ'
  /-- `if (c) { … } else { … }`, each branch a scope of locals and labels. -/
  | ite {Γ Γ₁ Γ₂ Γ' : Ctx} (c : Val C Γ .bool) (thn : Labelled C Γ Γ₁) (els : Labelled C Γ Γ₂)
      (Q : Labelled C Γ Γ') : Labelled C Γ Γ'
  /-- `while (c) invariant I { … }`, the body a scope of locals and labels. -/
  | loop {Γ Γ₁ Γ' : Ctx} (I : Claim C Γ) (c : Val C Γ .bool) (body : Labelled C Γ Γ₁)
      (Q : Labelled C Γ Γ') : Labelled C Γ Γ'

/-- `P`, then `Q`. -/
def _root_.Solidity.Prog.followedBy : {Γ Γ₁ Γ' : Ctx} → Prog C Γ Γ₁ → Prog C Γ₁ Γ' → Prog C Γ Γ'
  | _, _, _, .nil, Q => Q
  | _, _, _, .cons s P, Q => .cons s (P.followedBy Q)

/-- `P`, then `Q`, runs `P` and then `Q` from where it ended. -/
theorem _root_.Solidity.Prog.runSt_followedBy : {Γ Γ₁ Γ' : Ctx} → (P : Prog C Γ Γ₁) → (Q : Prog C Γ₁ Γ') →
    (σ : State C Γ) → Prog.runSt σ (P.followedBy Q) = (Prog.runSt σ P).bind (Prog.runSt · Q)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons s P, Q, σ => by
    show Prog.runSt σ (.cons s (P.followedBy Q)) = _
    rw [Prog.runSt_cons, Prog.runSt_cons]
    cases Stmt.runSt σ s with
    | error => rfl
    | ok τ => exact Prog.runSt_followedBy P Q τ

namespace Labelled

/-- The program without its marks: what is compiled and run. -/
def erase : {Γ Γ' : Ctx} → Labelled C Γ Γ' → Prog C Γ Γ'
  | _, _, .nil => .nil
  | _, _, .code P Q => P.followedBy Q.erase
  | _, _, .label _ Q => Q.erase
  | _, _, .assert _ Q => Q.erase
  | _, _, .ite c thn els Q => .cons (.ite c thn.erase els.erase) Q.erase
  | _, _, .loop _ c body Q => .cons (.loop .auto c body.erase) Q.erase

/-- The locals the program leaves on top of its own. -/
def ext {Γ Γ' : Ctx} (P : Labelled C Γ Γ') : Ext Γ Γ' := P.erase.ext

/-- A scope's locals popped; the captures stay in the history. -/
def dropC {Γ Γ' : Ctx} (e : Ext Γ Γ') (s : Config C Γ') : Config C Γ := (s.1.drop e, s.2)

/-- **The run with the history of its captures.** -/
noncomputable def run : {Γ Γ' : Ctx} → Labelled C Γ Γ' → Config C Γ → TRes (Config C Γ')
  | _, _, .nil, s => .ok s
  | _, _, .code P Q, s => (Prog.runSt s.1 P).bind fun τ => Q.run (τ, s.2)
  | _, _, .label L Q, s => Q.run (s.1, s.2.capture (.named L) s.1)
  | _, _, .assert _ Q, s => Q.run s
  | _, _, .ite c thn els Q, s =>
    ((c.evalT s.1).bind fun v => if boolT v then (thn.run s).map (dropC thn.ext)
      else (els.run s).map (dropC els.ext)).bind Q.run
  | _, _, .loop _ c body Q, s =>
    (TLoop.run (fun s => (body.run s).map (dropC body.ext)) (fun s => c.evalT s.1) s).bind Q.run

/-- A loop's run, read through its states. -/
theorem _root_.Solidity.Stmt.runSt_loop_states {Γ Γ₁ : Ctx} (σ : State C Γ) (a : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    Stmt.runSt σ (.loop a c body) =
      TLoop.run (fun τ => (Prog.runSt τ body).map (State.drop body.ext)) (c.evalT ·) σ := by
  unfold Stmt.runSt
  rw [Stmt.run_loop]
  symm
  refine TLoop.run_map (Out.st (C := C) (H := σ.H) (Γ := Γ)) (fun _ => rfl) (fun o => ?_)
    ⟨σ, List.prefix_refl _⟩
  show ((Prog.run o.st body).map _).map _ = ((Prog.run o.st body).map _).map _
  cases Prog.run o.st body <;> rfl

/-- **The marks change nothing**: the run of the labelled program, its
history forgotten, is the run of the program without them. -/
theorem run_erase : {Γ Γ' : Ctx} → (P : Labelled C Γ Γ') → (s : Config C Γ) →
    (P.run s).map Prod.fst = Prog.runSt s.1 P.erase
  | _, _, .nil, _ => rfl
  | _, _, .code P Q, s => by
    show ((Prog.runSt s.1 P).bind _).map _ = Prog.runSt s.1 (P.followedBy Q.erase)
    rw [Prog.runSt_followedBy]
    cases Prog.runSt s.1 P with
    | error => rfl
    | ok τ => exact run_erase Q (τ, s.2)
  | _, _, .label _ Q, _ => run_erase Q _
  | _, _, .assert _ Q, s => run_erase Q s
  | _, _, .ite c thn els Q, s => by
    show (Except.bind _ _).map _ = Prog.runSt s.1 (.cons _ Q.erase)
    rw [Prog.runSt_cons, Stmt.runSt_ite, ← run_erase thn s, ← run_erase els s]
    cases c.evalT s.1 with
    | error => rfl
    | ok v =>
      cases v with
      | false =>
        cases els.run s with
        | error => rfl
        | ok t => exact run_erase Q _
      | true =>
        cases thn.run s with
        | error => rfl
        | ok t => exact run_erase Q _
  | _, _, .loop I c body Q, s => by
    show (Except.bind _ _).map _ = Prog.runSt s.1 (.cons _ Q.erase)
    rw [Prog.runSt_cons, Stmt.runSt_loop_states]
    have hm := TLoop.run_map (body := fun s => (body.run s).map (dropC body.ext))
      (c := fun s => c.evalT s.1)
      (body' := fun τ => (Prog.runSt τ body.erase).map (State.drop body.erase.ext)) (c' := (c.evalT ·))
      (Prod.fst : Config C _ → State C _) (fun _ => rfl) (fun a => by
        show (Prog.runSt a.1 body.erase).map _ = ((body.run a).map _).map _
        rw [← run_erase body a]
        cases body.run a <;> rfl) s
    rw [hm]
    cases TLoop.run _ _ s with
    | error => rfl
    | ok t => exact run_erase Q t

end Labelled

/-- **The run of `P` from `s` comes to the claim `A` in the state and history
`t`**: at an assertion, or at a loop's head, each time round. -/
inductive Arrives {C : Contract} : {Γ Γ' : Ctx} → Labelled C Γ Γ' → Config C Γ →
    {Γ₁ : Ctx} → Claim C Γ₁ → Config C Γ₁ → Prop where
  | here {Γ Γ' : Ctx} {A : Claim C Γ} {Q : Labelled C Γ Γ'} {s : Config C Γ} :
      Arrives (.assert A Q) s A s
  | assert {Γ Γ' Γ₁ : Ctx} {A : Claim C Γ} {Q : Labelled C Γ Γ'} {s : Config C Γ}
      {B : Claim C Γ₁} {t : Config C Γ₁} (h : Arrives Q s B t) : Arrives (.assert A Q) s B t
  | code {Γ Γ₀ Γ' Γ₁ : Ctx} {P : Prog C Γ Γ₀} {Q : Labelled C Γ₀ Γ'} {s : Config C Γ}
      {τ : State C Γ₀} {B : Claim C Γ₁} {t : Config C Γ₁} (hr : Prog.runSt s.1 P = .ok τ)
      (h : Arrives Q (τ, s.2) B t) : Arrives (.code P Q) s B t
  | label {Γ Γ' Γ₁ : Ctx} {L : Name} {Q : Labelled C Γ Γ'} {s : Config C Γ}
      {B : Claim C Γ₁} {t : Config C Γ₁} (h : Arrives Q (s.1, s.2.capture (.named L) s.1) B t) :
      Arrives (.label L Q) s B t
  | thn {Γ Γ₂ Γ₃ Γ' Γ₁ : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂}
      {els : Labelled C Γ Γ₃} {Q : Labelled C Γ Γ'} {s : Config C Γ} {B : Claim C Γ₁}
      {t : Config C Γ₁} (hc : c.evalT s.1 = .ok true) (h : Arrives thn s B t) :
      Arrives (.ite c thn els Q) s B t
  | els {Γ Γ₂ Γ₃ Γ' Γ₁ : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂}
      {els : Labelled C Γ Γ₃} {Q : Labelled C Γ Γ'} {s : Config C Γ} {B : Claim C Γ₁}
      {t : Config C Γ₁} (hc : c.evalT s.1 = .ok false) (h : Arrives els s B t) :
      Arrives (.ite c thn els Q) s B t
  /-- Past the `if`: the branch taken ended in `u`. -/
  | join {Γ Γ₂ Γ₃ Γ' Γ₁ : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂}
      {els : Labelled C Γ Γ₃} {Q : Labelled C Γ Γ'} {s u : Config C Γ} {B : Claim C Γ₁}
      {t : Config C Γ₁} (hr : (Labelled.ite c thn els .nil).run s = .ok u) (h : Arrives Q u B t) :
      Arrives (.ite c thn els Q) s B t
  /-- The invariant at the loop's head. -/
  | head {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {s : Config C Γ} : Arrives (.loop I c body Q) s I s
  | body {Γ Γ₂ Γ' Γ₁ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {s : Config C Γ} {B : Claim C Γ₁} {t : Config C Γ₁}
      (hc : c.evalT s.1 = .ok true) (h : Arrives body s B t) : Arrives (.loop I c body Q) s B t
  /-- Round again: the body ended in `u`. -/
  | turn {Γ Γ₂ Γ' Γ₁ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {s : Config C Γ} {u : Config C Γ₂} {B : Claim C Γ₁} {t : Config C Γ₁}
      (hc : c.evalT s.1 = .ok true) (hr : body.run s = .ok u)
      (h : Arrives (.loop I c body Q) (Labelled.dropC body.ext u) B t) : Arrives (.loop I c body Q) s B t
  | done {Γ Γ₂ Γ' Γ₁ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {s : Config C Γ} {B : Claim C Γ₁} {t : Config C Γ₁}
      (hc : c.evalT s.1 = .ok false) (h : Arrives Q s B t) : Arrives (.loop I c body Q) s B t

/-- **`P` does what its claims say** from `s`: every claim its run comes to
holds there, the run ends in no panic, and where it ends `A` holds. -/
def Meets {Γ Γ' : Ctx} (P : Labelled C Γ Γ') (A : Claim C Γ') (s : Config C Γ) : Prop :=
  (∀ {Γ₁ : Ctx} (B : Claim C Γ₁) (t : Config C Γ₁), Arrives P s B t → B.Holds t) ∧
    Modality.box.afterRunTR A.Holds (P.run s)

/-- **Partial correctness with labels**: from every state where `req` holds,
the entry captured, `P` does what its claims and `ens` say. -/
def Correct {Γ Γ' : Ctx} (req : Fml C Γ) (P : Labelled C Γ Γ') (ens : Claim C Γ') : Prop :=
  ∀ σ : State C Γ, holds σ req → Meets P ens (σ, History.entry σ)

/-! ## Control paths -/

/-- **A control path of `P` from its start to its end**, past the labels `ls`
before it and `ls'` after it, whatever the conditions evaluate to. -/
inductive Exits {C : Contract} : {Γ Γ' : Ctx} → Labelled C Γ Γ' → List Label → List Label → Prop where
  | nil {Γ : Ctx} {ls : List Label} : Exits (.nil (Γ := Γ)) ls ls
  | code {Γ Γ₀ Γ' : Ctx} {P : Prog C Γ Γ₀} {Q : Labelled C Γ₀ Γ'} {ls ls' : List Label}
      (h : Exits Q ls ls') : Exits (.code P Q) ls ls'
  | label {Γ Γ' : Ctx} {L : Name} {Q : Labelled C Γ Γ'} {ls ls' : List Label}
      (h : Exits Q (.named L :: ls) ls') : Exits (.label L Q) ls ls'
  | assert {Γ Γ' : Ctx} {A : Claim C Γ} {Q : Labelled C Γ Γ'} {ls ls' : List Label}
      (h : Exits Q ls ls') : Exits (.assert A Q) ls ls'
  | thn {Γ Γ₂ Γ₃ Γ' : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂} {els : Labelled C Γ Γ₃}
      {Q : Labelled C Γ Γ'} {ls ls₁ ls' : List Label} (h₁ : Exits thn ls ls₁) (h : Exits Q ls₁ ls') :
      Exits (.ite c thn els Q) ls ls'
  | els {Γ Γ₂ Γ₃ Γ' : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂} {els : Labelled C Γ Γ₃}
      {Q : Labelled C Γ Γ'} {ls ls₁ ls' : List Label} (h₁ : Exits els ls ls₁) (h : Exits Q ls₁ ls') :
      Exits (.ite c thn els Q) ls ls'
  | done {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls ls' : List Label} (h : Exits Q ls ls') : Exits (.loop I c body Q) ls ls'
  | turn {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls ls₁ ls' : List Label} (h₁ : Exits body ls ls₁)
      (h : Exits (.loop I c body Q) ls₁ ls') : Exits (.loop I c body Q) ls ls'

/-- **A control path of `P` from its start to a claim that reads `Ls`**, past
the labels `ls` before `P` and `ls'` at the claim. -/
inductive Reaches {C : Contract} : {Γ Γ' : Ctx} → Labelled C Γ Γ' → List Label → List Label →
    List Label → Prop where
  | here {Γ Γ' : Ctx} {A : Claim C Γ} {Q : Labelled C Γ Γ'} {ls : List Label} :
      Reaches (.assert A Q) ls A.labels ls
  | assert {Γ Γ' : Ctx} {A : Claim C Γ} {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label}
      (h : Reaches Q ls Ls ls') : Reaches (.assert A Q) ls Ls ls'
  | code {Γ Γ₀ Γ' : Ctx} {P : Prog C Γ Γ₀} {Q : Labelled C Γ₀ Γ'} {ls Ls ls' : List Label}
      (h : Reaches Q ls Ls ls') : Reaches (.code P Q) ls Ls ls'
  | label {Γ Γ' : Ctx} {L : Name} {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label}
      (h : Reaches Q (.named L :: ls) Ls ls') : Reaches (.label L Q) ls Ls ls'
  | thn {Γ Γ₂ Γ₃ Γ' : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂} {els : Labelled C Γ Γ₃}
      {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label} (h : Reaches thn ls Ls ls') :
      Reaches (.ite c thn els Q) ls Ls ls'
  | els {Γ Γ₂ Γ₃ Γ' : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂} {els : Labelled C Γ Γ₃}
      {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label} (h : Reaches els ls Ls ls') :
      Reaches (.ite c thn els Q) ls Ls ls'
  | join {Γ Γ₂ Γ₃ Γ' : Ctx} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₂} {els : Labelled C Γ Γ₃}
      {Q : Labelled C Γ Γ'} {ls ls₁ Ls ls' : List Label}
      (h₁ : Exits (.ite c thn els (.nil (Γ := Γ))) ls ls₁) (h : Reaches Q ls₁ Ls ls') :
      Reaches (.ite c thn els Q) ls Ls ls'
  | head {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls : List Label} : Reaches (.loop I c body Q) ls I.labels ls
  | body {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label} (h : Reaches body ls Ls ls') :
      Reaches (.loop I c body Q) ls Ls ls'
  | turn {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls ls₁ Ls ls' : List Label} (h₁ : Exits body ls ls₁)
      (h : Reaches (.loop I c body Q) ls₁ Ls ls') : Reaches (.loop I c body Q) ls Ls ls'
  | done {Γ Γ₂ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₂}
      {Q : Labelled C Γ Γ'} {ls Ls ls' : List Label} (h : Reaches Q ls Ls ls') :
      Reaches (.loop I c body Q) ls Ls ls'

/-- **Some control path to a read misses its label**: a claim of `P`, or the
postcondition `ens` at its end, reads a label the path did not capture. -/
def MissesLabel {Γ Γ' : Ctx} (P : Labelled C Γ Γ') (ens : Claim C Γ') : Prop :=
  (∃ Ls ls L, Reaches P [.entry] Ls ls ∧ L ∈ Ls ∧ L ∉ ls) ∨
    ∃ ls L, Exits P [.entry] ls ∧ L ∈ ens.labels ∧ L ∉ ls

end Solidity.LabelledOld
