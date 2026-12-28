import Solidity.Calculus.GhostState.Rules
import Solidity.Calculus.GhostState.SourceErase
import Solidity.Calculus.Sum.Update
import Solidity.Syntax.Splice

/-!
# Hunt: ghost state and its erasure

**Claim attacked.** Ghost state lets one prove a statement about a plain contract that is false of
it.  The attacks below, on `contract Purse { uint total; uint[] list; }`, found none: each is
refused by a type, or proves only what holds of the erased program, or claims something of the
ghost state that an explicit run refutes.

1. **Flow.** A ghost expression is no value, condition or argument of a program (three pinned type
   errors), and by no route does ghost state reach the runtime: `independent` (its cases `no_copy`,
   `no_branch`), and `source_blind` for the Source evaluator.
2. **Halts.** A runtime statement is no ghost statement (pinned).  A run halts exactly when the
   erased one does, with the same halt (`halts_iff`): a ghost counter does not end `while (true)`
   (`spin_diverges`); a ghost read of `list[0]` past the end does not revert, where the runtime
   read does (`bad_read`).
3. **Assumptions.** One that no state satisfies proves anything (`impossible_proves`); one with no
   ghost value at some runtime states says nothing there: `even_proves` is valid, its plain part
   false (`plain_false`, `no_ghost`).  What is proved is the implication; the plain claim follows
   where a ghost state satisfies the assumption (`discharge`) or with none (`plain_of_steps`).
4. **Names.** The name of a ghost local is never looked up (`name_irrelevant`): ghosts called
   `total` and `n` leave the state variable, the local and the ghost field of that name alone
   (`shadow_state`, `shadow_local`, `shadow_field`).
5. **Reverts.** A ghost update in a branch that reverts is not seen after it (`branch_undone`,
   `diamond_refuted`), nor in the `catch` of a self-call that reverted (`catch_undone`).
6. **Arithmetic.** The ghost operators are exact, and their result is no `uint` (pinned).  After
   `n := total + 1`, `total == n` holds where a checked `total = total + 1` ends (`checked_exact`),
   and is false after an unchecked one at `2^256 - 1` (`unchecked_refuted`), where the wrapped
   `total == 0` holds with and without the ghost (`plain_wraps`); ghost `total + 1` is never `0`
   (`no_wrap`).  A ghost *read* of the runtime sum gives `0` there (`read_sum`): the wrapped sum
   of the unchecked `+`, and the default of the type for the checked one, which has no value.

**A reading to know, not a finding.** A ghost atom gives a runtime read with no value the default of
its type (`Calculus/GhostState/Types.lean`), where the plain equation is false: `list[0] == 0` holds
of the empty array as a ghost atom only (`default_read`).

Not attacked: the written form of ghost code, where names are resolved (`Solidity/GhostSpec/`).
Points 2 to 6 are attacked in the calculus only, not in Source bodies.
-/

namespace Solidity.HuntGhostState

open Solidity.GhostState
open Solidity.MappingSum (Word readWord read_save)

def Purse : Contract := contract!{ uint total; uint[] list; }

/-- `ghost int n; ghost bool b; ghost uint u;`, fields. -/
abbrev Fields : GCtx := [.int, .val .bool, .val .uint]

section
variable {Γ : Ctx} {Δ : GCtx}

abbrev n : GVar Fields Δ .int := .field .here
abbrev b : GVar Fields Δ (.val .bool) := .field (.there .here)
abbrev u : GVar Fields Δ (.val .uint) := .field (.there (.there .here))

/-- `total`, a term of the logic. -/
abbrev total : Tm Purse Γ (.val .uint) := .app2 .find (.app0 .storage) (.app0 (.root "total" rfl))

/-- `total` as a ghost `int`. -/
abbrev totalInt : GExp (Read Purse Γ) Fields Δ .int := .toInt (.read (.val total))

/-- `k`, a term of the logic. -/
abbrev word (k : PrimTy.uint.Denote) : Tm Purse Γ (.val .uint) := .app0 (.lit k)

abbrev store (v : Val Purse Γ .uint) : Stmt Purse Γ Γ := .assign (.root "total" rfl) (.val v)

/-- `total`, a value of the program. -/
abbrev readTotal : Val Purse Γ .uint := .read (.root "total" rfl)

/-- `1`, a value of the program. -/
abbrev one : Val Purse Γ .uint := .simple (.lit 1 rfl)
end

abbrev totalAt : SRef Purse (.prim .uint) := .ofRoot "total" rfl

/-- The deployed contract with `total` set to `k`. -/
def holding (k : PrimTy.uint.Denote) : State Purse [] :=
  { State.init Purse with
    storage := ((Storage.init Purse).save totalAt (.prim k)).getD (Storage.init _)
    tx := { selfAddress := ⟨7, rfl⟩ } }

/-- The ghost state `n`, `b`, `u`. -/
def ghosts (n : Int) (b : Bool := false) (u : PrimTy.uint.Denote := ⟨0, rfl⟩) : GSt Fields [] :=
  ⟨(n, b, u, ()), ()⟩

/-- What a run leaves in `total` and in `n`; `none` where it halts. -/
def left {Γ' : Ctx} {Δ' : GCtx} (P : GProg Purse Fields [] [] Γ' Δ') (σ : State Purse [])
    (g : GSt Fields []) : Option (Int × Int) :=
  (P.run σ g).toOption.map fun o =>
    (toInt (p := .uint) ((Read.val total).eval o.1.st), o.2.fields.1)

/-- A run whose end is computed. -/
theorem ends {α β : Type} {f : α → β} {v : β} {r : TRes α} (h : r.toOption.map f = some v) :
    ∃ a, r = .ok a ∧ f a = v :=
  match r, h with | .ok a, h => ⟨a, rfl, Option.some.inj h⟩

/-- A run computed to revert. -/
def reverts {α : Type} : TRes α → Bool
  | .error .revert => true
  | _ => false

theorem of_reverts {α : Type} {r : TRes α} (h : reverts r = true) : r = .error .revert := by
  unfold reverts at h
  split at h <;> first | rfl | exact nomatch h

/-- What a derivation by the ghost rules proves of a plain statement holds of the erased program,
in every runtime state: the ghost state quantified over is never empty. -/
theorem plain_of_steps {C : Contract} {F : GCtx} {Γ' : Ctx} {Δ Δ' : GCtx} {m : Modality}
    {P : GProg C F [] Δ Γ' Δ'} {φ : Spec C Γ'} {ψ : GSpec C F [] Δ}
    (h : GhostSteps (.modal m P (.base φ)) ψ) (hψ : ψ.Valid) (σ : State C []) :
    (specModal m P.erase φ).sat σ :=
  let g : GSt F Δ := ⟨GEnv.dflt F, GEnv.dflt Δ⟩
  (sat_modal_base m P φ σ g).mp ((h.sound σ g).mpr (hψ σ g))

/-! ## 1. A ghost value in a real variable, a branch condition, a call argument -/

/--
error: Application type mismatch: The argument
  e
has type
  GExp (Read Purse []) Fields [] (GTy.val PrimTy.uint)
but is expected to have type
  Val Purse [] PrimTy.uint
in the application
  store e
-/
#guard_msgs in
example (e : GExp (Read Purse []) Fields [] (.val .uint)) : Stmt Purse [] [] := store e

/--
error: Application type mismatch: The argument
  e
has type
  GExp (Read Purse []) Fields [] (GTy.val PrimTy.bool)
but is expected to have type
  Val Purse [] PrimTy.bool
in the application
  GStmt.ite e
-/
#guard_msgs in
example (e : GExp (Read Purse []) Fields [] (.val .bool)) : GStmt Purse Fields [] [] [] :=
  .ite e .nil .nil

/--
error: Application type mismatch: The argument
  e
has type
  GExp (Read Purse []) Fields [] (GTy.val PrimTy.uint)
but is expected to have type
  Val Purse [] PrimTy.uint
in the application
  Args.nil.snoc PrimTy.uint (Var.user "a") e
-/
#guard_msgs in
example (e : GExp (Read Purse []) Fields [] (.val .uint)) : Args Purse [] [.val .uint] :=
  .snoc .nil .uint (.user "a") e

/-- **No route from ghost to runtime state**: what is read of the runtime end is a function of the
ghost state only if that function is constant. -/
theorem independent {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} {α : Type}
    (P : GProg C F Γ Δ Γ' Δ') (σ : State C Γ) (seen : Out C σ.H Γ' → α) (secret : GSt F Δ → α)
    (h : ∀ g, ∃ o, P.run σ g = .ok o ∧ seen o.1 = secret g) (g g' : GSt F Δ) :
    secret g = secret g' := by
  obtain ⟨o, ho, e⟩ := h g
  obtain ⟨o', ho', e'⟩ := h g'
  have hb := (P.run_erase σ g).trans (P.run_erase σ g').symm
  rw [ho, ho'] at hb
  rw [← e, ← e', show o.1 = o'.1 from Except.ok.inj hb]

/-- No program does `total = u;`. -/
theorem no_copy {Γ' : Ctx} {Δ' : GCtx} (P : GProg Purse Fields [] [] Γ' Δ') (σ : State Purse []) :
    ¬ ∀ g, ∃ o, P.run σ g = .ok o ∧ (Read.val total).eval o.1.st = g.get u := fun h =>
  absurd (independent P σ (fun o => (Read.val total).eval o.st) (·.get u) h
    (ghosts 0 false ⟨0, rfl⟩) (ghosts 0 false ⟨1, rfl⟩)) (by decide)

/-- No program does `if (b) { … }`, ending with `total == 0` exactly where `b` is `true`. -/
theorem no_branch {Γ' : Ctx} {Δ' : GCtx} (P : GProg Purse Fields [] [] Γ' Δ')
    (σ : State Purse []) :
    ¬ ∀ g, ∃ o, P.run σ g = .ok o ∧
      decide ((Read.val total).eval o.1.st = ⟨0, rfl⟩) = g.get b := fun h =>
  absurd (independent P σ (fun o => decide ((Read.val total).eval o.st = ⟨0, rfl⟩)) (·.get b) h
    (ghosts 0 false) (ghosts 0 true)) (by decide)

/-- The Source evaluator's end and transaction state do not depend on the ghost state either. -/
theorem source_blind {E : Source.Env} {F : GCtx} {R : List Source.STy} {M : Bool}
    {k : Source.SCtx} {Γ Γ' : Source.RCtx} {Δ Δ' : GCtx} (b : Src.GItems E F R M k Γ Δ Γ' Δ')
    (G : Source.Glob E) (Fr₀ : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
    (l : Source.Locals E.layout Γ) (g g' : GSt F Δ) (plan : Source.FailureExecution.RuntimePlan)
    (cd : Bool) :
    Src.GOut.rt <$> b.exec G Fr₀ n nps ph l g plan cd =
      Src.GOut.rt <$> b.exec G Fr₀ n nps ph l g' plan cd :=
  (b.exec_erase G Fr₀ n nps ph l g plan cd).trans (b.exec_erase G Fr₀ n nps ph l g' plan cd).symm

/-! ## 2. Ghost code that halts, loops or reverts -/

/--
error: Type mismatch
  Stmt.revert
has type
  Stmt Purse [] []
but is expected to have type
  GhostStmt (Read Purse []) Fields [] []
-/
#guard_msgs in
example : GhostStmt (Read Purse []) Fields [] [] := (Stmt.revert : Stmt Purse [] [])

/-- **The same halt**: erasure adds no run and removes none. -/
theorem halts_iff {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} (P : GProg C F Γ Δ Γ' Δ')
    (σ : State C Γ) (g : GSt F Δ) (e : THalt) :
    P.run σ g = .error e ↔ Prog.run σ P.erase = .error e := by
  rw [← P.run_erase σ g]
  cases P.run σ g <;> simp [Except.map]

/-- `while (true) { ghost n := n + 1; }` -/
abbrev spin : GProg Purse Fields [] [] [] [] :=
  .stmt (.loop .auto (.simple (.bool true))
    (.ghost (.set n (.op .add (.var n) (.num 1))) .nil)) .nil

/-- The ghost counter ends the loop no more than `while (true) { }` ends. -/
theorem spin_diverges (σ : State Purse []) (g : GSt Fields []) :
    Prog.run σ spin.erase = .error .diverge ∧ spin.run σ g = .error .diverge := by
  have h : spin.run σ g = .error .diverge := by
    show (TLoop.run _ _ _ >>= _) = _
    rw [TLoop.run_induct (P := fun _ => True) (Q := (· = .error .diverge)) trivial
      (fun _ _ => trivial) rfl]
    rfl
  exact ⟨(halts_iff spin σ g _).mp h, h⟩

/-- `list[0]`, a value of the program. -/
abbrev firstEntry : Val Purse [] .uint :=
  .read (.index (.arr .dyn) (.loc (.root "list" rfl)) (.simple (.lit 0 rfl)))

/-- `ghost n := list[0];` ends with the default where `total = list[0];` reverts. -/
theorem bad_read :
    left (.ghost (.set n (.toInt (.read (.val firstEntry.lower)))) .nil) (holding ⟨5, rfl⟩)
      (ghosts 3) = some (5, 0) ∧
    Prog.run (holding ⟨5, rfl⟩) (.cons (store firstEntry) .nil) = .error .revert :=
  ⟨by decide +kernel, of_reverts (by decide +kernel)⟩

/-! ## 3. An assumption about a ghost variable that no state satisfies -/

/-- `n == 0 && n == 1` -/
abbrev impossible : GSpec Purse Fields [] [] := .and (.eq (.var n) (.num 0)) (.eq (.var n) (.num 1))

/-- It proves every statement over `Purse` and these ghost fields. -/
theorem impossible_proves (φ : GSpec Purse Fields [] []) : (GSpec.imp impossible φ).Valid :=
  fun _ _ ⟨h, h'⟩ => absurd (show (0 : Int) = 1 from h.symm.trans h') (by decide)

abbrev even : GSpec Purse Fields [] [] := .eq totalInt (.op .mul (.num 2) (.var n))

abbrev notOne : Spec Purse [] := .not (.eq total (word ⟨1, rfl⟩))

/-- `total == 2 * n -> [ ghost n := 0; ] total != 1` is valid, -/
theorem even_proves :
    (GSpec.imp even (.modal .box (.ghost (.set n (.num 0)) .nil) (.base notOne))).Valid := by
  intro σ g h
  show Modality.box.afterRunTR _ (.ok _)
  refine ⟨fun ⟨v, hv, h1⟩ => ?_, nofun⟩
  have h' : toInt (p := .uint) ((total.eval σ).getD (PrimTy.dflt .uint)) = 2 * g.fields.1 := h
  rw [show total.eval σ = some v from hv] at h'
  cases h1
  exact absurd (show (1 : Int) = 2 * g.fields.1 from h') (by omega)

/-- its plain part, of the erased program, is false at `total == 1`, under both modalities, -/
theorem plain_false (m : Modality) : ¬ (specModal m .nil notOne).sat (holding ⟨1, rfl⟩) := fun h =>
  (show m.afterRunTR _ (.ok _) from (specModal_sat ..).mp h).1 ⟨⟨1, rfl⟩, rfl, rfl⟩

/-- where no ghost state satisfies the assumption. -/
theorem no_ghost (g : GSt Fields []) : ¬ even.sat (holding ⟨1, rfl⟩) g := by
  exact fun h => by have h : (1 : Int) = 2 * g.fields.1 := h; omega

/-- The plain claim follows where some ghost state satisfies the assumption. -/
theorem discharge {C : Contract} {F : GCtx} {Γ' : Ctx} {Δ Δ' : GCtx} {A : GSpec C F [] Δ}
    {m : Modality} {P : GProg C F [] Δ Γ' Δ'} {φ : Spec C Γ'}
    (h : (GSpec.imp A (.modal m P (.base φ))).Valid) {σ : State C []} {g : GSt F Δ}
    (hA : A.sat σ g) : (specModal m P.erase φ).sat σ :=
  (sat_modal_base m P φ σ g).mp (h σ g hA)

/-! ## 4. A ghost variable named as a state variable or a local -/

/-- A ghost variable runs the same under any name. -/
theorem name_irrelevant {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} {T : GTy} (x y : Var)
    (e : Option (GExp (Read C Γ) F Δ T)) (P : GProg C F Γ (T :: Δ) Γ' Δ') (σ : State C Γ)
    (g : GSt F Δ) :
    (GProg.ghost (.decl T x e) P).run σ g = (GProg.ghost (.decl T y e) P).run σ g := by
  rw [run_ghost, run_ghost]; cases e <;> rfl

/-- `ghost int total := 7; total = total + 1; ghost n := total;`, the last one the ghost `total`. -/
def shadowState : GProg Purse Fields [] [] [] [.int] :=
  .ghost (.decl .int (.user "total") (some (.num 7)))
    (.stmt (.code (store (.binop .add rfl rfl readTotal one)))
      (.ghost (.set n (.var (.local .here))) .nil))

/-- `total` goes from `2` to `3`, not to `8`. -/
theorem shadow_state : left shadowState (holding ⟨2, rfl⟩) (ghosts 0) = some (3, 7) := by rfl

/-- `uint n = 1; ghost int n := 7; total = n;` -/
def shadowLocal : GProg Purse Fields [] [] [.val .uint] [.int] :=
  .stmt (.code (.declLocal .uint (.user "n") (some one)))
    (.ghost (.decl .int (.user "n") (some (.num 7)))
      (.stmt (.code (store (.simple (.local .here)))) .nil))

/-- `total` is the runtime `n`. -/
theorem shadow_local : left shadowLocal (holding ⟨2, rfl⟩) (ghosts 4) = some (1, 4) := by rfl

/-- `{ ghost int n := 7; ghost n := 8; }`, both the ghost local `n`: the field `n` stays. -/
theorem shadow_field : left (.stmt (.block (.ghost (.decl .int (.user "n") (some (.num 7)))
    (.ghost (.set (.local .here) (.num 8)) .nil))) .nil) (holding ⟨2, rfl⟩) (ghosts 4) =
    some (2, 4) := by rfl

/-! ## 5. A ghost update in a branch that reverts -/

/-- `if (total == 0) { ghost n := 1; revert(); }` -/
abbrev guarded : GProg Purse Fields [] [] [] [] :=
  .stmt (.ite (.binop .eqB rfl rfl readTotal (.simple (.lit 0 rfl)))
    (.ghost (.set n (.num 1)) (.stmt (.code .revert) .nil)) .nil) .nil

/-- Wherever the program ends, its ghost state is the one it started in. -/
theorem branch_undone (σ : State Purse []) (g : GSt Fields []) (o)
    (h : guarded.run σ g = .ok o) : o.2 = g := by
  change ((Val.evalT σ _ >>= _) >>= _) = _ at h
  cases hc : Val.evalT σ (.binop .eqB rfl rfl readTotal (.simple (.lit 0 rfl)) :
      Val Purse [] .bool) with
  | error e => rw [hc] at h; exact nomatch h
  | ok v =>
    rw [hc] at h
    cases (v : Bool) <;> cases h
    rfl

/-- `⟨ … ⟩ n == 1` is false where the branch is taken, and the erased program reverts there. -/
theorem diamond_refuted (g : GSt Fields []) :
    ¬ (GSpec.modal .diamond guarded (.eq (.var n) (.num 1))).sat (holding ⟨0, rfl⟩) g ∧
    Prog.run (holding ⟨0, rfl⟩) guarded.erase = .error .revert := by
  have h : Prog.run (holding ⟨0, rfl⟩) guarded.erase = .error .revert := by rfl
  refine ⟨fun hs => ?_, h⟩
  change Modality.diamond.afterRunTR _ (GProg.run _ _ _) at hs
  rw [(halts_iff _ _ g _).mpr h] at hs
  exact nomatch hs.1

/-- `try this.f() { } catch { }`, with `ghost n := n + 1; total = 1; revert();` the body of `f`. -/
def attempt : GProg Purse Fields [] [] [] [] :=
  .stmt (.tryCall ⟨.env .selfAddress rfl, "f", [], .call, .site 0⟩ .nil .nil .nil .none .nil .nil
    .nil (.ghost (.set n (.op .add (.var n) (.num 1)))
      (.stmt (.code (store one)) (.stmt (.code .revert) .nil))) true) .nil

/-- The attempt is not counted, as its write is not kept. -/
theorem catch_undone : left attempt (holding ⟨5, rfl⟩) (ghosts 3) = some (5, 3) := by rfl

/-! ## 6. Ghost arithmetic read as wrapping or as exact -/

/--
error: Application type mismatch: The argument
  GExp.op GOp.add totalInt (GExp.num 1)
has type
  GExp (Read Purse []) Fields [] GTy.int
but is expected to have type
  GExp (Read Purse []) Fields [] (GTy.val PrimTy.uint)
in the application
  GhostStmt.set u (GExp.op GOp.add totalInt (GExp.num 1))
-/
#guard_msgs in
example : GhostStmt (Read Purse []) Fields [] [] :=
  .set u (GExp.op .add (totalInt (Γ := []) (Δ := [])) (.num 1))

/-- `ghost n := total + 1; total = total + 1;`, the second `+` checked (`add`) or not (`addW`). -/
abbrev bump (op : BinOp) (h : op.accepts .uint = true) (hq : op.ret .uint = .uint) :
    GProg Purse Fields [] [] [] [] :=
  .ghost (.set n (.op .add totalInt (.num 1)))
    (.stmt (.code (store (.binop op h hq readTotal one))) .nil)

/-- `2^256 - 1` -/
def top : PrimTy.uint.Denote := ⟨2 ^ 256 - 1, by decide +kernel⟩

abbrev agrees : GSpec Purse Fields [] [] := .eq totalInt (.var n)

/-- A partial step under the box: with no value it reverts. -/
private theorem box_ofOpt {α : Type} {Q : α → Prop} {o : Option α} (h : ∀ a, o = some a → Q a) :
    Modality.box.afterRunTR Q (TRes.ofOpt o) :=
  match o, h with | none, _ => ⟨trivial, nofun⟩ | some a, h => ⟨h a rfl, nofun⟩

/-- The ghost read of `total` is its storage word. -/
private theorem total_word (σ : State Purse []) :
    toInt (p := .uint) ((Read.val total).eval σ) = readWord σ.storage totalAt := by
  show toInt (p := .uint) (((σ.storage.find totalAt).map SVal.view).getD (PrimTy.dflt .uint)) = _
  unfold readWord
  rcases σ.storage.find totalAt with _ | x
  · rfl
  · cases x; rfl

/-- `[ ghost n := total + 1; total = total + 1; ] total == n`, checked. -/
theorem checked_exact : (GSpec.modal .box (bump .add rfl rfl) agrees).Valid := by
  intro σ g
  change Modality.box.afterRunTR _ (GProg.run _ _ _)
  rw [run_ghost]
  refine (sat_modal_code .box (store (.binop .add rfl rfl readTotal one)) .nil agrees σ _).mpr ?_
  have hv : Modality.box.afterRunTR (fun w : Word => w.1 = readWord σ.storage totalAt + 1)
      (Val.evalT σ (.binop .add rfl rfl readTotal one)) := by
    show Modality.box.afterRunTR _ ((TRes.ofOpt (σ.storage.find totalAt) >>= fun v => pure v.view)
      >>= fun x : Word => TRes.ofOpt (PrimTy.uint.ofInt? (x.1 + 1)))
    refine (Modality.afterRunTR_bind_iff ..).mpr ((Modality.afterRunTR_bind_iff ..).mpr
      (box_ofOpt fun x hx => ⟨box_ofOpt fun w hw => ?_, nofun⟩))
    cases x
    rw [readWord, hx]
    simp only [PrimTy.ofInt?] at hw
    split at hw <;> cases hw <;> rfl
  refine (Modality.afterRunTR_bind_iff ..).mpr ((Modality.afterRunTR_bind_iff ..).mpr ?_)
  cases he : Val.evalT σ (.binop .add rfl rfl readTotal one : Val Purse [] .uint) with
  | error e => rw [he] at hv; exact hv
  | ok w =>
    rw [he] at hv
    refine ⟨⟨(Modality.afterRunTR_bind_iff ..).mpr ⟨(Modality.afterRunTR_bind_iff ..).mpr
      (box_ofOpt fun t ht => ?_), nofun⟩, nofun⟩, nofun⟩
    refine ⟨((GhostTaclet.ghostEmptyModality ..).sound _ _).mpr ?_, nofun⟩
    have ht : σ.storage.save totalAt (.prim w) = some t := ht
    show toInt (p := .uint) ((Read.val total).eval (σ.withStorage t)) =
      toInt (p := .uint) ((Read.val total).eval σ) + 1
    rw [total_word, total_word]
    exact (read_save ht).trans hv.1

/-- The unchecked sum leaves `total == 0` and `n == 2^256` at `total == 2^256 - 1`. -/
theorem unchecked_run :
    left (bump .addW rfl rfl) (holding top) (ghosts 0) = some (0, 2 ^ 256) := by decide +kernel

/-- So `total == n` is false after it. -/
theorem unchecked_refuted (m : Modality) :
    ¬ (GSpec.modal m (bump .addW rfl rfl) agrees).sat (holding top) (ghosts 0) := by
  intro h
  change m.afterRunTR _ (GProg.run _ _ _) at h
  obtain ⟨o, ho, e⟩ := ends unchecked_run
  rw [ho] at h
  exact absurd (show (0 : Int) = 2 ^ 256 from (congrArg Prod.fst e).symm.trans
    ((show _ = _ from h.1).trans (congrArg Prod.snd e))) (by decide +kernel)

/-- `total == 0`, the sum wrapped, holds of the annotated and of the erased program. -/
theorem plain_wraps (m : Modality) :
    (GSpec.modal m (bump .addW rfl rfl) (.base (.eq total (word ⟨0, rfl⟩)))).sat (holding top)
      (ghosts 0) ∧
    (specModal m (bump .addW rfl rfl).erase (.eq total (word ⟨0, rfl⟩))).sat (holding top) := by
  have h : (GSpec.modal m (bump .addW rfl rfl) (.base (.eq total (word ⟨0, rfl⟩)))).sat
      (holding top) (ghosts 0) := by
    obtain ⟨o, ho, e⟩ := ends (f := fun o => total.eval o.1.st) (v := some ⟨0, rfl⟩)
      (r := (bump .addW rfl rfl).run (holding top) (ghosts 0)) (by decide +kernel)
    change m.afterRunTR _ (GProg.run _ _ _)
    rw [ho]
    exact ⟨⟨_, e, rfl⟩, nofun⟩
  exact ⟨h, (sat_modal_base ..).mp h⟩

/-- `total + 1 == 0`, as if ghost `+` wrapped, holds in no state. -/
theorem no_wrap (σ : State Purse []) (g : GSt Fields []) :
    ¬ (GSpec.eq (.op .add totalInt (.num 1)) (.num 0) : GSpec Purse Fields [] []).sat σ g := by
  have := PrimTy.uint_nonneg ((Read.val total).eval σ)
  exact fun h => by have h : ((Read.val total).eval σ).1 + 1 = (0 : Int) := h; omega

/-- `ghost n := total + 1;`, a read of the runtime sum at `2^256 - 1`: `0`, the wrapped sum of the
unchecked `+`, and the default where the checked one has no value. -/
theorem read_sum : ∀ v ∈ [(.binop .addW rfl rfl readTotal one : Val Purse [] .uint),
      .binop .add rfl rfl readTotal one],
    left (.ghost (.set n (.toInt (.read (.val v.lower)))) .nil) (holding top) (ghosts 0) =
      some (2 ^ 256 - 1, 0) := by
  simp only [List.forall_mem_cons]
  exact ⟨by decide +kernel, by decide +kernel, nofun⟩

/-! ## A runtime read with no value -/

/-- `list[0] == 0` on the empty array: true as a ghost atom, false as a plain statement. -/
theorem default_read (g : GSt Fields []) :
    (GSpec.eq (.read (.val firstEntry.lower)) (.lit (p := .uint) ⟨0, rfl⟩) :
      GSpec Purse Fields [] []).sat (holding ⟨0, rfl⟩) g ∧
    ¬ (GSpec.base (.eq firstEntry.lower (word ⟨0, rfl⟩)) :
      GSpec Purse Fields [] []).sat (holding ⟨0, rfl⟩) g :=
  ⟨rfl, fun ⟨_, h, _⟩ => nomatch h⟩

/-! ## Axioms -/

open Lean Elab Command in
run_elab do
  for target in [``plain_of_steps, ``independent, ``no_copy, ``no_branch, ``source_blind,
      ``halts_iff, ``spin_diverges, ``bad_read, ``impossible_proves, ``even_proves, ``plain_false,
      ``no_ghost, ``discharge, ``name_irrelevant, ``shadow_state, ``shadow_local, ``shadow_field,
      ``branch_undone, ``diamond_refuted, ``catch_undone, ``checked_exact, ``unchecked_refuted,
      ``plain_wraps, ``no_wrap, ``read_sum, ``default_read, ``unchecked_run] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntGhostState
