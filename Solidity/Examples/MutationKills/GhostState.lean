import Solidity.Calculus.GhostState.Rules
import Solidity.Syntax.Splice

/-!
# Mutation kills: ghost state

Each theorem states a property of a definition of `Types.lean`, `Syntax.lean`, `Run.lean` or
`Rules.lean` in `Calculus/GhostState/` that one small change of the definition breaks, although
the modules that use the definition still checked under it (protocol of
`docs/audits/direction-tools/mutation-run/`).  The docstrings name the change.  A printer has no
theorem: its output is guarded.
-/

namespace Solidity.Examples.MutationKills.GhostState

open Solidity.GhostState

variable {C : Contract} {F Δ : GCtx} {Γ : Ctx} {T : GTy}

/-! ## Ghost variables and scopes -/

/-- An uninitialized ghost variable holds the default of its type: an `int` is `0`.
Mutant: `GEnv.dflt` starts an `int` at `1`. -/
theorem get_dflt : {Δ : GCtx} → {T : GTy} → (i : GIdx Δ T) → GEnv.get i (GEnv.dflt Δ) = T.dflt
  | _, _, .here => rfl
  | _, _, .there i => get_dflt i

/-- The end of a scope that declared no ghost local changes no ghost variable.
Mutant: `GExt.drop` resets the locals of such a scope. -/
theorem drop_refl (g : GSt F Δ) : g.drop .refl = g := rfl

/-- `{ ghost T x := v; }` leaves every outer ghost variable as it was.  Mutants:
`GExt.drop` or `GSt.drop` resets the outer locals. -/
theorem drop_push (g : GSt F Δ) (v : T.Den) : (g.push v).drop (.push .refl) = g := rfl

/-! ## Expressions -/

section Expressions

variable {ρ : GTy → Type} (r : {T : GTy} → ρ T → T.Den) (g : GSt F Δ)

/-- `a + b` is the integer sum.  Mutant: `GOp.den` subtracts. -/
theorem eval_add (a b : GExp ρ F Δ .int) : (GExp.op .add a b).eval r g =
    (show Int from a.eval r g) + (show Int from b.eval r g) := rfl

/-- `a - b` is the integer difference.  Mutant: `GOp.den` adds. -/
theorem eval_sub (a b : GExp ρ F Δ .int) : (GExp.op .sub a b).eval r g =
    (show Int from a.eval r g) - (show Int from b.eval r g) := rfl

/-- `true` counts as `1` and `false` as `0`.  Mutant: `toInt` swaps them. -/
theorem eval_toInt_bool (b : Bool) :
    (GExp.toInt (.lit (p := .bool) b) : GExp ρ F Δ .int).eval r g = (if b then 1 else 0 : Int) :=
  rfl

/-- A runtime `int` keeps its sign as a ghost integer.  Mutant: `toInt` takes the
absolute value. -/
theorem eval_toInt_int (n : PrimTy.int.Denote) :
    (GExp.toInt (.lit n) : GExp ρ F Δ .int).eval r g = n.1 := rfl

end Expressions

/-- Ghost code reads the value a defined ledger term has.  Mutant: `Read.eval` returns
`0` for every `int` term. -/
theorem read_int (σ : State C Γ) (t : Tm C Γ .kint) (n : Int) (h : t.eval σ = some n) :
    (Read.int t).eval σ = n :=
  congrArg (fun o : Option Int => o.getD 0) h

/-! ## Runs -/

private def Log : Contract := contract!{ uint total; uint[] items; }

/-- `ghost seq<int> history;` -/
private abbrev Fields : GCtx := [.seq .int]

/-- `history := history + [e];` -/
private abbrev log {Γ : Ctx} {Δ : GCtx} (e : GExp (Read Log Γ) Fields Δ .int) :
    GhostStmt (Read Log Γ) Fields Δ Δ :=
  .set (.field .here) (.snoc (.var (.field .here)) e)

/-- The history a program leaves, from deployment and an empty history; `none` where it halts. -/
private def left {Δ : GCtx} (P : GProg Log Fields [] [] [] Δ) : Option (List Int) :=
  (P.run (State.init Log) ⟨([], ()), ()⟩).toOption.map fun o => o.2.fields.1

/-- `ghost int n := 5; s; history := history + [n];` -/
private abbrev around (s : GStmt Log Fields [] [.int] []) : GProg Log Fields [] [] [] [.int] :=
  .ghost (.decl .int (.user "n") (some (.num 5))) (.stmt s
    (.ghost (log (.var (.local .here))) .nil))

/-- The body of `f() returns (uint[] storage r)`: `history := history + [1]; r = items;` -/
private abbrev items : GProg Log Fields ([.alias (.array (.prim .uint))] ++ []) []
    ([.alias (.array (.prim .uint))] ++ []) [] :=
  .ghost (log (.num 1)) (.stmt (.code (.rebind .here (.path (.loc (.root "items" rfl))))) .nil)

/-- A ghost local keeps its value over a block, here `{ }`.  Mutant: `GRun.leave` resets the
locals outside the block. -/
theorem block_keeps_local : left (around (.block .nil)) = some [5] := by decide +kernel

/-- A ghost local keeps its value over a call.  Mutant: `GRun.call` resets the caller's
locals. -/
theorem call_keeps_local : left (around (.call "f" .nil .none .nil)) = some [5] := by
  decide +kernel

/-- `f().push();`: what `f` assigned to a ghost field stays.  Mutant: `GRun.callReceiver`
returns the ghost state from before the call. -/
theorem receiver_keeps_field :
    left (.stmt (.callReceiver "f" .nil (.user "r") items (.push none rfl)) .nil) = some [1] := by
  decide +kernel

/-- `f().push(v);`: what the code of `v` assigned to a ghost field stays too, after what `f`
assigned.  Mutant: `GRun.callReceiverPush` returns the ghost state from before that code. -/
theorem receiverPush_keeps_field :
    left (.stmt (.callReceiverPush "f" .nil (.user "r") items (.ghost (log (.num 2)) .nil)
      (.val (.simple (.lit (p := .uint) 5 rfl)))) .nil) = some [1, 2] := by
  decide +kernel

/-! ## Rules

An update or a declaration is carried out inside each connective.  Mutants: the rule for the
connective rewrites the formula to itself, which is sound and gets nowhere. -/

section Rules

variable (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T) (y : Var)
  (d : Option (GExp (Read C Γ) F Δ T))

/-- `{x := e} ¬φ`, by `GhostTaclet.ghostUpdateNot`. -/
theorem steps_update_not {φ φ' : GSpec C F Γ Δ} (h : GhostSteps dl{ ghostUpd x := e ; φ } φ') :
    GhostSteps dl{ ghostUpd x := e ; .not φ } (.not φ') :=
  .trans (.rule (.ghostUpdateNot ..)) (.not h)

/-- `{x := e} (φ ∧ ψ)`, by `GhostTaclet.ghostUpdateAnd`. -/
theorem steps_update_and {φ φ' ψ ψ' : GSpec C F Γ Δ}
    (h : GhostSteps dl{ ghostUpd x := e ; φ } φ') (h' : GhostSteps dl{ ghostUpd x := e ; ψ } ψ') :
    GhostSteps dl{ ghostUpd x := e ; .and φ ψ } (.and φ' ψ') :=
  .trans (.rule (.ghostUpdateAnd ..)) (.and h h')

/-- `{x := e} (φ → ψ)`, by `GhostTaclet.ghostUpdateImp`. -/
theorem steps_update_imp {φ φ' ψ ψ' : GSpec C F Γ Δ}
    (h : GhostSteps dl{ ghostUpd x := e ; φ } φ') (h' : GhostSteps dl{ ghostUpd x := e ; ψ } ψ') :
    GhostSteps dl{ ghostUpd x := e ; .imp φ ψ } (.imp φ' ψ') :=
  .trans (.rule (.ghostUpdateImp ..)) (.imp h h')

/-- `{T y := d} ¬φ`, by `GhostTaclet.ghostDeclNot`. -/
theorem steps_decl_not {φ : GSpec C F Γ (T :: Δ)} {φ' : GSpec C F Γ Δ}
    (h : GhostSteps dl{ ghostDecl y := d ; φ } φ') :
    GhostSteps dl{ ghostDecl y := d ; .not φ } (.not φ') :=
  .trans (.rule (.ghostDeclNot ..)) (.not h)

/-- `{T y := d} (φ ∧ ψ)`, by `GhostTaclet.ghostDeclAnd`. -/
theorem steps_decl_and {φ ψ : GSpec C F Γ (T :: Δ)} {φ' ψ' : GSpec C F Γ Δ}
    (h : GhostSteps dl{ ghostDecl y := d ; φ } φ') (h' : GhostSteps dl{ ghostDecl y := d ; ψ } ψ') :
    GhostSteps dl{ ghostDecl y := d ; .and φ ψ } (.and φ' ψ') :=
  .trans (.rule (.ghostDeclAnd ..)) (.and h h')

/-- `{T y := d} (φ → ψ)`, by `GhostTaclet.ghostDeclImp`. -/
theorem steps_decl_imp {φ ψ : GSpec C F Γ (T :: Δ)} {φ' ψ' : GSpec C F Γ Δ}
    (h : GhostSteps dl{ ghostDecl y := d ; φ } φ') (h' : GhostSteps dl{ ghostDecl y := d ; ψ } ψ') :
    GhostSteps dl{ ghostDecl y := d ; .imp φ ψ } (.imp φ' ψ') :=
  .trans (.rule (.ghostDeclImp ..)) (.imp h h')

/-- `{T y := d} φ` is `φ` where `φ` names no ghost variable, by `GhostTaclet.ghostDeclDrop`. -/
theorem steps_decl_free (φ : Spec C Γ) :
    GhostSteps (F := F) dl{ ghostDecl y := d ; .base φ } (.base φ) :=
  .rule (.ghostDeclDrop ..)

end Rules

/-! ## Notation -/

section Notation

variable (a b : GExp (Read C Γ) F Δ .int) (φ ψ : GSpec C F Γ Δ)

/-- `ghostLe a , b` says `a ≤ b`.  Mutant: the notation swaps its sides. -/
theorem le_notation (σ : State C Γ) (g : GSt F Δ) : dl{ ghostLe a , b }.sat σ g ↔
    (show Int from a.eval (Read.eval σ) g) ≤ (show Int from b.eval (Read.eval σ) g) := Iff.rfl

/-- `ghostAnd φ , ψ` says both.  Mutant: the notation repeats `φ` and forgets `ψ`. -/
theorem and_notation (σ : State C Γ) (g : GSt F Δ) :
    dl{ ghostAnd φ , ψ }.sat σ g ↔ φ.sat σ g ∧ ψ.sat σ g := Iff.rfl

-- Mutants: `printLe` and `printAnd` swap their sides, `printFree` prints a negation and
-- `printDecl` an update.
/-- info: dl{ghostLe a , b } : GSpec C F Γ Δ -/
#guard_msgs in #check dl{ ghostLe a , b }
/-- info: dl{ghostAnd φ , ψ } : GSpec C F Γ Δ -/
#guard_msgs in #check dl{ ghostAnd φ , ψ }

variable (χ : Spec C Γ) (y : Var) (e : GExp (Read C Γ) F Δ T) (φ' : GSpec C F Γ (T :: Δ))

/-- info: dl{ghostFree χ } : GSpec C F Γ Δ -/
#guard_msgs in #check (dl{ ghostFree χ } : GSpec C F Γ Δ)
/-- info: dl{ghostDecl y := some e ; φ' } : GSpec C F Γ Δ -/
#guard_msgs in #check dl{ ghostDecl y := some e ; φ' }

end Notation

/-- info: 'Solidity.Examples.MutationKills.GhostState.get_dflt' does not depend on any axioms -/
#guard_msgs in #print axioms get_dflt
/-- info: 'Solidity.Examples.MutationKills.GhostState.drop_refl' does not depend on any axioms -/
#guard_msgs in #print axioms drop_refl
/-- info: 'Solidity.Examples.MutationKills.GhostState.drop_push' does not depend on any axioms -/
#guard_msgs in #print axioms drop_push
/-- info: 'Solidity.Examples.MutationKills.GhostState.eval_add' does not depend on any axioms -/
#guard_msgs in #print axioms eval_add
/-- info: 'Solidity.Examples.MutationKills.GhostState.eval_sub' does not depend on any axioms -/
#guard_msgs in #print axioms eval_sub
/-- info: 'Solidity.Examples.MutationKills.GhostState.eval_toInt_bool' does not depend on any axioms -/
#guard_msgs in #print axioms eval_toInt_bool
/-- info: 'Solidity.Examples.MutationKills.GhostState.eval_toInt_int' does not depend on any axioms -/
#guard_msgs in #print axioms eval_toInt_int
/-- info: 'Solidity.Examples.MutationKills.GhostState.read_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_int
/-- info: 'Solidity.Examples.MutationKills.GhostState.block_keeps_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms block_keeps_local
/-- info: 'Solidity.Examples.MutationKills.GhostState.call_keeps_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_keeps_local
/-- info: 'Solidity.Examples.MutationKills.GhostState.receiver_keeps_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms receiver_keeps_field
/-- info: 'Solidity.Examples.MutationKills.GhostState.receiverPush_keeps_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms receiverPush_keeps_field
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_update_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_update_not
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_update_and' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_update_and
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_update_imp' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_update_imp
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_decl_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_decl_not
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_decl_and' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_decl_and
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_decl_imp' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_decl_imp
/-- info: 'Solidity.Examples.MutationKills.GhostState.steps_decl_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_decl_free
/-- info: 'Solidity.Examples.MutationKills.GhostState.le_notation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms le_notation
/-- info: 'Solidity.Examples.MutationKills.GhostState.and_notation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms and_notation

end Solidity.Examples.MutationKills.GhostState
