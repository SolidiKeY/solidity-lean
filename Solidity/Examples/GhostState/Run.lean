import Solidity.Calculus.GhostState.Erase
import Solidity.Syntax.Splice

/-!
# Runs of annotated programs

```solidity
contract Steps {
    uint total;
    // ghost seq<int> history;
}
```

What a run leaves in the ghost state: after a block, a branch, a loop, a call
and a revert; what a statement over ghost state says of it; and that the
runtime end is the one of the program without ghost code.
-/

namespace Solidity.Examples.GhostState.Run

open Solidity.GhostState

def Steps : Contract := contract!{ uint total; }

/-- `ghost seq<int> history;` -/
abbrev Fields : GCtx := [.seq .int]

private abbrev history {Δ : GCtx} : GVar Fields Δ (.seq .int) := .field .here

/-- `history := history + [total];`, read where it stands. -/
private abbrev note {Γ : Ctx} {Δ : GCtx} : GhostStmt (Read Steps Γ) Fields Δ Δ :=
  .set history (.snoc (.var history)
    (.toInt (.read (.val (.app2 .find (.app0 .storage) (.app0 (.root "total" rfl)))))))

/-- `total += 1;` -/
private abbrev bump {Γ : Ctx} : Stmt Steps Γ Γ :=
  .opAssign .add rfl rfl (.root "total" rfl) (.simple (.lit 1 rfl))

/-- `total < 3` -/
private abbrev small {Γ : Ctx} : Val Steps Γ .bool :=
  .binop .lt rfl rfl (.read (.root "total" rfl)) (.simple (.lit 3 rfl))

/-- The history a program leaves, from deployment; `none` where it halts. -/
private def left {Γ : Ctx} {Δ : GCtx} (P : GProg Steps Fields [] [] Γ Δ) : Option (List Int) :=
  (P.run { State.init Steps with tx := { selfAddress := ⟨7, rfl⟩ } }
    ⟨GEnv.dflt Fields, ()⟩).toOption.map fun o => o.2.fields.1

/-- `total += 1; ghost history := history + [total];` -/
private abbrev step {Γ : Ctx} {Δ : GCtx} : GProg Steps Fields Γ Δ Γ Δ :=
  .stmt (.code bump) (.ghost note .nil)

-- Ghost code reads the state it stands in, before or after a write.
#guard left (.ghost note step) = some [0, 1]
-- A ghost local ends with its block; the field it was copied to stays.
#guard left (.stmt (.block (.ghost (.decl .int (.user "n") (some (.num 7)))
  (.ghost (.set history (.snoc (.var history) (.var (.local .here)))) .nil))) .nil) = some [7]
-- `if (total < 3) { … } else { ghost history := []; }`
#guard left (.stmt (.ite small step (.ghost (.set history .empty) .nil)) .nil) = some [1]
-- `while (total < 3) { … }`: one entry a turn.
#guard left (.stmt (.loop .auto small step) .nil) = some [1, 2, 3]
-- `f();`: the body of `f` writes the caller's ghost field.
#guard left (.stmt (.call "f" .nil .none step) step) = some [1, 2]
-- `…; revert();` leaves no ghost state, as it leaves no runtime state.
#guard left (.stmt (.block step) (.stmt (.code .revert) .nil)) = none

/-- `try this.f() { ghost history := history + [total]; } catch { … }`, the
same ghost code in every clause; the body of `f` is `body`. -/
private def tried {Δf : GCtx} (body : GProg Steps Fields [] [] [] Δf) :
    GProg Steps Fields [] [] [] [] :=
  .stmt (.tryCall ⟨.env .selfAddress rfl, "f", [], .call, .site 0⟩ .nil (.ghost note .nil)
    (.ghost note .nil) .none (.ghost note .nil) (.ghost note .nil) .nil body true) .nil

-- `f` ends: what its body noted stays.
#guard left (tried step) = some [1, 1]
-- `f` reverts: its note is undone with its write, and the `catch` notes `total == 0`.
#guard left (tried (.stmt (.block step) (.stmt (.code .revert) .nil))) = some [0]

/-! ## Statements over ghost state -/

/-- `ghost history := []; len(history) == 0`, under both modalities. -/
example (m : Modality) : (GSpec.modal m (.ghost (.set history .empty) .nil)
    (.eq (.len (.var history)) (.num 0)) : GSpec Steps Fields [] []).Valid := by
  intro σ g
  show m.afterRunTR _ (.ok _)
  exact ⟨rfl, nofun⟩

/-- `history` itself can hold anything where a program starts. -/
example : ¬ (GSpec.eq (.len (.var history)) (.num 0) : GSpec Steps Fields [] []).Valid :=
  fun h => absurd (show (1 : Int) = 0 from h (State.init Steps) ⟨([1], ()), ()⟩) (by decide)

/-- `[ total += 1; ] true`, `Spec`'s own box. -/
example (σ : State Steps []) : (specModal .box (.cons bump .nil) .tt).sat σ ↔
    Modality.box.afterRunTR (fun o : Out Steps σ.H [] => Spec.tt.sat o.st)
      (Prog.run σ (.cons bump .nil)) := specModal_sat .box _ .tt σ

/-! ## Without the ghost code -/

/-- `while (total < 3) { total += 1; ghost history := history + [total]; }` -/
private abbrev count : GProg Steps Fields [] [] [] [] := .stmt (.loop .auto small step) .nil

/-- `while (total < 3) { total += 1; }` -/
private abbrev plainCount : Prog Steps [] [] :=
  .cons (.loop .auto small (.cons bump .nil)) .nil

/-- The annotated loop ends, or halts, as the plain one does. -/
example (σ : State Steps []) (g : GSt Fields []) :
    (count.run σ g).map Prod.fst = Prog.run σ plainCount := count.run_erase σ g

/-- What names no ghost variable is proved of either. -/
example (m : Modality) (φ : Spec Steps []) (σ : State Steps []) (g : GSt Fields []) :
    (GSpec.modal m count (.base φ)).sat σ g ↔ (specModal m plainCount φ).sat σ :=
  sat_modal_base m count φ σ g

/-- `ghost history := history + [total];` ends normally, in the state it starts in. -/
example (σ : State Steps []) (g : GSt Fields []) :
    ∃ g', (GProg.ghost note .nil).run σ g = .ok (⟨σ, List.prefix_refl _⟩, g') :=
  GProg.run_ghostOnly _ rfl σ g

end Solidity.Examples.GhostState.Run
