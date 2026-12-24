import Solidity.Theory.Progress.Controls

/-!
# Mutation kills: the progress fragment

A theorem whose docstring names a mutant is false under that small change of a definition
of `Theory/Progress/`, where the seven modules there still checked.  Every such change
makes a fragment smaller or alters an example program.  `tickLoop_ends` and `tickLoop_run`
kill no mutant: they show what the program admitted by `tickLoop_frag` does.
-/

namespace Solidity.Examples.MutationKills.ProgressFragment

open Solidity.Source Solidity.Source.Progress Solidity.Source.SemanticsExamples
open Solidity.Theory.Progress Solidity.Theory.Progress.Controls EM

variable {E : Env} {A : Decl → Prop} {R : List STy} {M : Bool} {k : SCtx} {Γ : RCtx}

/-- An `emit` is admitted exactly when its parameters have key types and its arguments are in
the fragment, at every position and with any number of arguments.
Mutants: `EmitNode` only outside loops and `unchecked`; only with an argument. -/
theorem emitNode_iff {ps : List STy} (ev : Decl) (he : ev.paramTys E = some ps)
    (args : RConvArgs E Γ ps) :
    EmitNode A (RStmt.emit (R := R) (M := M) (k := k) ev he args) ↔
      ps.all STy.keyable = true ∧ RConvArgs.ValFragC A args :=
  ⟨fun h => by cases h with | mk _ _ _ hp ha => exact ⟨hp, ha⟩, fun h => .mk _ _ _ h.1 h.2⟩

/-- The same for a revert with a declared error.  Mutants: `RevertErrorNode` only outside loops
and `unchecked`; only with no local in scope; only with an argument. -/
theorem revertErrorNode_iff {ps : List STy} (er : Decl) (he : er.paramTys E = some ps)
    (args : RConvArgs E Γ ps) :
    RevertErrorNode A (RStmt.revertError (R := R) (M := M) (k := k) er he args) ↔
      ps.all STy.keyable = true ∧ RConvArgs.ValFragC A args :=
  ⟨fun h => by cases h with | mk _ _ _ hp ha => exact ⟨hp, ha⟩, fun h => .mk _ _ _ h.1 h.2⟩

/-- A builtin statement is admitted exactly when its call is, at every position.
Mutant: `BuiltinNode` only outside loops and `unchecked`. -/
theorem builtinNode_iff {ts : List STy} {t : STy} (b : Builtin) (args : RArgs E Γ ts)
    (ht : b.callTy E.isBase E.mapFree ts = some t) :
    BuiltinNode A (RStmt.expr (R := R) (M := M) (k := k) (.builtin b args ht)) ↔
      BuiltinFragment A b args t :=
  ⟨fun h => by cases h with | mk _ _ _ h => exact h, fun h => .mk _ _ _ h⟩

/-- `event Tick();` -/
def tick : Decl := ⟨.event, "Tick", none, true, .event "Tick" .nil false⟩

/-- `error Stop();` -/
def stop : Decl := ⟨.error, "Stop", none, true, .error "Stop" .nil⟩

/-- `while (true) { bool x; assert(true); emit Tick(); revert Stop(); }` -/
def tickLoop : RStmt E0 [] false .body [] [] :=
  .whileLoop (u := false) (.bool true) (.block (.stmt (.declVar .bool)
    (.stmt (.expr (.builtin .assert (.cons (.bool true) .nil) rfl))
      (.stmt (.emit tick rfl .nil) (.stmt (.revertError stop rfl .nil) .nil)))))

/-- The leaves are admitted in a loop body, under a local.  Mutants: those of `emitNode_iff`,
`revertErrorNode_iff` and `builtinNode_iff`. -/
theorem tickLoop_frag : SFrag (leafExt fun _ => False) (fun _ => False) tickLoop :=
  .whileLoop _ _ trivial (.block _ (.stmt _ _ (.base _ rfl)
    (.stmt _ _ (.ext _ [] (.inr (.inr ((builtinNode_iff _ _ _).2
        (.assert _ (.cons (.checked _ trivial trivial) .nil))))) (fun _ h => nomatch h))
      (.stmt _ _ (.ext _ [] (.inl ((emitNode_iff _ _ _).2 ⟨rfl, trivial⟩)) (fun _ h => nomatch h))
        (.stmt _ _ (.ext _ [] (.inr (.inl ((revertErrorNode_iff _ _ _).2 ⟨rfl, trivial⟩)))
          (fun _ h => nomatch h)) .nil)))))

/-- So in the world `G0 p` and frame `F0` the loop is never stuck, at any fuel and state. -/
theorem tickLoop_ends (p : Roadmap.Pipeline) (n : Nat) (x : Locals E0.layout [] × St E0) :
    Ends ((execS (G0 p) F0 n 0 none tickLoop .nil).run x).1 :=
  stmt_progress (c := F0.contract) (callsOKX_none _ _ _) (leafExt_sound_callFree _ _) F0 rfl n 0
    none tickLoop .nil tickLoop_frag
    (by simp only [tickLoop, RStmt.OpsOK, RItems.OpsOK, RExpr.OpsOK, RArgs.OpsOK,
      RConvArgs.OpsOK, and_self])
    ⟨[], [], rfl, rfl⟩ x

/-- With fuel 12 its run from `s0` reaches the declared error: it reverts with the selector
`G0` gives `Stop()`. -/
theorem tickLoop_run :
    ((execS (G0 .legacy) F0 12 0 none tickLoop .nil).run (.nil, s0)).1 =
      .error (.revert ((G0 .legacy).selector (sigOf E0.layout "Stop" []))) := by
  rfl

/-- A tuple literal is an admitted initializer exactly when its components are, `()` included.
Mutant: `TupleInit.lit` only for a nonempty tuple. -/
theorem tupleInit_lit_iff {σs : List STy} (es : RArgs E Γ σs) :
    TupleInit A (.tuple es) ↔ ArgsFragment A es :=
  ⟨fun h => by cases h with
    | checked _ hf => exact hf.elim
    | lit _ hs => exact hs, .lit es⟩

/-- A call that returns nothing is an admitted initializer when its function is admitted and
its arguments are in the fragment with their operators defined (`OpsOK`).
Mutant: `TupleInit.checked` only for a nonempty tuple. -/
theorem tupleInit_call_unit {ps : List STy} (d : Decl) (h : d.fnSig E = some (ps, []))
    (args : RConvArgs E Γ ps) (hd : A d) (hf : RConvArgs.ValFragC A args) (ho : args.OpsOK) :
    TupleInit A (σs := []) (.call d h args) :=
  .checked _ ⟨hd, hf⟩ ho

/-- The component of `pairDecl` that its slots skip is `false`, so `pairDecl_run`, which binds
`true` twice, shows that the hole was skipped.  Mutant: the skipped component is `true`. -/
theorem pairDecl_skips_false : ∃ es h,
    pairDecl = .declTuple [some .bool, none, some .bool] (.tuple es) h ∧
      ((evalArgs (G0 .legacy) F0 5 es).run (.nil, s0)).1 =
        .ok (.cons (.val (.bool true)) (.cons (.val (.bool false)) (.cons (.val (.bool true)) .nil))) :=
  ⟨_, _, rfl, rfl⟩

/-- `StmtExt.all` admits every statement with any nested blocks.
Mutant: only statements without nested blocks. -/
theorem all_admits {Γ' : RCtx} (s : RStmt E R M k Γ Γ') (bs : List (Blk E R M)) :
    (Controls.StmtExt.all E).P s bs := trivial

/-- `assertAt [] b` asserts `b`: its run from `s0` returns on `true` and panics on `false`.
Mutant: it asserts `false` whatever the argument. -/
theorem assertAt_run (b : Bool) :
    ((execS (G0 .legacy) F0 6 0 none (assertAt [] b) .nil).run (.nil, s0)).1 =
      if b then .ok (.normal .nil) else .error (.revert (panicData .assert)) := by
  cases b <;> rfl

/-- `blockExt` admits a block with exactly that block as its nested one, at every position.
Mutants: `BlockNode` only outside loops and `unchecked`; only with no local in scope. -/
theorem blockNode_iff {Γ₁ : RCtx} (b : RItems E R M k Γ Γ₁) (bs : List (Blk E R M)) :
    BlockNode (.block b) bs ↔ bs = [⟨k, Γ, Γ₁, b⟩] :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .mk b⟩

end Solidity.Examples.MutationKills.ProgressFragment

/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.emitNode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.emitNode_iff
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.revertErrorNode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.revertErrorNode_iff
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.builtinNode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.builtinNode_iff
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.tickLoop_frag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.tickLoop_frag
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.tickLoop_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.tickLoop_ends
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.tickLoop_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.tickLoop_run
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.tupleInit_lit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.tupleInit_lit_iff
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.tupleInit_call_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.tupleInit_call_unit
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.pairDecl_skips_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.pairDecl_skips_false
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.all_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.all_admits
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.assertAt_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.assertAt_run
/-- info: 'Solidity.Examples.MutationKills.ProgressFragment.blockNode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ProgressFragment.blockNode_iff
