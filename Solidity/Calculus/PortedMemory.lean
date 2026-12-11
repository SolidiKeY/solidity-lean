import Solidity.Calculus.Sound
import Solidity.Calculus.SoundMem

/-!
# solkey's memory capture taclets, ported as they stand

`RuleShapes.unclaimedTaclets` excuses five memory taclets of
`solidityProgramRules.key` as architectural: the strategy (`Stmt.step`) never
fires them: for four, a memory path is a source as it stands (`mpath`) and a
value read is captured by the write rules' own capture; the fifth is made by
the elaborator (below).  They are rules all the same.  This module states them as lines of a judgement of their own, `PortedMemoryTaclet C k m s p`, read as
`Calculus/Rules.lean` reads its table, and proves each sound over the typed
state (`PortedMemoryTaclet.sound`): the premise's run is the statement's, the
fresh local popped (`Premise.Runs`).  `Stmt.step` is untouched, so no rule
of the table changes; a ported rule is one more way to take the statement
apart.

| solkey | here |
|---|---|
| `memoryFieldRead_unfold_rightSndResult` | `…rightSndResult` (the target in storage), `…rightSndResultMemory` (in memory) |
| `memoryIndexRead_unfold_rightSndResult` | likewise |
| `memoryFieldWriteCaptureSrc` | `memoryFieldWriteCaptureSrc` |
| `memoryIndexWriteMemRefRhsCapture` | `memoryIndexWriteMemRefRhsCapture` |
| `memoryIndexWriteStorageRefRhsCapture` | on the hoisted form: see below |

## Where a line differs from solkey's

* `nlhs` (`Path[complex,primitive]`) is one schema variable upstream, a
  storage or a memory path.  Here the two are different statements
  (`Stmt.assign`, `Stmt.assignMem`), so each read rule has a second line for
  the memory target, `mloc`.
* `nlhs` is any storage location, a state variable too (upstream it is
  complex).  At a state variable the line is solkey's
  `storageRootWriteValueRhsCapture`, the same `\replacewith`.
* The fresh local is `se` where upstream writes `pv`, as in the table's
  `fieldWriteValueRhsCapture`.
* `nmp` carries the table's two side conditions of a reference written into
  a target: not a memory local (upstream's `complex`) and bindable
  (`MPath.isBindable`: `mv.fld`, `mv[ie]`).  A deeper source is unfolded
  first by `memoryFieldRead_unfold_rightFst` and its kin.  The capture is
  sound for every source and every target: `sound_memRefSourceCapture`.

## `memoryIndexWriteStorageRefRhsCapture`

Its `\find`, `mv1[ie] = src;` with `src` a storage reference, is not a
statement of the scoped syntax: a memory target takes an `MSrc`, a value or
a memory path, so the source-level redex has no counterpart in the
semantics.  The elaborator hoists it (`hoistAssignPartsWith`,
`Syntax/Elab/Stmt.lean`): the statement is read as
`T memory mv = src; mv1[ie] = mv;`, the taclet's `\replacewith`.  The rule is
therefore stated by hand.  The elaborator emits the pair flat, with no
block around it; the rule's `\find` is the pair wrapped in a `Stmt.block`,
`{ T memory mv = src; mv₁[ie] = mv; }`, a statement the elaborator never
produces for this assignment, and its premise is the pair in the open (what
the elaborator does produce), the fresh `mv` popped after it.  So the rule
does not fire on an elaborated `mv1[ie] = src;`: there the taclet's step has
already been taken.  The schema variables are
upstream's (`mv₁` any memory path, `ie` any expression, `src` a storage
reference path, `mv` fresh); `src` is free of mappings (`hm`), as every copy
into memory is.  It is derived from `Taclet.blockEmpty`, and the statements
it leaves are the table's (`memoryStorageCopy`, then
`memoryIndexWriteMemRef…`/`memoryIndexWriteCopy`).  Only its premise prints
in `dl`; the `dl` grammar has no block `\find`.
-/

namespace Solidity

open Solidity (Modality)

open scoped Solidity.Schema

/-- solkey's memory capture taclets that `Stmt.step` does not fire, as
lines.  For example `carol.account = david.account;` is
`Account memory mv = david.account; carol.account = mv;`
(`memoryFieldWriteCaptureSrc`). -/
inductive PortedMemoryTaclet (C : Contract) (k : Nat) :
    Modality → {Γ Γ' : Ctx} → Stmt C Γ Γ' → Premise C Γ Γ' → Prop where
  | memoryFieldRead_unfold_rightSndResult :
      dl[PortedMemoryTaclet C k]{
        ⟨[ nlhs = ‹Val.readMem (.field (.var mv hmv) fld hfld)›; ]⟩ ⇝
        ⟨[ T se = mv.fld; nlhs = se; ]⟩ }
  | memoryFieldRead_unfold_rightSndResultMemory :
      dl[PortedMemoryTaclet C k]{
        ⟨[ mloc = ‹Val.readMem (.field (.var mv hmv) fld hfld)›; ]⟩ ⇝
        ⟨[ T se = mv.fld; mloc = se; ]⟩ }
  | memoryIndexRead_unfold_rightSndResult :
      dl[PortedMemoryTaclet C k]{
        ⟨[ nlhs = ‹Val.readMem (.index mk (.var mv hmv) (.simple ie))›; ]⟩ ⇝
        ⟨[ T se = mv[ie]; nlhs = se; ]⟩ }
  | memoryIndexRead_unfold_rightSndResultMemory :
      dl[PortedMemoryTaclet C k]{
        ⟨[ mloc = ‹Val.readMem (.index mk (.var mv hmv) (.simple ie))›; ]⟩ ⇝
        ⟨[ T se = mv[ie]; mloc = se; ]⟩ }
  | memoryFieldWriteCaptureSrc :
      dl[PortedMemoryTaclet C k]{ ⟨[ mv₁.fld = nmp; ]⟩ ⇝ ⟨[ T memory mv = nmp; mv₁.fld = mv; ]⟩ }
  | memoryIndexWriteMemRefRhsCapture :
      dl[PortedMemoryTaclet C k]{ ⟨[ mv₁[ie] = nmp; ]⟩ ⇝ ⟨[ T memory mv = nmp; mv₁[ie] = mv; ]⟩ }
  /-- Stated by hand.  The elaborator reads `mv₁[ie] = src;` as the flat pair
  `T memory mv = src; mv₁[ie] = mv;` and makes no block; this rule's `\\find`
  is that pair wrapped in a `Stmt.block`, which the elaborator does not make
  of this assignment, and its premise is the pair itself.  The `dl` grammar has no
  block `\\find` (as for `Taclet.blockEmpty`). -/
  | memoryIndexWriteStorageRefRhsCapture {Γ : Ctx} {R R' : RefTy} {mk : ArrTy R (.ref R')}
      {mv₁ : MPath C Γ (.ref R)} {ie : Val C Γ .uint} {src : SPath C Γ (.ref R')}
      {hm : (Ty.ref R').mapFree = true} :
      PortedMemoryTaclet C k m
        (.block (.cons (.declMem R' (fmv k) (some (.copy src hm)) rfl hm)
          (.cons (.assignMem (.index mk mv₁.up ie.up) (.ref (.var .here hm))) .nil)))
        (.unfold (.cons (.declMem R' (fmv k) (some (.copy src hm)) rfl hm)
          (.cons (.assignMem (.index mk mv₁.up ie.up) (.ref (.var .here hm))) .nil))
          (.push .refl))

variable {C : Contract} {Γ : Ctx} {m : Modality}

/-- **A memory reference captured before it is written**, any source into
any target: `l = b;` runs as `T memory mv = b; l = mv;`.  The statement
reads its source first, so the two halt alike.  For example
`people[i + 1].account = david.account.backup;`. -/
theorem sound_memRefSourceCapture (σ : State C Γ) {R : RefTy} (l : MLoc C Γ (.ref R))
    (b : MPath C Γ (.ref R)) (hm : (Ty.ref R).mapFree = true) (x : Var) :
    Premise.Runs m (.assignMem l (.ref b))
      (.captureMV x b (.assignMem l.up (.ref (.var .here hm)))) σ := by
  refine Premise.sound_captureMVSim σ (fun v hv => ?_) (fun h hh _ => ?_)
  · refine runSt_pushed σ (t := .mem R) (some v) (TRun.assignMem_pushT σ (t := .mem _) (some v)
      l.up l (.ref (.var .here hm)) (.ref b) (MLoc.addrT_up σ _ l) ?_)
    simp only [MSrc.mvalT, hv]; rfl
  · show TRes.Sim _ ((TRun.assignMem l (.ref b) σ).map _)
    simp only [TRun.assignMem, MSrc.mvalT, hh]
    exact TRes.Sim.refl _

/-- **Every ported memory taclet is sound over the typed state**, in every
typed state, at any fresh index, under either modality: where its premise
holds in front of the rest of the program, the statement's modality does.
For example what holds after `Account memory mv = david.account;
carol.account = mv;` holds after `carol.account = david.account;`.  The
captures are the table's own (`VHole.sound_capture`,
`sound_memRefSourceCapture`); the hoisted block is `Taclet.blockEmpty`'s. -/
theorem PortedMemoryTaclet.sound {k : Nat} {Γ' : Ctx} {s : Stmt C Γ Γ'} {p : Premise C Γ Γ'}
    (d : PortedMemoryTaclet C k m s p) (σ : State C Γ) : Premise.Sound m s p σ := by
  cases d with
  | memoryFieldRead_unfold_rightSndResult => exact (VHole.sound_capture σ (.store _) _ _).sound
  | memoryFieldRead_unfold_rightSndResultMemory =>
    exact (VHole.sound_capture σ (.mem _) _ _).sound
  | memoryIndexRead_unfold_rightSndResult => exact (VHole.sound_capture σ (.store _) _ _).sound
  | memoryIndexRead_unfold_rightSndResultMemory =>
    exact (VHole.sound_capture σ (.mem _) _ _).sound
  | memoryFieldWriteCaptureSrc =>
    refine Premise.Runs.sound ?_
    exact sound_memRefSourceCapture σ (.field (.var _ _) _ _) _ _ _
  | memoryIndexWriteMemRefRhsCapture =>
    refine Premise.Runs.sound ?_
    exact sound_memRefSourceCapture σ (.index _ (.var _ _) (.simple _)) _ _ _
  | memoryIndexWriteStorageRefRhsCapture =>
    exact Stmt.sound k m _ _ (Taclet.blockEmpty (k := k)).toStep σ

/-- info: 'Solidity.PortedMemoryTaclet.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PortedMemoryTaclet.sound

/-- info: 'Solidity.sound_memRefSourceCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sound_memRefSourceCapture

end Solidity
