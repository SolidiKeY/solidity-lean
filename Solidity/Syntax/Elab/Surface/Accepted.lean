import Solidity.Semantics.Surface.LowerCorrect.Accepts
import Solidity.Syntax.Elab.Surface.Elab

/-!
# The surface elaborator's output is lowered

With its loop flag `lp` off, `elabXStmts` refuses each `break` or `continue` it
reads and drops unread what follows a jump, so what it returns has no stray jump
(`elabXStmts_noStray`), nor has a program that `elabXProgS` returns
(`elabXProgS_noStray`).  Stray jumps are all that
`XProg.lowerLoops` refuses (`XProg.lowerLoops_ok_iff`), so it succeeds on both
(`elabXStmts_lowers`, `elabXProgS_lowers`), and `elabLowered` fails exactly when
`elabXProgS` does, with its error (`elabLowered_error_iff`).  Nothing here is
about runs, or about which raw statements `elabXProgS` accepts.
-/

namespace Solidity.SurfaceAccepted

open ElabControlProof (obs_pure obs_bind obs_any obs_throw)

variable {C : Contract}

/-! ## The sequences the elaborator builds -/

/-- An embedded intrinsic sequence has no jump. -/
theorem surface_noStray : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → P.surface.strayJump = false
  | _, _, .nil => rfl
  | _, _, .cons _ P => by
    simp only [Prog.surface, XProg.strayJump, XStmt.strayJump, surface_noStray P, Bool.or_false]

/-- Joined sequences have the stray jumps of both. -/
theorem join_stray : {Γ Γ₁ Γ₂ : Ctx} → (P : XProg C Γ Γ₁) → (Q : XProg C Γ₁ Γ₂) →
    (P.join Q).strayJump = (P.strayJump || Q.strayJump)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons s P, Q => by
    simp only [XProg.join, XProg.strayJump, join_stray P Q, Bool.or_assoc]

mutual

/-- `withOF_stray` for a statement. -/
theorem withOF_strayS (o : OFMode) (sf : Bool) :
    {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → (s.withOF o sf).strayJump = s.strayJump
  | _, _, .stmt _ | _, _, .ret | _, _, .loop .. | _, _, .doWhile .. | _, _, .brk
  | _, _, .cont => by simp only [XStmt.withOF, XStmt.strayJump]
  | _, _, .ite _ thn els => by
    simp only [XStmt.withOF, XStmt.strayJump, withOF_stray o sf thn, withOF_stray o sf els]
  | _, _, .block body => by simp only [XStmt.withOF, XStmt.strayJump, withOF_stray o sf body]

/-- The overflow mode's guards add no jump and drop none. -/
theorem withOF_stray (o : OFMode) (sf : Bool) :
    {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → (P.withOF o sf).strayJump = P.strayJump
  | _, _, .nil => by simp only [XProg.withOF]
  | _, _, .cons s P => by
    unfold XProg.withOF
    split <;> simp only [XProg.strayJump, XStmt.strayJump, withOF_strayS o sf s,
      withOF_stray o sf P, Bool.false_or]

end

/-! ## What an elaborator step returns -/

/-- A changed scope keeps what `x` returns from every scope. -/
theorem obs_reader {α : Type} {P : α → Prop} {f : ElabScope → ElabScope} {x : ElabM α}
    (h : ElabControlProof.Obs x P) : ElabControlProof.Obs (withReader f x) P :=
  fun sc => h (f sc)

/-- `scoped` returns what `x` returns. -/
theorem obs_scoped {α : Type} {P : α → Prop} {x : ElabM α} (h : ElabControlProof.Obs x P) :
    ElabControlProof.Obs x.scoped P :=
  obs_any fun _ => obs_bind (obs_reader h) fun _ hr => obs_any fun _ => obs_pure hr

/-- Both branches, each under its condition. -/
theorem obs_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : ElabM α}
    (hx : c → ElabControlProof.Obs x P) (hy : ¬c → ElabControlProof.Obs y P) :
    ElabControlProof.Obs (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- What a run returns, from any scope and state, has what every value has. -/
theorem obs_runFrom' {α : Type} {P : α → Prop} {x : ElabM α} (h : ElabControlProof.Obs x P)
    {sc : ElabScope} {st : ECtx × Nat} {a : α} (e : x.runFrom' sc st = .ok a) : P a := by
  replace e : Except.map (·.1) (Except.map (·.1) (x sc st {})) = .ok a := e
  match hx : x sc st {} with
  | .ok ((b, st'), m') => rw [hx] at e; cases e; exact h _ _ _ _ _ _ hx
  | .error _ => rw [hx] at e; cases e

/-! ## The elaborator -/

/-- Outside a loop (`lp = false`) the sequence has no stray jump. -/
def Placed (lp : Bool) {Δ : Ctx} (X : XBlk C Δ) : Prop :=
  lp = false → X.prog.strayJump = false

/-- A block's own sequence, embedded, then one statement without a stray jump. -/
theorem Placed.snoc {lp : Bool} {ns : List Var} {Δ Δ₁ Δ₂ : Ctx} (P : Prog C Δ Δ₁)
    {s : XStmt C Δ₁ Δ₂} (h : lp = false → s.strayJump = false) :
    Placed lp ⟨Δ₂, P.surface.join (.cons s .nil), ns⟩ := fun hl => by
  show (P.surface.join (.cons s .nil)).strayJump = false
  rw [join_stray, surface_noStray, XProg.strayJump, h hl]; rfl

theorem obs_placed {lp : Bool} {Δ : Ctx} {X : XBlk C Δ}
    (h : lp = false → X.prog.strayJump = false) :
    ElabControlProof.Obs (pure X) (Placed lp) := obs_pure h

section
variable [FreshNames]

/-- What production elaborates has no jump. -/
theorem elabPlain_placed (lp un : Bool) (ns : List Var) (Δ : Ctx) (ss : List RawStmt) :
    ElabControlProof.Obs (do pure ((← elabPlain C un ns Δ ss).surface C ns)) (Placed lp) :=
  obs_any fun b => obs_placed fun _ => surface_noStray b.2

mutual

/-- **What `elabXStmts` returns outside a loop has no stray jump.** -/
theorem elabXStmts_placed (rs : Option (List String)) (lp un : Bool) (ns : List Var) (Δ : Ctx)
    (ss : List RawStmt) : ElabControlProof.Obs (elabXStmts C rs lp un ns Δ ss) (Placed lp) := by
  rw [elabXStmts.eq_def]
  refine obs_ite (fun _ => elabPlain_placed _ _ _ _ _) fun _ => obs_any fun _ => ?_
  match ss with
  | [] => exact obs_placed fun _ => rfl
  | s :: ss =>
    refine obs_bind (elabXStmt_placed rs lp un ns Δ s) fun X hX => ?_
    refine obs_ite (fun _ => obs_pure hX) fun _ => obs_any fun _ => ?_
    refine obs_bind (elabXStmts_placed rs lp un X.names X.ctx ss) fun Y hY => ?_
    refine obs_placed fun h => ?_
    show (X.prog.join Y.prog).strayJump = false
    rw [join_stray, hX h, hY h]; rfl
termination_by sizeOf ss

/-- **What `elabXStmt` returns outside a loop has no stray jump.** -/
theorem elabXStmt_placed (rs : Option (List String)) (lp un : Bool) (ns : List Var) (Δ : Ctx)
    (s : RawStmt) : ElabControlProof.Obs (elabXStmt C rs lp un ns Δ s) (Placed lp) := by
  rw [elabXStmt.eq_def]
  refine obs_ite (fun _ => elabPlain_placed _ _ _ _ _) fun _ => obs_any fun _ => ?_
  dsimp only
  split
  · exact obs_ite (fun hl => obs_placed fun h => nomatch hl.symm.trans h) fun _ => obs_throw
  · exact obs_ite (fun hl => obs_placed fun h => nomatch hl.symm.trans h) fun _ => obs_throw
  · split
    · split <;> exact obs_any fun _ => obs_any fun b => obs_pure (.snoc b.2 fun _ => rfl)
    · exact obs_throw
  · exact obs_scoped (elabXStmts_placed _ _ _ _ _ _)
  · exact obs_reader (obs_scoped (elabXStmts_placed _ _ _ _ _ _))
  · refine obs_ite (fun _ => obs_any fun _ => ?_) fun _ => obs_any fun _ => ?_
    all_goals
      refine obs_any fun sc => ?_
      split
      · exact obs_ite (fun _ => obs_scoped (elabXStmts_placed _ _ _ _ _ _)) fun _ => obs_throw
      · exact obs_bind (obs_reader (obs_scoped (elabXStmts_placed _ _ _ _ _ _))) fun X hX =>
          obs_any fun _ => obs_placed fun h => (withOF_stray _ _ X.prog).trans (hX h)
  · refine obs_any fun _ => obs_any fun q => ?_
    refine obs_bind (obs_scoped (elabXStmts_placed rs lp un _ _ _)) fun t ht => ?_
    refine obs_bind (obs_scoped (elabXStmts_placed rs lp un _ _ _)) fun e he => ?_
    exact obs_pure (.snoc q.pre fun h => by rw [XStmt.strayJump, ht h, he h]; rfl)
  iterate 2  -- `while` and the plain loop
    · exact obs_any fun _ => obs_ite
        (fun _ => obs_any fun _ => obs_any fun _ => obs_placed fun _ => rfl)
        fun _ => obs_any fun _ => obs_any fun _ => obs_any fun _ => obs_placed fun _ => rfl
  · exact obs_scoped (obs_any fun i => obs_any fun _ => obs_any fun _ => obs_any fun _ =>
      obs_any fun _ => obs_pure (.snoc i.2 fun _ => rfl))
  · exact obs_any fun _ => obs_any fun _ => obs_any fun _ => obs_placed fun _ => rfl
  · exact obs_ite (fun _ => obs_throw) fun _ => obs_ite (fun _ => obs_throw) fun _ =>
      elabPlain_placed _ _ _ _ _
  · exact elabPlain_placed _ _ _ _ _
termination_by sizeOf s

end

/-! ## Runs of the elaborator -/

/-- **A sequence elaborated outside every loop has no stray jump**: any scope,
state, frame and return variables. -/
theorem elabXStmts_noStray {rs : Option (List String)} {un : Bool} {ns : List Var} {Δ : Ctx}
    {ss : List RawStmt} {sc : ElabScope} {st : ECtx × Nat} {X : XBlk C Δ}
    (h : (elabXStmts C rs false un ns Δ ss).runFrom' sc st = .ok X) : X.prog.strayJump = false :=
  obs_runFrom' (elabXStmts_placed rs false un ns Δ ss) h rfl

/-- The loop lowering succeeds on it, so on a function's body too. -/
theorem elabXStmts_lowers {rs : Option (List String)} {un : Bool} {ns : List Var} {Δ : Ctx}
    {ss : List RawStmt} {sc : ElabScope} {st : ECtx × Nat} {X : XBlk C Δ}
    (h : (elabXStmts C rs false un ns Δ ss).runFrom' sc st = .ok X) :
    ∃ s, X.prog.lowerLoops = .ok s :=
  X.prog.lowerLoops_ok_iff.2 (elabXStmts_noStray h)

/-- **A program that `elabXProgS` returns has no `break` or `continue` outside
a loop.** -/
theorem elabXProgS_noStray {ss : List RawStmt} {X : XBlk C []} (h : elabXProgS C ss = .ok X) :
    X.prog.strayJump = false := by
  unfold elabXProgS at h
  cases hf : freshenBlocks (C.vars.map (·.1)) [] ss with
  | error _ => rw [hf] at h; cases h
  | ok ss' => rw [hf] at h; exact elabXStmts_noStray h

/-- **`XProg.lowerLoops` succeeds on every program that `elabXProgS` returns.** -/
theorem elabXProgS_lowers {ss : List RawStmt} {X : XBlk C []} (h : elabXProgS C ss = .ok X) :
    ∃ s, X.prog.lowerLoops = .ok s :=
  X.prog.lowerLoops_ok_iff.2 (elabXProgS_noStray h)

/-- **`elabLowered` fails exactly when `elabXProgS` does**, with its error. -/
theorem elabLowered_error_iff {ss : List RawStmt} {e : String} :
    elabLowered C ss = .error e ↔ elabXProgS C ss = .error e := by
  unfold elabLowered
  cases h : elabXProgS C ss with
  | error _ => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | ok X =>
    obtain ⟨s, hs⟩ := elabXProgS_lowers h
    show X.prog.lowerLoops = _ ↔ _
    rw [hs]
    exact ⟨nofun, nofun⟩

/-- `elabLowered` succeeds exactly when `elabXProgS` does. -/
theorem elabLowered_ok_iff {ss : List RawStmt} :
    (∃ s, elabLowered C ss = .ok s) ↔ ∃ X, elabXProgS C ss = .ok X := by
  cases h : elabXProgS C ss with
  | error e => rw [elabLowered_error_iff.2 h]; exact ⟨nofun, nofun⟩
  | ok X =>
    cases hl : elabLowered C ss with
    | error e => exact nomatch h.symm.trans (elabLowered_error_iff.1 hl)
    | ok s => exact ⟨fun _ => ⟨X, rfl⟩, fun _ => ⟨s, rfl⟩⟩

end

end Solidity.SurfaceAccepted

/-! ## Axioms -/

/-- info: 'Solidity.SurfaceAccepted.elabXStmts_noStray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabXStmts_noStray
/-- info: 'Solidity.SurfaceAccepted.elabXStmts_lowers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabXStmts_lowers
/-- info: 'Solidity.SurfaceAccepted.elabXProgS_noStray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabXProgS_noStray
/-- info: 'Solidity.SurfaceAccepted.elabXProgS_lowers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabXProgS_lowers
/-- info: 'Solidity.SurfaceAccepted.elabLowered_error_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabLowered_error_iff
/-- info: 'Solidity.SurfaceAccepted.elabLowered_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceAccepted.elabLowered_ok_iff
