import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame

/-! Kernel-checked controls for the recursive-call frame equations: a one-level
and a two-level recursive call, a recursive revert and an exhausted depth, on
actual runs of the recursive Source family and of intrinsic `Stmt.callRec`. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame

namespace SourceControls

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env}

/-- `function down(bool again) internal`. -/
def down : Decl := ⟨.function, "down", none, false,
  .function (.ident "down") (.cons (.param (.elem .bool) none (some "again")) .nil)
    (some .internal) none .nil false none .nil (.some (.block .nil))⟩

/-- `{ if (again) down(next); else stop }`. -/
def body (E : Env) (next : RExpr E [.bool] .bool) (stop : RStmt E [] false .body [.bool] [.bool]) :
    RBody E :=
  { ps := [.bool], rs := [], inModifier := false, locals := [.bool], out := [.bool],
    items := .stmt (.ifElse (.local .here)
      (.expr (.call down (by rfl) (.cons next (by rfl) .nil))) stop) .nil }

def glob (G : Glob E) (b : RBody E) : Glob E :=
  { G with prog := { G.prog with body := fun _ => some b } }

/-- The call `down(first)` from empty caller locals, at fuel `n`. -/
def run (G : Glob E) (b : RBody E) (n : Nat) (F : Fr) (first : Bool) (state : St E) :
    Result E [] (RVal E.layout (.ret [])) :=
  ((family (glob G b) (Program.legacy (glob G b).prog) none n).expression F true [] []
    (.call down (by rfl) (.cons (.bool first) (by rfl) .nil))).run (.nil, state)

/-- One level: `down(false)` enters once and returns. -/
example (G : Glob E) (F : Fr) (state : St E) :
    run G (body E (.bool false) (.block .nil)) 8 F false state =
      (.ok (.tuple .nil), (.nil, state)) := by rfl

/-- Two levels: `down(true)` re-enters `down` (then active) and both return. -/
example (G : Glob E) (F : Fr) (state : St E) :
    run G (body E (.bool false) (.block .nil)) 16 F true state =
      (.ok (.tuple .nil), (.nil, state)) := by rfl

/-- A recursive revert: the inner frame's revert is the outer call's. -/
example (G : Glob E) (F : Fr) (state : St E) :
    run G (body E (.bool false) (.expr (.builtin .revert .nil rfl))) 16 F true state =
      (.error (.source (.revert [])), (.nil, state)) := by rfl

/-- An exhausted depth: unbounded recursion is `timeout` at the fuel given. -/
example (G : Glob E) (F : Fr) (state : St E) :
    run G (body E (.bool true) (.block .nil)) 16 F true state =
      (.error (.source .timeout), (.nil, state)) := by rfl

/-- The level equation on the one-level run's own program. -/
example (G : Glob E) (F : Fr) (n : Nat) (state : St E) (b : RBody E)
    (frame : ([] : List STy).reverseAux ([STy.bool].reverseAux []) = b.locals) :
    run G b (n + 3) F false state = SourceCall.call
      ((family (glob G b) (Program.legacy _) none (n + 2)).converted F true [0] []
        (.cons (.bool false) (by rfl) .nil))
      (SourceRec.entered (glob G b) (Program.legacy _) none n F [1] [] down [] rfl frame)
      (.nil, state) :=
  SourceRec.family_call (glob G b) (Program.legacy _) none n F [] [] down _ _ rfl frame _

end SourceControls

namespace IntrinsicControls

variable {C : Contract}

abbrev Frame : Ctx := [.val .bool] ++ []

/-- The leaf in the last frame; above it, the call of the frame below
(`n + 1` frames left there) into the same return slot. -/
def step (f : Name) (r : Var) (leaf : Prog C Frame Frame) :
    Nat → (Unit → Prog C Frame Frame) → Prog C Frame Frame
  | 0, _ => leaf
  | n + 1, below => .cons (.callRec f (n + 1) .nil (.val .bool r (some .here)) below) .nil

def setTrue : Prog C Frame Frame := .cons (.assignLocal .here (.simple (.bool true))) .nil

def call (f : Name) (r : Var) (leaf : Prog C Frame Frame) (d : Nat) :
    Stmt C [.val .bool] [.val .bool] :=
  .callRec f d .nil (.val .bool r (some .here)) fun _ => recUnroll Prog.recBase (step f r leaf) d

/-- One level: the frame's slot lands in the caller's local. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (call f r setTrue 1) = .ok ⟨σ.setLocal .here true, List.prefix_refl _⟩ := rfl

/-- One level whose frame is the elaborator's block. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (call f r (.cons (.block setTrue) .nil) 1) =
      .ok ⟨σ.setLocal .here true, List.prefix_refl _⟩ := rfl

/-- Two levels: the inner frame's slot, through the outer frame's. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (call f r setTrue 2) = .ok ⟨σ.setLocal .here true, List.prefix_refl _⟩ := rfl

/-- A recursive revert and a recursive panic: the inner halt is the outer call's. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (call f r (.cons .revert .nil) 2) = .error .revert ∧
      Stmt.run σ (call f r (.cons (.assert (.simple (.bool false))) .nil) 2) = .error .panic :=
  ⟨rfl, rfl⟩

/-- An exhausted depth: one frame too few. -/
example (σ : State C [.val .bool]) (f : Name) (r : Var) :
    Stmt.run σ (call f r setTrue 0) = .error .exhausted := rfl

/-- A function that only calls itself. -/
def spin (f : Name) :
    Nat → (Unit → Prog C ([] ++ []) ([] ++ [])) → Prog C ([] ++ []) ([] ++ [])
  | n, below => .cons (.callRec f n .nil .none below) .nil

theorem single_halt {Γ Γ₁ : Ctx} (τ : State C Γ) (s : Stmt C Γ Γ₁) (h : THalt)
    (halted : Stmt.run τ s = .error h) : Prog.run τ (.cons s .nil) = .error h := by
  change TRun.seq (Stmt.run · s) TRun.nil τ = _
  simp only [TRun.seq, halted]

/-- Unbounded recursion is `exhausted` at every depth, never `diverge`. -/
theorem spin_exhausted {Γ : Ctx} (f : Name) : ∀ (d : Nat) (σ : State C Γ),
    Stmt.run σ (.callRec f d .nil .none fun _ => recUnroll Prog.recBase (spin f) d) =
      .error .exhausted
  | 0, σ => IntrinsicCall.unrolled_bottom σ f .nil .none (spin f)
  | d + 1, σ => by
    rw [IntrinsicCall.unrolled_frame]
    exact IntrinsicCall.call_halt (ps := []) _ _ σ () _ .exhausted
      (single_halt _ _ _ (spin_exhausted f d _))

/-- So is the fresh call, with all `recDepth` frames. -/
example {Γ : Ctx} (σ : State C Γ) (f : Name) :
    Stmt.run σ (.callRec f recDepth .nil .none fun _ => recUnroll Prog.recBase (spin f) recDepth) =
      .error .exhausted := spin_exhausted f recDepth σ

end IntrinsicControls

/-- Surface check only: the exported equations no control above instantiates. -/
example : True := by
  have := @SourceRec.entered_plain; have := @SourceRec.call_args_halt
  have := @SourceRec.call_args_ok; have := @SourceRec.enter_ok; have := @SourceRec.level_return
  have := @SourceRec.level_normal; have := @SourceRec.exit_delivered; have := @SourceRec.level_halt
  have := @SourceRec.family_fuel_zero; have := @SourceRec.family_fuel_one
  have := @SourceRec.family_fuel_two; have := @SourceRec.entered_fuel_three
  have := @IntrinsicRec.fresh_run; have := @IntrinsicRec.call_halt_iff
  have := @IntrinsicRec.callRec_halt_iff; have := @IntrinsicRec.bottom_exhausted_iff
  have := @IntrinsicRec.bottom_diverge_iff; have := @IntrinsicRec.frame_block_run
  have := @Solidity.Correctness.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame.related
  trivial

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame
