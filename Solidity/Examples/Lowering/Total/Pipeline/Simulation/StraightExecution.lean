import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution

/-! Controls for exact straight-line executions: actual local writes and pushes,
temporaries dropped, and each halt kind kept apart on both sides. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightExecution

open Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution
open Correctness.Lowering.Total.IntrinsicExhaustionSites

section Source
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env}

/-- `bool b = false; b = true;` at the write: `b` holds `true`, the globals unchanged. -/
theorem local_write_true (F : Fr) (n : Nat) (st : St E) :
    (assignTail F n (.local .here) (RVal.val (Val.bool true) : RVal E.layout .bool)).run
        (Locals.cons (Val.bool false) .nil, st) =
      (.ok (.val (Val.bool true)), (Locals.cons (Val.bool true) .nil, st)) :=
  assignTail_local F n .here _ rfl _ st

/-- A Source initializer revert leaves its globals and the outer locals; the intrinsic
prefix revert is the declaration's. -/
theorem decl_revert_pair {R M k Γs σs τ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (ops : StatementCalls E) (path : List Nat) (calls : List Decl)
    (e : RExpr E Γs σs) (h : σs.implicit E.isBase E.mapFree τ = true) (l : Locals E.layout Γs)
    (st : St E) {d l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) =
      (.error (.source (.revert d)), (l1, st1)))
    {C Γ Γ₁} (pre : TStep C Γ Γ₁) (σ : State C Γ) (hpre : pre σ = .error .revert) :
    (StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls (.declInit e h) l).run
        (.nil, st) = (.error (.source (.revert d)), (.nil, st1)) ∧
      declCaptured pre .uint none σ = .error .revert :=
  declInit_fail G F n nps ph ops path calls e h l .nil st hexpr pre .uint none σ hpre

end Source

section Intrinsic
variable {C : Contract} {Γ : Ctx}

/-- `{ bool t; }` as a capture prefix with no write: the temporary is dropped and the
state is the one the statement started in. -/
theorem temporary_dropped (σ : State C Γ) :
    captured (.push .refl) (TRun.declLocal .bool none) TRun.nil σ =
      .ok ⟨σ, List.prefix_refl _⟩ := rfl

/-- `bool t = true;` after an empty prefix: the literal pushed. -/
theorem decl_true (σ : State C Γ) :
    declCaptured TRun.nil .bool (some (.simple (.bool true))) σ =
      .ok ⟨σ.push (t := .val .bool) true, List.prefix_refl _⟩ := rfl

/-- A panicking prefix (`assert(false)` among the captures) is the statement's panic. -/
theorem prefix_panic (write : TStep C Γ Γ) (σ : State C Γ) :
    captured .refl (fun _ => .error .panic) write σ = .error .panic := rfl

/-- A refused prefix exhausts the statement; the write is never reached. -/
theorem prefix_exhausted (q : Stmt C Γ Γ) (hq : AtomicNonproducer q) (σ : State C Γ) :
    captured .refl (fun s => Stmt.run s .assumeFalse) (fun s => Stmt.run s q) σ =
      .error .exhausted :=
  (captured_exhausted_iff .refl _ _ (atomic_write_ends q hq) σ).mpr (assumeFalse_exhausted σ)

/-- A write's revert after a successful prefix is not attributed to the prefix. -/
theorem write_revert (σ : State C Γ) :
    captured .refl TRun.nil (fun _ => .error .revert) σ = .error .revert := rfl

/-- Exhaustion of a declaration is exactly its prefix's. -/
theorem decl_not_exhausted (σ : State C Γ) :
    declCaptured TRun.nil .bool none σ ≠ .error .exhausted := fun h =>
  nomatch (declCaptured_exhausted_iff TRun.nil .bool none σ).mp h

end Intrinsic

#print axioms declInit_run
#print axioms assign_run
#print axioms compound_run
#print axioms captured_error_iff
#print axioms declCaptured_exhausted_iff
#print axioms expr_ok
#print axioms declInit_ok

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightExecution
