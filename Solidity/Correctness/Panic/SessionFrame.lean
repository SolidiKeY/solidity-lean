import Solidity.Goals.IntrinsicSession
import Solidity.Semantics.Panic.Run

/-!
# The panic-carrying runner does not refine the session frame on every body

`IntrinsicSession.Laws.transacts` reads a transaction whose body never leaves
its contract (`Prog.callsBack true = false`) as `World.transact` of `World.call`,
over the current run. Replacing that run by `Panic.Run.program` is not a
refinement on this fragment. Two intrinsic bodies show it, in a call of an
installed instance without payment whose result no response table changes:

* `overflowBody`, a checked overflow. The current run halts with `revert`, which
  has empty data; the runner halts with the intrinsic code `0x11`. `Result.toV1`
  maps that to `panic`, and `IntrinsicSession.Matches` refuses the 36 bytes of
  `Panic(0x11)`: only `THalt.panic` leaves its data open.
* `catchBody`, a `Stmt.catchData` of the contract's own failing function.
  `callsBack` looks inside the statement but does not count it. The callee's
  division by zero gives the current handler no bytes and the runner's handler 36,
  so the current frame commits a changed world where the runner reverts. The
  elaborator builds `catchData` only inside a `tryCall`, which `callsBack` counts;
  the laws quantify over every typed body.

So neither the projection to the current frame nor `Matches` of the new outcome
holds for the whole fragment. No panic-carrying frame is defined here, and the
session premises of the law and `World.create` are not treated.
-/

namespace Solidity.Correctness.Panic.SessionFrame

open Solidity.Semantics.Panic
open Solidity.Goals.IntrinsicSession (Matches)

/-! ## One instance at address 1, called without payment -/

/-- A contract with one storage word `x`. -/
def cell : Contract := { vars := [("x", .prim .uint)] }

def catalog : Unit → Contract := fun _ => cell

def self : ContractWorld.Address := ⟨⟨1, by decide⟩, by decide +kernel⟩

def world : ContractWorld.World catalog :=
  { accounts := fun a => if a = self then some ⟨(), Storage.init cell⟩ else none,
    funds := fun _ => PrimTy.dflt .uint }

def entry (body : Prog cell [] []) : ContractWorld.Entry (catalog ()) Roadmap.Bytes :=
  ⟨[], body, fun _ => .ok [], false⟩

def context (ext : List (Semantics.ExtKey × Semantics.ExtResult)) : ContractWorld.Context :=
  { sender := ⟨⟨2, by decide⟩, by decide +kernel⟩, ext }

/-- The current transaction frame, as `Laws.transacts` states it. -/
def frame (body : Prog cell [] []) (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    ContractWorld.World catalog × TRes Roadmap.Bytes :=
  world.transact fun w => w.call (⟨self⟩ : ContractWorld.Handle ()) (entry body) (context ext)

/-- The state the frame runs its body from (`start_enters`). -/
def start (ext : List (Semantics.ExtKey × Semantics.ExtResult)) : State cell [] :=
  { storage := Storage.resetTransient (Storage.init cell), H := [], heap := Heap.empty, env := (),
    selfBalance := PrimTy.dflt .uint, net := [],
    tx := (context ext).tx world.resetTransient self }

theorem start_enters (body : Prog cell [] [])
    (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    (world.resetTransient.storage? (⟨self⟩ : ContractWorld.Handle ()) =
      some (Storage.resetTransient (Storage.init cell))) ∧
    world.resetTransient.enter (k := ()) self (context ext)
      (Storage.resetTransient (Storage.init cell)) (entry body).payable = .ok (start ext) :=
  ⟨rfl, rfl⟩

/-! ## A checked overflow -/

def one : Val cell [] .uint := .simple (.lit 1 (by decide))
def zero : Val cell [] .uint := .simple (.lit 0 (by decide))

/-- A block declaring `y` as the checked `0 - 1` (an intrinsic term; solc folds
constants). -/
def overflowBody : Prog cell [] [] :=
  .cons (.block (.cons (.declLocal .uint (.user "y") (some (.binop .sub rfl rfl zero one))) .nil))
    .nil

theorem overflow_stays : Prog.callsBack true overflowBody = false := rfl

/-- The current frame reverts, with every response table. -/
theorem overflow_frame (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    frame overflowBody ext = (world.resetTransient, .error .revert) := rfl

/-- The runner raises the arithmetic code from the same state. -/
theorem overflow_program (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    ∃ origin, Run.program overflowBody (start ext) = .error (.intrinsic .arithmetic origin) :=
  ⟨_, rfl⟩

/-- The projection of the runner is not the current run. -/
theorem overflow_not_projected (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    (Run.program overflowBody (start ext)).toV1 ≠ overflowBody.run (start ext) := by
  obtain ⟨origin, raised⟩ := overflow_program ext
  rw [raised]
  intro same
  have current : overflowBody.run (start ext) = .error .revert := rfl
  rw [current] at same
  cases same

/-- The session law admits no `Panic(0x11)` data for this transaction. -/
theorem overflow_not_matches (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    ¬ Matches (frame overflowBody ext).2
      (.revert (Semantics.encodePanic Code.arithmetic.code)) := by
  rw [overflow_frame]
  rintro ⟨_, d, same, data⟩
  have empty : d = [] := data (by decide)
  subst empty
  exact absurd (Roadmap.Outcome.revert.inj same) (by decide)

/-! ## Catch data of the contract's own function -/

/-- `this.f()`, the contract's own function. -/
def selfCall : ExtCall cell [] := ⟨.lit 1 (by decide), "f", [], .call, .unknown⟩

/-- A declaration of `y` as the checked `1 / 0`, also an intrinsic term. -/
def divBody : Prog cell [] [.val .uint] :=
  .cons (.declLocal .uint (.user "y") (some (.binop .div rfl rfl one zero))) .nil

/-- `require(d.length < 1); x = 1;` over the caught data `d`. -/
def emptyHandler : Prog cell [.mem bytesR] [.mem bytesR] :=
  .cons (.require (.binop (p := .uint) .lt rfl rfl (.mlen (.var .here rfl) rfl)
      (.simple (.lit 1 (by decide)))))
    (.cons (.assign (.root "x" rfl) (.val (.simple (.lit 1 (by decide))))) .nil)

/-- The data `this.f()` fails with, bound as `d` in the handler. -/
def catchBody : Prog cell [] [] :=
  .cons (.catchData selfCall .nil .nil divBody true .raw (.user "d") emptyHandler) .nil

/-- `callsBack` does not exclude the catch. -/
theorem catch_stays : Prog.callsBack true catchBody = false := rfl

/-- The cell `x` of the instance. -/
def cellValue (w : ContractWorld.World catalog) : Option Int := do
  let st ← w.storage? (⟨self⟩ : ContractWorld.Handle ())
  let v ← st.find (SRef.ofRoot (C := cell) (T := .prim .uint) "x" rfl)
  pure (v.view : PrimTy.uint.Denote).1

/-- No response table changes the current frame. -/
theorem catch_frame_ext (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    frame catchBody ext = frame catchBody [] := by with_unfolding_all rfl

/-- The current frame succeeds and commits `x = 1` over `x = 0`. -/
theorem catch_frame : (frame catchBody []).2 = .ok [] ∧
    cellValue world = some 0 ∧ cellValue (frame catchBody []).1 = some 1 :=
  ⟨by with_unfolding_all rfl, by decide +kernel, by decide +kernel⟩

def isRevert {α : Type} : EvalResult α → Bool
  | .error .revert => true
  | _ => false

/-- The current run gives the handler no data. -/
theorem catch_bytes_current : TRun.catchBytes selfCall .nil .nil divBody.ext divBody.runR true
    (start []) = .ok [] := rfl

/-- The runner gives it the data of `Panic(0x12)`. -/
theorem catch_bytes_program : Run.catchBytes selfCall .nil .nil divBody.ext (Run.program divBody)
    true (start []) = .ok (Semantics.encodePanic Code.divZero.code) := rfl

/-- The runner reverts from the same state. -/
theorem catch_program : Run.program catchBody (start []) = .error .revert := by
  have reverts : isRevert (Run.program catchBody (start [])) = true := by decide +kernel
  revert reverts
  cases Run.program catchBody (start []) with
  | ok _ => exact fun h => nomatch h
  | error halt => cases halt <;> first | exact fun _ => rfl | exact fun h => nomatch h

/-- The projection of the runner is not the current run. -/
theorem catch_not_projected :
    (Run.program catchBody (start [])).toV1 ≠ catchBody.run (start []) := by
  have current : (catchBody.run (start [])).isOk = true := by with_unfolding_all rfl
  intro same
  rw [← same, catch_program] at current
  cases current

/-- The session law admits no revert, whatever its data, for this transaction. -/
theorem catch_not_matches (data : Roadmap.Bytes) :
    ¬ Matches (frame catchBody []).2 (.revert data) := by
  rw [catch_frame.1]
  intro same
  cases (show Roadmap.Outcome.revert data = .success [] from same)

/-! ## The refinement fails on the fragment -/

/-- The projection to the current run fails on the fragment (`overflowBody`). -/
theorem runner_not_refinement :
    ¬ ∀ (C : Contract) (body : Prog C [] []) (σ : State C []),
      Prog.callsBack true body = false → (Run.program body σ).toV1 = body.run σ :=
  fun all => overflow_not_projected [] (all cell overflowBody (start []) overflow_stays)

/-- No local reading of the intrinsic codes repairs it: on `catchBody` the runs
differ in success. -/
theorem runner_not_refinement_with (read : Code → Raised → THalt) :
    ¬ ∀ (C : Contract) (body : Prog C [] []) (σ : State C []),
      Prog.callsBack true body = false →
        (Run.program body σ).toV1With read = body.run σ := by
  intro all
  have same := all cell catchBody (start []) catch_stays
  have current : (catchBody.run (start [])).isOk = true := by with_unfolding_all rfl
  rw [← same, catch_program] at current
  cases current

end Solidity.Correctness.Panic.SessionFrame
