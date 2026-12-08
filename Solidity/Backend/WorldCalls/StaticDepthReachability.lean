import Solidity.Source.HorizonFuel

/-!
Reachability prerequisite for `Solidity.Goals.soundnessRedTeam` (H8154).
The witness uses the unchanged Source evaluator, not an EVM correspondence.
A non-view fallback calls a view interface at its own address. The interface
function is absent from the implementation, so dispatch enters fallback again.
At the depth boundary, catch attempts a nonzero-value send.
-/
namespace Solidity.Backend.WorldCalls.StaticDepthReachability
open Solidity.Source Solidity.Source.EM
open Solidity.Roadmap (Address Word Bytes Outcome Pipeline)

def address : Address := ⟨1, by decide⟩
def zero : Word := ⟨0, by decide⟩
def one : Word := ⟨1, by decide⟩
def fallbackDecl : Decl :=
  ⟨.fallback, "", some "C", false,
    .fallback .fbNoParams true none .nil false none (.some (.block .nil))⟩
def interfaceDecl : Decl :=
  ⟨.function, "f", some "I", false,
    .function (.ident "f") .nil (some .external) (some .view) .nil false none .nil .none⟩
def environment : Env := ⟨[fallbackDecl, interfaceDecl]⟩
def target : RExpr environment [] (.contract ⟨none, "I"⟩) :=
  .convExplicit (.convExplicit (τ := .address false) (.this "C") (by decide)) (by decide)
def recipient : RExpr environment [] (.address true) :=
  .payable (.addressLit [2])
def amount : RExpr environment [] (.int IntTy.u256) :=
  .conv (.const (Q.ofInt 1)) (.inl (by decide))
def probe : RExpr environment [] .bool := .send recipient amount

def body : RBody environment where
  ps := []
  rs := []
  inModifier := false
  locals := []
  out := []
  items := .stmt (.tryCall (rs := []) target interfaceDecl (by decide) .nil .nil false
    (.stmt (.expr probe) .nil)) .nil

def program : Program environment where
  body _ := some body
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]

def fixed : Solidity.Roadmap.Fixed where
  evm := { keccak := fun _ => 0, keccak_lt := fun _ => (by decide),
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

def global (pipeline : Pipeline) : Glob environment :=
  ⟨program, pipeline, fixed, fun _ => zero, fun _ _ => false,
    fun _ => .answer (.success []), zero⟩
def initial : St environment :=
  let s := St.init environment
  let account : Account environment.layout (environment.lay address) :=
    { (Account.empty _) with code := some 0 }
  { s with ex := { s.ex with world := s.ex.world.set address account } }
def request : Solidity.Roadmap.Request := ⟨address, address, zero, zero, []⟩

def frame (depth : Nat) (static : Bool) (input : Bytes := []) : Fr :=
  { this := address, sender := address, value := zero, static := static,
    contract := "C", depth := depth, cd := input }

/-- Both empty transaction calldata and interface calldata dispatch fallback. -/
theorem dispatch_body (p : Pipeline) (d : Nat) (b : Bool) (input : Bytes) (n : Nat) :
    dispatch (global p) (frame d b input) (n + 1) input = (do
      let _ ← runMods (global p) (frame d b input) n body [] (L0 environment)
      pure []) := by
  cases input <;> rfl

/-- The depth guard returns an ordinary failure, even in a static frame. -/
theorem boundary_call (p : Pipeline) (n : Nat) (s : St environment) :
    (callAddr (global p) (frame 1024 true) (n + 1) address one [] false).run
      (L0 environment, s) = (.ok (.revert []), (L0 environment, s)) := by rfl

/-- One level below the boundary, the same value attempt halts the caller. -/
theorem static_value_call (p : Pipeline) (n : Nat) (s : St environment) :
    (callAddr (global p) (frame 1023 true) (n + 1) address one [] false).run
      (L0 environment, s) = (.error (.revert []), (L0 environment, s)) := by rfl

/-- The actual send expression observes ordinary failure at the boundary. -/
theorem boundary_send (p : Pipeline) (n : Nat) (s : St environment) :
    (evalE (global p) (frame 1024 true) (n + 4) probe).run
      (L0 environment, s) = (.ok (.val (.bool false)), (L0 environment, s)) := by rfl

/-- Below the boundary send cannot convert the static-value halt to false. -/
theorem static_value_send (p : Pipeline) (n : Nat) (s : St environment) :
    (evalE (global p) (frame 1023 true) (n + 4) probe).run
      (L0 environment, s) = (.error (.revert []), (L0 environment, s)) := by rfl

/-- The state after runTx credits its zero-value request. -/
def entry : St environment :=
  ((credit (E := environment) (Γ := []) address zero).run (L0 environment, initial)).2.2

theorem boundary_dispatch (p : Pipeline) (b : Bool) (input : Bytes) :
    (dispatch (global p) (frame 1024 b input) 20 input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  cases b <;> cases input <;> rfl

def interfaceInput : Bytes := (wordBytes zero).take 4

theorem self_call_success (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (hd : d < 1024)
    (h : (dispatch (global p) (frame (d + 1) true interfaceInput) n interfaceInput).run
      (L0 environment, entry) = (.ok [], (L0 environment, entry))) :
    (callAddr (global p) (frame d b input) (n + 2) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry)) := by
  rw [callAddr]
  simp only [FailureExecution.preflight, frame, zero, Nat.not_le.mpr hd,
    Nat.zero_eq, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
    Bool.false_eq_true, if_false]
  change (enterInstance (global p) (n + 1) address address zero interfaceInput true "C"
    (d + 1) (entry.ex.journal.length, entry.logs.length, entry.heap)).run
      (L0 environment, entry) = _
  rw [enterInstance, run_bind]
  change ((do
    let r ← attempt (dispatch (global p) (frame (d + 1) true interfaceInput) n interfaceInput)
    modSt fun s => { s with heap := entry.heap }
    match r with
    | .ok data => pure (Outcome.success data)
    | .error (.revert data) => do
      rollbackTo (entry.ex.journal.length, entry.logs.length, entry.heap)
      pure (.revert data)
    | .error e => halt e) : EM environment [] Outcome).run (L0 environment, entry) = _
  rw [run_bind]
  simp only [EM.attempt, ExceptT.run, ExceptT.mk]
  simp only [ExceptT.run] at h
  rw [h]
  rfl

theorem dispatch_success (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (h : (callAddr (global p) (frame d b input) (n + 4) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry))) :
    (dispatch (global p) (frame d b input) (n + 8) input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  rw [dispatch_body, run_bind]
  rw [runMods, run_bind]
  simp only [body]
  rw [execItems, run_bind, execS, run_bind]
  have ht : evalE (global p) (frame d b input) (n + 4) target =
      pure (.val (.contract address)) := rfl
  rw [ht]
  simp only [pure_bind]
  have hg : getV (E := environment) (Γ := []) (.val (.contract (d := ⟨none, "I"⟩) address)) =
      pure (.contract address) := rfl
  rw [hg]
  simp only [pure_bind]
  have ha : evalConvArgs (global p) (frame d b input) (n + 4) (RConvArgs.nil : RConvArgs environment [] []) =
      pure Vals.nil := rfl
  rw [ha]
  simp only [pure_bind]
  have he : encodeVals (E := environment) (Γ := []) (frame d b input) (n + 4) false Vals.nil.toR =
      pure [] := rfl
  rw [he]
  simp only [pure_bind]
  have hi : (instanceAt (global p) address : EM environment [] (Option String)).run
      (L0 environment, entry) = (.ok (some "C"), (L0 environment, entry)) := rfl
  have hs : (st : EM environment [] (St environment)).run (L0 environment, entry) =
      (.ok entry, (L0 environment, entry)) := rfl
  simp only [run_sub, run_bind, hi, hs, Option.isNone_some, Bool.false_and,
    Bool.false_eq_true, if_false]
  have sig : interfaceDecl.fnSig environment = some ([], []) := rfl
  have sel : (global p).selector (sigOf environment.layout interfaceDecl.name []) ++ [] =
      interfaceInput := by rw [List.append_nil]; rfl
  have hm : (interfaceDecl.fnMut == some Mutability.view ||
      interfaceDecl.fnMut == some Mutability.pure) = true := rfl
  simp only [sig, sel, hm]
  simp only [zero] at h
  rw [h]
  rfl

/-- Six evaluator layers per self-call; the induction uses the actual child dispatch. -/
theorem dispatch_chain (p : Pipeline) (k : Nat) (d : Nat) (b : Bool) (input : Bytes)
    (boundary : d + k = 1024) :
    (dispatch (global p) (frame d b input) (6 * k + 20) input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  induction k generalizing d b input with
  | zero =>
    have hd : d = 1024 := by omega
    subst d
    exact boundary_dispatch p b input
  | succ k ih =>
    have hd : d < 1024 := by omega
    have child := ih (d + 1) true interfaceInput (by omega)
    have call := self_call_success p d (6 * k + 20) b input hd child
    have result := dispatch_success p d (6 * k + 18) b input
      (by simpa [Nat.add_assoc] using call)
    simpa [Nat.mul_succ, Nat.add_assoc] using result

end Solidity.Backend.WorldCalls.StaticDepthReachability
