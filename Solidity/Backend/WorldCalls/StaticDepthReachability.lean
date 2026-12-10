import Solidity.Source.HorizonFuel

/-!
Reachability prerequisite for `Solidity.Goals.soundnessRedTeam` (H8154).
The witness uses the unchanged Source evaluator, not an EVM correspondence.
Partial model-admission checkpoint (H9814): the witness is an intrinsically typed
Source program, not proved to be an image of the frontend `elaborate`. It makes no
frontend claim and does not discharge the admitted-program reachability goal.
A non-view fallback calls a view interface at its own address. The interface
function is absent from the implementation, so dispatch enters fallback again.
At the depth boundary, catch attempts a nonzero-value send. The catch
expression is a parameter, so the path theorem holds for every such expression.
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
abbrev Probe := RExpr environment [] .bool
def probe : Probe := .send recipient amount

def body (e : Probe) : RBody environment where
  ps := []
  rs := []
  inModifier := false
  locals := []
  out := []
  items := .stmt (.tryCall (rs := []) target interfaceDecl (by decide) .nil .nil false
    (.stmt (.expr e) .nil)) .nil

def program (e : Probe) : Program environment where
  body _ := some (body e)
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

def global (e : Probe) (pipeline : Pipeline) : Glob environment :=
  ⟨program e, pipeline, fixed, fun _ => zero, fun _ _ => false,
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
theorem dispatch_body (e : Probe) (p : Pipeline) (d : Nat) (b : Bool) (input : Bytes) (n : Nat) :
    dispatch (global e p) (frame d b input) (n + 1) input = (do
      let _ ← runMods (global e p) (frame d b input) n (body e) [] (L0 environment)
      pure []) := by
  cases input <;> rfl

/-- The depth guard returns an ordinary failure, even in a static frame. -/
theorem boundary_call (e : Probe) (p : Pipeline) (n : Nat) (s : St environment) :
    (callAddr (global e p) (frame 1024 true) (n + 1) address one [] false).run
      (L0 environment, s) = (.ok (.revert []), (L0 environment, s)) := by rfl

/-- One level below the boundary, the same value attempt halts the caller. -/
theorem static_value_call (e : Probe) (p : Pipeline) (n : Nat) (s : St environment) :
    (callAddr (global e p) (frame 1023 true) (n + 1) address one [] false).run
      (L0 environment, s) = (.error (.revert []), (L0 environment, s)) := by rfl

/-- The actual send expression observes ordinary failure at the boundary. -/
theorem boundary_send (p : Pipeline) (n : Nat) (s : St environment) :
    (evalE (global probe p) (frame 1024 true) (n + 4) probe).run
      (L0 environment, s) = (.ok (.val (.bool false)), (L0 environment, s)) := by rfl

/-- Below the boundary send cannot convert the static-value halt to false. -/
theorem static_value_send (p : Pipeline) (n : Nat) (s : St environment) :
    (evalE (global probe p) (frame 1023 true) (n + 4) probe).run
      (L0 environment, s) = (.error (.revert []), (L0 environment, s)) := by rfl

/-- The state after runTx credits its zero-value request. -/
def entry : St environment :=
  ((credit (E := environment) (Γ := []) address zero).run (L0 environment, initial)).2.2

theorem boundary_dispatch (p : Pipeline) (b : Bool) (input : Bytes) :
    (dispatch (global probe p) (frame 1024 b input) 20 input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  cases b <;> cases input <;> rfl

def interfaceInput : Bytes := (wordBytes zero).take 4

/-- Instance-return handling of `enterInstance`, specialised to mark `entry`. -/
def restoreCall (result : Except Halt Bytes) : EM environment [] Outcome := do
  modSt fun s => { s with heap := entry.heap }
  match result with
  | .ok data => pure (.success data)
  | .error (.revert data) => do
    rollbackTo (entry.ex.journal.length, entry.logs.length, entry.heap)
    pure (.revert data)
  | .error h => halt h

/-- Before any child outcome is supplied, self-call reduction enters its dispatcher. -/
theorem self_call_prefix (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (hd : d < 1024) :
    (callAddr (global e p) (frame d b input) (n + 2) address zero interfaceInput true).run
      (L0 environment, entry) =
    ((do
      let r ← attempt (dispatch (global e p) (frame (d + 1) true interfaceInput) n interfaceInput)
      restoreCall r) : EM environment [] Outcome).run (L0 environment, entry) := by
  rw [callAddr]
  simp only [FailureExecution.preflight, frame, zero, Nat.not_le.mpr hd,
    ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
  change (enterInstance (global e p) (n + 1) address address zero interfaceInput true "C"
    (d + 1) (entry.ex.journal.length, entry.logs.length, entry.heap)).run
      (L0 environment, entry) = _
  rw [enterInstance, run_bind]
  rfl

theorem self_call_success (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (hd : d < 1024)
    (h : (dispatch (global e p) (frame (d + 1) true interfaceInput) n interfaceInput).run
      (L0 environment, entry) = (.ok [], (L0 environment, entry))) :
    (callAddr (global e p) (frame d b input) (n + 2) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry)) := by
  rw [callAddr]
  simp only [FailureExecution.preflight, frame, zero, Nat.not_le.mpr hd,
    ne_eq, not_true_eq_false, decide_false, Bool.and_false,
    Bool.false_eq_true, if_false]
  change (enterInstance (global e p) (n + 1) address address zero interfaceInput true "C"
    (d + 1) (entry.ex.journal.length, entry.logs.length, entry.heap)).run
      (L0 environment, entry) = _
  rw [enterInstance, run_bind]
  change ((do
    let r ← attempt (dispatch (global e p) (frame (d + 1) true interfaceInput) n interfaceInput)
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

/-- The fixed continuation of this fallback after its interface call. -/
def afterCall (e : Probe) (p : Pipeline) (F : Fr) (n : Nat) (out : Outcome) :
    EM environment [] Bytes :=
  match out with
  | .success _ => pure []
  | .revert _ => do
    let _ ← evalE (global e p) F n e
    pure []

theorem dispatch_prefix (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    : (dispatch (global e p) (frame d b input) (n + 8) input).run (L0 environment, entry) =
      ((do
        let out ← callAddr (global e p) (frame d b input) (n + 4) address zero interfaceInput true
        afterCall e p (frame d b input) (n + 2) out) : EM environment [] Bytes).run
          (L0 environment, entry) := by
  rw [dispatch_body, run_bind]
  rw [runMods, run_bind]
  simp only [body]
  rw [execItems, run_bind, execS, run_bind]
  have ht : evalE (global e p) (frame d b input) (n + 4) target =
      pure (.val (.contract address)) := rfl
  rw [ht]
  simp only [pure_bind]
  have hg : getV (E := environment) (Γ := []) (.val (.contract (d := ⟨none, "I"⟩) address)) =
      pure (.contract address) := rfl
  rw [hg]
  simp only [pure_bind]
  have ha : evalConvArgs (global e p) (frame d b input) (n + 4)
      (RConvArgs.nil : RConvArgs environment [] []) =
      pure Vals.nil := rfl
  rw [ha]
  simp only [pure_bind]
  have he : encodeVals (E := environment) (Γ := []) (frame d b input) (n + 4) false Vals.nil.toR =
      pure [] := rfl
  rw [he]
  simp only [pure_bind]
  have hi : (instanceAt (global e p) address : EM environment [] (Option String)).run
      (L0 environment, entry) = (.ok (some "C"), (L0 environment, entry)) := rfl
  have hs : (st : EM environment [] (St environment)).run (L0 environment, entry) =
      (.ok entry, (L0 environment, entry)) := rfl
  simp only [run_sub, run_bind, hi, hs, Option.isNone_some, Bool.false_and,
    Bool.false_eq_true, if_false]
  have sig : interfaceDecl.fnSig environment = some ([], []) := rfl
  have sel : (global e p).selector (sigOf environment.layout interfaceDecl.name []) ++ [] =
      interfaceInput := by rw [List.append_nil]; rfl
  have hm : (interfaceDecl.fnMut == some Mutability.view ||
      interfaceDecl.fnMut == some Mutability.pure) = true := rfl
  simp only [sig, sel, hm]
  simp only [zero]
  generalize result : (callAddr (global e p) (frame d b input) (n + 4) address ⟨0, by decide⟩
      interfaceInput true).run
    (L0 environment, entry) = r
  rcases r with ⟨out, l, state⟩
  cases l
  cases out with
  | error e => rfl
  | ok out =>
    cases out with
    | success data =>
      simp only [List.length_nil, Nat.mul_zero, Nat.not_lt_zero, if_false]
      rfl
    | revert data =>
      have hpure {α : Type} (a : α) (x : Locals environment.layout [] × St environment) :
          (pure a : EM environment [] α).run x = (.ok a, x) := rfl
      simp only [execItems, execS, run_bind, run_sub, afterCall, hpure]
      generalize terminal : (evalE (global e p) (frame d b input) (n + 2) e).run
        (L0 environment, state) = t
      rcases t with ⟨answer, locals, state'⟩
      cases locals
      cases answer <;> rfl

theorem dispatch_success (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (h : (callAddr (global e p) (frame d b input) (n + 4) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry))) :
    (dispatch (global e p) (frame d b input) (n + 8) input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  rw [dispatch_prefix, run_bind, h]
  rfl

/-- Six evaluator layers per self-call; the induction uses the actual child dispatch. -/
theorem dispatch_chain (p : Pipeline) (k : Nat) (d : Nat) (b : Bool) (input : Bytes)
    (boundary : d + k = 1024) :
    (dispatch (global probe p) (frame d b input) (6 * k + 20) input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  induction k generalizing d b input with
  | zero =>
    have hd : d = 1024 := by omega
    subst d
    exact boundary_dispatch p b input
  | succ k ih =>
    have hd : d < 1024 := by omega
    have child := ih (d + 1) true interfaceInput (by omega)
    have call := self_call_success probe p d (6 * k + 20) b input hd child
    have result := dispatch_success probe p d (6 * k + 18) b input
      (by simpa [Nat.add_assoc] using call)
    simpa [Nat.mul_succ, Nat.add_assoc] using result

def finalState : St environment :=
  { entry with
    ex := entry.ex.endTx
    heap := Heap.empty
    events := entry.events ++ [.tx address address zero zero [] (.success [])] }

theorem transaction_of_dispatch (e : Probe) (p : Pipeline) (n : Nat)
    (execution : (dispatch (global e p) (frame 0 false) n []).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry))) :
    (runTx (global e p) n request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) := by
  have root : ((do
      credit address zero
      dispatch (global e p) (frame 0 false) n []) : EM environment [] Bytes).run
      (L0 environment, initial) = (.ok [], (L0 environment, entry)) := by
    exact execution
  have hm : (mark : EM environment [] _).run (L0 environment, initial) =
      (.ok (0, 0, Heap.empty), (L0 environment, initial)) := rfl
  have hi : (instanceAt (global e p) address : EM environment [] _).run (L0 environment, initial) =
      (.ok (some "C"), (L0 environment, initial)) := rfl
  have hg : { global e p with timestamp := request.timestamp } = global e p := rfl
  rw [runTx]
  simp only [request, run_bind, hm]
  dsimp only [request] at hg
  rw [hg]
  simp only [hi, run_bind]
  simp only [EM.attempt, ExceptT.run, ExceptT.mk]
  simp only [ExceptT.run, frame] at root
  rw [root]
  rfl

theorem transaction_execution (p : Pipeline) :
    (runTx (global probe p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) :=
  transaction_of_dispatch probe p _ (dispatch_chain p 1024 0 false [] rfl)

/-- The root-to-boundary path, written without `dispatch`. With `d + k = 1024`,
level `k + 1` is frame `d` waiting on its static child frame `d + 1`; level `0`
is the boundary frame evaluating the nonzero-value send in its catch clause. -/
def descent (e : Probe) (p : Pipeline) : Nat → Nat → Bool → Bytes → EM environment [] Bytes
  | 0, d, b, input => do
    let _ ← evalE (global e p) (frame d b input) 14 e
    pure []
  | k + 1, d, b, input => do
    let r ← attempt (descent e p k (d + 1) true interfaceInput)
    let out ← restoreCall r
    afterCall e p (frame d b input) (6 * k + 20) out

/-- Each level runs its child first, from the very state it was entered in. -/
theorem descent_step (e : Probe) (p : Pipeline) (k d : Nat) (b : Bool) (input : Bytes)
    (x : Locals environment.layout [] × St environment) :
    (descent e p (k + 1) d b input).run x =
      match (descent e p k (d + 1) true interfaceInput).run x with
      | (r, y) => ((do
          let out ← restoreCall r
          afterCall e p (frame d b input) (6 * k + 20) out) : EM environment [] Bytes).run y := by
  rw [descent, run_bind]
  rfl

theorem run_attempt {α : Type} (m : EM environment [] α)
    (x : Locals environment.layout [] × St environment) :
    (attempt m).run x = match m.run x with | (r, y) => (.ok r, y) := rfl

/-- The boundary frame's own interface call is refused by the depth guard. -/
theorem boundary_refusal (e : Probe) (p : Pipeline) (b : Bool) (input : Bytes) (n : Nat) :
    (callAddr (global e p) (frame 1024 b input) (n + 1) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.revert []), (L0 environment, entry)) := by rfl

/-- Path theorem, with no hypothesis on any child result: for every catch
expression and either pipeline, the actual dispatcher entered in state `entry` in
a chain frame `d` at fuel `6 * k + 20` computes the descent to the boundary. -/
theorem dispatch_descent (e : Probe) (p : Pipeline) (k d : Nat) (b : Bool) (input : Bytes)
    (boundary : d + k = 1024) :
    (dispatch (global e p) (frame d b input) (6 * k + 20) input).run (L0 environment, entry) =
      (descent e p k d b input).run (L0 environment, entry) := by
  induction k generalizing d b input with
  | zero =>
    have hd : d = 1024 := by omega
    subst d
    rw [show 6 * 0 + 20 = 12 + 8 from rfl, dispatch_prefix, run_bind,
      boundary_refusal e p b input 15]
    rfl
  | succ k ih =>
    have hd : d < 1024 := by omega
    rw [show 6 * (k + 1) + 20 = (6 * k + 18) + 8 from by omega, dispatch_prefix, run_bind,
      show 6 * k + 18 + 4 = (6 * k + 20) + 2 from by omega,
      self_call_prefix e p d (6 * k + 20) b input hd, descent_step, run_bind,
      ← ih (d + 1) true interfaceInput (by omega), run_attempt]
    generalize (dispatch (global e p) (frame (d + 1) true interfaceInput) (6 * k + 20)
      interfaceInput).run (L0 environment, entry) = t
    rcases t with ⟨r, y⟩
    exact (run_bind _ _ _).symm

/-- The same send with value zero: the control for the static-value guard. -/
def freeProbe : Probe := .send recipient (.conv (.const (Q.ofInt 0)) (.inl (by decide)))

/-- What is established, for either pipeline, under the unchanged Source evaluator,
for the hand-built intrinsically typed `program` (not shown to be an elaboration
image) and the hand-built `initial` state:
1. `runTx` at fuel `6 * 1024 + 20` returns `success []` with state `finalState`;
2. for every catch expression `e`, the root dispatch is `descent e` of height 1024,
   whose level `0` evaluates `e` in the static frame at depth 1024 (`descent`), each
   level entering its child in the state it was itself entered in (`descent_step`);
3. the nonzero-value send in that frame and state returns `false` (depth guard first);
4. one level lower the same static send halts (static-value guard);
5. there the zero-value send does not halt and returns `true`.
`runTxWithPlan`, other fuels and deployment are not covered. -/
theorem root_to_boundary (p : Pipeline) :
    (runTx (global probe p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) ∧
    (∀ e : Probe,
      (dispatch (global e p) (frame 0 false) (6 * 1024 + 20) []).run (L0 environment, entry) =
        (descent e p 1024 0 false []).run (L0 environment, entry)) ∧
    (evalE (global probe p) (frame 1024 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.ok (.val (.bool false)), (L0 environment, entry)) ∧
    (evalE (global probe p) (frame 1023 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.error (.revert []), (L0 environment, entry)) ∧
    ((evalE (global probe p) (frame 1023 true interfaceInput) 14 freeProbe).run
      (L0 environment, entry)).1 = .ok (.val (.bool true)) :=
  ⟨transaction_execution p, fun e => dispatch_descent e p 1024 0 false [] rfl, rfl, rfl, rfl⟩

end Solidity.Backend.WorldCalls.StaticDepthReachability
