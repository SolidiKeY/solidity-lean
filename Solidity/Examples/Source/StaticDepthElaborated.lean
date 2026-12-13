import Solidity.Source.Progress.StaticDepthReachability
import Solidity.Lowering.P9.InferenceCuts
import Solidity.Lowering.P9.DeclarationIdentity

/-!
Elaborate-image witness for the static depth boundary, proved on the frontend image.
The surface unit below is resolved and elaborated by the unchanged frontend; the
path lemmas of `Solidity.Source.Progress.StaticDepthReachability` are reproved for
its environment, which has four declarations (the hand-built one has two), by the
same parametric induction. Unchanged Source evaluator; no EVM correspondence.
-/
namespace Solidity.Examples.Source.StaticDepthElaborated
open Solidity.Source Solidity.Source.EM
open Solidity.Roadmap (Address Word Bytes Outcome Pipeline)
open Solidity.Source.Progress.StaticDepthReachability (address zero fixed request
  interfaceInput)

def num (n : Nat) : Syn .expr := .lit (.num (.dec n 0 0))
def callee : Syn .expr :=
  .call (.member (.call (.ident "I") (.positional (.cons
    (.call (.elemType .address (by decide)) (.positional (.cons (.ident "this") .nil))) .nil))) "f")
    (.positional .nil)
def sendCall : Syn .expr :=
  .call (.member (.payableConv (.positional (.cons
    (.call (.elemType .address (by decide)) (.positional (.cons (num 2) .nil))) .nil))) "send")
    (.positional (.cons (num 1) .nil))
def fallbackPart : Syn (.part false) :=
  .fallback .fbNoParams true none .nil false none (.some (.block (.cons (.stmtItem
    (.tryStmt callee .nil (.block .nil)
      (.catchPlain (.block (.cons (.stmtItem (.simpleStmt (.exprStmt sendCall))) .nil))) .nil))
    .nil)))
def interfacePart : Syn (.part false) :=
  .function (.ident "f") .nil (some .external) (some .view) .nil false none .nil .none
def contractTop : Syn .top := .contract false "C" .none .nil (.cons fallbackPart .nil)
def interfaceSyn : Syn .top := .interface "I" .nil (.cons interfacePart .nil)
/-- `try I(address(this)).f() {} catch { payable(address(2)).send(1); }` in `C`'s
non-view fallback, and `function f() external view` in interface `I`. -/
def unit : Syn .unit := .unit (.cons contractTop (.cons interfaceSyn .nil))
def resolution (p : Pipeline) := resolveUnit {pipeline := p} unit
def contractDecl : Decl := ⟨.contract, "C", none, true, contractTop⟩
def fallbackDecl : Decl := ⟨.fallback, "", some "C", false, fallbackPart⟩
def interfaceTop : Decl := ⟨.interface, "I", none, true, interfaceSyn⟩
def interfaceDecl : Decl := ⟨.function, "f", some "I", false, interfacePart⟩
def environment : Env := ⟨[contractDecl, fallbackDecl, interfaceTop, interfaceDecl]⟩
theorem resolution_env (p : Pipeline) : (resolution p).env = environment := rfl

def frame0 := (fallbackDecl.frame? environment).get (by rfl)
def inferred := (ItemsD.infer (frame0.ctx environment fallbackDecl.scope) frame0.locals
  frame0.body).get (by rfl)
theorem frame_eq : fallbackDecl.frame? environment = some frame0 := rfl
theorem inferred_eq : ItemsD.infer (frame0.ctx environment fallbackDecl.scope) frame0.locals
    frame0.body = some inferred := rfl
theorem invs_eq : fallbackDecl.modInvs.invList = [] := by
  rw [show fallbackDecl.modInvs = .nil from rfl, Syn.invList]
theorem body_exists : (elabBody environment fallbackDecl).isSome = true :=
  Solidity.Lowering.P9.InferenceCuts.body_some environment fallbackDecl frame0 frame_eq
    (by rw [inferred_eq]; rfl) invs_eq

theorem elaborates_eq (p : Pipeline) : elaborates (resolution p).env = true := by
  have h : (!fallbackDecl.hasBody || (elabBody environment fallbackDecl).isSome) = true := by
    rw [body_exists]; rfl
  rw [resolution_env, elaborates,
    show environment.decls = [contractDecl, fallbackDecl, interfaceTop, interfaceDecl] from rfl]
  simp only [List.all_cons, List.all_nil, h]
  have h1 : contractDecl.hasBody = false := rfl
  have h2 : interfaceTop.hasBody = false := rfl
  have h3 : interfaceDecl.hasBody = false := rfl
  have h4 : contractDecl.init?.isNone = true := rfl
  have h5 : fallbackDecl.init?.isNone = true := rfl
  have h6 : interfaceTop.init?.isNone = true := rfl
  have h7 : interfaceDecl.init?.isNone = true := rfl
  have h8 : environment.contracts = ["C"] := rfl
  have h9 : (elabBaseArgs environment "C").isSome = true :=
    Solidity.Lowering.P9.InferenceCuts.base_some environment "C"
      (by rw [show environment.inheritOf "C" = .nil from rfl, Syn.inheritList]) rfl
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, List.all_cons, List.all_nil, Bool.not_false,
    Bool.true_or, Bool.and_self]

theorem actual_elaboration (p : Pipeline) : (elaborate (resolution p)).isSome = true := by
  simp only [elaborate, elaborates_eq, ↓reduceIte, Option.isSome_some]

/-- The body the frontend computes for the fallback. -/
def elaboratedBody := RBody.ofDerivation frame0 inferred.2 []
theorem prog_body : (progOf environment).body fallbackDecl = some elaboratedBody := by
  have hm : (elabMods environment fallbackDecl frame0 fallbackDecl.modInvs.invList).map
      Subtype.val = some [] := by
    rw [invs_eq, elabMods]
    rfl
  simp only [progOf, elabBody, frame_eq, inferred_eq]
  cases he : elabMods environment fallbackDecl frame0 fallbackDecl.modInvs.invList with
  | none => rw [he] at hm; cases hm
  | some v =>
    rcases v with ⟨ms, hms⟩
    simp only [he, Option.map_some, Option.some.injEq] at hm
    subst ms
    rfl

def target : RExpr environment [] (.contract ⟨none, "I"⟩) :=
  .convExplicit (.convExplicit (τ := .address false) (.this "C") (by decide)) (by decide)
def recipient : RExpr environment [] (.address true) :=
  .payable (.convExplicit (τ := .address false) (.const (Q.ofInt 2)) (by decide))
def amount : RExpr environment [] (.int IntTy.u256) :=
  .conv (.const (Q.ofInt 1)) (.inl (by decide))
abbrev Probe := RExpr environment [] .bool
def probe : Probe := .send recipient amount

/-- The flat normal form of the elaborated body, with its catch expression a parameter. -/
def body (e : Probe) : RBody environment where
  ps := []
  rs := []
  inModifier := false
  locals := []
  out := []
  items := .stmt (.tryCall (rs := []) target interfaceDecl (by decide) .nil .nil false
    (.stmt (.expr e) .nil)) .nil

theorem body_flat : elaboratedBody = body probe := by rfl

/-- The elaborated program has a body on the fallback only. -/
theorem prog_bodies : (progOf environment).body fallbackDecl = some (body probe) ∧
    (progOf environment).body contractDecl = none ∧
    (progOf environment).body interfaceTop = none ∧
    (progOf environment).body interfaceDecl = none :=
  ⟨by rw [prog_body, body_flat], rfl, rfl, rfl⟩

/-- The actual elaborated program of the unit, in the landed witness's surroundings. -/
def global (p : Pipeline) : Glob (resolution p).env :=
  ⟨progOf (resolution p).env, p, fixed, fun _ => zero, fun _ _ => false,
    fun _ => .answer (.success []), zero⟩

/-- A pointwise body cache; `cached probe p` is the elaborated `global p` (`cached_eq`). -/
def cached (e : Probe) (p : Pipeline) : Glob environment :=
  {global p with prog := {(global p).prog with
    body := fun d => if d = fallbackDecl then some (body e) else (global p).prog.body d}}

theorem cached_eq (p : Pipeline) : cached probe p = global p := by
  have hp : (fun d => if d = fallbackDecl then some (body probe) else (global p).prog.body d) =
      (global p).prog.body := by
    funext d
    split
    next h => subst d; exact prog_bodies.1.symm
    next h => rfl
  unfold cached
  rw [hp]
  rfl

def initial : St environment :=
  let s := St.init environment
  let account : Account environment.layout (environment.lay address) :=
    { (Account.empty _) with code := some 0 }
  { s with ex := { s.ex with world := s.ex.world.set address account } }

def frame (depth : Nat) (static : Bool) (input : Bytes := []) : Fr :=
  { this := address, sender := address, value := zero, static := static,
    contract := "C", depth := depth, cd := input }

/-- Both empty transaction calldata and interface calldata dispatch fallback. -/
theorem dispatch_body (e : Probe) (p : Pipeline) (d : Nat) (b : Bool) (input : Bytes) (n : Nat) :
    dispatch (cached e p) (frame d b input) (n + 1) input = (do
      let _ ← runMods (cached e p) (frame d b input) n (body e) [] (L0 environment)
      pure []) := by
  cases input <;> rfl

/-- The state after runTx credits its zero-value request. -/
def entry : St environment :=
  ((credit (E := environment) (Γ := []) address zero).run (L0 environment, initial)).2.2

theorem boundary_dispatch (p : Pipeline) (b : Bool) (input : Bytes) :
    (dispatch (cached probe p) (frame 1024 b input) 20 input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  cases b <;> cases input <;> rfl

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
    (callAddr (cached e p) (frame d b input) (n + 2) address zero interfaceInput true).run
      (L0 environment, entry) =
    ((do
      let r ← attempt (dispatch (cached e p) (frame (d + 1) true interfaceInput) n interfaceInput)
      restoreCall r) : EM environment [] Outcome).run (L0 environment, entry) := by
  rw [callAddr]
  simp only [FailureExecution.preflight, frame, zero, Nat.not_le.mpr hd,
    ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
  change (enterInstance (cached e p) (n + 1) address address zero interfaceInput true "C"
    (d + 1) (entry.ex.journal.length, entry.logs.length, entry.heap)).run
      (L0 environment, entry) = _
  rw [enterInstance, run_bind]
  rfl

theorem self_call_success (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (hd : d < 1024)
    (h : (dispatch (cached e p) (frame (d + 1) true interfaceInput) n interfaceInput).run
      (L0 environment, entry) = (.ok [], (L0 environment, entry))) :
    (callAddr (cached e p) (frame d b input) (n + 2) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry)) := by
  rw [callAddr]
  simp only [FailureExecution.preflight, frame, zero, Nat.not_le.mpr hd,
    ne_eq, not_true_eq_false, decide_false, Bool.and_false,
    Bool.false_eq_true, if_false]
  change (enterInstance (cached e p) (n + 1) address address zero interfaceInput true "C"
    (d + 1) (entry.ex.journal.length, entry.logs.length, entry.heap)).run
      (L0 environment, entry) = _
  rw [enterInstance, run_bind]
  change ((do
    let r ← attempt (dispatch (cached e p) (frame (d + 1) true interfaceInput) n interfaceInput)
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
    let _ ← evalE (cached e p) F n e
    pure []

theorem dispatch_prefix (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    : (dispatch (cached e p) (frame d b input) (n + 8) input).run (L0 environment, entry) =
      ((do
        let out ← callAddr (cached e p) (frame d b input) (n + 4) address zero interfaceInput true
        afterCall e p (frame d b input) (n + 2) out) : EM environment [] Bytes).run
          (L0 environment, entry) := by
  rw [dispatch_body, run_bind]
  rw [runMods, run_bind]
  simp only [body]
  rw [execItems, run_bind, execS, run_bind]
  have ht : evalE (cached e p) (frame d b input) (n + 4) target =
      pure (.val (.contract address)) := rfl
  rw [ht]
  simp only [pure_bind]
  have hg : getV (E := environment) (Γ := []) (.val (.contract (d := ⟨none, "I"⟩) address)) =
      pure (.contract address) := rfl
  rw [hg]
  simp only [pure_bind]
  have ha : evalConvArgs (cached e p) (frame d b input) (n + 4)
      (RConvArgs.nil : RConvArgs environment [] []) =
      pure Vals.nil := rfl
  rw [ha]
  simp only [pure_bind]
  have he : encodeVals (E := environment) (Γ := []) (frame d b input) (n + 4) false Vals.nil.toR =
      pure [] := rfl
  rw [he]
  simp only [pure_bind]
  have hi : (instanceAt (cached e p) address : EM environment [] (Option String)).run
      (L0 environment, entry) = (.ok (some "C"), (L0 environment, entry)) := rfl
  have hs : (st : EM environment [] (St environment)).run (L0 environment, entry) =
      (.ok entry, (L0 environment, entry)) := rfl
  simp only [run_sub, run_bind, hi, hs, Option.isNone_some, Bool.false_and,
    Bool.false_eq_true, if_false]
  have sig : interfaceDecl.fnSig environment = some ([], []) := rfl
  have sel : (cached e p).selector (sigOf environment.layout interfaceDecl.name []) ++ [] =
      interfaceInput := by rw [List.append_nil]; rfl
  have hm : (interfaceDecl.fnMut == some Mutability.view ||
      interfaceDecl.fnMut == some Mutability.pure) = true := rfl
  simp only [sig, sel, hm]
  simp only [zero]
  generalize result : (callAddr (cached e p) (frame d b input) (n + 4) address ⟨0, by decide⟩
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
      generalize terminal : (evalE (cached e p) (frame d b input) (n + 2) e).run
        (L0 environment, state) = t
      rcases t with ⟨answer, locals, state'⟩
      cases locals
      cases answer <;> rfl

theorem dispatch_success (e : Probe) (p : Pipeline) (d n : Nat) (b : Bool) (input : Bytes)
    (h : (callAddr (cached e p) (frame d b input) (n + 4) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.success []), (L0 environment, entry))) :
    (dispatch (cached e p) (frame d b input) (n + 8) input).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry)) := by
  rw [dispatch_prefix, run_bind, h]
  rfl

/-- Six evaluator layers per self-call; the induction uses the actual child dispatch. -/
theorem dispatch_chain (p : Pipeline) (k : Nat) (d : Nat) (b : Bool) (input : Bytes)
    (boundary : d + k = 1024) :
    (dispatch (cached probe p) (frame d b input) (6 * k + 20) input).run (L0 environment, entry) =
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
    (execution : (dispatch (cached e p) (frame 0 false) n []).run (L0 environment, entry) =
      (.ok [], (L0 environment, entry))) :
    (runTx (cached e p) n request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) := by
  have root : ((do
      credit address zero
      dispatch (cached e p) (frame 0 false) n []) : EM environment [] Bytes).run
      (L0 environment, initial) = (.ok [], (L0 environment, entry)) := by
    exact execution
  have hm : (mark : EM environment [] _).run (L0 environment, initial) =
      (.ok (0, 0, Heap.empty), (L0 environment, initial)) := rfl
  have hi : (instanceAt (cached e p) address : EM environment [] _).run (L0 environment, initial) =
      (.ok (some "C"), (L0 environment, initial)) := rfl
  have hg : { cached e p with timestamp := request.timestamp } = cached e p := rfl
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
    (runTx (cached probe p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) :=
  transaction_of_dispatch probe p _ (dispatch_chain p 1024 0 false [] rfl)

/-- The root-to-boundary path, written without `dispatch`. With `d + k = 1024`,
level `k + 1` is frame `d` waiting on its static child frame `d + 1`; level `0`
is the boundary frame evaluating the nonzero-value send in its catch clause. -/
def descent (e : Probe) (p : Pipeline) : Nat → Nat → Bool → Bytes → EM environment [] Bytes
  | 0, d, b, input => do
    let _ ← evalE (cached e p) (frame d b input) 14 e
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

/-- The boundary frame's own interface call is refused by the depth guard. -/
theorem boundary_refusal (e : Probe) (p : Pipeline) (b : Bool) (input : Bytes) (n : Nat) :
    (callAddr (cached e p) (frame 1024 b input) (n + 1) address zero interfaceInput true).run
      (L0 environment, entry) = (.ok (.revert []), (L0 environment, entry)) := by rfl

/-- Path theorem, with no hypothesis on any child result: for every catch
expression and either pipeline, the actual dispatcher entered in state `entry` in
a chain frame `d` at fuel `6 * k + 20` computes the descent to the boundary. -/
theorem dispatch_descent (e : Probe) (p : Pipeline) (k d : Nat) (b : Bool) (input : Bytes)
    (boundary : d + k = 1024) :
    (dispatch (cached e p) (frame d b input) (6 * k + 20) input).run (L0 environment, entry) =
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
    generalize (dispatch (cached e p) (frame (d + 1) true interfaceInput) (6 * k + 20)
      interfaceInput).run (L0 environment, entry) = t
    rcases t with ⟨r, y⟩
    exact (run_bind _ _ _).symm

/-- The same send with value zero: the control for the static-value guard. -/
def freeProbe : Probe := .send recipient (.conv (.const (Q.ofInt 0)) (.inl (by decide)))

/-- What is established, for either pipeline `p`: the surface unit `unit` (contract
`C` with the non-view fallback `try I(address(this)).f() {} catch {
payable(address(2)).send(1); }` and interface `I` with `function f() external view`)
is resolved by `resolveUnit` and accepted by the unchanged frontend `elaborate`. Among
its four declarations its elaboration image `progOf (resolution p).env` has a body on
the fallback only, the flat `body probe`. For `global p`, built from that image, under
the unchanged Source evaluator:
1. `runTx` at fuel `6 * 1024 + 20` from `initial` returns `success []` with `finalState`;
2. the root dispatch is `descent probe` of height 1024, whose level `0` evaluates the
   catch clause's send in the static frame at depth 1024. `descent` is written over
   `cached probe p`, which is `global p`; the same path holds for `cached e p`, the
   image with its catch expression replaced by any `e` (not itself an elaboration image);
3. that value-1 send returns `false` there (depth guard first);
4. one level lower the same static send halts (static-value guard);
5. there the zero-value send does not halt and returns `true`.
Hand-built surroundings, as in the landed witness: `initial` (code at `address`, not
shown to be a deployment result), the self-sent zero-value `request`, and the `Glob`
stubs of `global` (`fixed` with constant keccak `0`, so `f`'s selector is four zero
bytes; zero balances; no foreign code; a constant callee). Items 2 to 5 are at state
`entry` (to which `descent` and `restoreCall` are specialised), fuel 14 and `frame`.
`runTx` only: `runTxWithPlan`, deployment, other fuels and any EVM correspondence are
not covered. -/
theorem elaborated_root_to_boundary (p : Pipeline) :
    elaborates (resolution p).env = true ∧ (elaborate (resolution p)).isSome = true ∧
    ((progOf (resolution p).env).body fallbackDecl = some (body probe) ∧
      (progOf (resolution p).env).body contractDecl = none ∧
      (progOf (resolution p).env).body interfaceTop = none ∧
      (progOf (resolution p).env).body interfaceDecl = none) ∧
    cached probe p = global p ∧
    (∀ e : Probe,
      (dispatch (cached e p) (frame 0 false) (6 * 1024 + 20) []).run (L0 environment, entry) =
        (descent e p 1024 0 false []).run (L0 environment, entry)) ∧
    (runTx (global p) (6 * 1024 + 20) request).run (L0 environment, initial) =
      (.ok (.success []), (L0 environment, finalState)) ∧
    (dispatch (global p) (frame 0 false) (6 * 1024 + 20) []).run (L0 environment, entry) =
      (descent probe p 1024 0 false []).run (L0 environment, entry) ∧
    descent probe p 0 1024 true interfaceInput = (do
      let _ ← evalE (global p) (frame 1024 true interfaceInput) 14 probe
      pure []) ∧
    (evalE (global p) (frame 1024 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.ok (.val (.bool false)), (L0 environment, entry)) ∧
    (evalE (global p) (frame 1023 true interfaceInput) 14 probe).run (L0 environment, entry) =
      (.error (.revert []), (L0 environment, entry)) ∧
    ((evalE (global p) (frame 1023 true interfaceInput) 14 freeProbe).run
      (L0 environment, entry)).1 = .ok (.val (.bool true)) := by
  refine ⟨elaborates_eq p, actual_elaboration p, prog_bodies, cached_eq p,
    fun e => dispatch_descent e p 1024 0 false [] rfl, ?_⟩
  rw [← cached_eq p]
  exact ⟨transaction_execution p, dispatch_descent probe p 1024 0 false [] rfl, rfl, rfl, rfl,
    rfl⟩

#print axioms elaborates_eq
#print axioms prog_bodies
#print axioms cached_eq
#print axioms elaborated_root_to_boundary
end Solidity.Examples.Source.StaticDepthElaborated
