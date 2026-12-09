import Solidity.Source.Eval

/-! Version 1 of Source storage-array mutation. This module is independent of
lowering and does not change `RExpr`, `RLVal`, or the existing evaluator.

The first operation is pop: evaluate the receiver once, validate its actual
Source path type, read its current length, reject zero with panic 0x31, delete
the last element, then reduce length. Recursive deletion uses Source fuel and
preserves mapping cells. `EM` retains the state reached on failure; rollback is
the responsibility of the existing enclosing call/transaction machinery.

This is an incremental interface, not an adopted SC2 contract. Push and the
capacity-exhaustion rule require the H9725 owner/consumer review.
-/
namespace Solidity.Source.ArrayMutation.V1

open EM
variable {E : Env} {Γ : RCtx}

/-- Resolve an actual typed Source array value; reject a forged/mistyped path
before reading or mutating its cells. No independent storage model is used. -/
def arrayPath {σ : STy} (a : Val E.layout (.array .storage σ none)) :
    EM E Γ SPath :=
  match a with
  | .storRef _ p =>
    if E.pathTy p = some (.array .storage σ none) then pure p
    else halt (.stuck "array-mutation-v1: receiver path type")

/-- `a.pop()`: delete before shortening, including for nested reference elements.
At zero fuel no operand or storage effect occurs. -/
def pop {σ : STy} (F : Fr) (fuel : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) : EM E Γ Unit :=
  match fuel with
  | 0 => halt .timeout
  | n + 1 => do
    let p ← arrayPath (← receiver)
    let length ← readLen F p
    if length = 0 then lift (panic .popEmpty)
    else
      deleteStor F n σ (p.go (.index (length - 1)))
      writeLen F p (length - 1)

/-- Executable versioned representation over the existing typed Source syntax. -/
structure Pop (E : Env) (Γ : RCtx) where
  element : STy
  receiver : RExpr E Γ (.array .storage element none)

/-- Preserve the actual evaluator's execution plan and calldata knowledge when
running a receiver. One unit of fuel is consumed by the pop node before
evaluating its child, as in the existing Source expression evaluator. -/
def Pop.eval (G : Glob E) (F : Fr) (fuel : Nat) (p : Pop E Γ)
    (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVal E.layout (.tuple [])) := do
  pop F fuel (do getV (← evalE G F (fuel - 1) p.receiver plan calldataKnown))
  pure RVal.unit

/-- A zero-budget pop preserves the entire actual Source state. -/
theorem pop_zero {σ : STy} (F : Fr)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none)))
    (s : Locals E.layout Γ × St E) :
    (pop F 0 receiver).run s = (.error .timeout, s) := rfl

/-- An operand error preserves its complete reached state and bypasses cleanup. -/
theorem pop_receiver_error {σ : STy} (F : Fr) (n : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none)))
    (s t : Locals E.layout Γ × St E) (h : Halt)
    (failed : receiver.run s = (.error h, t)) :
    (pop F (n + 1) receiver).run s = (.error h, t) := by
  simp only [pop]
  rw [ExceptT.run_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind, failed]
  rfl


/-- Transport a named successful local child result without a correspondence premise. -/
theorem bind_ok {α β : Type} {m : EM E Γ α} {k : α → EM E Γ β}
    {s t : Locals E.layout Γ × St E} {a : α}
    (child : m.run s = (.ok a, t)) : (m >>= k).run s = (k a).run t := by
  rw [ExceptT.run_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind, child]
  rfl

/-- Exact empty-pop result from named receiver and length child executions. -/
theorem pop_empty {σ : STy} (F : Fr) (n : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t u : Locals E.layout Γ × St E)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (typed : E.pathTy p = some (.array .storage σ none))
    (length : (readLen F p : EM E Γ Nat).run t = (.ok 0, u)) :
    (pop F (n + 1) receiver).run s = (.error (.revert (panicData .popEmpty)), u) := by
  simp only [pop]
  rw [bind_ok received]
  simp only [arrayPath, typed, ↓reduceIte, pure_bind]
  rw [bind_ok length]
  rfl

/-- Exact successful pop from local receiver, length, deletion and length-write
results, including their full intervening states and journals. -/
theorem pop_success {σ : STy} (F : Fr) (n length : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t u v w : Locals E.layout Γ × St E)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (typed : E.pathTy p = some (.array .storage σ none))
    (measured : (readLen F p : EM E Γ Nat).run t = (.ok length, u))
    (nonempty : length ≠ 0)
    (deleted : (deleteStor F n σ (p.go (.index (length - 1))) : EM E Γ Unit).run u = (.ok (), v))
    (shortened : (writeLen F p (length - 1) : EM E Γ Unit).run v = (.ok (), w)) :
    (pop F (n + 1) receiver).run s = (.ok (), w) := by
  simp only [pop]
  rw [bind_ok received]
  simp only [arrayPath, typed, ↓reduceIte, pure_bind]
  rw [bind_ok measured]
  simp only [if_neg nonempty]
  rw [bind_ok deleted]
  exact shortened

/-- Transport a named failed local child, retaining its complete failure state. -/
theorem bind_error {α β : Type} {m : EM E Γ α} {k : α → EM E Γ β}
    {s t : Locals E.layout Γ × St E} {h : Halt}
    (child : m.run s = (.error h, t)) : (m >>= k).run s = (.error h, t) := by
  rw [ExceptT.run_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind, child]
  rfl

/-- Cleanup failure retains the deleted prefix and never executes the shortening. -/
theorem pop_delete_error {σ : STy} (F : Fr) (n length : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t u v : Locals E.layout Γ × St E) (h : Halt)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (typed : E.pathTy p = some (.array .storage σ none))
    (measured : (readLen F p : EM E Γ Nat).run t = (.ok length, u))
    (nonempty : length ≠ 0)
    (failed : (deleteStor F n σ (p.go (.index (length - 1))) : EM E Γ Unit).run u = (.error h, v)) :
    (pop F (n + 1) receiver).run s = (.error h, v) := by
  simp only [pop]
  rw [bind_ok received]
  simp only [arrayPath, typed, ↓reduceIte, pure_bind]
  rw [bind_ok measured]
  simp only [if_neg nonempty]
  exact bind_error failed

/-- A length-read failure follows the receiver's effects and bypasses deletion. -/
theorem pop_length_error {σ : STy} (F : Fr) (n : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t u : Locals E.layout Γ × St E) (h : Halt)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (typed : E.pathTy p = some (.array .storage σ none))
    (failed : (readLen F p : EM E Γ Nat).run t = (.error h, u)) :
    (pop F (n + 1) receiver).run s = (.error h, u) := by
  simp only [pop]
  rw [bind_ok received]
  simp only [arrayPath, typed, ↓reduceIte, pure_bind]
  exact bind_error failed

/-- A place computation yields the existing typed Source location. The future
push-place entry point supplies this computation without inventing another store. -/
abbrev Place (E : Env) (Γ : RCtx) (τ : STy) := EM E Γ (Loc E.layout Γ τ)

/-- Assignment evaluates the RHS before the place. A local storage-reference
location rebinds; a storage location copies, exactly as `writeLoc` specifies. -/
def assignPlace {τ : STy} (F : Fr) (n : Nat) (place : Place E Γ τ)
    (rhs : EM E Γ (RVal E.layout τ)) : EM E Γ (RVal E.layout τ) := do
  let v ← rhs
  let loc ← place
  let x ← getV v
  writeLoc F n loc x
  pure (.val x)

/-- Compound assignment evaluates RHS, place, old value, conversion/operation,
then write. Failures retain every earlier effect, including place allocation. -/
def compoundPlace {τ σ : STy} (F : Fr) (n : Nat) (op : AssignOp)
    (place : Place E Γ τ) (rhs : EM E Γ (RVal E.layout σ)) : EM E Γ (RVal E.layout τ) := do
  let v ← rhs
  let loc ← place
  let old ← readLoc F loc
  let new ← match op.kind? with
    | some .shift =>
      lift (shiftVal F.checked (if op = .shl then .shl else if op = .sar then .sar else .shr) (← lift v.amount) old)
    | _ => do
      let y ← getV (← convRV F n τ v)
      lift (binVal F.checked (AssignOp.binOp op) old y)
  writeLoc F n loc new
  pure (.val new)

/-- Prefix/postfix increment or decrement resolves the place once, then reads,
computes and writes. Postfix returns the old value; prefix returns the new one. -/
def incDecPlace {τ : STy} (F : Fr) (n : Nat) (inc pre : Bool)
    (place : Place E Γ τ) : EM E Γ (RVal E.layout τ) := do
  let loc ← place
  let old ← readLoc F loc
  let new ← lift (incDecVal F.checked inc old)
  writeLoc F n loc new
  pure (.val (if pre then new else old))

/-- Exact legacy assignment endpoint, including its calldata-observation gate. -/
theorem assign_legacy {τ : STy} (G : Glob E) (F : Fr) (n : Nat)
    (l : RLVal E Γ τ) (rhs : RExpr E Γ τ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE G F (n + 1) (.assign l rhs) plan known =
      withLibraryCalldata known τ (assignPlace F n (evalLoc G F n l plan known)
        (evalE G F n rhs plan known)) := rfl

/-- Exact legacy compound endpoint; its original typing premise is preserved. -/
theorem compound_legacy {τ σ : STy} (G : Glob E) (F : Fr) (n : Nat) (op : AssignOp)
    (l : RLVal E Γ τ) (rhs : RExpr E Γ σ) (fit : op.fits E.isBase E.mapFree σ τ = true)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE G F (n + 1) (.compound op l rhs fit) plan known =
      withLibraryCalldata known τ (compoundPlace F n op (evalLoc G F n l plan known)
        (evalE G F n rhs plan known)) := rfl

/-- Exact legacy increment endpoint, preserving plans and calldata knowledge. -/
theorem incDec_legacy {τ : STy} (G : Glob E) (F : Fr) (n : Nat) (inc pre : Bool)
    (l : RLVal E Γ τ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE G F (n + 1) (.incDec inc pre l) plan known =
      withLibraryCalldata known τ (incDecPlace F n inc pre (evalLoc G F n l plan known)) := rfl

/-- Storage-copy assignment returns the target reference, unlike local rebinding. -/
def copyPlace {τ σ : STy} (F : Fr) (n : Nat) (place : Place E Γ τ)
    (rhs : EM E Γ (RVal E.layout σ)) : EM E Γ (RVal E.layout τ) := do
  let v ← rhs
  match ← place with
  | .stor p => do
    copyInto F n τ p v
    pure (.val (← storRef τ p))
  | _ => halt (.stuck "copy target")

/-- Exact legacy copying endpoint, retaining its original copiesTo premise. -/
theorem copy_legacy {τ σ : STy} (G : Glob E) (F : Fr) (n : Nat)
    (l : RLVal E Γ τ) (rhs : RExpr E Γ σ) (fit : σ.copiesTo τ = true)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    evalE G F (n + 1) (.assignCopy l rhs fit) plan known =
      withLibraryCalldata known τ (copyPlace F n (evalLoc G F n l plan known)
        (evalE G F n rhs plan known)) := rfl

/-- Initialize an actual Source local from a value or storage reference, using
Source conversion and sub-frame failure handling; the returned context grows. -/
def declareValue {σ : STy} (F : Fr) (n : Nat) (τ : STy) (l : Locals E.layout Γ)
    (rhs : EM E Γ (RVal E.layout σ)) : EM E [] (Out E.layout Γ (τ :: Γ)) := do
  let (v, l') ← sub l (do getV (← convRV F n τ (← rhs)))
  pure (.normal (.cons v l'))

/-- Exact legacy declaration endpoint, preserving the implicit-conversion premise. -/
theorem declare_legacy {σ τ : STy} {R : List STy} {M : Bool} {k : SCtx}
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (rhs : RExpr E Γ σ) (fit : σ.implicit E.isBase E.mapFree τ = true)
    (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    execS G F (n + 1) nps ph (.declInit rhs fit : RStmt E R M k Γ (τ :: Γ)) l plan known =
      declareValue F n τ l (evalE G F n rhs plan known) := rfl

/-- Invalid receiver-path rejection retains the receiver's full reached state. -/
theorem pop_path_error {σ : STy} (F : Fr) (n : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t : Locals E.layout Γ × St E)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (invalid : E.pathTy p ≠ some (.array .storage σ none)) :
    (pop F (n + 1) receiver).run s = (.error (.stuck "array-mutation-v1: receiver path type"), t) := by
  simp only [pop]; rw [bind_ok received]
  simp only [arrayPath, if_neg invalid]; rfl

/-- The final length write determines success or failure after completed cleanup. -/
theorem pop_write_result {σ : STy} (F : Fr) (n length : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) (p : SPath)
    (s t u v w : Locals E.layout Γ × St E) (result : Except Halt Unit)
    (received : receiver.run s = (.ok (.storRef rfl p), t))
    (typed : E.pathTy p = some (.array .storage σ none))
    (measured : (readLen F p : EM E Γ Nat).run t = (.ok length, u)) (nonempty : length ≠ 0)
    (deleted : (deleteStor F n σ (p.go (.index (length - 1))) : EM E Γ Unit).run u = (.ok (), v))
    (shortened : (writeLen F p (length - 1) : EM E Γ Unit).run v = (result, w)) :
    (pop F (n + 1) receiver).run s = (result, w) := by
  simp only [pop]; rw [bind_ok received]
  simp only [arrayPath, typed, ↓reduceIte, pure_bind]; rw [bind_ok measured]
  simp only [if_neg nonempty]; rw [bind_ok deleted]; exact shortened

/-- The actual versioned syntax entry point preserves every halt and post-state. -/
theorem Pop.eval_result (G : Glob E) (F : Fr) (fuel : Nat) (p : Pop E Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool)
    (s t : Locals E.layout Γ × St E) (result : Except Halt Unit)
    (executed : (pop F fuel (do getV (← evalE G F (fuel - 1) p.receiver plan known))).run s = (result, t)) :
    (p.eval G F fuel plan known).run s = (result.map (fun _ => RVal.unit), t) := by
  simp only [Pop.eval]; rw [ExceptT.run_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind, executed]; cases result <;> rfl

end Solidity.Source.ArrayMutation.V1

namespace Solidity.Source.ArrayMutation.V2
/-- H9759: capacity exhaustion is distinct from every legacy Source halt. -/
inductive Halt where
  | source : Solidity.Source.Halt → Halt
  | capacityExhausted : Halt
abbrev M (E : Env) (Γ : RCtx) := ExceptT Halt (StateM (Locals E.layout Γ × St E))
/-- Embed actual Source execution without discarding its success, halt or post-state. -/
def ofSource {E : Env} {Γ : RCtx} {α : Type} (m : EM E Γ α) : M E Γ α :=
  fun s => let (r, t) := m.run s; (r.mapError Halt.source, t)
theorem ofSource_run {E : Env} {Γ : RCtx} {α : Type} (m : EM E Γ α) (s) :
    (ofSource m).run s = ((m.run s).1.mapError Halt.source, (m.run s).2) := rfl
end Solidity.Source.ArrayMutation.V2
