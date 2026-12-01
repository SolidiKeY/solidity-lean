import Solidity.Syntax.Elab.Stmt

/-!
# Unchecked caller entry, v2

Additive versioned entry reusing the existing elaborator callbacks. Consumer
contracts and full-domain correctness remain under review; the implementation
and helper equations are not a simulation certificate. Existing elaboration
and registered goals are unchanged.
-/
namespace Solidity.UncheckedEntryV2

/-- The arithmetic operators whose caller-mode execution wraps. -/
def wrapOp : BinOp → BinOp
  | .add => .addW
  | .sub => .subW
  | .mul => .mulW
  | .pow => .powW
  | op => op

/-- Change arithmetic spelling without evaluating or rejecting an expression.
Constant rational trees remain intact for the original elaborator to fold and
check at its original evaluation point. Increments retain their capture form. -/
def prepareExpr (e : RawExpr) : RawExpr :=
  Id.run (e.mapM fun e => pure <|
    if e.constRat?.isSome then e else
    match e with
    | .binop op a b => .binop (wrapOp op) a b
    | e => e)

/-- Normalize only this statement's evaluated expressions. `prepareList`
traverses ordinary blocks; explicit mode regions keep their separate entry.
Loop specifications are not program arithmetic and stay as written. -/
def prepareStmt (unchecked : Bool) (s : RawStmt) : RawStmt :=
  if !unchecked then s else
  match s with
  | .whileLoop a c b => .whileLoop a (prepareExpr c) b
  | .doWhile a b c => .doWhile a b (prepareExpr c)
  | .loop a c b => .loop a (prepareExpr c) b
  | .forLoop a i c u b => .forLoop a i (c.map prepareExpr) u b
  | s => Id.run (s.mapExprsM (pure ∘ prepareExpr))

/-- The entry prepass visits source blocks once, before elaborator-generated
helpers exist. Explicit mode regions keep their existing separate entry. In
particular compound assignments retain their capture protocol and operator. -/
def prepareList : List RawStmt → List RawStmt
  | [] => []
  | s :: ss =>
    let nested := match s with
      | .ite c t e => .ite c (prepareList t) (prepareList e)
      | .block b => .block (prepareList b)
      | .tryCall e g as rets ok err code pnc other =>
        .tryCall e g as rets (prepareList ok) (prepareList err) code
          (prepareList pnc) (prepareList other)
      | .whileLoop a c b => .whileLoop a c (prepareList b)
      | .doWhile a b c => .doWhile a (prepareList b) c
      | .loop a c b => .loop a c (prepareList b)
      | .forLoop a i c u b => .forLoop a (prepareList i) c (prepareList u) (prepareList b)
      | s => s
    prepareStmt true nested :: prepareList ss
termination_by ss => CalleeKernel.listWeight ss
decreasing_by
  all_goals simp_wf
  all_goals simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight]
  all_goals first
    | omega
    | (have := CalleeKernel.stmtWeight_pos ‹RawStmt›; omega)

/-- Select the prepass from the actual entry reader's mode. -/
def prepareEntry (unchecked : Bool) (ss : List RawStmt) : List RawStmt :=
  if unchecked then prepareList ss else ss

/-- Checked entry preserves the complete raw input, without traversing it. -/
theorem prepareEntry_checked (ss : List RawStmt) : prepareEntry false ss = ss := rfl

/-- Write through a target whose index/receiver captures already exist. -/
def writeOpLoc {C : Contract} {Γ : Ctx} {p : PrimTy}
    (l : OpLoc C Γ p) (v : Val C Γ p) : Stmt C Γ Γ :=
  match l with
  | .local i => .assignLocal i v
  | .root r h => .assign (.root r h) (.val v)
  | .field b f h => .assign (.field b f h) (.val v)
  | .index it b i => .assign (.index it b (.simple i)) (.val v)
  | .mfield b f h => .assignMem (.field b f h) (.val v)
  | .mindex a b i => .assignMem (.index a b (.simple i)) (.val v)

/-- A word truncated at the source width, with no new capture or error. -/
def lowWord {C : Contract} {Γ : Ctx} (n : Nat) (v : Val C Γ .uint) : Val C Γ .uint :=
  if h : n < 256 then
    .binop .mod rfl rfl v (.simple (.lit (2 ^ n : Nat) (by
      simp only [PrimTy.inRange, decide_eq_true_eq]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) h)⟩)))
  else v

/-- The same two's-complement interpretation as the existing raw signedAt. -/
def signedWord {C : Contract} {Γ : Ctx} (n : Nat) (v : Val C Γ .uint) : Val C Γ .int :=
  .unop .toInt rfl rfl (if h : n < 256 then
    let half : Val C Γ .uint := .simple (.lit (2 ^ (n - 1) : Nat) (by
      simp only [PrimTy.inRange, decide_eq_true_eq]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr
        (Nat.pow_lt_pow_right (by decide) (by omega))⟩))
    .binop .subW rfl rfl (lowWord n (.binop .addW rfl rfl v half)) half
  else v)

/-- Word arithmetic for compound updates; unsupported operators return none. -/
def wordOp {C : Contract} {Γ : Ctx} (op : BinOp) (a b : Val C Γ .uint) :
    Option (Val C Γ .uint) :=
  match op with
  | .add => some (.binop .addW rfl rfl a b)
  | .sub => some (.binop .subW rfl rfl a b)
  | .mul => some (.binop .mulW rfl rfl a b)
  | _ => none

def wrappingValue {C : Contract} {Γ : Ctx} (n : Nat) (op : BinOp) :
    (p : PrimTy) → Val C Γ p → Val C Γ p → Option (Val C Γ p)
  | .uint, a, b => (wordOp op a b).map (lowWord n)
  | .int, a, b =>
    let wa := Val.unop .toUint rfl rfl a
    let wb := Val.unop .toUint rfl rfl b
    if op == .div then
      let q := Val.ternary (.binop .eqB rfl rfl b (.simple (.lit (-1) (by decide))))
        (.unop .toInt rfl rfl (.binop .subW rfl rfl (.simple (.lit 0 (by decide))) wa))
        (.binop .div rfl rfl a b)
      some (signedWord n (.unop .toUint rfl rfl q))
    else (wordOp op wa wb).map (signedWord n)
  | .bool, _, _ => none

private def one {C : Contract} {Γ : Ctx} : (p : PrimTy) → Val C Γ p
  | .uint => .simple (.lit 1 (by decide))
  | .int => .simple (.lit 1 (by decide))
  | .bool => .simple (.bool true)

/-- Convert direct updates only, leaving nested bodies unchanged.
Touching the RHS retains its failure before target resolution. Assigned
postfix updates write the target first, then recover the old value at its
source width, so even an aliased result destination is assigned last. The
inverse recovers the canonical low-width value; a Source simulation must
derive canonicality from its existing value relation. -/
def updateStmt {C : Contract} (n : Nat) (s : SStmt C) : SProg C :=
  match s with
  | ⟨Γ, _, .opAssign op _ _ l r⟩ =>
    match wrappingValue n op _ l.val r with
    | some v => [.of Γ (writeOpLoc l (.ternary (Checked.touch _ r) v v))]
    | none => [s]
  | ⟨Γ, _, .incDec op _ l⟩ =>
    match wrappingValue n (if op.isIncrement then .add else .sub) _ l.val (one _) with
    | some v => [.of Γ (writeOpLoc l v)]
    | none => [s]
  | ⟨Γ, _, .assignIncDec i op _ l _⟩ =>
    match wrappingValue n (if op.isIncrement then .add else .sub) _ l.val (one _),
      wrappingValue n (if op.isIncrement then .sub else .add) _ l.val (one _) with
    | some v, some old =>
      [.of Γ (writeOpLoc l v), .of Γ (.assignLocal i (if op.isPre then l.val else old))]
    | _, _ => [s]
  | _ => [s]


/-- Direct update repair preserves both the caller's named context and the
intrinsic output context. This is a helper fact, not a producer naming claim. -/
theorem updateStmt_context {C : Contract} (n : Nat) (s u : SStmt C)
    (hu : u ∈ updateStmt n s) : u.Γ = s.Γ ∧ u.Γ' = s.Γ' := by
  rcases s with ⟨Γ, Δ, stmt⟩
  cases stmt <;> simp only [updateStmt] at hu
  all_goals first
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
       subst u
       exact ⟨rfl, rfl⟩)
    | (split at hu <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
       all_goals first
         | (subst u; exact ⟨rfl, rfl⟩)
         | (rcases hu with rfl | rfl <;> exact ⟨rfl, rfl⟩))

/-- Generated word conversions are pure; source casts stay captures. A narrow
result retains its cast and width metadata, while a full word needs no capture.
Defer helper errors to the original validation stage. -/
private def signedWrapExpr (C : Contract) (Γ : ECtx) (e : RawExpr) : RawExpr :=
  Id.run (e.mapM fun e => pure <| match e with
    | .binop op _ _ =>
      if let some (.int, n) := intTyOf C Γ e then
        if !(op matches .addW | .subW | .mulW | .powW) then e else
        match narrowWrapNode C true Γ e with
        | .ok (.call ty [.binop op a b]) =>
          let word : RawExpr → RawExpr
            | .call "uint" [x] => .unop .toUint x
            | x => x
          let w := .binop op (word a) (if op == .powW then b else word b)
          if n == 256 then .unop .toInt w else .call ty [w]
        | _ => e
      else e
    | _ => e)

/-- Rewrite only the terminal update; its optional final width guard is
redundant once that update wraps. Prefix captures and guards stay untouched.
Only the exact helper suffix shape may use this internal rewrite; its
equations still need verification before publication. -/
private def updateSuffix {C : Contract} (n : Nat) (p : SProg C) : SProg C :=
  match p.getLast? with
  | none => p
  | some last =>
    match last with
    | ⟨_, _, .opAssign ..⟩ | ⟨_, _, .incDec ..⟩ | ⟨_, _, .assignIncDec ..⟩ =>
      p.dropLast ++ updateStmt n last
    | _ =>
      if n < 256 then
        let body := p.dropLast
        match body.getLast? with
        | none => p
        | some s => match s with
          | ⟨_, _, .opAssign ..⟩ | ⟨_, _, .incDec ..⟩ | ⟨_, _, .assignIncDec ..⟩ => body.dropLast ++ updateStmt n s
          | _ => p
      else p

section
variable (C : Contract) [FreshNames]

private def updateResult (target : RawExpr) (action : ElabM (SProg C)) : ElabM (SProg C) := do
  let p ← action
  let n := widthIn C (← ctx) target
  pure (updateSuffix n p)

private def updateArm (emit : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) :=
  match s with
  | .opAssign op l _ =>
    if op matches .add | .sub | .mul | .div then updateResult C l (emit s)
    else emit s
  | .incDec _ l | .assignIncDec _ _ l => updateResult C l (emit s)
  | _ => emit s

/-- Checked scopes use the original computation, including every state layer
and error. This also dispatches callee and recursive frames after their
existing helpers reset the reader. -/
def inMode {α : Type} (unchecked checked : ElabM α) : ElabM α :=
  fun sc => if sc.unchecked then unchecked sc else checked sc

private def callbacks
    (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C))
    (call : (f : String) → (args : List RawExpr) → (res : Option (Var × PrimTy)) →
      (resW : Nat) → (targets ctor resNew selfFrame : Bool) →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))) : ElabRec C :=
  let h := fun e => inMode (hoist e) (Solidity.hoist C e)
  let s := fun e => inMode (stmt e) (Solidity.elabStmtP C e)
  let c := fun f args res resW targets ctor resNew selfFrame =>
    inMode (call f args res resW targets ctor resNew selfFrame)
      (Solidity.elabCallRet C f args res resW targets ctor resNew selfFrame)
  let base := elabRecWithProducers C (elabRecWithCallbacks C h s @c)
    (panicProducerWithCallbacks C s @c)
  { base with elabStmt1 := updateArm C base.elabStmt1 }

local instance {α : Type} : Inhabited (ElabM α) := ⟨fun _ _ => .error ""⟩
mutual
private partial def hoistUnchecked (e : RawExpr) : ElabM (SProg C × RawExpr) := do
  let rc := callbacks C hoistUnchecked stmtUnchecked callUnchecked
  let (p, r) ← hoistWith C rc e
  match e with
  | .incDec .. => pure (updateSuffix (widthIn C (← ctx) r) p, r)
  | _ => pure (p, r)

private partial def stmtUnchecked (s : RawStmt) : ElabM (SProg C) :=
  match s with
  | .checked .checking _ =>
    withReader (fun sc => { sc with unchecked := false }) (Solidity.elabStmtP C s)
  | .checked .ignoring _ | .unchecked _ => Solidity.elabStmtP C s
  | s => do
    let Γ ← ctx
    let s := match s with
      | .loop spec cond body => .loop spec (signedWrapExpr C Γ cond) body
      | s => Id.run (s.mapExprsM (pure ∘ signedWrapExpr C Γ))
    elabStmtPClosedWith C
      (callbacks C hoistUnchecked stmtUnchecked callUnchecked) s

private partial def callUnchecked (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :=
  elabCallRetWith C (callbacks C hoistUnchecked stmtUnchecked callUnchecked)
    f args res resW targets ctor resNew selfFrame
end

/-- Single-statement entry with the same checked dispatch. -/
def elabStmtP (s : RawStmt) : ElabM (SProg C) :=
  inMode (elabStmtsPWith C (stmtUnchecked C) (prepareList [s])) (Solidity.elabStmtP C s)

/-- Versioned entry. Raw lowering precedes this call, unchanged; preprocessing
runs exactly once, before compiler-generated helpers. The checked branch is
the original producer, not a reconstruction of its elaborator. -/
def elabStmtsP (ss : List RawStmt) : ElabM (SProg C) :=
  inMode (elabStmtsPWith C (stmtUnchecked C) (prepareList ss)) (Solidity.elabStmtsP C ss)

/-- A checked single statement keeps the complete original computation. -/
theorem elabStmtP_checked (s : RawStmt) (sc : ElabScope) (h : sc.unchecked = false) :
    (elabStmtP C s).run sc = (Solidity.elabStmtP C s).run sc := by
  simp only [elabStmtP, inMode, ReaderT.run, h]
  rfl

/-- Exact checked-reader compatibility, including both mutable state layers. -/
theorem elabStmtsP_checked (ss : List RawStmt) (sc : ElabScope) (h : sc.unchecked = false) :
    (elabStmtsP C ss).run sc = (Solidity.elabStmtsP C ss).run sc := by
  simp only [elabStmtsP, inMode, ReaderT.run, h]
  rfl
end


end Solidity.UncheckedEntryV2
