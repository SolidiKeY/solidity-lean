import Solidity.Syntax.Elab.Stmt

/-!
# Unchecked caller entry, v2

Additive entry reusing elaborator callbacks; full-domain contracts remain under review.
Helper equations are not simulation certificates; existing goals remain unchanged.
-/
namespace Solidity.UncheckedEntryV2

/-- The arithmetic operators whose caller-mode execution wraps. -/
def wrapOp : BinOp → BinOp
  | .add => .addW | .sub => .subW | .mul => .mulW | .pow => .powW
  | op => op

/-- Change spelling without evaluation; retain constant folding and increment captures. -/
def prepareExpr (e : RawExpr) : RawExpr :=
  Id.run (e.mapM fun e => pure <|
    if e.constRat?.isSome then e else
    match e with
    | .binop op a b => .binop (wrapOp op) a b
    | e => e)

/-- Normalize evaluated expressions; preserve loop specifications and explicit regions. -/
def prepareStmt (unchecked : Bool) (s : RawStmt) : RawStmt :=
  if !unchecked then s else
  match s with
  | .whileLoop a c b => .whileLoop a (prepareExpr c) b
  | .doWhile a b c => .doWhile a b (prepareExpr c)
  | .loop a c b => .loop a (prepareExpr c) b
  | .forLoop a i c u b => .forLoop a i (c.map prepareExpr) u b
  | s => Id.run (s.mapExprsM (pure ∘ prepareExpr))

/-- Visit source blocks before generated helpers; retain explicit mode entries and
compound-assignment capture protocols and operators. -/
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

/-- The prepass preserves source-statement boundaries. -/
theorem prepareList_cons (s : RawStmt) (ss : List RawStmt) :
    prepareList (s :: ss) = prepareList [s] ++ prepareList ss := by
  cases s <;> simp only [prepareList, List.cons_append, List.nil_append]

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

/-- Repair direct updates only; touch the RHS before target resolution.
Postfix writes the target before its possibly aliased result. Recovering the old
value needs canonicality derived from the existing Source value relation. -/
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

/-- Generated word conversions are pure; source casts remain captures. Narrow results
retain cast/width metadata; helper errors defer to original validation. -/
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

/-- Repair only a terminal update and its optional width guard; retain prefixes.
Exact helper-suffix equations still require verification before publication. -/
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

section CaptureMap
variable {C : Contract}
/-- Change a capture initializer after elaboration. The binder and context are retained.
`keepSuffix = false` removes the entire suffix; using it requires a producer-specific
suffix and placement proof. This helper alone is not a runtime correctness result. -/
def mapCapture (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (keepSuffix : Bool) : SProg C → SProg C
  | ⟨Γ, _, .declLocal p x (some v)⟩ :: rest =>
    .of Γ (.declLocal p x (some (f Γ p v))) :: (if keepSuffix then rest else [])
  | pre => pre
theorem mapCapture_default (pre : SProg C) :
    mapCapture (fun _ _ v => v) true pre = pre := by
  rcases pre with _ | ⟨⟨Γ, Δ, stmt⟩, rest⟩ <;> try rfl
  cases stmt <;> try rfl
  case declLocal p x init => cases init <;> rfl
/-- The action runs before the pure output transformation. -/
def captureMapped (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (keepSuffix : Bool) (action : ElabM (SProg C × RawExpr)) : ElabM (SProg C × RawExpr) :=
  (fun (pre, e) => (mapCapture f keepSuffix pre, e)) <$> action
theorem captureMapped_default (action : ElabM (SProg C × RawExpr)) :
    captureMapped (fun _ _ v => v) true action = action := by
  simp only [captureMapped, mapCapture_default, id_map']
theorem captureMapped_raw (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (keepSuffix : Bool) (action : ElabM (SProg C × RawExpr)) :
    Prod.snd <$> captureMapped f keepSuffix action = Prod.snd <$> action := by
  simp only [captureMapped, Functor.map_map]
/-- Exact computation through the reader and both mutable state layers. -/
theorem captureMapped_run
    (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (keepSuffix : Bool) (action : ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((captureMapped f keepSuffix action).run sc).run st).run memo =
      (do let (((pre, e), st'), memo') ← ((action.run sc).run st).run memo
          pure (((mapCapture f keepSuffix pre, e), st'), memo')) := rfl
section Placement
variable [FreshNames]
private theorem decl_initializer_place (Γ : NCtx) (p : PrimTy) (x : Var)
    (v w : Val C Γ.ctx p) (ns : List Var) (Δ : Ctx)
    (r : (Δ' : Ctx) × Stmt C Δ Δ')
    (h : (SStmt.of Γ (.declLocal p x (some v))).place ns Δ = .ok r) :
    ∃ r', (SStmt.of Γ (.declLocal p x (some w))).place ns Δ = .ok r' ∧
      r'.1 = r.1 ∧ r'.2.outNames ns = r.2.outNames ns := by
  unfold SStmt.place at h ⊢; split at h
  · rename_i hΓ
    rw [dif_pos hΓ]; rcases hΓ with ⟨hΔ, hns⟩; subst Δ; cases h; exact ⟨_, rfl, rfl, rfl⟩
  · rename_i hΓ
    rw [dif_neg hΓ]; split at h
    · rename_i th hth; rw [hth]; cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
private theorem decl_initializer_chain (Γ : NCtx) (p : PrimTy) (x : Var)
    (v w : Val C Γ.ctx p) (ns : List Var) (Δ : Ctx) (rest : SProg C) (out : Blk C Δ)
    (h : SProg.chain ns Δ (.of Γ (.declLocal p x (some v)) :: rest) = .ok out) :
    ∃ code : Prog C Δ out.1,
      SProg.chain ns Δ (.of Γ (.declLocal p x (some w)) :: rest) = .ok ⟨out.1, code⟩ := by
  rcases hp : (SStmt.of Γ (.declLocal p x (some v))).place ns Δ with err | ⟨Δ₁, s₁⟩
  · simp only [SProg.chain, hp, bind, Except.bind] at h; cases h
  · obtain ⟨⟨Δ₂, s₂⟩, hp', hc, hn⟩ := decl_initializer_place Γ p x v w ns Δ ⟨Δ₁, s₁⟩ hp
    dsimp at hc hn; subst Δ₂
    rcases ht : SProg.chain (s₁.outNames ns) Δ₁ rest with err | ⟨Δf, P⟩
    · simp only [SProg.chain, hp, ht, bind, Except.bind] at h; cases h
    · simp only [SProg.chain, hp, ht, pure, bind, Except.bind] at h; cases h
      exact ⟨.cons s₂ P, by simp only [SProg.chain, hp', hn, ht, pure, bind, Except.bind, Except.pure]⟩
/-- Retaining the suffix preserves every successful chain's output context. -/
theorem mapCapture_chain
    (f : (Γ : NCtx) → (p : PrimTy) → Val C Γ.ctx p → Val C Γ.ctx p)
    (pre : SProg C) (ns : List Var) (Δ : Ctx) (out : Blk C Δ)
    (h : SProg.chain ns Δ pre = .ok out) :
    ∃ code : Prog C Δ out.1,
      SProg.chain ns Δ (mapCapture f true pre) = .ok ⟨out.1, code⟩ := by
  rcases pre with _ | ⟨⟨Γ, Δ', stmt⟩, rest⟩ <;> try exact ⟨out.2, h⟩
  cases stmt <;> try exact ⟨out.2, h⟩
  case declLocal p x init =>
    cases init <;> first | exact ⟨out.2, h⟩ | exact decl_initializer_chain _ _ _ _ _ _ _ _ _ h
end Placement
end CaptureMap
section
variable (C : Contract) [FreshNames]
private def updateResult (target : RawExpr) (action : ElabM (SProg C)) : ElabM (SProg C) := do
  let p ← action
  return updateSuffix (widthIn C (← ctx) target) p
private def updateArm (emit : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) :=
  match s with
  | .opAssign op l _ =>
    if op matches .add | .sub | .mul | .div then updateResult C l (emit s)
    else emit s
  | .incDec _ l | .assignIncDec _ _ l => updateResult C l (emit s)
  | _ => emit s
/-- Preserve the complete checked computation, including callee/recursive scope resets. -/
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
/-- Retain signed power's unit-magnitude shortcut and unsigned exponent. -/
def wrappingSignedPower {C : Contract} {Γ : Ctx} (n : Nat) (a : Val C Γ .int) (b : Val C Γ .uint) : Val C Γ .int :=
  let m := Val.signedMagnitude a
  let power := match Val.magnitudePower m b with
    | .ternary c t _ => .ternary c t (.binop .powW rfl rfl m b)
    | v => v
  signedWord n (.ternary (Val.powerNegative a b)
    (.binop .subW rfl rfl (.simple (.lit 0 (by decide))) power) power)
/-- Wrap source arithmetic; retain conversion shells and recognize signed-power scaffolding. -/
private def rootValueWith {Γ : Ctx} (powers : Bool) (n : Nat) : {p : PrimTy} → Val C Γ p → Val C Γ p
  | _, .binop .add h hq a b => hq ▸ (wrappingValue n .add _ (rootValueWith powers n a) (rootValueWith powers n b)).getD (.binop .add h rfl a b)
  | _, .binop .sub h hq a b => hq ▸ (wrappingValue n .sub _ (rootValueWith powers n a) (rootValueWith powers n b)).getD (.binop .sub h rfl a b)
  | _, .binop .mul h hq a b => hq ▸ (wrappingValue n .mul _ (rootValueWith powers n a) (rootValueWith powers n b)).getD (.binop .mul h rfl a b)
  | _, .binop (p := .uint) .pow _ hq a b => hq ▸ lowWord n (.binop .powW rfl rfl (if powers then rootValueWith powers n a else a) (if powers then rootValueWith powers 256 b else b))
  | .int, .ternary (.ternary (.binop .and _ _ (.binop (p := .int) .lt _ _ a _)
      (.binop (p := .uint) .eqB _ _ (.binop (p := .uint) .mod _ _ b _) _)) _ _) _ _ => wrappingSignedPower n (if powers then rootValueWith powers n a else a) (if powers then rootValueWith powers 256 b else b)
  | _, .unop op h hq a => if powers then .unop op h hq (rootValueWith powers 256 a) else .unop op h hq a
  | _, .binop op h hq a b => if powers then .binop op h hq (rootValueWith powers 256 a) (rootValueWith powers 256 b) else .binop op h hq a b
  | _, .ternary c a b => if powers then .ternary (rootValueWith powers 256 c) (rootValueWith powers 256 a) (rootValueWith powers 256 b) else .ternary c a b
  | _, v => v
/-- Map writes and generated conditions; retain guard suffixes and branch structure. -/
private def mapAssignmentWith (powers : Bool) (n : Nat) : SStmt C → SStmt C
  | ⟨Γ, _, .declLocal p x (some v)⟩ => .of Γ (.declLocal p x (some (rootValueWith C powers n v)))
  | ⟨Γ, _, .assignLocal i v⟩ => .of Γ (.assignLocal i (rootValueWith C powers n v))
  | ⟨Γ, _, .assign l (.val v)⟩ => .of Γ (.assign l (.val (rootValueWith C powers n v)))
  | ⟨Γ, _, .assignMem l (.val v)⟩ => .of Γ (.assignMem l (.val (rootValueWith C powers n v)))
  | ⟨Γ, _, .ite c a b⟩ => .of Γ (.ite (if powers then rootValueWith C powers 256 c else c) a b)
  | s => s
def mapAssignment (n : Nat) : SStmt C → SStmt C := mapAssignmentWith C false n
/-- Signed power maps to its wrapping initializer without changing the declaration. -/
theorem mapAssignment_signedPower {Γ : NCtx} (n : Nat) (x : Var) (a : Val C Γ.ctx .int) (b : Val C Γ.ctx .uint) :
    mapAssignment C n (.of Γ (.declLocal .int x (some (Val.checkedSignedPower a b)))) =
      .of Γ (.declLocal .int x (some (wrappingSignedPower n a b))) := rfl
omit [FreshNames] in
/-- The caller context and intrinsic output context are unchanged. -/
theorem mapAssignment_context (n : Nat) (s : SStmt C) :
    (mapAssignment C n s).Γ = s.Γ ∧ (mapAssignment C n s).Γ' = s.Γ' := by
  rcases s with ⟨Γ, Δ, stmt⟩; cases stmt <;> try exact ⟨rfl, rfl⟩
  case declLocal p x init => cases init <;> exact ⟨rfl, rfl⟩
  case assign l r => cases r <;> exact ⟨rfl, rfl⟩
  case assignMem l r => cases r <;> exact ⟨rfl, rfl⟩

/-- Validate and allocate exactly as before; use the original RHS width, not the target's. -/
def assignmentMapped (r : RawExpr) (action : ElabM (SProg C)) : ElabM (SProg C) := do
  let n := widthIn C (← ctx) r
  return (← action).map (mapAssignment C n)

/-- Complete success/error and both-state equation; no freshness or admission premise. -/
theorem assignmentMapped_run (r : RawExpr) (action : ElabM (SProg C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((assignmentMapped C r action).run sc).run st).run memo =
      (do let ((p, st'), memo') ← ((action.run sc).run st).run memo
          pure ((p.map (mapAssignment C (widthIn C st.1 r)), st'), memo')) := rfl
/-- Map a root while its branch-local widths are still available. -/
private def mappedArm (emit : RawStmt → ElabM (SProg C)) (s : RawStmt) : ElabM (SProg C) := do
  let r := match s with | .assign _ r | .decl _ _ (some r) => r | _ => .num 0
  let n := widthIn C (← ctx) r
  return (← emit s).map (mapAssignmentWith C true n)
mutual
private partial def mappedHoist (e : RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistWith C (elabRecWithCallbacks C mappedHoist mappedStmt (@Solidity.elabCallRet C _)) e
private partial def mappedStmt (s : RawStmt) : ElabM (SProg C) := do
  let rc := elabRecWithCallbacks C mappedHoist mappedStmt (@Solidity.elabCallRet C _)
  let p ← elabStmtPClosedWith C {rc with elabStmt1 := mappedArm C rc.elabStmt1} s
  let Γ ← ctx
  let root := match s with | .decl _ x _ => some x | _ => none
  return p.map fun stmt => match stmt with
    | ⟨_, _, .declLocal _ x _⟩ => if root == some (toString x) then stmt
      else mapAssignmentWith C true (widthIn C Γ (.name (toString x))) stmt
    | _ => stmt
end
private def entryStmt (s : RawStmt) : ElabM (SProg C) :=
  match s with
  | .assign (.name _) (r@(.binop op a b)) | .decl _ _ (some (r@(.binop op a b))) =>
    let atomic := (a matches .name _ | .num _) && (b matches .name _ | .num _)
    if atomic && (op matches .addW | .subW | .mulW | .powW) then Solidity.elabStmtP C s
    else do
      let pureTree := !r.any fun e => if e.constRat?.isSome then false else match e with
        | .name _ | .num _ => false
        | .call f [_] => (castTy? f).isNone
        | .binop .div .. => false
        | .binop op .. => !(op matches .add | .sub | .mul | .pow | .mod)
        | _ => true
      if pureTree then mappedStmt C s
      else elabStmtsPWith C (stmtUnchecked C) (prepareList [s])
  | _ => elabStmtsPWith C (stmtUnchecked C) (prepareList [s])

/-- Source control bodies retain original syntax; generated helper callbacks stay unchanged. -/
private partial def controlEntry (s : RawStmt) : ElabM (SProg C) :=
  if let .block b := s then elabBranchWith C controlEntry b
  else if s matches .ite .. | .loop .. then do
    let rc := { callbacks C (hoistUnchecked C) (stmtUnchecked C) (callUnchecked C) with
      elabBranch := elabBranchWith C controlEntry
      elabScope := elabScopeWith C (elabBranchWith C controlEntry) }
    let Γ ← ctx
    let s := match prepareStmt true s with
      | .loop a c b => .loop a (signedWrapExpr C Γ c) b
      | s => Id.run (s.mapExprsM (pure ∘ signedWrapExpr C Γ))
    elabStmtPClosedWith C {rc with elabStmt1 := elabStmt1ClosedWith C rc} s
  else entryStmt C s

private def sourceEntry (s : RawStmt) : ElabM (SProg C) :=
  if s matches .block .. | .ite .. | .loop .. then controlEntry C s else entryStmt C s

omit [FreshNames] in
/-- Singleton preparation has the same state-threaded sequence as the whole prepass. -/
theorem prepareList_sequence (emit : RawStmt → ElabM (SProg C)) (ss : List RawStmt) :
    elabStmtsPWith C (fun s => elabStmtsPWith C emit (prepareList [s])) ss =
      elabStmtsPWith C emit (prepareList ss) := by
  have hz : prepareList [] = [] := by rw [prepareList]
  induction ss with
  | nil => rw [hz]; rfl
  | cons s ss ih =>
    have ht : ∃ t, prepareList [s] = [t] := by
      cases s <;> simp only [prepareList] <;> exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := ht
    rw [prepareList_cons, ht]
    simp only [elabStmtsPWith, ht, ih, pure_bind, List.append_nil, bind_pure,
      List.cons_append, List.nil_append]

/-- Single-statement entry with the same checked dispatch. -/
def elabStmtP (s : RawStmt) : ElabM (SProg C) :=
  inMode (sourceEntry C s) (Solidity.elabStmtP C s)

/-- Entry after unchanged lowering: preprocess once before generated helpers;
checked dispatch uses the original complete producer. -/
def elabStmtsP (ss : List RawStmt) : ElabM (SProg C) :=
  inMode (elabStmtsPWith C (sourceEntry C) ss) (Solidity.elabStmtsP C ss)
/-- Atomic explicit-word assignments retain the complete legacy action, including
all captures, errors and both mutable state layers. No context or width premise. -/
theorem elabStmtP_explicitWord (op : BinOp) (z a b : String)
    (h : op = .addW ∨ op = .subW ∨ op = .mulW ∨ op = .powW) :
    elabStmtP C (.assign (.name z) (.binop op (.name a) (.name b))) =
      Solidity.elabStmtP C (.assign (.name z) (.binop op (.name a) (.name b))) := by
  rcases h with rfl | rfl | rfl | rfl <;> funext sc <;>
    simp only [elabStmtP, inMode] <;> split <;> rfl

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
