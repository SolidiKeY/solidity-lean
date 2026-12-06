import Solidity.Syntax.Elab.Stmt

/-!
# Unchecked caller entry, v2

Additive entry helpers. The callback producer and its consumer contract are
under construction; these helpers alone are not a production or simulation
certificate. Existing elaboration and registered goals are unchanged.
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

/-! ## The versioned entry and its laws

The v1 producer is called unchanged; nothing below unfolds or copies it. -/

theorem wrapOp_wrapOp (op : BinOp) : wrapOp (wrapOp op) = wrapOp op := by cases op <;> rfl

/-- Exactly the four ordinary arithmetic operators change. -/
theorem wrapOp_ne_iff (op : BinOp) :
    wrapOp op ≠ op ↔ op = .add ∨ op = .sub ∨ op = .mul ∨ op = .pow := by
  cases op <;> simp [wrapOp]

private def wrapNode (e : RawExpr) : RawExpr :=
  if e.constRat?.isSome then e else
  match e with
  | .binop op a b => .binop (wrapOp op) a b
  | e => e

private theorem wrapNode_size (e : RawExpr) : sizeOf (wrapNode e) ≤ sizeOf e := by
  have hop : ∀ op : BinOp, sizeOf (wrapOp op) = sizeOf op := fun op => by cases op <;> rfl
  unfold wrapNode; split
  · exact Nat.le_refl _
  · split
    · simp [hop]
    · exact Nat.le_refl _

private theorem prepareExpr_eq (e : RawExpr) :
    prepareExpr e = RawExpr.mapM (m := Id) wrapNode e := rfl

/-- **Each ordinary arithmetic node becomes its wrapping operator**, with both
operands prepared in place: operand order and tree shape are unchanged. A
rational constant tree is the only exception (`prepareExpr_const_root`). -/
theorem prepareExpr_binop (op : BinOp) (a b : RawExpr)
    (h : (RawExpr.binop op a b).constRat? = none) :
    prepareExpr (.binop op a b) = .binop (wrapOp op) (prepareExpr a) (prepareExpr b) := by
  rw [prepareExpr_eq, RawExpr.mapM_id_eq RawExpr.measure_sizeOf wrapNode wrapNode_size]
  simp only [wrapNode, h, Option.isSome_none, Bool.false_eq_true, if_false]
  rfl

/-- A rational constant keeps its root operator for the v1 fold and range check. -/
theorem prepareExpr_const_root (op : BinOp) (a b : RawExpr)
    (h : (RawExpr.binop op a b).constRat?.isSome = true) :
    prepareExpr (.binop op a b) = .binop op (prepareExpr a) (prepareExpr b) := by
  rw [prepareExpr_eq, RawExpr.mapM_id_eq RawExpr.measure_sizeOf wrapNode wrapNode_size]
  simp only [wrapNode, h, if_true]
  rfl

/-- Helper fact: at a word, `wordOp`'s node is the wrapping operator's. That v1
elaborates a raw wrapping node to this value is checked by regression only
(v1's statement producer is opaque). `**` has no `wordOp` node. -/
theorem wordOp_eq_wrapOp {C : Contract} {Γ : Ctx} (op : BinOp) (a b : Val C Γ .uint)
    (h : op = .add ∨ op = .sub ∨ op = .mul) :
    ∃ ht hr, wordOp op a b = some (.binop (wrapOp op) ht hr a b) := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- At an unsigned source width the value is that word, truncated. -/
theorem wrappingValue_uint {C : Contract} {Γ : Ctx} (n : Nat) (op : BinOp)
    (a b : Val C Γ .uint) :
    wrappingValue n op .uint a b = (wordOp op a b).map (lowWord n) := rfl

/-- At a signed source width (other than division) it is the operands'
words, combined by `wordOp` and read back at the width. -/
theorem wrappingValue_int {C : Contract} {Γ : Ctx} (n : Nat) (op : BinOp)
    (a b : Val C Γ .int) (h : op ≠ .div) :
    wrappingValue n op .int a b =
      (wordOp op (.unop .toUint rfl rfl a) (.unop .toUint rfl rfl b)).map (signedWord n) := by
  cases op <;> first | rfl | exact absurd rfl h

/-- The prepass maps statements one for one, in order. -/
theorem prepareList_cons (s : RawStmt) (ss : List RawStmt) :
    prepareList (s :: ss) = prepareList [s] ++ prepareList ss := by
  cases s <;> simp only [prepareList, List.cons_append, List.nil_append]

theorem prepareList_length (ss : List RawStmt) : (prepareList ss).length = ss.length := by
  induction ss with
  | nil => rw [prepareList]
  | cons s ss ih =>
    rw [prepareList_cons, List.length_append, ih]
    cases s <;> simp only [prepareList, List.length_cons, List.length_nil] <;> omega

theorem prepareList_append (ss ts : List RawStmt) :
    prepareList (ss ++ ts) = prepareList ss ++ prepareList ts := by
  induction ss with
  | nil => rw [prepareList]; rfl
  | cons s ss ih =>
    rw [List.cons_append, prepareList_cons, ih, prepareList_cons s ss, List.append_assoc]

/-- Explicit mode regions are not entered: their bodies stay as written, for
the v1 region arms (`checked`, `ignoringOverflow`, `unchecked`) to elaborate. -/
theorem prepareList_checked (o : OFMode) (b : List RawStmt) :
    prepareList [.checked o b] = [.checked o b] := by
  simp only [prepareList, prepareStmt]; rfl

theorem prepareList_unchecked (b : List RawStmt) :
    prepareList [.unchecked b] = [.unchecked b] := by
  simp only [prepareList, prepareStmt]; rfl

section Entry
variable (C : Contract) [FreshNames]

/-- **The v2 statement-list entry.** It reads the caller's mode, prepares the
(already lowered) statements once, and runs the v1 producer on them. Lowering
itself is v1's and runs before, unchanged.

Limits of this increment. Only binary `+ - * **` nodes are respelled:
compound updates (`x += e`, `x++`, `v = x++`, push arithmetic) keep v1's
checked form (`updateStmt` is not wired in yet). A prepared input can be
refused where v1 admitted the original (a signed loop condition). An explicit
region is v1's as written, so `checked { … }` stays checked under the flag,
unlike v1's `unchecked { checked { … } }`, which is refused. -/
def elabStmtsP (ss : List RawStmt) : ElabM (SProg C) := do
  Solidity.elabStmtsP C (prepareEntry (← read).unchecked ss)

/-- The entry at a scope is v1 on the prepared input, from the same scope and
state: reader, locals, fresh counter and memo are v1's. -/
theorem elabStmtsP_run (ss : List RawStmt) (sc : ElabScope) :
    (elabStmtsP C ss).run sc =
      (Solidity.elabStmtsP C (prepareEntry sc.unchecked ss)).run sc := rfl

/-- **Checked entry is the v1 producer**, on every input, at both state
layers, successes and errors alike. -/
theorem elabStmtsP_checked (ss : List RawStmt) (sc : ElabScope) (h : sc.unchecked = false) :
    (elabStmtsP C ss).run sc = (Solidity.elabStmtsP C ss).run sc := by
  rw [elabStmtsP_run, h]; rfl

/-- Unchecked entry is v1 on the prepass of the whole list. -/
theorem elabStmtsP_unchecked (ss : List RawStmt) (sc : ElabScope) (h : sc.unchecked = true) :
    (elabStmtsP C ss).run sc = (Solidity.elabStmtsP C (prepareList ss)).run sc := by
  rw [elabStmtsP_run, h]; rfl

/-- **Elaboration order**: the entry elaborates the head statement, then the
tail from the head's state, and concatenates, exactly as v1 sequences a list. -/
theorem elabStmtsP_cons (s : RawStmt) (ss : List RawStmt) (sc : ElabScope) :
    (elabStmtsP C (s :: ss)).run sc = (do
      let P ← (elabStmtsP C [s]).run sc
      let Q ← (elabStmtsP C ss).run sc
      pure (P ++ Q)) := by
  have one : ∀ t, Solidity.elabStmtsP C [t] = Solidity.elabStmtP C t := fun t => by
    rw [Solidity.elabStmtsP_cons, Solidity.elabStmtsP_nil]
    simp only [pure_bind, List.append_nil, bind_pure]
  simp only [elabStmtsP_run]
  cases hu : sc.unchecked
  · simp only [prepareEntry, Bool.false_eq_true, if_false, Solidity.elabStmtsP_cons, one]; rfl
  · have ht : ∃ t, prepareList [s] = [t] := by
      cases s <;> simp only [prepareList] <;> exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := ht
    simp only [prepareEntry, if_true, prepareList_cons s ss, ht, List.cons_append,
      List.nil_append, Solidity.elabStmtsP_cons, one]; rfl

/-- A single explicit region is handed to v1 as written, in either mode. -/
theorem elabStmtsP_region (o : OFMode) (b : List RawStmt) (sc : ElabScope) :
    (elabStmtsP C [.checked o b]).run sc = (Solidity.elabStmtsP C [.checked o b]).run sc := by
  rw [elabStmtsP_run]; cases sc.unchecked
  · rfl
  · simp only [prepareEntry, if_true, prepareList_checked]

theorem elabStmtsP_uncheckedRegion (b : List RawStmt) (sc : ElabScope) :
    (elabStmtsP C [.unchecked b]).run sc = (Solidity.elabStmtsP C [.unchecked b]).run sc := by
  rw [elabStmtsP_run]; cases sc.unchecked
  · rfl
  · simp only [prepareEntry, if_true, prepareList_unchecked]

end Entry

end Solidity.UncheckedEntryV2
