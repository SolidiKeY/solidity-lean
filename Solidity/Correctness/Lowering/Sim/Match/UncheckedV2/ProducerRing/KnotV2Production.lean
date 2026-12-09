import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing.SignedProduction
import Solidity.Correctness.Elab.KnotStable.StmtConditional
import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2

/-! The local ring fragment at the totalized producer `elabStmtPV2`, for every
measure `μ`. A successful run is traced through each measure cut to the existing
capture helpers; nothing is claimed about the public `elabStmtP`. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering Solidity.Lowering.G16.Arithmetic Solidity.Lowering.V07
open Solidity.ElabAgree
local instance : FreshNames := productionNames

namespace KnotV2
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  (μ : ElabV2.Call → ElabScope → α) (K : Contract)

/-- Success refinement: every completed result of `x` is the result of `y`. -/
def Le {β : Type} (x y : Except String β) : Prop := ∀ r, x = .ok r → y = .ok r

theorem le_bind {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
    {sc : ElabScope} {st : ECtx × Nat} {m : CallMemo} (h : Le (x sc st m) (y sc st m))
    (hf : ∀ a st' m', y sc st m = .ok ((a, st'), m') → Le (f a sc st' m') (g a sc st' m')) :
    Le ((x >>= f) sc st m) ((y >>= g) sc st m) := by
  intro r hr
  change (x sc st m >>= fun p => f p.1.1 sc p.1.2 p.2) = .ok r at hr
  change (y sc st m >>= fun p => g p.1.1 sc p.1.2 p.2) = .ok r
  cases hx : x sc st m with
  | error e => rw [hx] at hr; cases hr
  | ok p =>
    rw [hx] at hr
    rw [h p hx]
    exact hf p.1.1 p.1.2 p.2 (h p hx) r hr

/-- A measure cut only removes results. -/
theorem bind_ok {β γ : Type} {x : ElabM β} {f : β → ElabM γ} {sc : ElabScope}
    {st : ECtx × Nat} {m : CallMemo} {r} (h : (x >>= f) sc st m = .ok r) :
    ∃ a st' m', x sc st m = .ok ((a, st'), m') ∧ f a sc st' m' = .ok r := by
  change (x sc st m >>= fun p => f p.1.1 sc p.1.2 p.2) = .ok r at h
  cases hx : x sc st m with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1.1, p.1.2, p.2, rfl, h⟩

theorem cut_le (level : α) (k : DecodeKnot K) (i : ElabV2.Call) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) : Le (ElabV2.cut μ level k i sc st m) (k i sc st m) := by
  intro r hr
  unfold ElabV2.cut at hr
  split at hr
  · exact hr
  · cases hr

/-- The measured knot is the production body over its own cut. -/
theorem knot_eq (i : ElabV2.Call) (sc : ElabScope) :
    knotWith μ K i sc = knotF K (ElabV2.cut μ (μ i sc) (knotWith μ K)) i sc :=
  ElabV2.fix_eq μ (knotF K) i sc

/-- The word conversion of a local is selected by the V2 call dispatch and
reaches the production cast capture, at every measure. -/
theorem knot_uint (x : String) (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo)
    (plain : Semantics.lookupBy "uint" K.enums = none) :
    knotWith μ K (.hoist (.call "uint" [.name x])) sc st m =
      castCapture K "uint" (.name x) sc st m := by
  rw [knot_eq, Conversion.knotF_hoist_call,
    Conversion.hoistWith_conversion_single K _ sc st m "uint" (.name x) .cast
      (by rw [UncheckedQuotRemProducerV2.select_uint, plain])]
  change (castCapture K "uint" (.name x) sc st m >>= _) = _
  cases castCapture K "uint" (.name x) sc st m <;> rfl

/-- A call reaches the knot's own hoist entry. -/
theorem hoist_call (k : DecodeKnot K) (f : String) (args : List RawExpr) :
    (callBodyRec K k).hoist (.call f args) = k (.hoist (.call f args)) := by
  change hoistWithCallbacks K _ _ _ _ = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_call]

/-- The production arm of a wrapping ring operation, for every record. -/
theorem hoistWith_ring (rc : ElabRec K) (op : RingOp) (x y : RawExpr)
    (fold : (RawExpr.binop (rawOp op) x y).foldConst = .ok (.binop (rawOp op) x y)) :
    hoistWith K rc (.binop (rawOp op) x y) = (do
      let (P, e) ← rc.hoistBinop (rawOp op) x y
      let (Q, e) ← narrowCapture K e
      pure (P ++ Q, e)) := by
  have hf : (liftM (RawExpr.binop (rawOp op) x y).foldConst : ElabM RawExpr) =
      pure (.binop (rawOp op) x y) := by rw [fold]; rfl
  have short : (rawOp op).shortCircuits = false := by cases op <;> rfl
  have power : (rawOp op == .pow) = false := by cases op <;> rfl
  unfold hoistWith
  extract_lets
  rw [hf]
  simp -zeta only [pure_bind]
  simp -zeta only [power, short, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The cut record's hoister at a wrapping ring operation. -/
theorem hoist_ring (k : DecodeKnot K) (op : RingOp) (x y : RawExpr)
    (fold : (RawExpr.binop (rawOp op) x y).foldConst = .ok (.binop (rawOp op) x y)) :
    (callBodyRec K k).hoist (.binop (rawOp op) x y) = (do
      let (P, e) ← hoistBinopWith K (callBodyRec K k).hoist (rawOp op) x y
      let (Q, e) ← narrowCapture K e
      pure (P ++ Q, e)) := by
  change hoistWithCallbacks K _ _ _ _ = _
  unfold hoistWithCallbacks ElabHoist.namedStructural
  rw [ElabHoist.hoistStructural_eq,
    if_pos (show ElabHoist.structural (.binop (rawOp op) x y) = true from rfl),
    hoistWith_ring K _ op x y fold]
  rfl

/-- A wrapping ring operation on names needs no narrow capture. -/
theorem narrowCapture_ring (op : RingOp) (a b : String) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) :
    narrowCapture K (.binop (rawOp op) (.name a) (.name b)) sc st m =
      .ok ((([], .binop (rawOp op) (.name a) (.name b)), st), m) := by
  have hn : checkedNarrow? K st.1 (.binop (rawOp op) (.name a) (.name b)) = none := by
    cases typed : intTyOf K st.1 (.binop (rawOp op) (.name a) (.name b)) with
    | none => cases op <;> simp only [rawOp] at typed ⊢ <;> simp [checkedNarrow?, typed]
    | some ty =>
      rcases ty with ⟨p, n⟩
      cases op <;> simp only [rawOp] at typed ⊢ <;> simp [checkedNarrow?, typed]
  have ctx_run {β : Type} (f : ECtx → ElabM β) : (ctx >>= f) sc st m = f st.1 sc st m := rfl
  rw [narrowCapture, ctx_run, hn]
  rfl

theorem of_check {β : Type} {c : Except String Unit} {z : Except String β} {r : β}
    (h : (c >>= fun _ => z) = .ok r) : z = .ok r := by
  cases c <;> first | exact h | cases h

/-- Both operand word captures, in the contract's binary schedule. -/
abbrev wordPair (a b : String) : ElabM (SProg K × RawExpr × RawExpr) := do
  let (P, u) ← castCapture K "uint" (.name (if K.evalOrder.binaryLeftToRight then a else b))
  let (Q, v) ← castCapture K "uint" (.name (if K.evalOrder.binaryLeftToRight then b else a))
  pure (P ++ Q, u, v)

/-- The three signed captures: the word pair, then the width cast. -/
def signedHoisted (bits : Nat) (op : RingOp) (a b : String) : ElabM (SProg K × RawExpr) :=
  (wordPair K a b >>= fun (P, u, v) => pure (P, RawExpr.binop (rawOp op)
    (if K.evalOrder.binaryLeftToRight then u else v)
    (if K.evalOrder.binaryLeftToRight then v else u))) >>=
  fun (P, e) => castCapture K (tyName .int bits) e >>= fun (Q, r) => pure (P ++ Q, r)

/-- Operand scheduling over a cut knot reaches the two word captures. -/
theorem binop_uint_le (level : α) (op : RingOp) (a b : String) (sc : ElabScope)
    (st : ECtx × Nat) (m : CallMemo) (plain : Semantics.lookupBy "uint" K.enums = none) :
    Le (hoistBinopWith K (callBodyRec K (ElabV2.cut μ level (knotWith μ K))).hoist (rawOp op)
        (.call "uint" [.name a]) (.call "uint" [.name b]) sc st m)
      ((wordPair K a b >>= fun (P, u, v) => pure (P, RawExpr.binop (rawOp op)
        (if K.evalOrder.binaryLeftToRight then u else v)
        (if K.evalOrder.binaryLeftToRight then v else u))) sc st m) := by
  have leaf (x : String) (st : ECtx × Nat) (m : CallMemo) :
      Le ((callBodyRec K (ElabV2.cut μ level (knotWith μ K))).hoist
        (.call "uint" [.name x]) sc st m) (castCapture K "uint" (.name x) sc st m) := by
    rw [hoist_call, ← knot_uint μ K x sc st m plain]
    exact cut_le μ K level _ _ sc st m
  rw [hoistBinop_uint_names]
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [wordPair, order, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  all_goals
    exact le_bind (leaf _ _ _) fun _ _ _ _ => le_bind (leaf _ _ _) fun _ _ _ _ _ h => h

/-- Preprocessing of the wrapping assignment for any callback record: only the
narrowed right-hand side reaches the record's hoister, and a returned scalar-name
assignment is finished by the record's final elaborator. -/
theorem stmt_factor (rc : ElabRec K) (Γ : ECtx) (op : RingOp) (d a b : String)
    (p : PrimTy) (n k : Nat) (r : RawExpr) (sc : ElabScope) (memo : CallMemo)
    (unchecked : sc.unchecked = true)
    (hd : Semantics.lookupBy d Γ = some (.val p n))
    (ha : Semantics.lookupBy a Γ = some (.val p n))
    (hb : Semantics.lookupBy b Γ = some (.val p n))
    (narrow : narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) = .ok r) :
    ∃ T : SProg K × RawStmt → ElabM (SProg K),
      elabStmtPWith K rc (rawAssignment op d a b) sc (Γ, k) memo =
        (rc.hoistStmt (.assign (.name d) r) >>= T) sc (Γ, k) memo ∧
      ∀ P e st m, widthPath? K st.1 (.name d) = none →
        T (P, .assign (.name d) e) sc st m =
          (rc.elabStmt1 (.assign (.name d) e) >>= fun Q => pure (P ++ Q)) sc st m := by
  let raw := RawStmt.assign (.name d) (.binop (rawOp op) (.name a) (.name b))
  have fuel (e : RawExpr) : ∃ q, RawExpr.mapMSlack + e.fuel = (q + 1) + 1 := by
    refine ⟨RawExpr.mapMSlack + e.fuel - 2, ?_⟩
    unfold RawExpr.mapMSlack
    omega
  have on (fs : List (Name × FunDecl)) (x : String) :
      RawExpr.orderNamed fs (.name x) = .ok (.name x) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.name x)
    rw [hq]; rfl
  have ob (fs : List (Name × FunDecl)) :
      RawExpr.orderNamed fs (.binop (rawOp op) (.name a) (.name b)) =
        .ok (.binop (rawOp op) (.name a) (.name b)) := by
    unfold RawExpr.orderNamed RawExpr.mapM
    obtain ⟨q, hq⟩ := fuel (.binop (rawOp op) (.name a) (.name b))
    rw [hq]; rfl
  have ordered (fs : List (Name × FunDecl)) : raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := by
    simp only [raw, RawStmt.mapExprsM, on, ob]
    rfl
  have functions : raw.mapExprsM (fnPure K Γ) = .ok raw := by
    simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    rfl
  have bd : bytesOf? K Γ (.name d) = none := by
    simp [bytesOf?_name, hd, localBytes?, LocalTy.shape, Semantics.lookupBy]
  have bytes : bytesStmt K Γ raw = .ok raw := by
    cases op <;> simp [bytesStmt, raw, rawOp, RawStmt.mapExprsM, bytesPure_binop,
      bytesPure_other, bd, toBytesAt?] <;> rfl
  have narrowed : raw.mapExprsM (narrowPure K true Γ) = .ok (.assign (.name d) r) := by
    simp only [raw, RawStmt.mapExprsM, narrowPure_other, narrow, pure_bind]
    rfl
  have wp (x : String) (hx : Semantics.lookupBy x Γ = some (.val p n)) :
      widthPath? K Γ (.name x) = none := by simp [widthPath?, hx]
  have wd := wp d hd
  have ua : narrowWhole K Γ (.name a) = false := by simp [narrowWhole, placeShape, wp a ha]
  have ub : narrowWhole K Γ (.name b) = false := by simp [narrowWhole, placeShape, wp b hb]
  have ud : narrowWhole K Γ (.name d) = false := by simp [narrowWhole, placeShape, wd]
  have read_run {α : Type} (f : ElabScope → ElabM α) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  have ctx_run {α : Type} (f : ECtx → ElabM α) (st) (m) :
      (ctx >>= f) sc st m = f st.1 sc st m := rfl
  have lift_ok {α : Type} (x : α) : ElabM.lift (.ok x) = (pure x : ElabM α) := rfl
  change ∃ T, elabStmtPWith K rc raw sc (Γ, k) memo = _ ∧ _
  unfold elabStmtPWith
  simp only [raw, pure_bind, Bool.false_eq_true, ↓reduceIte]
  dsimp only [raw] at ordered functions bytes narrowed
  simp only [read_run, ordered, lift_ok, pure_bind]
  simp only [read_run, ctx_run, pure_bind, functions, bytes, lift_ok, ite_self]
  simp only [Bool.false_eq_true, ↓reduceIte, ctx_run, wd, Option.any]
  simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons,
    List.forIn_nil, Bool.false_eq_true, ↓reduceIte, narrowWholeUse?_name,
    narrowWholeUse?_binop, ud, ua, ub, Option.orElse, pure_bind,
    read_run, ctx_run, unchecked, narrowed, lift_ok, bind_pure_comp]
  refine ⟨_, rfl, fun P e st m w => ?_⟩
  simp only [ctx_run, w, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Assignment hoisting at a named target leaves the hoisted right-hand side in
place whenever the target is a scalar local in the returned context. -/
theorem hoistAssign_name (H : RawExpr → ElabM (SProg K × RawExpr)) (d : String) (r : RawExpr)
    (hname : H (.name d) = pure ([], .name d)) :
    ∃ T : SProg K × RawExpr → ElabM (SProg K × RawStmt),
      hoistAssignWith K H (.name d) r = (hoistTopWith K H r >>= T) ∧
      ∀ P e sc st m p, st.1.toNCtx.lookupTy (Var.ofName d) = some (.val p) →
        T (P, e) sc st m = .ok (((P, .assign (.name d) e), st), m) := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [RawExpr.hasIncDec, RawExpr.any, ↓reduceIte, pure_bind, bind_assoc, hname]
  refine ⟨_, rfl, fun P e sc st m p ty => ?_⟩
  have hs : synth K st.1.toNCtx (.name d) = (st.1.toNCtx.idx (Var.ofName d) (.val p) >>=
      fun i => pure (.val p (.simple (.local i)))) := by rw [synth]; simp only [ty]
  have hn {β : Type} (f : NCtx → ElabM β) : (nctx >>= f) sc st m = f st.1.toNCtx sc st m := rfl
  rw [hn]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  rw [hs]
  cases st.1.toNCtx.idx (Var.ofName d) (.val p) <;>
    simp only [bind, Except.bind, pure, Except.pure, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, List.append_nil] <;> rfl

theorem hoistTop_call (H : RawExpr → ElabM (SProg K × RawExpr)) (f : String) (x : RawExpr)
    (fold : (RawExpr.call f [x]).foldConst = .ok (.call f [x])) :
    hoistTopWith K H (.call f [x]) = H (.call f [x]) := by
  have hf : (liftM (RawExpr.call f [x]).foldConst : ElabM RawExpr) = pure (.call f [x]) := by
    rw [fold]; rfl
  simp only [hoistTopWith, hf, pure_bind]

theorem stmt1_public (c : DecodeKnot K) (l r : RawExpr) (notCall : (r matches .call ..) = false) :
    (callBodyRec K c).elabStmt1 (.assign l r) = elabStmt1 K (.assign l r) := by
  obtain ⟨rc, pub⟩ : ∃ rc, (elabRecCore K ()).elabStmt1 = elabStmt1With K rc := ⟨_, by
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [StmtConditional.statementFinal_eq, elabStmt1, pub]
  exact StmtConditional.nonCall_assign_independent K _ _ l r notCall

/-- A scalar-local target sends an operation or a cast call to the record's
assignment hoister. -/
theorem hoistStmt_name (rc : ElabRec K) (Γ : ECtx) (d : String) (r : RawExpr) (p : PrimTy)
    (id : Idx Γ.toNCtx.ctx (.val p)) (sc : ElabScope) (k : Nat) (memo : CallMemo)
    (hs : synth K Γ.toNCtx (.name d) = .ok (.val p (.simple (.local id))))
    (shape : match r with
      | .binop .. => True | .call f _ => (castTy? f).isSome = true | _ => False) :
    hoistStmtWith K rc (.assign (.name d) r) sc (Γ, k) memo =
      rc.hoistAssign (.name d) r sc (Γ, k) memo := by
  have hn {β : Type} (f : NCtx → ElabM β) :
      (nctx >>= f) sc (Γ, k) memo = f Γ.toNCtx sc (Γ, k) memo := rfl
  have read_run {β : Type} (f : ElabScope → ElabM β) :
      ((read : ElabM ElabScope) >>= f) sc (Γ, k) memo = f sc sc (Γ, k) memo := rfl
  cases r <;> first | exact False.elim shape | skip
  all_goals simp only [hoistStmtWith, pure_bind, hn, hs, read_run]
  generalize List.find? _ sc.funs = q
  rcases q with _ | ⟨_, fd⟩ <;> simp only [pure_bind, hn, hs, read_run, shape, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte]

section Signed
variable (Γ : ECtx) (d a b : String) (bits k : Nat)
  (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
  (separateSecond : Var.ofName (toString (Var.fresh "se" k)) ≠
    Var.ofName (if K.evalOrder.binaryLeftToRight then b else a))
  (ha : Semantics.lookupBy a Γ = some (.val .int bits))
  (hb : Semantics.lookupBy b Γ = some (.val .int bits))
  (ia ib : Idx Γ.toNCtx.ctx (.val .int))
  (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
  (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
  (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .int))
  (hib : Γ.toNCtx.idx (Var.ofName b) (.val .int) = .ok ib)
  (sc : ElabScope) (memo : CallMemo)
include separateSecond ha hb hta hia htb hib

/-- The names and state returned by the word pair, from its success alone. -/
theorem wordPair_ok (P : SProg K) (u v : RawExpr) (st : ECtx × Nat) (m : CallMemo)
    (run : wordPair K a b sc (Γ, k) memo = .ok (((P, u, v), st), m)) :
    u = .name (toString (Var.fresh "se" k)) ∧ v = .name (toString (Var.fresh "se" (k + 1))) ∧
      st = ((toString (Var.fresh "se" (k + 1)), .val .uint 256) ::
        (toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 2) ∧ m = memo := by
  have pair := castCapture_signed_pair K Γ (if K.evalOrder.binaryLeftToRight then a else b)
    (if K.evalOrder.binaryLeftToRight then b else a) bits k separateSecond
    (by split <;> assumption) (by split <;> assumption)
    (if K.evalOrder.binaryLeftToRight then ia else ib)
    (if K.evalOrder.binaryLeftToRight then ib else ia)
    (by split <;> assumption) (by split <;> assumption)
    (by split <;> assumption) (by split <;> assumption) sc memo
  cases Except.ok.inj (of_check (of_check (pair.symm.trans run)))
  exact ⟨rfl, rfl, rfl, rfl⟩

include valid in
theorem signedHoisted_ok (P : SProg K) (e : RawExpr) (st : ECtx × Nat) (m : CallMemo)
    (run : signedHoisted K bits op a b sc (Γ, k) memo = .ok (((P, e), st), m)) :
    e = .name (toString (Var.fresh "se" (k + 2))) ∧ m = memo ∧
      st = ((toString (Var.fresh "se" (k + 2)), .val .int bits) ::
        (toString (Var.fresh "se" (k + 1)), .val .uint 256) ::
        (toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 3) := by
  obtain ⟨⟨P1, e1⟩, st1, m1, h1, h2⟩ := bind_ok run
  obtain ⟨⟨P', u, v⟩, st', m', hw, hp⟩ := bind_ok h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wordPair_ok K Γ a b bits k separateSecond ha hb ia ib
    hta hia htb hib sc memo P' u v st' m' hw
  cases hp
  obtain ⟨⟨Q, r⟩, st2, m2, hc, hq⟩ := bind_ok h2
  cases hq
  have outer := castCapture_signed_ring_after_words K Γ bits k valid op
    K.evalOrder.binaryLeftToRight sc m1
  have name_ite (x y : String) : RawExpr.name (if K.evalOrder.binaryLeftToRight then x else y) =
      if K.evalOrder.binaryLeftToRight then RawExpr.name x else RawExpr.name y := by split <;> rfl
  dsimp only at outer
  rw [name_ite, name_ite] at outer
  rw [outer] at hc
  cases Except.ok.inj (of_check hc)
  exact ⟨rfl, rfl, rfl⟩

variable (plainU : Semantics.lookupBy "uint" K.enums = none)
  (plainI : Semantics.lookupBy (tyName .int bits) K.enums = none)
include valid plainU plainI

/-- The V2 call dispatch selects the three signed conversions: each completed
hoist of the generated cast is a completed run of the capture helpers. -/
theorem signed_hoist_le :
    Le (knotWith μ K (.hoist (.call (tyName .int bits)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])])) sc (Γ, k) memo)
      (signedHoisted K bits op a b sc (Γ, k) memo) := by
  rw [knot_eq, Conversion.knotF_hoist_call,
    Conversion.hoistWith_conversion_single K _ sc _ memo _ _ .cast
      (by rw [UncheckedQuotRemProducerV2.select_signed_width K sc bits valid, plainI]),
    hoist_ring K _ op _ _ (by cases op <;> rfl)]
  simp only [bind_assoc, pure_bind]
  unfold signedHoisted
  refine le_bind (binop_uint_le μ K _ op a b sc _ memo plainU) ?_
  rintro ⟨P, e⟩ st m run
  obtain ⟨⟨P', u, v⟩, st', m', hw, hp⟩ := bind_ok run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wordPair_ok K Γ a b bits k separateSecond ha hb ia ib
    hta hia htb hib sc memo P' u v st' m' hw
  cases hp
  clear hw run
  intro r hr
  obtain ⟨x, st', m', hn, hr⟩ := bind_ok hr
  cases order : K.evalOrder.binaryLeftToRight <;>
    simp only [order, Bool.false_eq_true, ↓reduceIte] at hn hr ⊢ <;>
    (rw [narrowCapture_ring] at hn; cases hn; rw [List.append_nil] at hr; exact hr)

variable (hd : Semantics.lookupBy d Γ = some (.val .int bits)) (id : Idx Γ.toNCtx.ctx (.val .int))
  (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
  (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
  (separateDest : ∀ j ∈ [k, k + 1, k + 2],
    Var.ofName (toString (Var.fresh "se" j)) ≠ Var.ofName d)
  (unchecked : sc.unchecked = true)
include hd htd hid separateDest unchecked

/-- Every completed V2 run of the signed assignment is a completed run of the
capture helpers followed by the public final writeback. -/
theorem signed_stmt_le :
    Le (elabStmtPV2 μ K (rawAssignment op d a b) sc (Γ, k) memo)
      ((signedHoisted K bits op a b >>= fun (P, r) =>
        elabStmt1 K (.assign (.name d) r) >>= fun R => pure (P ++ R)) sc (Γ, k) memo) := by
  intro res hres
  have sep (j) (hj : j ∈ [k, k + 1, k + 2]) : d ≠ toString (Var.fresh "se" j) :=
    fun h => separateDest j hj (congrArg Var.ofName h.symm)
  rw [elabStmtPV2, knot_eq, StmtConditional.statementEntry_eq] at hres
  unfold elabStmtPClosedWith at hres
  obtain ⟨T, eq, spec⟩ := stmt_factor K _ Γ op d a b .int bits k _ sc memo unchecked hd ha hb
    (narrow_signed_local_ring K Γ op a b bits ha hb)
  rw [eq] at hres
  obtain ⟨⟨P, s⟩, st, m, hh, ht⟩ := bind_ok hres
  dsimp only at hh
  rw [StmtConditional.statementPrepare_eq, hoistStmt_name K _ Γ d _ .int id sc k memo
    (by rw [synth, htd]; simp only [hid, bind, Except.bind, pure, Except.pure])
    (by show (castTy? _).isSome = true; rw [signed_ring_cast_type bits valid]; rfl)] at hh
  change hoistAssignWith K (callBodyRec K _).hoist _ _ sc (Γ, k) memo = _ at hh
  obtain ⟨T', eq', spec'⟩ := hoistAssign_name K (callBodyRec K (ElabV2.cut μ _ (knotWith μ K))).hoist
    d _ (hoistWithCallbacks_name K _ d)
  rw [eq'] at hh
  obtain ⟨⟨P', e⟩, st', m', htop, hT⟩ := bind_ok hh
  rw [hoistTop_call K _ _ _ (by cases op <;> rfl), hoist_call] at htop
  have sh := signed_hoist_le μ K Γ a b bits k valid op separateSecond ha hb ia ib hta hia htb hib
    sc memo plainU plainI _ (cut_le μ K _ _ _ sc _ memo _ htop)
  obtain ⟨rfl, rfl, rfl⟩ := signedHoisted_ok K Γ a b bits k valid op separateSecond ha hb ia ib
    hta hia htb hib sc memo _ _ _ _ sh
  have ty3 : NCtx.lookupTy (Var.ofName d) (ECtx.toNCtx
      ((toString (Var.fresh "se" (k + 2)), .val .int bits) ::
        (toString (Var.fresh "se" (k + 1)), .val .uint 256) ::
        (toString (Var.fresh "se" k), .val .uint 256) :: Γ)) = some (.val .int) := by
    change (if Var.ofName _ = Var.ofName d then _ else if Var.ofName _ = Var.ofName d then _
      else if Var.ofName _ = Var.ofName d then _ else _) = _
    simp only [separateDest _ (List.mem_cons_self), separateDest (k + 1) (by simp),
      separateDest (k + 2) (by simp), ↓reduceIte]
    exact htd
  rw [spec' _ _ sc _ _ .int ty3] at hT
  cases hT
  rw [spec _ _ _ _ (by simp [widthPath?, Semantics.lookupBy, sep k (by simp), sep (k + 1) (by simp),
    sep (k + 2) (by simp), hd])] at ht
  dsimp only at ht
  rw [stmt1_public K _ _ _ rfl] at ht
  change (signedHoisted K bits op a b sc (Γ, k) _ >>= fun p => _) = _
  rw [sh]
  exact ht

variable (raw : List RawStmt) (after st : ECtx × Nat) (memo' m : CallMemo) (parts : SProg K)
  (placed : (Δ : Ctx) × Prog K Γ.toNCtx.ctx Δ)
  (lowered : (((lowerAt none [rawAssignment op d a b]).run sc).run (Γ, k)).run memo =
    .ok ((raw, after), memo'))
  (receipt : elabStmtsPV2 μ K raw sc after memo' = .ok ((parts, st), m))
  (chain : SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx parts = .ok placed)
include lowered receipt chain

/-- The lowering result, V2 elaboration receipt and placement select exactly the
existing signed helper composition, with its returned states. -/
theorem signed_receipt :
    signedComponentRun K Γ d a b bits k op K.evalOrder.binaryLeftToRight sc memo =
      .ok ((placed, st), m) := by
  cases Except.ok.inj ((lower_assignment op d a b sc ⟨(Γ, k), memo⟩).symm.trans lowered)
  obtain ⟨P, st1, m1, hs, rest⟩ := bind_ok (f := fun P => pure (P ++ [])) receipt
  cases rest
  have blk := signed_stmt_le μ K Γ d a b bits k valid op separateSecond ha hb ia ib hta hia htb hib
    sc memo plainU plainI hd id htd hid separateDest unchecked _ hs
  have block : signedComponentRun K Γ d a b bits k op K.evalOrder.binaryLeftToRight sc memo =
      ((signedHoisted K bits op a b >>= fun (P, r) =>
        elabStmt1 K (.assign (.name d) r) >>= fun R => pure (P ++ R)) sc (Γ, k) memo >>=
        fun out => do
          let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
          pure ((program, out.1.2), out.2)) := by
    unfold signedComponentRun
    simp only [signedHoisted, wordPair, bind_assoc, pure_bind]
  rw [block, blk]
  simp only [List.append_nil] at chain
  simp only [bind, Except.bind, chain]
  rfl

variable (C : Source.Ctx) (L : List (String × Source.STy))
  (member : LocalRing C L (SignedWidthCasts.ty bits valid) d a b)
  (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
  (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
  (cm : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
  (related : cm.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
  (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
  (destMap : cm.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .int, id⟩)
  (leftMap : cm.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .int, ia⟩)
  (rightMap : cm.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .int, ib⟩)
  (x y : Int)
  (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
  (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
  (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
  (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy)
include related glob frame destMap leftMap rightMap readA readB

/-- V2 producer output for the signed ring assignment, at every measure: emitted
program and returned states are derived, with forward completed-result agreement,
source-fuel stability, backward nondivergent agreement and frame preservation. -/
theorem signed_production :
    ∃ program : Prog K Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx),
      placed = ⟨_, program⟩ ∧ m = memo ∧
      st = ((toString (Var.fresh "se" (k + 2)), .val .int bits) ::
        (toString (Var.fresh "se" (k + 1)), .val .uint 256) ::
        (toString (Var.fresh "se" k), .val .uint 256) :: Γ, k + 3) ∧
      (let thin : Thin Γ.toNCtx.ctx (.val .int :: .val .uint :: .val .uint :: Γ.toNCtx.ctx) :=
         .drop (.drop (.drop .refl))
       let run := fun n => (Source.execS G F n nps ph
         (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final cm thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final cm thin (run j) (program.runF n tgt)) ∧
       (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st)) := by
  obtain ⟨program, produced, sim⟩ := member.signed_component_simulates C L K Γ d a b bits k valid op
    separateDest separateSecond hd ha hb id ia ib htd hid hta hia htb hib sc memo G F nps ph src tgt
    cm related glob frame destMap leftMap rightMap x y hx hy readA readB
  have run := signed_receipt μ K Γ d a b bits k valid op separateSecond ha hb ia ib hta hia htb hib
    sc memo plainU plainI hd id htd hid separateDest unchecked raw after st memo' m parts placed
    lowered receipt chain
  cases Except.ok.inj (of_check (of_check (of_check (produced.symm.trans run))))
  exact ⟨program, rfl, rfl, rfl, sim⟩

end Signed

end KnotV2
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
