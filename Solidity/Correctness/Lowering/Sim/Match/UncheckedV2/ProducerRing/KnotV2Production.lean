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

end Signed

end KnotV2
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
