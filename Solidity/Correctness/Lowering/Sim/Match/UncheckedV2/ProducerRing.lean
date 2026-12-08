import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Leaves

/-! Producer boundary lemmas for the primitive local ring fragment.
The public elaborator-to-assignment bridge and simulation composition remain
separate obligations; these lemmas do not assume or assert them. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.G16.Arithmetic

/-- The already-unchecked raw operator selected by the ring fragment. -/
def rawOp : RingOp → BinOp
  | .add => .addW
  | .sub => .subW
  | .mul => .mulW

/-- Actual ring type inference reads both local operand types. The names may
alias, and no global spelling or emitted-program premise is needed. -/
theorem local_ring_type (K : Contract) (names : ECtx) (op : RingOp)
    (a b : String) (p : PrimTy) (width : Nat)
    (left : Semantics.lookupBy a names = some (.val p width))
    (right : Semantics.lookupBy b names = some (.val p width)) :
    intTyOf K names (.binop (rawOp op) (.name a) (.name b)) = some (p, width) := by
  have named (x : String) (h : Semantics.lookupBy x names = some (.val p width)) :
      intTyOf K names (.name x) = some (p, width) := by
    change (match Semantics.lookupBy x names with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match K.rootType x with
        | some (.prim p) => some (p, (Semantics.lookupBy x K.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [h]
  cases op <;>
    change joinIT (intTyOf K names (.name a)) (intTyOf K names (.name b)) = _
  all_goals rw [named a left, named b right]; simp only [joinIT, Nat.max_self]

/-- Actual signed preprocessing inserts both operand word casts and the
width-specific result cast, retaining operand order and compatible aliases. -/
theorem narrow_signed_local_ring (K : Contract) (names : ECtx) (op : RingOp)
    (a b : String) (width : Nat)
    (left : Semantics.lookupBy a names = some (.val .int width))
    (right : Semantics.lookupBy b names = some (.val .int width)) :
    narrowPure K true names (.binop (rawOp op) (.name a) (.name b)) =
      .ok (.call (tyName .int width)
        [.binop (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b])]) := by
  have typed := local_ring_type K names op a b .int width left right
  cases op <;>
    simp only [rawOp, narrowPure, bind, Except.bind, pure, Except.pure, narrowWrapNode,
      typed, BEq.rfl, Bool.and_self, ↓reduceIte, Bool.true_and, beq_iff_eq, reduceCtorEq,
      RawExpr.litVal?, Bool.and_eq_true, decide_eq_true_eq, List.forIn_cons, List.forIn_nil] at *

/-- Actual unsigned preprocessing uses the local width to select its modulus;
word-width expressions stay unchanged. All local-name aliases are allowed. -/
theorem narrow_unsigned_local_ring (K : Contract) (names : ECtx) (op : RingOp)
    (a b : String) (width : Nat)
    (left : Semantics.lookupBy a names = some (.val .uint width))
    (right : Semantics.lookupBy b names = some (.val .uint width)) :
    narrowPure K true names (.binop (rawOp op) (.name a) (.name b)) =
      .ok (if 256 ≤ width then .binop (rawOp op) (.name a) (.name b)
        else .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num (2 ^ width))) := by
  have typed := local_ring_type K names op a b .uint width left right
  cases op <;> by_cases wide : 256 ≤ width <;>
    simp only [rawOp, wide, not_false_eq_true, narrowPure, bind, Except.bind, pure,
      Except.pure, narrowWrapNode, typed, Bool.true_and, beq_iff_eq, reduceCtorEq,
      ↓reduceIte, Bool.and_eq_true, and_self, Bool.and_true, decide_eq_true_eq,
      false_and, Bool.false_eq_true, RawExpr.litVal?, List.forIn_cons, List.forIn_nil] at *

/-- One primitive local assignment, with aliases permitted among all names. -/
def rawAssignment (op : RingOp) (dest left right : String) : RawStmt :=
  .assign (.name dest) (.binop (rawOp op) (.name left) (.name right))

/-- Actual unchecked respelling selects exactly the three wrapping operators.
This includes arbitrary local names and all destination/operand aliases. -/
theorem uncheck_assignment (op : RingOp) (dest left right : String) :
    uncheckStmts [.assign (.name dest) (.binop
      (match op with | .add => .add | .sub => .sub | .mul => .mul)
      (.name left) (.name right))] = .ok [rawAssignment op dest left right] := by
  have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel =
      (4294967294 + e.fuel) + 2 := by
    simp only [RawExpr.mapMSlack]
    omega
  cases op <;> simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck,
    RawExpr.mapM, fuel] <;> rfl

/-- Actual standalone lowering leaves this loop-free assignment and both
producer state layers unchanged. No desired lowering result is assumed. -/
theorem lower_assignment [FreshNames] (op : RingOp) (dest left right : String)
    (scope : ElabScope) (before : Checker.Snapshot) :
    (((lowerAt none [rawAssignment op dest left right]).run scope).run
      before.locals).run before.memo =
      .ok (([rawAssignment op dest left right], before.locals), before.memo) := by
  apply Coverage.lowerAt_of_lowersTo
  exact ⟨3, rfl⟩

/-- Placement of a same-context assignment is derived from the actual chain
operation, including the resulting context; it is not a program certificate. -/
theorem chain_assignment [FreshNames] {C : Contract} (names : NCtx) {p : PrimTy}
    (dest : Idx names.ctx (.val p)) (value : Val C names.ctx p) :
    SProg.chain names.names names.ctx [SStmt.of names (.assignLocal dest value)] =
      .ok ⟨names.ctx, .cons (.assignLocal dest value) .nil⟩ := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl

open Solidity.Lowering.V07

/-- Intrinsic arithmetic written by `signedAt`, before the separate elaborator
receipt bridge. This definition makes no producer-selection assertion. -/
def signedAtValue {C : Contract} {Γ : Ctx} (bits : Nat)
    (word : Val C Γ .uint) : Val C Γ .int :=
  if h : bits < 256 then
    let half : Val C Γ .uint := .simple (.lit ((2^(bits-1) : Nat) : Int)
      (UnsignedNarrowing.modulus_range (bits-1) (by omega)))
    .unop .toInt rfl rfl (.binop .subW rfl rfl
      (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)) half)
  else .unop .toInt rfl rfl word

/-- Actual synthesis of a wrapping ring expression over named word locals.
Both lookups are explicit and the operand names may coincide. -/
theorem word_ring_synth (K : Contract) (Γ : NCtx) (op : RingOp) (a b : String)
    (ia ib : Idx Γ.ctx (.val .uint))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    synth K Γ (.binop (rawOp op) (.name a) (.name b)) =
      .ok (.val .uint (wrappingValue .u256 op (.simple (.local ia))
        (.simple (.local ib)))) := by
  have sa : synth K Γ (.name a) = .ok (.val .uint (.simple (.local ia))) := by
    rw [synth, hta]
    simp only [hia, bind, Except.bind, pure, Except.pure]
  have sb : synth K Γ (.name b) = .ok (.val .uint (.simple (.local ib))) := by
    rw [synth, htb]
    simp only [hib, bind, Except.bind, pure, Except.pure]
  have ca : check K Γ .uint (.name a) = .ok (.simple (.local ia)) := by
    rw [check, checkVia, sa]; rfl
    all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]
  have cb : check K Γ .uint (.name b) = .ok (.simple (.local ib)) := by
    rw [check, checkVia, sb]; rfl
    all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]
  cases op <;> rw [synth] <;>
    simp only [RawExpr.constRat?, bind, Option.bind, rawOp, Except.bind, pure, Except.pure,
      RawExpr.isLit, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, sa,
      TExpr.toVal?, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_self, ca, cb, imp_self]
  all_goals rfl

private theorem check_binary_synth (K : Contract) (Γ : NCtx) (op : BinOp)
    (a b : RawExpr) (v : Val K Γ.ctx .uint)
    (nonlit : a.isLit = false) (nonconst : a.constRat? = none)
    (hs : synth K Γ (.binop op a b) = .ok (.val .uint v)) :
    check K Γ .uint (.binop op a b) = .ok v := by
  rw [check]
  simp only [RawExpr.constRat?, nonconst, bind, Option.bind, nonlit, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Except.bind, pure, Except.pure]
  rw [checkVia, hs]
  rfl

private theorem word_literal_check (K : Contract) (Γ : NCtx) (p : PrimTy) (k : Nat)
    (range : p.inRange (k : Int) = true) :
    check K Γ p (.num k) = .ok (.simple (.lit (k : Int) range)) := by
  have hl : litAt K Γ p (k : Int) = .ok (.lit (k : Int) range) := by
    unfold litAt
    split
    · rfl
    · rename_i h
      rw [range] at h
      contradiction
  rw [check, hl]
  rfl

private theorem word_literal_synth (K : Contract) (Γ : NCtx) (op : BinOp)
    (e : RawExpr) (v : Val K Γ.ctx .uint) (k : Nat)
    (range : PrimTy.uint.inRange (k : Int) = true) (accepts : op.accepts .uint = true)
    (plain : op = .addW ∨ op = .mod ∨ op = .subW)
    (nonlit : e.isLit = false) (nonconst : e.constRat? = none)
    (hs : synth K Γ e = .ok (.val .uint v)) (hc : check K Γ .uint e = .ok v) :
    synth K Γ (.binop op e (.num k)) =
      .ok (.val (op.ret .uint) (.binop op accepts rfl v (.simple (.lit (k : Int) range)))) := by
  have lit := word_literal_check K Γ .uint k range
  rcases plain with rfl | rfl | rfl <;> rw [synth] <;>
    simp_all only [RawExpr.constRat?, bind, Option.bind, Except.bind, pure, Except.pure,
      Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, TExpr.toVal?,
      Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_self, implies_true]
  all_goals rfl

private theorem check_word_literal (K : Contract) (Γ : NCtx) (op : BinOp)
    (e : RawExpr) (v : Val K Γ.ctx .uint) (k : Nat)
    (range : PrimTy.uint.inRange (k : Int) = true)
    (accepts : op.accepts .uint = true) (ret : op.ret .uint = .uint)
    (plain : op = .addW ∨ op = .mod ∨ op = .subW)
    (nonlit : e.isLit = false) (nonconst : e.constRat? = none)
    (hs : synth K Γ e = .ok (.val .uint v)) (hc : check K Γ .uint e = .ok v) :
    let out := Val.binop op accepts ret v (.simple (.lit (k : Int) range))
    synth K Γ (.binop op e (.num k)) = .ok (.val .uint out) ∧
      check K Γ .uint (.binop op e (.num k)) = .ok out := by
  have result : synth K Γ (.binop op e (.num k)) =
      .ok (.val .uint (.binop op accepts ret v (.simple (.lit (k : Int) range)))) := by
    have result := word_literal_synth K Γ op e v k range accepts plain nonlit nonconst hs hc
    rcases plain with rfl | rfl | rfl <;> exact result
  exact ⟨result, check_binary_synth K Γ op e (.num k) _ nonlit nonconst result⟩

private theorem check_word_toInt (K : Contract) (Γ : NCtx) (e : RawExpr)
    (v : Val K Γ.ctx .uint) (hs : synth K Γ e = .ok (.val .uint v)) :
    check K Γ .int (.unop .toInt e) = .ok (.unop .toInt rfl rfl v) := by
  have result : synth K Γ (.unop .toInt e) =
      .ok (.val .int (.unop .toInt rfl rfl v)) := by
    rw [synth, hs]
    rfl
    all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]
  rw [check, checkVia, result]
  rfl
  all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]

/-- Actual checking selects the retained signed readback value. The input
word's synthesis and checking are explicit premises of this compositional lemma. -/
private theorem signedAt_check (K : Contract) (Γ : NCtx) (bits : Nat) (e : RawExpr)
    (word : Val K Γ.ctx .uint) (nonlit : e.isLit = false)
    (nonconst : e.constRat? = none)
    (hs : synth K Γ e = .ok (.val .uint word))
    (hc : check K Γ .uint e = .ok word) :
    check K Γ .int (signedAt bits e) = .ok (signedAtValue bits word) := by
  by_cases narrow : bits < 256
  · have half := UnsignedNarrowing.modulus_range (bits-1) (by omega : bits-1 < 256)
    have modulus := UnsignedNarrowing.modulus_range bits narrow
    have plus := check_word_literal K Γ .addW e word (2^(bits-1)) half rfl rfl
      (Or.inl rfl) nonlit nonconst hs hc
    have plusConst : (RawExpr.binop .addW e (.num (2^(bits-1)))).constRat? = none := by
      simp only [RawExpr.constRat?, bind, Option.bind, nonconst, Int.natCast_pow,
        Int.cast_ofNat_Int]
    have plusLit : (RawExpr.binop .addW e (.num (2^(bits-1)))).isLit = false := by
      simp only [RawExpr.isLit]
    have cut := check_word_literal K Γ .mod _ _ (2^bits) modulus rfl rfl
      (Or.inr (Or.inl rfl)) plusLit plusConst plus.1 plus.2
    have cutConst : (RawExpr.binop .mod (.binop .addW e (.num (2^(bits-1))))
        (.num (2^bits))).constRat? = none := by
      simp only [RawExpr.constRat?, bind, Option.bind, nonconst, Int.natCast_pow,
        Int.cast_ofNat_Int]
    have cutLit : (RawExpr.binop .mod (.binop .addW e (.num (2^(bits-1))))
        (.num (2^bits))).isLit = false := by
      simp only [RawExpr.isLit]
    have moved := check_word_literal K Γ .subW _ _ (2^(bits-1)) half rfl rfl
      (Or.inr (Or.inr rfl)) cutLit cutConst cut.1 cut.2
    have final := check_word_toInt K Γ _ _ moved.1
    simpa only [signedAt, show ¬256 ≤ bits by omega, ↓reduceIte, signedAtValue,
      narrow, ↓reduceDIte, UnsignedCasts.castValue] using final
  · simpa only [signedAt, show 256 ≤ bits by omega, ↓reduceIte, signedAtValue,
      narrow, ↓reduceDIte] using check_word_toInt K Γ e word hs

/-- The signed capture readback is selected by actual checking of named ring
operands, without assuming any synthesis result or emitted program equality. -/
theorem signedAt_ring_check (K : Contract) (Γ : NCtx) (bits : Nat) (op : RingOp)
    (a b : String) (ia ib : Idx Γ.ctx (.val .uint))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    check K Γ .int (signedAt bits (.binop (rawOp op) (.name a) (.name b))) =
      .ok (signedAtValue bits (wrappingValue .u256 op (.simple (.local ia))
        (.simple (.local ib)))) := by
  have hs := word_ring_synth K Γ op a b ia ib hta hia htb hib
  have hc := check_binary_synth K Γ (rawOp op) (.name a) (.name b) _ rfl rfl hs
  exact signedAt_check K Γ bits _ _ rfl rfl hs hc

/-- Actual checking of the unsigned preprocessing result selects the existing
width-specific simulation value. Named operand lookup premises permit aliases. -/
theorem unsigned_ring_check (K : Contract) (Γ : NCtx) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (a b : String) (ia ib : Idx Γ.ctx (.val .uint))
    (hta : Γ.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.idx (Var.ofName b) (.val .uint) = .ok ib) :
    check K Γ .uint (if 256 ≤ bits then .binop (rawOp op) (.name a) (.name b)
      else .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num (2^bits))) =
      .ok (wrappingValue (UnsignedNarrowing.ty bits valid) op
        (.simple (.local ia)) (.simple (.local ib))) := by
  have hs := word_ring_synth K Γ op a b ia ib hta hia htb hib
  have hc := check_binary_synth K Γ (rawOp op) (.name a) (.name b) _ rfl rfl hs
  by_cases narrow : bits < 256
  · have cut := check_word_literal K Γ .mod _ _ (2^bits)
      (UnsignedNarrowing.modulus_range bits narrow) rfl rfl
      (Or.inr (Or.inl rfl)) rfl rfl hs hc
    cases op <;> simpa only [show ¬256 ≤ bits by omega, ↓reduceIte, wrappingValue,
      UnsignedNarrowing.ty, UnsignedAddition.addValue, UnsignedNarrowing.subValue,
      UnsignedMultiplication.mulValue, narrow, ↓reduceDIte, Source.IntTy.u256,
      show ¬(256 < 256) by decide] using cut.2
  · have wide : bits = 256 := by omega
    subst bits
    cases op <;> simpa only [show 256 ≤ 256 by decide, ↓reduceIte, wrappingValue,
      UnsignedNarrowing.ty, Source.IntTy.u256] using hc

/-- The actual unsigned preprocessing and checker compose on their shared
local-context representation; neither stage's output is assumed. -/
theorem unsigned_ring_preprocess_check (K : Contract) (Γ : ECtx) (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (a b : String)
    (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
    (ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib) :
    (narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>=
      check K Γ.toNCtx .uint) =
      .ok (wrappingValue (UnsignedNarrowing.ty bits valid) op
        (.simple (.local ia)) (.simple (.local ib))) := by
  rw [narrow_unsigned_local_ring K Γ op a b bits ha hb]
  exact unsigned_ring_check K Γ.toNCtx bits valid op a b ia ib hta hia htb hib

/-- Every supported signed width's generated name is recognized by the actual parser. -/
theorem signed_ring_cast_type (bits : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) :
    castTy? (tyName .int bits) = some (.int, bits) := by
  have widths : bits = 8 ∨ bits = 16 ∨ bits = 24 ∨ bits = 32 ∨ bits = 40 ∨ bits = 48 ∨ bits = 56 ∨ bits = 64 ∨
      bits = 72 ∨ bits = 80 ∨ bits = 88 ∨ bits = 96 ∨ bits = 104 ∨ bits = 112 ∨ bits = 120 ∨ bits = 128 ∨
      bits = 136 ∨ bits = 144 ∨ bits = 152 ∨ bits = 160 ∨ bits = 168 ∨ bits = 176 ∨ bits = 184 ∨ bits = 192 ∨
      bits = 200 ∨ bits = 208 ∨ bits = 216 ∨ bits = 224 ∨ bits = 232 ∨ bits = 240 ∨ bits = 248 ∨ bits = 256 := by
    by_cases h : bits ≤ 128
    · by_cases h' : bits ≤ 64 <;> omega
    · by_cases h' : bits ≤ 192 <;> omega
  rcases widths with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold tyName
    try simp only [↓reduceIte]
    unfold castTy?
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
    decide +kernel

section
local instance : FreshNames := productionNames

/-- Actual outer signed capture, including exact freshness refusal, returned
name, context/counter transition and unchanged memo. `parsed` is the explicit
cast-name representation; operand words are the already captured uint locals.
The name spelling is the actual fixed production spelling. -/
theorem castCapture_signed_ring (K : Contract) (Γ : ECtx)
    (f a b : String) (bits k : Nat) (op : RingOp)
    (parsed : castTy? f = some (.int, bits))
    (ha : Semantics.lookupBy a Γ = some (.val .uint 256))
    (hb : Semantics.lookupBy b Γ = some (.val .uint 256))
    (ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture K f (.binop (rawOp op) (.name a) (.name b)) sc (Γ, k) memo =
      (do let x := Var.fresh "se" k
          checkFresh K Γ (toString x)
          pure ((([SStmt.of Γ.toNCtx (.declLocal .int x (some
            (signedAtValue bits (wrappingValue .u256 op (.simple (.local ia))
              (.simple (.local ib))))))], .name (toString x)),
            ((toString x, .val .int bits) :: Γ, k + 1)), memo)) := by
  have typed := local_ring_type K Γ op a b .uint 256 ha hb
  have checked := signedAt_ring_check K Γ.toNCtx bits op a b ia ib hta hia htb hib
  have lift_bind {α β : Type} (x : Except String α) (g : α → ElabM β) :
      (ElabM.lift x >>= g) sc (Γ, k) memo =
        (x >>= fun v => g v sc (Γ, k) memo) := by cases x <;> rfl
  have get_bind {α : Type} (g : (ECtx × Nat) → ElabM α) :
      (get >>= g) sc (Γ, k) memo = g (Γ, k) sc (Γ, k) memo := rfl
  have capture_bind {α : Type} (p : PrimTy) (n : Nat) (g : Var → ElabM α) :
      (captureAs K "se" (.val p n) >>= g) sc (Γ, k) memo =
        (checkFresh K Γ (toString (Var.fresh "se" k)) >>= fun _ =>
          g (.fresh "se" k) sc ((toString (Var.fresh "se" k), .val p n) :: Γ, k + 1)
            memo) := by
    cases hf : checkFresh K Γ (toString (Var.fresh "se" k)) <;>
      simp only [captureAs, freshCapture, declare, bind, pure, get, set, liftM,
        ReaderT.bind, StateT.bind, StateT.get, StateT.set, ReaderT.pure, StateT.pure,
        StateT.lift, Except.bind, Except.pure, getThe, MonadStateOf.get, monadLift,
        MonadLift.monadLift, hf]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType) (· == ``Solidity.castCapture)
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [parsed, ctx, nctx, checkIn, bind_assoc, pure_bind, get_bind, lift_bind,
    capture_bind, typed, RawExpr.litVal?, checked]
  simp only [bind_assoc, pure_bind, get_bind, lift_bind, capture_bind, checked,
    BEq.rfl, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte]
  rfl

/-- Actual operand conversion inserted by signed preprocessing. The signed
local width is retained in the input representation; the emitted word capture
has width 256. Freshness failures and both state layers are preserved exactly. -/
theorem castCapture_signed_operand (K : Contract) (Γ : ECtx)
    (a : String) (bits k : Nat)
    (ha : Semantics.lookupBy a Γ = some (.val .int bits))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    castCapture K "uint" (.name a) sc (Γ, k) memo =
      (do let x := Var.fresh "se" k
          checkFresh K Γ (toString x)
          pure ((([SStmt.of Γ.toNCtx (.declLocal .uint x (some
            (.unop .toUint rfl rfl (.simple (.local ia)))))], .name (toString x)),
            ((toString x, .val .uint 256) :: Γ, k + 1)), memo)) := by
  have typed : intTyOf K Γ (.name a) = some (.int, bits) := by
    change (match Semantics.lookupBy a Γ with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match K.rootType a with
        | some (.prim p) => some (p, (Semantics.lookupBy a K.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [ha]
  have hs : synth K Γ.toNCtx (.name a) = .ok (.val .int (.simple (.local ia))) := by
    rw [synth, hta]
    simp only [hia, bind, Except.bind, pure, Except.pure]
  have word : synth K Γ.toNCtx (.unop .toUint (.name a)) =
      .ok (.val .uint (.unop .toUint rfl rfl (.simple (.local ia)))) := by
    rw [synth, hs]
    rfl
    all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]
  have checked : check K Γ.toNCtx .uint (.unop .toUint (.name a)) =
      .ok (.unop .toUint rfl rfl (.simple (.local ia))) := by
    rw [check, checkVia, word]
    rfl
    all_goals simp only [RawExpr.unop.injEq, reduceCtorEq, false_and, imp_self,
      imp_false, false_implies, implies_true]
  have lift_bind {α β : Type} (x : Except String α) (g : α → ElabM β) :
      (ElabM.lift x >>= g) sc (Γ, k) memo =
        (x >>= fun v => g v sc (Γ, k) memo) := by cases x <;> rfl
  have get_bind {α : Type} (g : (ECtx × Nat) → ElabM α) :
      (get >>= g) sc (Γ, k) memo = g (Γ, k) sc (Γ, k) memo := rfl
  have capture_bind {α : Type} (p : PrimTy) (n : Nat) (g : Var → ElabM α) :
      (captureAs K "se" (.val p n) >>= g) sc (Γ, k) memo =
        (checkFresh K Γ (toString (Var.fresh "se" k)) >>= fun _ =>
          g (.fresh "se" k) sc ((toString (Var.fresh "se" k), .val p n) :: Γ, k + 1)
            memo) := by
    cases hf : checkFresh K Γ (toString (Var.fresh "se" k)) <;>
      simp only [captureAs, freshCapture, declare, bind, pure, get, set, liftM,
        ReaderT.bind, StateT.bind, StateT.get, StateT.set, ReaderT.pure, StateT.pure,
        StateT.lift, Except.bind, Except.pure, getThe, MonadStateOf.get, monadLift,
        MonadLift.monadLift, hf]
  have parsed : castTy? "uint" = some (.uint, 256) := by
    unfold castTy?
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
    decide +kernel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType) (· == ``Solidity.castCapture)
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [parsed, ctx, nctx, checkIn,
    bind_assoc, pure_bind, get_bind, lift_bind, capture_bind, typed, RawExpr.litVal?,
    BEq.rfl, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, Bool.false_and,
    Bool.false_eq_true, false_and, ↓reduceIte, lowBits, Nat.le_refl, checked]
  rfl


/-- The second signed operand retains its original slot after a word capture.
Parsed-name noncollision is explicit: raw-name freshness alone does not state
this representation property. The next freshness error and full states remain exact. -/
theorem castCapture_signed_operand_after_word (K : Contract) (Γ : ECtx)
    (capture a : String) (bits k : Nat)
    (separate : Var.ofName capture ≠ Var.ofName a)
    (ha : Semantics.lookupBy a Γ = some (.val .int bits))
    (ia : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (sc : ElabScope) (memo : CallMemo) :
    let after : ECtx := (capture, .val .uint 256) :: Γ
    castCapture K "uint" (.name a) sc (after, k) memo =
      (do let x := Var.fresh "se" k
          checkFresh K after (toString x)
          pure ((([SStmt.of after.toNCtx (.declLocal .uint x (some
            (.unop .toUint rfl rfl (.simple (.local (.there ia))))))],
            .name (toString x)),
            ((toString x, .val .uint 256) :: after, k + 1)), memo)) := by
  have different : a ≠ capture := fun h => separate (congrArg Var.ofName h.symm)
  have raw : Semantics.lookupBy a ((capture, .val .uint 256) :: Γ) =
      some (.val .int bits) := by simp [Semantics.lookupBy, different, ha]
  have typed : (ECtx.toNCtx ((capture, .val .uint 256) :: Γ)).lookupTy
      (Var.ofName a) = some (.val .int) := by
    change (if Var.ofName capture = Var.ofName a then _ else _) = _
    simp only [separate, ↓reduceIte]
    exact hta
  have indexed : (ECtx.toNCtx ((capture, .val .uint 256) :: Γ)).idx
      (Var.ofName a) (.val .int) = .ok (.there ia) := by
    change NCtx.idx ((Var.ofName capture, .val .uint) :: Γ.toNCtx)
      (Var.ofName a) (.val .int) = _
    simp only [NCtx.idx, NCtx.find, separate, ↓reduceDIte, ↓reduceIte] at hia ⊢
    cases h : Γ.toNCtx.find (Var.ofName a) (.val .int) <;> simp_all [Except.map]
  exact castCapture_signed_operand K ((capture, .val .uint 256) :: Γ)
    a bits k raw (.there ia) typed indexed sc memo

/-- Actual operand scheduling inserts no extra capture between the two uint
conversions generated for signed ring arithmetic. This is an equation of the
existing helper for any callback, including the public hoister; it does not
identify the opaque public call callback with a replacement. -/
theorem hoistPair_uint_names (K : Contract)
    (h : RawExpr → ElabM (SProg K × RawExpr))
    (a b : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistPairWith K h (.call "uint" [.name a]) (.call "uint" [.name b]) sc st memo =
      (do let (P, a') ← h (.call "uint" [.name a])
          let (Q, b') ← h (.call "uint" [.name b])
          pure (P ++ Q, a', b')) sc st memo := by
  have hc : castTy? "uint" = some (.uint, 256) := by
    unfold castTy?
    rw [Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk]
    decide +kernel
  have power (sc' : ElabScope) (Γ : ECtx) :
      powerDataNeeded K sc' Γ (.call "uint" [.name b]) = false := by
    simp [powerDataNeeded, RawExpr.any]
  have narrow (Γ : ECtx) : hasNarrow K Γ (.call "uint" [.name b]) = false := by
    simp [hasNarrow, RawExpr.any, checkedNarrow?]
  have inc : (RawExpr.call "uint" [.name b]).hasIncDec = false := by
    simp [RawExpr.hasIncDec, RawExpr.any, hc]
  have cast : (RawExpr.call "uint" [.name b]).hasCast = true := by
    simp [RawExpr.hasCast, RawExpr.any, hc]
  simp only [hoistPairWith, power, captureBefore, narrow, inc, cast,
    List.any_cons, List.any_nil, List.append_nil, Bool.or_false, Bool.false_or,
    Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or,
    Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    bind, pure, read, readThe, MonadReaderOf.read, ReaderT.read,
    ctx, get, getThe, MonadStateOf.get, ReaderT.bind, StateT.bind,
    ReaderT.pure, StateT.pure, StateT.get, StateT.lift, liftM,
    monadLift, MonadLift.monadLift, Except.bind, Except.pure]

/-- The actual binary helper follows the contract's evaluation order while
retaining subtraction's left/right positions. All callback errors and states
are preserved by the equation; no callback success premise is imposed. -/
theorem hoistBinop_uint_names (K : Contract)
    (h : RawExpr → ElabM (SProg K × RawExpr)) (op : RingOp) (a b : String) :
    hoistBinopWith K h (rawOp op) (.call "uint" [.name a]) (.call "uint" [.name b]) =
      (if K.evalOrder.binaryLeftToRight then
        do let (P, a') ← h (.call "uint" [.name a])
           let (Q, b') ← h (.call "uint" [.name b])
           pure (P ++ Q, .binop (rawOp op) a' b')
      else
        do let (P, b') ← h (.call "uint" [.name b])
           let (Q, a') ← h (.call "uint" [.name a])
           pure (P ++ Q, .binop (rawOp op) a' b')) := by
  have pair (a b : String) :
      hoistPairWith K h (.call "uint" [.name a]) (.call "uint" [.name b]) =
        (do let (P, a') ← h (.call "uint" [.name a])
            let (Q, b') ← h (.call "uint" [.name b])
            pure (P ++ Q, a', b')) := by
    funext sc st memo
    exact hoistPair_uint_names K h a b sc st memo
  unfold hoistBinopWith
  cases K.evalOrder.binaryLeftToRight <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pair, bind_assoc, pure_bind]

/-- The outer signed capture reads the two actual generated word slots. Their
lookup and index equations are derived from production-name round trips, for
both operand schedules and every supported signed width. Original locals may
alias; the next generated-name refusal is retained rather than assumed away. -/
theorem castCapture_signed_ring_after_words (K : Contract) (Γ : ECtx)
    (bits k : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (op : RingOp) (ltr : Bool) (sc : ElabScope) (memo : CallMemo) :
    let x := toString (Var.fresh "se" k)
    let y := toString (Var.fresh "se" (k + 1))
    let after : ECtx := (y, .val .uint 256) :: (x, .val .uint 256) :: Γ
    castCapture K (tyName .int bits)
      (.binop (rawOp op) (.name (if ltr then x else y))
        (.name (if ltr then y else x))) sc (after, k + 2) memo =
      (do let z := Var.fresh "se" (k + 2)
          checkFresh K after (toString z)
          pure ((([SStmt.of after.toNCtx (.declLocal .int z (some
            (signedAtValue bits (wrappingValue .u256 op
              (.simple (.local (if ltr then .there .here else .here)))
              (.simple (.local (if ltr then .here else .there .here)))))))],
            .name (toString z)),
            ((toString z, .val .int bits) :: after, k + 2 + 1)), memo)) := by
  have parse (j : Nat) : Var.ofName (toString (Var.fresh "se" j)) = .fresh "se" j := by
    change (match FreshNames.parse (FreshNames.name "se" j) with
      | some (b, i) => Var.fresh b i | none => Var.user _) = _
    rw [FreshNames.roundTrip "se" (by simp) j]
  have distinct : toString (Var.fresh "se" k) ≠ toString (Var.fresh "se" (k + 1)) := by
    intro eq
    have := congrArg Var.ofName eq
    rw [parse k, parse (k + 1)] at this
    cases this
  dsimp only
  cases ltr <;>
    apply castCapture_signed_ring K _ _ _ _ bits (k + 2) op
      (signed_ring_cast_type bits valid)
  all_goals
    simp [Semantics.lookupBy, distinct, Ne.symm distinct, ECtx.toNCtx,
      LocalTy.toLTy, NCtx.lookupTy, NCtx.idx, NCtx.find, parse, Except.map]

/-- Actual final writeback between same-width primitive locals. This includes
name aliasing and preserves the complete elaborator state and memo. No emitted
assignment or intermediate checking result is a premise. -/
theorem elabStmt1_named_assign (K : Contract) (Γ : ECtx)
    (destination value : String) (p : PrimTy) (bits k : Nat)
    (hd : Semantics.lookupBy destination Γ = some (.val p bits))
    (hv : Semantics.lookupBy value Γ = some (.val p bits))
    (id iv : Idx Γ.toNCtx.ctx (.val p))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val p))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val p) = .ok id)
    (htv : Γ.toNCtx.lookupTy (Var.ofName value) = some (.val p))
    (hiv : Γ.toNCtx.idx (Var.ofName value) (.val p) = .ok iv)
    (sc : ElabScope) (memo : CallMemo) :
    elabStmt1 K (.assign (.name destination) (.name value)) sc (Γ, k) memo =
      .ok (([SStmt.of Γ.toNCtx (.assignLocal id (.simple (.local iv)))], (Γ, k)), memo) := by
  have typed (a : String) (ha : Semantics.lookupBy a Γ = some (.val p bits)) :
      intTyOf K Γ (.name a) = some (p, bits) := by
    change (match Semantics.lookupBy a Γ with
      | some (.val q n _) => some (q, n)
      | some _ => some (.uint, 256)
      | none => match K.rootType a with
        | some (.prim q) => some (q, (Semantics.lookupBy a K.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [ha]
  have named (a : String) (i : Idx Γ.toNCtx.ctx (.val p))
      (ht : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val p))
      (hi : Γ.toNCtx.idx (Var.ofName a) (.val p) = .ok i) :
      synth K Γ.toNCtx (.name a) = .ok (.val p (.simple (.local i))) := by
    rw [synth, ht]
    simp only [hi, bind, Except.bind, pure, Except.pure]
  have checked : check K Γ.toNCtx p (.name value) = .ok (.simple (.local iv)) := by
    rw [check, checkVia, named value iv htv hiv]
    simp only [bind, Except.bind, TExpr.toVal?, pure, Except.pure]
    all_goals first | rfl | simp only [reduceCtorEq, imp_self, implies_true]
  have fit : fitCheck K Γ p bits (.name value) = .ok () := by
    unfold fitCheck
    simp only [typed value hv, RawExpr.litVal?, Nat.lt_irrefl, decide_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  have lift_bind {α β : Type} (x : Except String α) (g : α → ElabM β) :
      (ElabM.lift x >>= g) sc (Γ, k) memo =
        (x >>= fun v => g v sc (Γ, k) memo) := by cases x <;> rfl
  have get_bind {α : Type} (g : (ECtx × Nat) → ElabM α) :
      (get >>= g) sc (Γ, k) memo = g (Γ, k) sc (Γ, k) memo := rfl
  unfold elabStmt1 elabRecCore elabRecWithCallbacks elabStmt1ClosedWith elabStmt1With
  simp only [narrowPost, ctx, nctx, synthM, checkIn, bind_assoc, pure_bind,
    get_bind, lift_bind, typed destination hd, typed value hv, checkedNarrow?,
    RawExpr.litVal?, fit, named destination id htd hid]
  simp only [bind, Except.bind]
  simp only [lift_bind, checked, pure_bind]
  rfl

/-- Actual unsigned preprocessing and public assignment elaboration emit the
width-specific wrapping value. All destination/operand aliases are admitted;
the context, counter and memo are returned unchanged. -/
theorem preprocess_unsigned_assignment (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (hd : Semantics.lookupBy destination Γ = some (.val .uint bits))
    (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    (narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>= fun r =>
      elabStmt1 K (.assign (.name destination) r) sc (Γ, k) memo) =
      .ok (([SStmt.of Γ.toNCtx (.assignLocal id
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local ia)) (.simple (.local ib))))], (Γ, k)), memo) := by
  rw [narrow_unsigned_local_ring K Γ op a b bits ha hb]
  let r : RawExpr := if 256 ≤ bits then .binop (rawOp op) (.name a) (.name b)
    else .binop .mod (.binop (rawOp op) (.name a) (.name b)) (.num (2^bits))
  change elabStmt1 K (.assign (.name destination) r) sc (Γ, k) memo = _
  have td : intTyOf K Γ (.name destination) = some (.uint, bits) := by
    change (match Semantics.lookupBy destination Γ with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match K.rootType destination with
        | some (.prim p) => some (p, (Semantics.lookupBy destination K.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [hd]
  have tr : intTyOf K Γ r = some (.uint, bits) := by
    have ht := local_ring_type K Γ op a b .uint bits ha hb
    dsimp only [r]
    split
    · exact ht
    · change joinIT (intTyOf K Γ (.binop (rawOp op) (.name a) (.name b))) none = _
      rw [ht]; rfl
  have nonlit : r.litVal? = none := by dsimp only [r]; split <;> rfl
  have unchecked : checkedNarrow? K Γ r = none := by
    unfold checkedNarrow?
    rw [tr]
    by_cases wide : 256 ≤ bits <;> simp only [r, wide, ↓reduceIte]
    all_goals cases op <;> simp only [rawOp,
      show (PrimTy.uint == PrimTy.int) = false from rfl, Bool.and_false,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have fit : fitCheck K Γ .uint bits r = .ok () := by
    unfold fitCheck
    simp only [tr, nonlit, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  have named : synth K Γ.toNCtx (.name destination) =
      .ok (.val .uint (.simple (.local id))) := by
    rw [synth, htd]
    simp only [hid, bind, Except.bind, pure, Except.pure]
  have checked := unsigned_ring_check K Γ.toNCtx bits valid op a b ia ib hta hia htb hib
  have lift_bind {α β : Type} (x : Except String α) (g : α → ElabM β) :
      (ElabM.lift x >>= g) sc (Γ, k) memo =
        (x >>= fun v => g v sc (Γ, k) memo) := by cases x <;> rfl
  have get_bind {α : Type} (g : (ECtx × Nat) → ElabM α) :
      (get >>= g) sc (Γ, k) memo = g (Γ, k) sc (Γ, k) memo := rfl
  by_cases wide : 256 ≤ bits
  all_goals
    dsimp only [r] at *
    simp only [wide, ↓reduceIte] at *
    unfold elabStmt1 elabRecCore elabRecWithCallbacks elabStmt1ClosedWith elabStmt1With
    simp only [narrowPost, ctx, nctx, synthM, checkIn, bind_assoc, pure_bind,
      get_bind, lift_bind, td, tr, unchecked, nonlit, fit, named]
    simp only [bind, Except.bind]
    simp only [lift_bind, checked, pure_bind]
    rfl

/-- Placement is computed by actual SProg.chain after preprocessing and public
assignment elaboration, retaining the returned compiler state and memo. -/
theorem preprocess_unsigned_assignment_chain (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (hd : Semantics.lookupBy destination Γ = some (.val .uint bits))
    (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (memo : CallMemo) :
    ((narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>= fun r =>
      elabStmt1 K (.assign (.name destination) r) sc (Γ, k) memo) >>= fun out => do
        let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
        pure ((program, out.1.2), out.2)) =
      .ok ((⟨Γ.toNCtx.ctx, .cons (.assignLocal id
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local ia)) (.simple (.local ib)))) .nil⟩, (Γ, k)), memo) := by
  rw [preprocess_unsigned_assignment K Γ destination a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib sc memo]
  change (do
    let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx
      [SStmt.of Γ.toNCtx (.assignLocal id
        (wrappingValue (UnsignedNarrowing.ty bits valid) op
          (.simple (.local ia)) (.simple (.local ib))))]
    pure ((program, (Γ, k)), memo)) = _
  rw [chain_assignment]
  rfl

end

/-- The shifted-modulus formula used in production reads back the wrapped
signed value at every supported width, including 256 bits. -/
theorem signedAtValue_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (word : Val C Γ .uint) (x : Int)
    (hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi)
    (read : word.evalT target = .ok (integerValue Source.IntTy.u256 x hx)) :
    (signedAtValue bits word).evalT target =
      .ok (integerValue (SignedWidthCasts.ty bits valid)
        ((SignedWidthCasts.ty bits valid).wrap x)
        ((SignedWidthCasts.ty bits valid).wrap_mem x)) := by
  unfold signedAtValue
  split
  · rename_i narrow
    let half : Val C Γ .uint := .simple (.lit ((2^(bits-1) : Nat) : Int)
      (UnsignedNarrowing.modulus_range (bits-1) (by omega)))
    let h : Int := ((2^(bits-1) : Nat) : Int)
    let q := (UnsignedNarrowing.ty bits valid).wrap (x+h)
    have raw : (Val.binop .addW rfl rfl word half).evalT target =
        .ok (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap (x+h))
          (Source.IntTy.u256.wrap_mem (x+h))) := by
      rw [Val.evalT,read]
      change TRes.ofOpt (BinOp.evalT .addW rfl (integerValue Source.IntTy.u256 x hx)
        (⟨h,UnsignedNarrowing.modulus_range (bits-1) (by omega)⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedAddition.word_add_eval]
      rfl
    have low := UnsignedCasts.value_run target bits valid
      (.binop .addW rfl rfl word half) (Source.IntTy.u256.wrap (x+h))
      (Source.IntTy.u256.wrap_mem (x+h)) raw
    have lowrun : (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)).evalT target =
        .ok (integerValue (UnsignedNarrowing.ty bits valid) q
          ((UnsignedNarrowing.ty bits valid).wrap_mem (x+h))) := by
      have residue : Source.IntTy.u256.wrap (x+h) % ((2^bits : Nat) : Int) = q :=
        UnsignedNarrowing.word_then_narrow bits valid.2.2 (x+h)
      simpa only [UnsignedNarrowing.wrap_eq,residue] using low
    have subrun : (Val.binop .subW rfl rfl
        (UnsignedCasts.castValue bits (.binop .addW rfl rfl word half)) half).evalT target =
        .ok (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap (q-h))
          (Source.IntTy.u256.wrap_mem (q-h))) := by
      rw [Val.evalT,lowrun]
      change TRes.ofOpt (BinOp.evalT .subW rfl
        (integerValue (UnsignedNarrowing.ty bits valid) q
          ((UnsignedNarrowing.ty bits valid).wrap_mem (x+h)))
        (⟨h,UnsignedNarrowing.modulus_range (bits-1) (by omega)⟩ : PrimTy.uint.Denote)) = _
      rw [UnsignedNarrowing.word_sub_eval]
      rfl
    have centered : (SignedWidthCasts.ty bits valid).wrap x = q-h :=
      Total.Decode.Casts.signed_value (n := bits) (by omega) x
    have range := SignedWidthCasts.word_range bits valid _
      ((SignedWidthCasts.ty bits valid).wrap_mem x)
    rw [centered] at range
    have result := WordCasts.to_int_run target _ _ (Source.IntTy.u256.wrap_mem (q-h)) subrun
    simpa only [SignedWordSubtraction.wrap_word,
      SignedWordSubtraction.wrap_of_range (q-h) range,centered] using result
  · have width : bits = 256 := by omega
    subst bits
    exact WordCasts.to_int_run target word x hx read

/-- Exact evaluation equality with the existing cast model, including every
error returned by the operand. No successful-run premise is needed. -/
theorem signedAtValue_eq_cast {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (word : Val C Γ .uint) :
    (signedAtValue bits word).evalT target =
      (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word)).evalT target := by
  cases read : word.evalT target with
  | error err =>
    by_cases narrow : bits < 256 <;>
      simp only [signedAtValue,SignedWidthCasts.castValue,UnsignedCasts.castValue,
        narrow,↓reduceDIte,Val.evalT,read,Bind.bind,Except.bind]
  | ok value =>
    obtain ⟨x,range⟩ := value
    have bound : 0 ≤ x ∧ x < ((2^256 : Nat) : Int) := of_decide_eq_true range
    have hx : Source.IntTy.u256.lo ≤ x ∧ x ≤ Source.IntTy.u256.hi := by
      change 0 ≤ x ∧ x ≤ ((2^256 : Nat) : Int)-1
      omega
    have left := signedAtValue_run target bits valid word x hx read
    have converted := WordCasts.to_int_run target word x hx read
    have right := SignedWidthCasts.value_run 256 (by decide) target bits valid
      (.unop .toInt rfl rfl word) (WordCasts.signed.wrap x)
      (WordCasts.signed.wrap_mem x) converted
    rw [left]
    simpa only [SignedNarrowing.wrap_word] using right.symm

/-- Replacing the signed formula inside an assignment preserves the complete
program result at every fuel, for any continuation and all operand aliases.
This transports an intrinsic assignment, not an elaboration receipt. -/
theorem signedAt_assignment_eq {C : Contract} {Γ Δ : Ctx}
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest : Idx Γ (.val .int)) (word : Val C Γ .uint)
    (tail : Prog C Γ Δ) (fuel : Nat) :
    (Prog.cons (.assignLocal dest (signedAtValue bits word)) tail).runF fuel =
      (Prog.cons (.assignLocal dest
        (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word))) tail).runF fuel := by
  have step : TRun.assignLocal dest (signedAtValue bits word) =
      TRun.assignLocal dest (SignedWidthCasts.castValue bits (.unop .toInt rfl rfl word)) := by
    funext target
    simp only [TRun.assignLocal,signedAtValue_eq_cast target bits valid word]
  change TRun.seq (TRun.assignLocal dest (signedAtValue bits word)) (tail.runF fuel) = _
  rw [step]
  rfl

/-- The signed formula depends only on the supplied word evaluation, even
when its operands live in different complete states and local contexts. -/
theorem signedAtValue_congr {C : Contract} {Γ Δ : Ctx}
    (left : State C Γ) (right : State C Δ) (bits : Nat)
    (a : Val C Γ .uint) (b : Val C Δ .uint)
    (same : a.evalT left = b.evalT right) :
    (signedAtValue bits a).evalT left = (signedAtValue bits b).evalT right := by
  by_cases narrow : bits < 256 <;>
    simp only [signedAtValue,UnsignedCasts.castValue,narrow,↓reduceDIte,
      Val.evalT,same,Simple.evalT]

/-- The three word ring operators followed by signed readback are the
existing arithmetic model; no emitted-program equality is assumed. -/
theorem signed_ring_eval {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (op : RingOp) (a b : Val C Γ .int) :
    (signedAtValue bits (wrappingValue .u256 op
      (.unop .toUint rfl rfl a) (.unop .toUint rfl rfl b))).evalT target =
      (wrappingValue (SignedWidthCasts.ty bits valid) op a b).evalT target := by
  rw [signedAtValue_eq_cast target bits valid]
  cases op <;> rfl

/-- The right-before-left signed ring capture shape, with three retained locals.
Names are parameters; selection and freshness belong to the receipt bridge. -/
def signedCaptures {C : Contract} {Γ : Ctx} (bits : Nat) (op : RingOp)
    (first second result : Var) (dest a b : Idx Γ (.val .int)) :
    Prog C Γ (.val .int :: .val .uint :: .val .uint :: Γ) :=
  .cons (.declLocal .uint first (some (.unop .toUint rfl rfl (.simple (.local b)))))
    (.cons (.declLocal .uint second (some (.unop .toUint rfl rfl (.simple (.local (.there a))))))
      (.cons (.declLocal .int result (some (signedAtValue bits
        (wrappingValue .u256 op (.simple (.local .here)) (.simple (.local (.there .here)))))))
        (.cons (.assignLocal (.there (.there (.there dest))) (.simple (.local .here))) .nil)))

/-- Exact execution of the retained-capture shape, derived from initial local
reads and existing ring arithmetic. All old locals, heap, storage and frame
fields are retained except the designated write; aliases are unrestricted. -/
theorem signedCaptures_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (first second result : Var) (dest a b : Idx Γ (.val .int)) (fuel : Nat)
    (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : TEnv.get a target.env = integerValue (SignedWidthCasts.ty bits valid) x hx)
    (readB : TEnv.get b target.env = integerValue (SignedWidthCasts.ty bits valid) y hy) :
    let t := SignedWidthCasts.ty bits valid
    let z := integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
    let ua := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let ub := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y)
    (signedCaptures bits op first second result dest a b).runF fuel target =
      .ok ⟨(((target.setLocal dest z).push (t := .val .uint) ub).push (t := .val .uint) ua).push (t := .val .int) z, List.prefix_refl _⟩ := by
  let t := SignedWidthCasts.ty bits valid
  let z := integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
  let ua := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
  let ub := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y)
  let middle := (target.push (t := .val .uint) ub).push (t := .val .uint) ua
  have castA : (Val.unop .toUint rfl rfl (.simple (.local a))).evalT target = .ok ua :=
    WordCasts.to_uint_run target _ x (SignedWidthCasts.word_range bits valid x hx) (congrArg Except.ok readA)
  have castB : (Val.unop .toUint rfl rfl (.simple (.local b))).evalT target = .ok ub :=
    WordCasts.to_uint_run target _ y (SignedWidthCasts.word_range bits valid y hy) (congrArg Except.ok readB)
  have castA' : (Val.unop .toUint rfl rfl (.simple (.local (.there a)))).evalT
      (target.push (t := .val .uint) ub) = .ok ua :=
    WordCasts.to_uint_run (target.push (t := .val .uint) ub) _ x (SignedWidthCasts.word_range bits valid x hx) (congrArg Except.ok readA)
  have left : (Val.simple (.local .here) :
      Val C (.val .uint :: .val .uint :: Γ) .uint).evalT middle = .ok ua := rfl
  have right : (Val.simple (.local (.there .here)) :
      Val C (.val .uint :: .val .uint :: Γ) .uint).evalT middle = .ok ub := rfl
  have words : (wrappingValue .u256 op (.simple (.local .here))
      (.simple (.local (.there .here)))).evalT middle =
      (wrappingValue .u256 op (.unop .toUint rfl rfl (.simple (.local a)))
        (.unop .toUint rfl rfl (.simple (.local b)))).evalT target := by
    cases op <;> simp only [Source.IntTy.u256,wrappingValue,UnsignedAddition.addValue,UnsignedNarrowing.subValue,
      UnsignedMultiplication.mulValue,Nat.lt_irrefl,↓reduceDIte]
    all_goals
      conv => lhs; rw [Val.evalT]
      conv => rhs; rw [Val.evalT]
      rw [left,right,castA,castB]
  have arithmetic : (wrappingValue t op (.simple (.local a)) (.simple (.local b))).evalT target =
      .ok z := by
    cases op with
    | add => exact SignedNarrowAddition.add_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
    | sub => exact SignedNarrowSubtraction.sub_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
    | mul => exact SignedNarrowMultiplication.mul_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
  have captured : (signedAtValue bits (wrappingValue .u256 op
      (.simple (.local .here)) (.simple (.local (.there .here))))).evalT middle = .ok z :=
    (signedAtValue_congr middle target bits _ _ words).trans
      ((signed_ring_eval target bits valid op _ _).trans arithmetic)
  simp only [signedCaptures,Prog.runF_eq,Prog.runFC,Stmt.runFC,TRun.seq,
    TRun.declLocal,TRun.assignLocal,TRun.nil]
  rw [castB]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [castA']
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [captured]
  rfl

/-- The exact old-local write and three captures preserve every initially
mapped binding, the complete global relation, and the original frame. -/
theorem signedCaptures_matching {E : Source.Env} {srcΓ : Source.RCtx}
    {C : Contract} {Γ : Ctx} (G : Source.Glob E) (F : Source.Fr)
    (src : Source.EMState E srcΓ) (target : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 target.env)
    (glob : diagramV3.globRel src.2 target) (frame : FrameRel G F target)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (out : Idx Γ (.val .int)) (mapped : m.slot dest = ⟨.val .int,out⟩)
    (z : Int) (hz : (SignedWidthCasts.ty bits valid).lo ≤ z ∧ z ≤ (SignedWidthCasts.ty bits valid).hi)
    (ua ub : PrimTy.uint.Denote) :
    let value := integerValue (SignedWidthCasts.ty bits valid) z hz
    let post := (((target.setLocal out value).push (t := .val .uint) ua).push
      (t := .val .uint) ub).push (t := .val .int) value
    (m.wk (.drop (.drop (.drop .refl)))).Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz)) post.env ∧
      diagramV3.globRel src.2 post ∧ FrameRel G F post := by
  dsimp only
  refine ⟨?_,glob,frame⟩
  have written : m.Related (fun τ u => diagramV3.valRel τ u)
      (src.1.set dest (.int z hz))
      (TEnv.set out (integerValue (SignedWidthCasts.ty bits valid) z hz) target.env) :=
    m.related_write (fun τ u => diagramV3.valRel τ u) src.1 target.env
      related dest out mapped (.int z hz) (integerValue (SignedWidthCasts.ty bits valid) z hz)
      ⟨rfl,integer_related (SignedWidthCasts.ty bits valid) z hz⟩
  intro τ i
  exact m.related_wk (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz))
    (fun τ u => diagramV3.valRel τ u) (src.1.set dest (.int z hz)) written
    (.drop (.drop (.drop .refl)) : Thin Γ (.val .int :: .val .uint :: .val .uint :: Γ))
    (integerValue (SignedWidthCasts.ty bits valid) z hz,ub,ua,
      (target.setLocal out (integerValue (SignedWidthCasts.ty bits valid) z hz)).env) i

/-- Complete simulation clauses for the explicit retained-capture program and
conversion-bearing Source block. This composes the existing arithmetic theorem;
it does not establish that an arbitrary elaboration receipt selects either syntax. -/
theorem signedCaptures_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int,ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (out : Idx Γ (.val .int)) (destMap : m.slot dest = ⟨.val .int,out⟩)
    (a b : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (first second result : Var)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid))) :
    let t := SignedWidthCasts.ty bits valid
    let program := signedCaptures (C := C) bits op first second result out (ti a) (ti b)
    let thin : Thin Γ (.val .int :: .val .uint :: .val .uint :: Γ) := .drop (.drop (.drop .refl))
    let run := fun n => (Source.execS G F n nps ph
      (convertedArithmeticBlock (R := R) (M := M) t op dest (si a) (si b) h) src.1).run (.nil,src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m thin (run j) (program.runF n tgt)) ∧
    (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st) := by
  let t := SignedWidthCasts.ty bits valid
  let program := signedCaptures (C := C) bits op first second result out (ti a) (ti b)
  let statement := convertedArithmeticBlock (E := E) (R := R) (M := M) t op dest (si a) (si b) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil,src.2)
  let thin : Thin Γ (.val .int :: .val .uint :: .val .uint :: Γ) := .drop (.drop (.drop .refl))
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have base := converted_arithmetic_simulates (R := R) (M := M) G F nps ph src tgt m
    related glob frame t op si ti mapped dest out destMap a b x y hx hy readA readB
    (.cons (.assignLocal out (wrappingValue t op (.simple (.local (ti a)))
      (.simple (.local (ti b))))) .nil) rfl h
  have targetRun := signedCaptures_run tgt bits valid op first second result out (ti a) (ti b)
  have targetReadsA := family.read a x hx readA
  have targetReadsB := family.read b y hy readB
  have matchPost := signedCaptures_matching G F src tgt m related glob frame bits valid dest out destMap
    (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
    (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y))
    (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))
  have sourceRun : run 10 = (.ok (.normal (src.1.set dest (Source.intWrap t (op.calculate x y)))), (.nil,src.2)) := by
    change ((Source.execS G F 10 nps ph _ src.1).run (.nil,src.2)) = _
    rw [converted_block_identity G F 0 nps ph]
    exact arithmetic_source G F 0 nps ph src tgt t op si ti family dest a b x y hx hy readA readB
  have done10 : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro bad; cases bad
  have final (n : Nat) : diagramV3.Final m thin (run 10) (program.runF n tgt) := by
    rw [sourceRun, targetRun n x y hx hy targetReadsA targetReadsB]
    exact ⟨matchPost.1,matchPost.2.1⟩
  refine ⟨?_,base.2.1,?_,?_⟩
  · intro n hn
    have same : run n = run 10 := by
      rcases Nat.le_total n 10 with le | le
      · exact (base.2.1 n 10 le hn).symm
      · exact base.2.1 10 n le done10
    change diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)
    rw [same]
    exact final _
  · intro n _
    exact ⟨10,final n⟩
  · intro n
    exact ⟨_,targetRun n x y hx hy targetReadsA targetReadsB,matchPost.2.2⟩

/-- The left-before-right signed ring capture shape, with three retained locals.
Names are parameters; selection and freshness belong to the receipt bridge. -/
def signedCapturesLTR {C : Contract} {Γ : Ctx} (bits : Nat) (op : RingOp)
    (first second result : Var) (dest a b : Idx Γ (.val .int)) :
    Prog C Γ (.val .int :: .val .uint :: .val .uint :: Γ) :=
  .cons (.declLocal .uint first (some (.unop .toUint rfl rfl (.simple (.local a)))))
    (.cons (.declLocal .uint second (some (.unop .toUint rfl rfl (.simple (.local (.there b))))))
      (.cons (.declLocal .int result (some (signedAtValue bits
        (wrappingValue .u256 op (.simple (.local (.there .here))) (.simple (.local .here))))))
        (.cons (.assignLocal (.there (.there (.there dest))) (.simple (.local .here))) .nil)))

/-- Exact execution of the retained-capture shape, derived from initial local
reads and existing ring arithmetic. All old locals, heap, storage and frame
fields are retained except the designated write; aliases are unrestricted. -/
theorem signedCapturesLTR_run {C : Contract} {Γ : Ctx} (target : State C Γ)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (first second result : Var) (dest a b : Idx Γ (.val .int)) (fuel : Nat)
    (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : TEnv.get a target.env = integerValue (SignedWidthCasts.ty bits valid) x hx)
    (readB : TEnv.get b target.env = integerValue (SignedWidthCasts.ty bits valid) y hy) :
    let t := SignedWidthCasts.ty bits valid
    let z := integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
    let ua := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let ub := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y)
    (signedCapturesLTR bits op first second result dest a b).runF fuel target =
      .ok ⟨(((target.setLocal dest z).push (t := .val .uint) ua).push (t := .val .uint) ub).push (t := .val .int) z, List.prefix_refl _⟩ := by
  let t := SignedWidthCasts.ty bits valid
  let z := integerValue t (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
  let ua := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
  let ub := integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y)
  let middle := (target.push (t := .val .uint) ua).push (t := .val .uint) ub
  have castA : (Val.unop .toUint rfl rfl (.simple (.local a))).evalT target = .ok ua :=
    WordCasts.to_uint_run target _ x (SignedWidthCasts.word_range bits valid x hx) (congrArg Except.ok readA)
  have castB : (Val.unop .toUint rfl rfl (.simple (.local b))).evalT target = .ok ub :=
    WordCasts.to_uint_run target _ y (SignedWidthCasts.word_range bits valid y hy) (congrArg Except.ok readB)
  have castB' : (Val.unop .toUint rfl rfl (.simple (.local (.there b)))).evalT
      (target.push (t := .val .uint) ua) = .ok ub :=
    WordCasts.to_uint_run (target.push (t := .val .uint) ua) _ y (SignedWidthCasts.word_range bits valid y hy) (congrArg Except.ok readB)
  have left : (Val.simple (.local (.there .here)) :
      Val C (.val .uint :: .val .uint :: Γ) .uint).evalT middle = .ok ua := rfl
  have right : (Val.simple (.local .here) :
      Val C (.val .uint :: .val .uint :: Γ) .uint).evalT middle = .ok ub := rfl
  have words : (wrappingValue .u256 op (.simple (.local (.there .here)))
      (.simple (.local .here))).evalT middle =
      (wrappingValue .u256 op (.unop .toUint rfl rfl (.simple (.local a)))
        (.unop .toUint rfl rfl (.simple (.local b)))).evalT target := by
    cases op <;> simp only [Source.IntTy.u256,wrappingValue,UnsignedAddition.addValue,UnsignedNarrowing.subValue,
      UnsignedMultiplication.mulValue,Nat.lt_irrefl,↓reduceDIte]
    all_goals
      conv => lhs; rw [Val.evalT]
      conv => rhs; rw [Val.evalT]
      rw [left,right,castA,castB]
  have arithmetic : (wrappingValue t op (.simple (.local a)) (.simple (.local b))).evalT target =
      .ok z := by
    cases op with
    | add => exact SignedNarrowAddition.add_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
    | sub => exact SignedNarrowSubtraction.sub_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
    | mul => exact SignedNarrowMultiplication.mul_value_run bits valid target _ _ x y hx hy (congrArg Except.ok readA) (congrArg Except.ok readB)
  have captured : (signedAtValue bits (wrappingValue .u256 op
      (.simple (.local (.there .here))) (.simple (.local .here)))).evalT middle = .ok z :=
    (signedAtValue_congr middle target bits _ _ words).trans
      ((signed_ring_eval target bits valid op _ _).trans arithmetic)
  simp only [signedCapturesLTR,Prog.runF_eq,Prog.runFC,Stmt.runFC,TRun.seq,
    TRun.declLocal,TRun.assignLocal,TRun.nil]
  rw [castA]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [castB']
  dsimp only
  rw [captured]
  rfl

/-- Full explicit-Source simulation for left-first captures; receipt selection remains separate. -/
theorem signedCapturesLTR_simulates {E : Source.Env} {R : List Source.STy} {M : Bool}
    {srcΓ : Source.RCtx} {C : Contract} {Γ : Ctx} {ι : Type}
    (G : Source.Glob E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph E))
    (src : Source.EMState E srcΓ) (tgt : State C Γ) (m : ContextMap srcΓ Γ)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (si : ι → Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (ti : ι → Idx Γ (.val .int)) (mapped : ∀ k, m.slot (si k) = ⟨.val .int,ti k⟩)
    (dest : Source.Idx srcΓ (.int (SignedWidthCasts.ty bits valid)))
    (out : Idx Γ (.val .int)) (destMap : m.slot dest = ⟨.val .int,out⟩)
    (a b : ι) (x y : Int)
    (hx : (SignedWidthCasts.ty bits valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty bits valid).hi)
    (hy : (SignedWidthCasts.ty bits valid).lo ≤ y ∧ y ≤ (SignedWidthCasts.ty bits valid).hi)
    (readA : src.1.get (si a) = .int x hx) (readB : src.1.get (si b) = .int y hy)
    (first second result : Var)
    (h : Source.Conv E.isBase E.mapFree (.int (SignedWidthCasts.ty bits valid))
      (.int (SignedWidthCasts.ty bits valid))) :
    let t := SignedWidthCasts.ty bits valid
    let program := signedCapturesLTR (C := C) bits op first second result out (ti a) (ti b)
    let thin : Thin Γ (.val .int :: .val .uint :: .val .uint :: Γ) := .drop (.drop (.drop .refl))
    let run := fun n => (Source.execS G F n nps ph
      (convertedArithmeticBlock (R := R) (M := M) t op dest (si a) (si b) h) src.1).run (.nil,src.2)
    (∀ n, (run n).1 ≠ .error .timeout →
      diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
    (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
    (∀ n, program.runF n tgt ≠ .error .diverge →
      ∃ j, diagramV3.Final m thin (run j) (program.runF n tgt)) ∧
    (∀ n, ∃ post, program.runF n tgt = .ok post ∧ FrameRel G F post.st) := by
  let t := SignedWidthCasts.ty bits valid
  let program := signedCapturesLTR (C := C) bits op first second result out (ti a) (ti b)
  let statement := convertedArithmeticBlock (E := E) (R := R) (M := M) t op dest (si a) (si b) h
  let run := fun n => (Source.execS G F n nps ph statement src.1).run (.nil,src.2)
  let thin : Thin Γ (.val .int :: .val .uint :: .val .uint :: Γ) := .drop (.drop (.drop .refl))
  have family := integerFamily m src.1 tgt.env related t si ti mapped
  have targetRun := signedCapturesLTR_run tgt bits valid op first second result out (ti a) (ti b)
  have targetReadsA := family.read a x hx readA
  have targetReadsB := family.read b y hy readB
  have matchPost := signedCaptures_matching G F src tgt m related glob frame bits valid dest out destMap
    (t.wrap (op.calculate x y)) (t.wrap_mem (op.calculate x y))
    (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x))
    (integerValue Source.IntTy.u256 (Source.IntTy.u256.wrap y) (Source.IntTy.u256.wrap_mem y))
  have sourceRun : run 10 = (.ok (.normal (src.1.set dest (Source.intWrap t (op.calculate x y)))), (.nil,src.2)) := by
    change ((Source.execS G F 10 nps ph _ src.1).run (.nil,src.2)) = _
    rw [converted_block_identity G F 0 nps ph]
    exact arithmetic_source G F 0 nps ph src tgt t op si ti family dest a b x y hx hy readA readB
  have done10 : (run 10).1 ≠ .error .timeout := by rw [sourceRun]; intro bad; cases bad
  have final (n : Nat) : diagramV3.Final m thin (run 10) (program.runF n tgt) := by
    rw [sourceRun, targetRun n x y hx hy targetReadsA targetReadsB]
    exact ⟨matchPost.1,matchPost.2.1⟩
  have base := signedCaptures_simulates (R := R) (M := M) G F nps ph src tgt m related glob frame
    bits valid op si ti mapped dest out destMap a b x y hx hy readA readB first second result h
  refine ⟨?_,base.2.1,fun n _ => ⟨10,final n⟩,
    fun n => ⟨_,targetRun n x y hx hy targetReadsA targetReadsB,matchPost.2.2⟩⟩
  intro n hn
  have same : run n = run 10 := (Nat.le_total n 10).elim
    (fun le => (base.2.1 n 10 le hn).symm) (fun le => base.2.1 10 n le done10)
  change diagramV3.Final m thin (run n) (program.runF (diagramV3.fuel n) tgt)
  rw [same]
  exact final _

/-- The actual Source syntax for a same-type primitive ring expression. -/
def sourceExpr (op : RingOp) (left right : String) : Source.Syn .expr :=
  match op with
  | .add => .addSub .add (.ident left) (.ident right)
  | .sub => .addSub .sub (.ident left) (.ident right)
  | .mul => .mulDivMod .mul (.ident left) (.ident right)

/-- A single unchecked Source assignment; names need not be distinct. -/
def sourceItems (op : RingOp) (dest left right : String) :
    Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt (.exprStmt
    (.assign .assign (.ident dest) (sourceExpr op left right))))) .nil))) .nil

/-- The checked spelling retained before the actual unchecked rewrite. -/
def originalAssignment (op : RingOp) (dest left right : String) : RawStmt :=
  .assign (.name dest) (.binop
    (match op with | .add => .add | .sub => .sub | .mul => .mul)
    (.name left) (.name right))

/-- Actual standalone lowering preserves the request's unchecked wrapper and
ordinary operator, together with both complete producer state layers. The
unchecked operator rewrite belongs to elaboration, not this lowering pass. -/
theorem lower_unchecked_assignment [FreshNames] (op : RingOp)
    (dest left right : String) (scope : ElabScope) (before : Checker.Snapshot) :
    (((lowerAt none [.unchecked [originalAssignment op dest left right]]).run scope).run
      before.locals).run before.memo =
      .ok (([.unchecked [originalAssignment op dest left right]], before.locals),
        before.memo) := by
  apply Coverage.lowerAt_of_lowersTo
  exact ⟨5, rfl⟩

/-- A standalone production lowering receipt selects the wrapped fragment and
preserves the complete input snapshot. Only input membership and the actual
receipt are hypotheses; no desired output equality is assumed. -/
theorem lowered_unchecked_assignment [FreshNames] (b : Body) (u : Emitted)
    (op : RingOp) (dest left right : String) (site : b.site = .loop)
    (raw : b.input.raw = [.unchecked [originalAssignment op dest left right]])
    (receipt : Lowered b u) :
    u.output.raw = b.input.raw ∧ u.output.afterLower = b.input.before := by
  rw [Lowered, site] at receipt
  have run := receipt.2
  rw [raw, lower_unchecked_assignment] at run
  obtain ⟨parts, memo⟩ := Prod.mk.inj (Except.ok.inj run)
  obtain ⟨output, locals⟩ := Prod.mk.inj parts
  refine ⟨output.symm.trans raw.symm, ?_⟩
  change Checker.Snapshot.mk u.output.afterLower.locals u.output.afterLower.memo =
    Checker.Snapshot.mk b.input.before.locals b.input.before.memo
  rw [locals, memo]

/-- Source spelling works for every decoder table. Wrapping operators belong
in the rewritten program, not in the Source decoder's input. -/
theorem source_spelling (tables : Total.Decode.Tables) (op : RingOp)
    (dest left right : String) :
    Total.Spells.ItemsT tables .body [.unchecked [originalAssignment op dest left right]]
      (sourceItems op dest left right) := by
  cases op <;> exact .unchecked
    (.stmt (.simple (.assign (.name dest)
      (.binop rfl (.name left) (.name right) rfl))) .nil) .nil

/-- The Source spelling and actual unchecked rewriting share one preimage. -/
theorem source_provenance (tables : Total.Decode.Tables) (op : RingOp)
    (dest left right : String) :
    Total.Spells.ItemsT tables .body [.unchecked [originalAssignment op dest left right]]
      (sourceItems op dest left right) ∧
    uncheckStmts [originalAssignment op dest left right] =
      .ok [rawAssignment op dest left right] :=
  ⟨source_spelling tables op dest left right, uncheck_assignment op dest left right⟩

/-- Same-type integer conversion is derived for every supported width and sign. -/
theorem integer_implicit (C : Source.Ctx) (t : Source.IntTy) :
    (Source.STy.int t).implicit C.isBase C.mapFree (.int t) = true := by
  change t.implicit t = true
  simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl,
    decide_true, Bool.and_true, Bool.true_or]

/-- Membership records actual name resolution and actual typed local slots.
No separation condition is imposed on the three indices or names. -/
structure LocalRing (C : Source.Ctx) (L : List (String × Source.STy))
    (t : Source.IntTy) (dest left right : String) where
  destIndex : Nat
  leftIndex : Nat
  rightIndex : Nat
  destName : (C.at L).resolve dest = some (.loc destIndex)
  leftName : (C.at L).resolve left = some (.loc leftIndex)
  rightName : (C.at L).resolve right = some (.loc rightIndex)
  destType : (Source.tysOf L)[destIndex]? = some (.int t)
  leftType : (Source.tysOf L)[leftIndex]? = some (.int t)
  rightType : (Source.tysOf L)[rightIndex]? = some (.int t)

/-- Construct the Source derivation from fragment membership, without assuming
its resolved program or an inference/simulation conclusion. -/
def LocalRing.derivation {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp) :
    Source.ItemsD C L (sourceItems op dest left right) L := by
  have ha : Source.Typed (C.at L) (.ident left) (.int t) :=
    .loc member.leftName member.leftType
  have hb : Source.Typed (C.at L) (.ident right) (.int t) :=
    .loc member.rightName member.rightType
  have common : Source.STy.common? (C.at L).isBase (C.at L).mapFree (.int t) (.int t) = some (.int t) := by
    simp only [Source.STy.common?, Source.STy.isConstTy, Bool.false_and,
      Bool.false_eq_true, if_false, Source.STy.mobile, integer_implicit, if_true]
  cases op <;> exact .unchecked (.stmt (.expr
    (.assign (.loc member.destName member.destType)
      (.arith rfl ha hb common rfl rfl) (integer_implicit _ _) rfl) (by cases C.inModifier <;> rfl)) .nil) .nil

/-- Actual typed resolution yields the conversion-bearing block consumed by
`converted_arithmetic_simulates`, with the complete original local context. -/
theorem LocalRing.resolved {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp) :
    Source.RStmt.block (member.derivation op).toR =
      convertedArithmeticBlock (R := C.rets) (M := C.inModifier) t op
        (Source.Idx.ofGet? _ member.destIndex member.destType)
        (Source.Idx.ofGet? _ member.leftIndex member.leftType)
        (Source.Idx.ofGet? _ member.rightIndex member.rightType)
        (.inl (integer_implicit C t)) := by
  cases op <;> rfl

/-- The actual resolved Source block has the adapter's full action, retaining
all errors, locals and global state at the explicit conversion fuel offset. -/
theorem LocalRing.resolved_run {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp)
    (G : Source.Glob C.env) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph C.env)) (ls : Source.Locals C.env.layout (Source.tysOf L)) :
    Source.execS G F (n + 10) nps ph (.block (member.derivation op).toR) ls =
    Source.execS G F (n + 8) nps ph (arithmeticBlock (R := C.rets) (M := C.inModifier) t op
      (Source.Idx.ofGet? _ member.destIndex member.destType)
      (Source.Idx.ofGet? _ member.leftIndex member.leftType)
      (Source.Idx.ofGet? _ member.rightIndex member.rightType)) ls := by
  rw [member.resolved]
  exact converted_block_identity G F n nps ph ls _ _ _ _ _ _

local instance : FreshNames := productionNames

/-- Any completely decoded caller context has total initial-state/frame
matching, including supported noninteger locals surrounding the ring slots. -/
theorem width_context_matching (E : Source.Env) (C : Contract)
    (typed : StorageTyped E C) {Γ : ECtx} {L : List (String × Source.STy)}
    (decoded : Total.Decode.tablesW.locals Γ = some L) :
    ∃ m : ContextMap (Source.tysOf L) (ECtx.toNCtx Γ).ctx,
      Aligned m ∧ ∀ (G : Source.Glob E) (F : Source.Fr),
        F.static = false → F.checked = true →
        ∀ src : Source.EMState E (Source.tysOf L),
        ∃ tgt : State C (ECtx.toNCtx Γ).ctx,
          m.Related (fun τ v => diagramV3.valRel τ v) src.1 tgt.env ∧
          diagramV3.globRel src.2 tgt ∧ FrameRel G F tgt := by
  obtain ⟨m, aligned⟩ := CheckedOverflowV4.width_locals_aligned decoded
  refine ⟨m, aligned, ?_⟩
  intro G F static checked src
  obtain ⟨env, related⟩ := aligned.locals E.layout C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame typed src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

/-- Decode the complete integer caller context at its actual widths and signs,
then construct a matching target state for every Source state and transactional
frame. This is initial representation, not an elaboration receipt. -/
theorem integer_context_matching (E : Source.Env) (C : Contract)
    (typed : StorageTyped E C) (ts : List (String × Source.IntTy)) :
    ∃ m : ContextMap (Source.tysOf (ts.map (fun (x,t) => (x, Source.STy.int t))))
        (ECtx.toNCtx (ts.map (fun (x,t) => (x, .val (integerPrim t) t.bits [])))).ctx,
      Aligned m ∧ ∀ (G : Source.Glob E) (F : Source.Fr),
        F.static = false → F.checked = true →
        ∀ src : Source.EMState E (Source.tysOf (ts.map (fun (x,t) => (x, Source.STy.int t)))),
        ∃ tgt : State C (ECtx.toNCtx (ts.map (fun (x,t) => (x, .val (integerPrim t) t.bits [])))).ctx,
          m.Related (fun τ v => diagramV3.valRel τ v) src.1 tgt.env ∧
          diagramV3.globRel src.2 tgt ∧ FrameRel G F tgt := by
  exact width_context_matching E C typed
    (CheckedOverflowV4.integer_width_locals_decoded ts)

/-- Intrinsic lookup selects the first parsed name at its exact position.
Later duplicate names are unrestricted, including destination/operand aliases. -/
theorem selected_name_position (pre suffix : NCtx) (x : Var) (u : LTy)
    (miss : ∀ entry ∈ pre, entry.1 ≠ x) :
    ∃ found, (pre ++ (x,u) :: suffix).find x u = .ok found ∧
      (pre ++ (x,u) :: suffix).lookupTy x = some u ∧
      found.1.toNat = pre.length := by
  induction pre with
  | nil => exact ⟨⟨.here, rfl⟩, by simp only [List.nil_append, NCtx.find, ↓reduceDIte],
      by simp only [List.nil_append, NCtx.lookupTy, ↓reduceIte], rfl⟩
  | cons entry rest ih =>
    have head := miss entry (List.mem_cons_self)
    obtain ⟨⟨idx, named⟩, found, lookup, position⟩ :=
      ih (fun e he => miss e (List.mem_cons_of_mem _ he))
    refine ⟨⟨.there idx, named⟩, ?_, ?_, ?_⟩
    · simp only [List.cons_append, NCtx.find, dif_neg head, found]
    · simp only [List.cons_append, NCtx.lookupTy, if_neg head, lookup]
    · exact congrArg Nat.succ position

/-- The intrinsic slot selected by a name is the aligned Source slot when
both first selections have the same position; mapping is a conclusion. -/
theorem selected_name_mapped {srcΓ : Source.RCtx} (pre suffix : NCtx)
    (x : String) (p : PrimTy) (C : Contract)
    (m : ContextMap srcΓ (pre ++ (Var.ofName x, .val p) :: suffix).ctx)
    (aligned : Aligned m) {τ : Source.STy} (source : Source.Idx srcΓ τ)
    (position : source.toNat = pre.length)
    (miss : ∀ entry ∈ pre, entry.1 ≠ Var.ofName x) :
    ∃ i : Idx (pre ++ (Var.ofName x, .val p) :: suffix).ctx (.val p),
      synth C (pre ++ (Var.ofName x, .val p) :: suffix) (.name x) =
        .ok (.val p (.simple (.local i))) ∧ m.slot source = ⟨.val p, i⟩ := by
  obtain ⟨⟨idx, named⟩, found, lookup, atPosition⟩ :=
    selected_name_position pre suffix (Var.ofName x) (.val p) miss
  refine ⟨idx, ?_, ?_⟩
  · rw [synth]
    simp only [lookup, NCtx.idx, found, Except.map, bind, Except.bind]
    rfl
  · exact Total.Simulation.slot_eq_of_toNat (m.slot source).2 idx
      ((aligned.positional source).trans (position.trans atPosition.symm))

/-- Source's indexed typing witness preserves its numeric slot position. -/
theorem source_index_position (types : Source.RCtx) (n : Nat) {τ : Source.STy}
    (typed : types[n]? = some τ) : (Source.Idx.ofGet? types n typed).toNat = n := by
  induction types generalizing n with
  | nil => cases n <;> cases typed
  | cons head rest ih =>
    cases n with
    | zero => cases Option.some.inj typed; rfl
    | succ n => exact congrArg Nat.succ (ih n typed)

/-- The actual typed local lookup and intrinsic first selection determine the
same mapped slot. The prefix position and parsed-name misses are explicit
representation conditions, not a desired emitted-program equality. -/
theorem selected_local_mapped {srcΓ : Source.RCtx} (pre suffix : NCtx)
    (x : String) (p : PrimTy) (C : Contract)
    (m : ContextMap srcΓ (pre ++ (Var.ofName x, .val p) :: suffix).ctx)
    (aligned : Aligned m) (n : Nat) {τ : Source.STy}
    (typed : srcΓ[n]? = some τ) (position : n = pre.length)
    (miss : ∀ entry ∈ pre, entry.1 ≠ Var.ofName x) :
    ∃ i : Idx (pre ++ (Var.ofName x, .val p) :: suffix).ctx (.val p),
      synth C (pre ++ (Var.ofName x, .val p) :: suffix) (.name x) =
        .ok (.val p (.simple (.local i))) ∧
      m.slot (Source.Idx.ofGet? srcΓ n typed) = ⟨.val p, i⟩ :=
  selected_name_mapped pre suffix x p C m aligned _
    ((source_index_position srcΓ n typed).trans position) miss

/-- A request with the explicit ring fragment and decoded complete contexts
spells the Source program constructed here, with no inference completeness or
resolved-program premise. This applies to the wrapped pre-uncheck request. -/
theorem LocalRing.spells_request {C L t dest left right}
    (member : LocalRing C L t dest left right) (op : RingOp)
    (tables : Total.Decode.Tables) (r : Total.Request)
    (plain : Total.Decode.plain r = true)
    (context : tables.context r = some C)
    (locals : tables.locals r.input.before.locals.1 = some L)
    (raw : r.input.raw = [.unchecked [originalAssignment op dest left right]]) :
    Total.SpellsT tables r
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L,
        (member.derivation op).toR⟩ := by
  refine ⟨plain, C, L, sourceItems op dest left right, L, member.derivation op,
    context, locals, ?_, rfl⟩
  rw [raw]
  exact source_spelling tables op dest left right

/-- The four signed capture statements, each retaining the exact named context
in which it is elaborated. Selection of this list by the public producer is
still the receipt bridge's obligation. -/
def scopedCaptures {C : Contract} (names : NCtx) (ltr : Bool) (bits : Nat) (op : RingOp)
    (first second result : Var) (dest a b : Idx names.ctx (.val .int)) : SProg C :=
  [.of names (.declLocal .uint first
      (some (.unop .toUint rfl rfl (.simple (.local (if ltr then a else b)))))),
   .of ((first, .val .uint) :: names) (.declLocal .uint second
      (some (.unop .toUint rfl rfl (.simple (.local (.there (if ltr then b else a))))))),
   .of ((second, .val .uint) :: (first, .val .uint) :: names)
      (.declLocal .int result (some (signedAtValue bits (wrappingValue .u256 op
        (.simple (.local (if ltr then .there .here else .here)))
        (.simple (.local (if ltr then .here else .there .here))))))),
   .of ((result, .val .int) :: (second, .val .uint) :: (first, .val .uint) :: names)
      (.assignLocal (.there (.there (.there dest))) (.simple (.local .here)))]

/-- Actual chaining derives the complete retained-capture program and output
context for either evaluation order. No emitted-program equality is assumed. -/
theorem chain_scopedCaptures {C : Contract} (names : NCtx) (ltr : Bool)
    (bits : Nat) (op : RingOp) (first second result : Var)
    (dest a b : Idx names.ctx (.val .int)) :
    SProg.chain names.names names.ctx
      (scopedCaptures (C := C) names ltr bits op first second result dest a b) =
      .ok ⟨.val .int :: .val .uint :: .val .uint :: names.ctx,
        if ltr then signedCapturesLTR bits op first second result dest a b
        else signedCaptures bits op first second result dest a b⟩ := by
  have declNames (Γ : Ctx) (p : PrimTy) (x : Var) (v : Option (Val C Γ p)) (ns : List Var) :
      (Stmt.declLocal p x v).outNames ns = x :: ns := rfl
  cases ltr <;>
    simp only [scopedCaptures, SProg.chain, SStmt.place, SStmt.of,
      NCtx.ctx, NCtx.names, List.map_cons, declNames, Bool.false_eq_true,
      and_self, ↓reduceIte, ↓reduceDIte,
      bind, Except.bind, Pure.pure, Except.pure, signedCaptures, signedCapturesLTR] <;> rfl

/-- The actual unsigned preprocessing/assignment/placement component agrees
with the resolved Source block at complete states. Its program is derived,
not assumed. Public elabStmtP receipt selection remains a separate obligation. -/
theorem LocalRing.unsigned_component_simulates (C : Source.Ctx)
    (L : List (String × Source.STy)) (K : Contract) (Γ : ECtx)
    (destination a b : String) (bits k : Nat)
    (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) (op : RingOp)
    (member : LocalRing C L (UnsignedNarrowing.ty bits valid) destination a b)
    (hd : Semantics.lookupBy destination Γ = some (.val .uint bits))
    (ha : Semantics.lookupBy a Γ = some (.val .uint bits))
    (hb : Semantics.lookupBy b Γ = some (.val .uint bits))
    (id ia ib : Idx Γ.toNCtx.ctx (.val .uint))
    (htd : Γ.toNCtx.lookupTy (Var.ofName destination) = some (.val .uint))
    (hid : Γ.toNCtx.idx (Var.ofName destination) (.val .uint) = .ok id)
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .uint))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .uint) = .ok ia)
    (htb : Γ.toNCtx.lookupTy (Var.ofName b) = some (.val .uint))
    (hib : Γ.toNCtx.idx (Var.ofName b) (.val .uint) = .ok ib)
    (sc : ElabScope) (memo : CallMemo)
    (G : Source.Glob C.env) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph C.env))
    (src : Source.EMState C.env (Source.tysOf L)) (tgt : State K Γ.toNCtx.ctx)
    (m : ContextMap (Source.tysOf L) Γ.toNCtx.ctx)
    (related : m.Related (fun τ u => diagramV3.valRel τ u) src.1 tgt.env)
    (glob : diagramV3.globRel src.2 tgt) (frame : FrameRel G F tgt)
    (destMap : m.slot (Source.Idx.ofGet? _ member.destIndex member.destType) = ⟨.val .uint, id⟩)
    (leftMap : m.slot (Source.Idx.ofGet? _ member.leftIndex member.leftType) = ⟨.val .uint, ia⟩)
    (rightMap : m.slot (Source.Idx.ofGet? _ member.rightIndex member.rightType) = ⟨.val .uint, ib⟩)
    (x y : Int)
    (hx : (UnsignedNarrowing.ty bits valid).lo ≤ x ∧ x ≤ (UnsignedNarrowing.ty bits valid).hi)
    (hy : (UnsignedNarrowing.ty bits valid).lo ≤ y ∧ y ≤ (UnsignedNarrowing.ty bits valid).hi)
    (readA : src.1.get (Source.Idx.ofGet? _ member.leftIndex member.leftType) = .int x hx)
    (readB : src.1.get (Source.Idx.ofGet? _ member.rightIndex member.rightType) = .int y hy) :
    ∃ program : Prog K Γ.toNCtx.ctx Γ.toNCtx.ctx,
      ((narrowPure K true Γ (.binop (rawOp op) (.name a) (.name b)) >>= fun r =>
        elabStmt1 K (.assign (.name destination) r) sc (Γ, k) memo) >>= fun out => do
          let placed ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out.1.1
          pure ((placed, out.1.2), out.2)) =
        .ok ((⟨Γ.toNCtx.ctx, program⟩, (Γ, k)), memo) ∧
      (let run := fun n => (Source.execS G F n nps ph
        (.block (member.derivation op).toR) src.1).run (.nil, src.2)
       (∀ n, (run n).1 ≠ .error .timeout →
         diagramV3.Final m .refl (run n) (program.runF (diagramV3.fuel n) tgt)) ∧
       (∀ n n', n ≤ n' → (run n).1 ≠ .error .timeout → run n' = run n) ∧
       (∀ n, program.runF n tgt ≠ .error .diverge →
         ∃ j, diagramV3.Final m .refl (run j) (program.runF n tgt)) ∧
       FrameRel G F (tgt.setLocal id (integerValue (UnsignedNarrowing.ty bits valid)
         ((UnsignedNarrowing.ty bits valid).wrap (op.calculate x y))
         ((UnsignedNarrowing.ty bits valid).wrap_mem (op.calculate x y))))) := by
  let program : Prog K Γ.toNCtx.ctx Γ.toNCtx.ctx := .cons (.assignLocal id
    (wrappingValue (UnsignedNarrowing.ty bits valid) op
      (.simple (.local ia)) (.simple (.local ib)))) .nil
  refine ⟨program, preprocess_unsigned_assignment_chain K Γ destination a b bits k valid op
    hd ha hb id ia ib htd hid hta hia htb hib sc memo, ?_⟩
  rw [member.resolved]
  let si := fun choose : Bool => if choose then
    Source.Idx.ofGet? _ member.leftIndex member.leftType else
    Source.Idx.ofGet? _ member.rightIndex member.rightType
  let ti := fun choose : Bool => if choose then ia else ib
  have mapped (choose : Bool) :
      m.slot (si choose) = ⟨.val (integerPrim (UnsignedNarrowing.ty bits valid)), ti choose⟩ := by
    cases choose
    · exact rightMap
    · exact leftMap
  exact converted_arithmetic_simulates G F nps ph src tgt m related glob frame
    (UnsignedNarrowing.ty bits valid) op si ti mapped
    (Source.Idx.ofGet? _ member.destIndex member.destType) id destMap true false
    x y hx hy readA readB program rfl (.inl (integer_implicit C _))

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
