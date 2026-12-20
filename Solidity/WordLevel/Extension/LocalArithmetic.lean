import Solidity.WordLevel.PassBCorrect
import Solidity.Evm.Sim
import Solidity.Semantics.RunFrame

/-!
# Local variables and arithmetic for the word-level pilot

These lemmas extend the pilot at typed contexts with the EVM frame levels. Arithmetic uses the
existing typed operator semantics and EVM guarded instruction tails. The
operator domain is the existing EVM fragment; signed wrapping operators and
short-circuit control flow are outside that domain. When composing with the
existing storage-write compiler, reserve its temporary cell `tmp = 0` by
choosing a positive local frame base.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

/-- The typed primitive locals occupy the existing EVM compiler frame levels. -/
def LocalRel {C : Contract} {H : HTy} {Γ : Ctx} (base : Nat) (env : TEnv C H Γ) (ws : WState) : Prop :=
  ∀ (p : PrimTy) (i : Idx Γ (.val p)), ws.locals (Evm.lvl base i) = PrimTy.word p (TEnv.get i env)

/-- The word-level read of a typed local. -/
theorem LocalRel.read {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
    {ws : WState} (h : LocalRel base env ws) (G : Geometry) (P : Params)
    {p : PrimTy} (i : Idx Γ (.val p)) :
    (WExpr.var (Evm.lvl base i)).eval G P ws = some (PrimTy.word p (TEnv.get i env)) := by
  exact congrArg some (h p i)

/-- Updating a word local preserves the relation to the typed environment. -/
theorem LocalRel.set {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
    {ws : WState} (h : LocalRel base env ws) {p : PrimTy} (i : Idx Γ (.val p))
    (v : p.Denote) :
    LocalRel base (TEnv.set i v env)
      { ws with locals := fun x => if x = Evm.lvl base i then PrimTy.word p v else ws.locals x } := by
  intro q j
  by_cases hlevel : Evm.lvl base j = Evm.lvl base i
  · have hj := (Evm.lvl_eq_iff base j i).mp hlevel
    have ht := j.getElem?_toNat
    rw [hj, i.getElem?_toNat] at ht
    have hp : p = q := by cases ht; rfl
    subst q
    have he := Idx.toNat_inj j i hj
    subst j
    simp only [if_true, TEnv.get_set]
  · have hj : i.toNat ≠ j.toNat := fun he => hlevel ((Evm.lvl_eq_iff base j i).mpr he.symm)
    simp only [if_neg hlevel, TEnv.get_set_ne i j v env hj]
    exact h q j

/-- Any evaluated word expression may be assigned to a typed local. The entire
physical state and all other word locals are preserved. -/
theorem local_set_run {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
    {ws : WState} (h : LocalRel base env ws) (G : Geometry) (P : Params)
    {p : PrimTy} (i : Idx Γ (.val p)) (v : p.Denote) {e : WExpr}
    (he : e.eval G P ws = some (PrimTy.word p v)) :
    ∃ ws', (WStmt.set (Evm.lvl base i) e).run G P ws = some ws' ∧
      LocalRel base (TEnv.set i v env) ws' ∧ ws'.phys = ws.phys ∧
      (∀ x, x ≠ (Evm.lvl base i) → ws'.locals x = ws.locals x) := by
  refine ⟨{ ws with locals := fun x => if x = (Evm.lvl base i) then PrimTy.word p v else ws.locals x },
    ?_, h.set i v, rfl, ?_⟩
  · simp only [WStmt.run, he, Option.map_some]
  · intro x hx
    exact if_neg hx

/-- The existing word-local load pushes the corresponding typed value on the
EVM stack, with the original machine otherwise intact. -/
theorem local_read_evm {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
    {ws : WState} {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m)
    {p : PrimTy} (i : Idx Γ (.val p)) :
    Evm.run (WExpr.var (Evm.lvl base i)).toEvm m =
      .ok (m.push (ew (PrimTy.word p (TEnv.get i env)))) 0 := by
  change Evm.Out.ok (m.push (m.mem (Evm.lvl base i))) 0 = _
  rw [hm.locals, hl p i]

/-- The local assignment composes the existing Pass B execution with the typed
local update. The word physical state and EVM storage stay intact. -/
theorem local_set_evm {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
    {ws : WState} {m : Evm.Machine} (hl : LocalRel base env ws) (hm : SimB ws m)
    {V : LayoutView} (hg : V.Geometric) (P : Params) {p : PrimTy}
    (i : Idx Γ (.val p)) (v : p.Denote) {e : WExpr} (he : e.Words)
    (hv : e.eval V.geometry P ws = some (PrimTy.word p v)) :
    ∃ ws' m', (WStmt.set (Evm.lvl base i) e).run V.geometry P ws = some ws' ∧
      Evm.run (WStmt.set (Evm.lvl base i) e).toEvm m = .ok m' 0 ∧
      LocalRel base (TEnv.set i v env) ws' ∧ SimB ws' m' ∧ ws'.phys = ws.phys ∧
      m'.store = m.store ∧ m'.stack = m.stack := by
  obtain ⟨r, hr, _, hc⟩ := WExpr.toEvm_run hg P he hm
  have h : r = PrimTy.word p v := Option.some.inj (hr.symm.trans hv)
  subst r
  refine ⟨{ws with locals := fun x => if x = (Evm.lvl base i) then PrimTy.word p v else ws.locals x},
    {m with mem := Evm.upd m.mem (Evm.lvl base i) (ew (PrimTy.word p v))},
    ?_, ?_, hl.set i v, ⟨hm.phys, ?_, ?_⟩, rfl, rfl, rfl⟩
  · simp only [WStmt.run, hv, Option.map_some]
  · simp only [WStmt.toEvm, Evm.run, hc]
    rfl
  · intro x
    by_cases hx : x = (Evm.lvl base i)
    · simp only [Evm.upd, if_pos hx]
    · simp only [Evm.upd, if_neg hx]
      exact hm.locals x
  · intro x
    by_cases hx : x = (Evm.lvl base i)
    · simp only [if_pos hx]
      exact PrimTy.word_lt p v
    · simp only [if_neg hx]
      exact hm.bound x

/-- A signed pilot word agrees with the existing EVM two's-complement encoder. -/
theorem int_word_eq (v : PrimTy.int.Denote) : PrimTy.word .int v = Evm.toWord v.val := by
  have hr := v.property
  simp only [PrimTy.inRange, decide_eq_true_eq] at hr
  change -(Evm.H : Int) ≤ v.val ∧ v.val < Evm.H at hr
  have hW := Evm.W_eq
  have hH := Evm.H_pos
  have hw : (2 ^ 256 : Int) = (Evm.W : Int) := by
    simp only [Evm.W, Int.natCast_pow, Int.cast_ofNat_Int]
  simp only [PrimTy.word, Evm.toWord, hw]
  split
  · rw [Int.emod_eq_of_lt] <;> omega
  · rw [← Int.add_emod_right v.val (Evm.W : Int), Int.emod_eq_of_lt] <;> omega

/-- The pilot's word is the canonical EVM representation, for every primitive type. -/
theorem repr_word (p : PrimTy) (v : p.Denote) : Evm.ReprV p v (ew (PrimTy.word p v)) := by
  cases p with
  | bool => cases v <;> rfl
  | uint =>
    apply Evm.ReprV.uint_of
    have hr := v.property
    simp only [PrimTy.inRange, decide_eq_true_eq] at hr
    change v.val = ((v.val.toNat % Evm.W : Nat) : Int)
    have hlt : v.val.toNat < Evm.W := PrimTy.word_lt .uint v
    rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hr.1]
  | int =>
    rw [int_word_eq]
    exact Evm.ReprV.int_word v

/-- A represented result has exactly the pilot's canonical encoded word. -/
theorem repr_word_unique {p : PrimTy} {v : p.Denote} {w : Evm.Word}
    (h : Evm.ReprV p v w) : w = ew (PrimTy.word p v) := by
  have hc := repr_word p v
  cases p with
  | bool => exact h.trans hc.symm
  | uint =>
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, hb, hv⟩ := hc
    rw [hb]
    congr 1
    apply Fin.ext
    exact Int.ofNat_inj.mp (ha.symm.trans hv)
  | int =>
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, hb, hv⟩ := hc
    rw [hb]
    congr 1
    apply Fin.ext
    exact Evm.sgn_inj a.isLt b.isLt (ha.symm.trans hv)

/-- Decode only words in range, using the existing primitive ABI decoder. -/
def decodeLocal (p : PrimTy) (n : Nat) : Option p.Denote :=
  if n < 2 ^ 256 then PrimTy.ofWord? p (uintOfNat n) else none

/-- Decoding inverts the pilot representation. -/
theorem decodeLocal_word (p : PrimTy) (v : p.Denote) :
    decodeLocal p (PrimTy.word p v) = some v := by
  have hw := PrimTy.word_lt p v
  simp only [decodeLocal, if_pos hw]
  cases p with
  | bool => cases v <;> rfl
  | uint =>
    change some (uintOfNat (PrimTy.word .uint v)) = some v
    congr 1
    apply Subtype.ext
    rw [uintOfNat_val hw]
    have hr := v.property
    simp only [PrimTy.inRange, decide_eq_true_eq] at hr
    exact Int.toNat_of_nonneg hr.1
  | int =>
    have h := repr_word .int v
    obtain ⟨a, ha, hv⟩ := h
    have hn : a.val = PrimTy.word .int v := by
      have he : a = ⟨PrimTy.word .int v % Evm.W, Nat.mod_lt _ Evm.W_pos⟩ :=
        Evm.Word.val.inj ha.symm
      rw [he]
      exact Nat.mod_eq_of_lt hw
    have hs : Evm.sgn (PrimTy.word .int v) = v.val := by rw [← hn, ← hv]
    simp only [PrimTy.ofWord?, uintOfNat_val hw]
    have hlt : ((PrimTy.word .int v : Nat) : Int) < 2 ^ 255 ↔
        PrimTy.word .int v < Evm.H := by
      change _ ↔ PrimTy.word .int v < 2 ^ 255
      norm_cast
    have he : (if ((PrimTy.word .int v : Nat) : Int) < 2 ^ 255 then
        ((PrimTy.word .int v : Nat) : Int) else
        ((PrimTy.word .int v : Nat) : Int) - 2 ^ 256) = v.val := by
      rw [← hs]
      simp only [Evm.sgn, hlt, Evm.W, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [he]
    simp only [PrimTy.ofInt?, v.property, dite_true]
    rfl

/-- Arithmetic on raw word operands, with the original typed result check and
failure semantics. The result is encoded using the pilot representation. -/
def evalLocalBin (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (a b : Nat) : Option Nat := do
  let x ← decodeLocal p a
  let y ← decodeLocal p b
  (op.evalT hacc x y).map (PrimTy.word (op.ret p))

/-- Both successful results and failures agree with typed evaluation. -/
theorem evalLocalBin_word (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (a b : p.Denote) :
    evalLocalBin p op hacc (PrimTy.word p a) (PrimTy.word p b) =
      (op.evalT hacc a b).map (PrimTy.word (op.ret p)) := by
  simp only [evalLocalBin, decodeLocal_word]
  rfl

/-- The arithmetic result at `uint` is exactly the existing integer operation
followed by its range check. This includes checked overflow, zero divisors,
and the modular operations in `arithInt`. -/
theorem evalLocalBin_uint_arith (op : BinOp) (ha : op.isArith = true)
    (hacc : op.accepts .uint = true) (a b : PrimTy.uint.Denote) :
    evalLocalBin .uint op hacc (PrimTy.word .uint a) (PrimTy.word .uint b) =
      ((op.arithInt a.val b.val).bind (PrimTy.ofInt? .uint)).map (PrimTy.word .uint) := by
  rw [evalLocalBin_word]
  cases op <;> first | exact absurd ha (by decide) | rfl

/-- The arithmetic result at `int` uses the signed range check, including the
failure at minimum signed integer divided by minus one. -/
theorem evalLocalBin_int_arith (op : BinOp) (ha : op.isArith = true)
    (hacc : op.accepts .int = true) (a b : PrimTy.int.Denote) :
    evalLocalBin .int op hacc (PrimTy.word .int a) (PrimTy.word .int b) =
      ((op.arithInt a.val b.val).bind (PrimTy.ofInt? .int)).map (PrimTy.word .int) := by
  rw [evalLocalBin_word]
  cases op <;> first | exact absurd ha (by decide) | rfl

/-- A typed operator failure is a word-level failure, and conversely. -/
theorem evalLocalBin_none_iff (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (a b : p.Denote) :
    evalLocalBin p op hacc (PrimTy.word p a) (PrimTy.word p b) = none ↔
      op.evalT hacc a b = none := by
  rw [evalLocalBin_word]
  cases op.evalT hacc a b <;> simp only [Option.map_none, Option.map_some, Option.some_ne_none]

/-- The existing guarded EVM tail computes the same encoded result, or reverts.
Success changes only the stack. -/
theorem local_bin_tail {p : PrimTy} {op : BinOp} (hop : Evm.binInFrag op p = true)
    (hand : op ≠ .and) (hor : op ≠ .or) (hacc : op.accepts p = true)
    (a b : p.Denote) (m : Evm.Machine) :
    Evm.run (Evm.binTail p op)
      { m with stack := ew (PrimTy.word p b) :: ew (PrimTy.word p a) :: m.stack } =
      match evalLocalBin p op hacc (PrimTy.word p a) (PrimTy.word p b) with
      | none => .revert
      | some r => .ok (m.push (ew r)) 0 := by
  have ht := Evm.tail_simT hop hand hor hacc (repr_word p a) (repr_word p b) m
  rw [evalLocalBin_word]
  rcases Evm.ValOutT.opt_cases ht with ⟨v, w, hv, hr, ho⟩ | ⟨hv, ho⟩
  · rw [hv, ho, repr_word_unique hr] <;> rfl
  · rw [hv, ho] <;> rfl

/-- Signed unary negation on a decoded word, with the original checked
minimum-integer overflow behavior. -/
def evalLocalNeg (a : Nat) : Option Nat := do
  let x ← decodeLocal .int a
  (UnOp.neg.evalT rfl x).map (PrimTy.word .int)

/-- The guarded signed negation sequence agrees with the word-level evaluation,
including exact revert and preservation of non-stack machine fields. -/
theorem local_neg_tail (a : PrimTy.int.Denote) (m : Evm.Machine) :
    Evm.run Evm.negCode (m.push (ew (PrimTy.word .int a))) =
      match evalLocalNeg (PrimTy.word .int a) with
      | none => .revert
      | some r => .ok (m.push (ew r)) 0 := by
  have ht := Evm.neg_simT (repr_word .int a) m
  simp only [evalLocalNeg, decodeLocal_word]
  change _ = (match (UnOp.neg.evalT rfl a).map (PrimTy.word .int) with
    | none => Evm.Out.revert
    | some r => Evm.Out.ok (m.push (ew r)) 0)
  rcases Evm.ValOutT.opt_cases ht with ⟨v, w, hv, hr, ho⟩ | ⟨hv, ho⟩
  · rw [hv, ho, repr_word_unique hr] <;> rfl
  · rw [hv, ho] <;> rfl

/-- Evaluate two local words and assign a successful result, leaving all physical
storage unchanged. Failure produces no successor state. -/
def runLocalBin (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (dst lhs rhs : Nat) (ws : WState) : Option WState :=
  (evalLocalBin p op hacc (ws.locals lhs) (ws.locals rhs)).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

/-- The arithmetic write is the existing word statement's local store after a
successful arithmetic evaluation. -/
theorem runLocalBin_set (G : Geometry) (P : Params) (p : PrimTy) (op : BinOp)
    (hacc : op.accepts p = true) (dst lhs rhs : Nat) (ws : WState) :
    runLocalBin p op hacc dst lhs rhs ws =
      (evalLocalBin p op hacc (ws.locals lhs) (ws.locals rhs)).bind
        (fun r => (WStmt.set dst (.lit r)).run G P ws) := by
  unfold runLocalBin
  cases evalLocalBin p op hacc (ws.locals lhs) (ws.locals rhs) <;> rfl

/-- The arithmetic assignment uses existing local loads, the guarded arithmetic
sequence, and the same local store as the pilot. -/
def localBinCode (p : PrimTy) (op : BinOp) (dst lhs rhs : Nat) : List Evm.Instr :=
  [ .mload lhs, .mload rhs ] ++ Evm.binTail p op ++ [.mstore dst]

/-- A typed local arithmetic assignment and its two lower-level executions agree.
The destination has the typed result type. Reads occur before the write, so this
also admits aliasing of the destination with either operand. -/
theorem local_bin_assign {C : Contract} {H : HTy} {Γ : Ctx}
    {base : Nat} {env : TEnv C H Γ} {ws : WState} {m : Evm.Machine}
    (hl : LocalRel base env ws) (hm : SimB ws m) {p : PrimTy} {op : BinOp}
    (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p)))
    (lhs rhs : Idx Γ (.val p)) :
    match op.evalT hacc (TEnv.get lhs env) (TEnv.get rhs env) with
    | none => runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ws = none ∧
        Evm.run (localBinCode p op (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs)) m = .revert
    | some v => ∃ ws' m', runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ws = some ws' ∧
        Evm.run (localBinCode p op (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs)) m = .ok m' 0 ∧
        LocalRel base (TEnv.set dst v env) ws' ∧ SimB ws' m' ∧ ws'.phys = ws.phys ∧
        m'.store = m.store ∧ m'.stack = m.stack ∧
        (∀ x, x ≠ (Evm.lvl base dst) → ws'.locals x = ws.locals x ∧ m'.mem x = m.mem x) := by
  have hw := evalLocalBin_word p op hacc (TEnv.get lhs env) (TEnv.get rhs env)
  have ht := local_bin_tail hop hand hor hacc (TEnv.get lhs env) (TEnv.get rhs env) m
  have hload : Evm.run [.mload (Evm.lvl base lhs), .mload (Evm.lvl base rhs)] m =
      .ok {m with stack := (ew (PrimTy.word p (TEnv.get rhs env)) ::
        ew (PrimTy.word p (TEnv.get lhs env)) :: m.stack)} 0 := by
    change Evm.Out.ok {m with stack := m.mem (Evm.lvl base rhs) :: m.mem (Evm.lvl base lhs) :: m.stack} 0 = _
    rw [hm.locals (Evm.lvl base rhs), hm.locals (Evm.lvl base lhs), hl p rhs, hl p lhs]
  simp only [localBinCode, List.append_assoc, Evm.run_append_ok hload]
  simp only [runLocalBin, hl p lhs, hl p rhs, hw]
  rw [hw] at ht
  cases hv : op.evalT hacc (TEnv.get lhs env) (TEnv.get rhs env) with
  | none =>
    simp only [hv, Option.map_none] at ht
    exact ⟨rfl, Evm.run_append_revert ht⟩
  | some v =>
    simp only [hv, Option.map_some] at ht
    let r := PrimTy.word (op.ret p) v
    refine ⟨{ws with locals := fun x => if x = (Evm.lvl base dst) then r else ws.locals x},
      {m with mem := Evm.upd m.mem (Evm.lvl base dst) (ew r)}, rfl, ?_, hl.set dst v,
      ⟨hm.phys, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
    · rw [Evm.run_append_ok ht]
      rfl
    · intro x
      by_cases hx : x = (Evm.lvl base dst)
      · simp only [Evm.upd, if_pos hx]
      · simp only [Evm.upd, if_neg hx]
        exact hm.locals x
    · intro x
      by_cases hx : x = (Evm.lvl base dst)
      · simp only [if_pos hx, r]
        exact PrimTy.word_lt _ v
      · simp only [if_neg hx]
        exact hm.bound x
    · intro x hx
      exact ⟨if_neg hx, if_neg hx⟩

end Solidity.WordLevel
