import Solidity.WordLevel.PassBCorrect
import Solidity.Evm.Sim
import Solidity.Semantics.RunFrame

/-!
The operator
domain is the existing EVM fragment (`Evm.binInFrag`): signed wrapping operators and
short-circuit `&&`/`||` are outside it. Composing with the storage-write compiler,
choose a positive frame base to keep its temporary cell `tmp = 0` free.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

variable {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
  {ws : WState} {m : Evm.Machine}

def LocalRel (base : Nat) (env : TEnv C H Γ) (ws : WState) : Prop :=
  ∀ (p : PrimTy) (i : Idx Γ (.val p)), ws.locals (Evm.lvl base i) = PrimTy.word p (TEnv.get i env)

abbrev Assigned (base : Nat) (env' : TEnv C H Γ) (d : Nat) (ws ws' : WState)
    (m m' : Evm.Machine) : Prop :=
  LocalRel base env' ws' ∧ SimB ws' m' ∧ ws'.phys = ws.phys ∧ m'.store = m.store ∧
    m'.stack = m.stack ∧ ∀ x, x ≠ d → ws'.locals x = ws.locals x ∧ m'.mem x = m.mem x

theorem LocalRel.read (h : LocalRel base env ws) (G : Geometry) (P : Params)
    {p : PrimTy} (i : Idx Γ (.val p)) :
    (WExpr.var (Evm.lvl base i)).eval G P ws = some (PrimTy.word p (TEnv.get i env)) :=
  congrArg some (h p i)

theorem LocalRel.of_locals {ws' : WState} (h : LocalRel base env ws)
    (he : ws'.locals = ws.locals) : LocalRel base env ws' := fun p i => he ▸ h p i

theorem LocalRel.set (h : LocalRel base env ws) {p : PrimTy} (i : Idx Γ (.val p))
    (v : p.Denote) : LocalRel base (TEnv.set i v env)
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

theorem LocalRel.store {ws' : WState} (h : LocalRel base env ws) {G : Geometry} {P : Params}
    {w : Nat} {l : Solidity.Goals.Shrink.Loc} {e : WExpr} (hr : (WStmt.store w l e).run G P ws = some ws') :
    LocalRel base env ws' := by
  refine h.of_locals ?_
  simp only [WStmt.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hr
  obtain ⟨_, _, _, _, rfl⟩ := hr
  rfl

theorem local_set_run (h : LocalRel base env ws) (G : Geometry) (P : Params)
    {p : PrimTy} (i : Idx Γ (.val p)) (v : p.Denote) {e : WExpr}
    (he : e.eval G P ws = some (PrimTy.word p v)) :
    ∃ ws', (WStmt.set (Evm.lvl base i) e).run G P ws = some ws' ∧
      LocalRel base (TEnv.set i v env) ws' ∧ ws'.phys = ws.phys ∧
      (∀ x, x ≠ (Evm.lvl base i) → ws'.locals x = ws.locals x) := by
  refine ⟨_, ?_, h.set i v, rfl, fun x hx => if_neg hx⟩
  simp only [WStmt.run, he, Option.map_some]

theorem local_read_evm (hl : LocalRel base env ws) (hm : SimB ws m)
    {p : PrimTy} (i : Idx Γ (.val p)) : Evm.run (WExpr.var (Evm.lvl base i)).toEvm m =
      .ok (m.push (ew (PrimTy.word p (TEnv.get i env)))) 0 := by
  change Evm.Out.ok (m.push (m.mem (Evm.lvl base i))) 0 = _
  rw [hm.locals, hl p i]

theorem store_sim (hl : LocalRel base env ws) (hm : SimB ws m) {q : PrimTy}
    (dst : Idx Γ (.val q)) (v : q.Denote) : Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws
      {ws with locals := fun x => if x = Evm.lvl base dst then PrimTy.word q v else ws.locals x} m
      {m with mem := Evm.upd m.mem (Evm.lvl base dst) (ew (PrimTy.word q v))} := by
  refine ⟨hl.set dst v, ⟨hm.phys, fun x => ?_, fun x => ?_⟩, rfl, rfl, rfl,
    fun x hx => ⟨if_neg hx, if_neg hx⟩⟩ <;> by_cases hx : x = Evm.lvl base dst
  · simp only [Evm.upd, if_pos hx]
  · simp only [Evm.upd, if_neg hx]; exact hm.locals x
  · simp only [if_pos hx]; exact PrimTy.word_lt _ v
  · simp only [if_neg hx]; exact hm.bound x

theorem local_set_evm (hl : LocalRel base env ws) (hm : SimB ws m)
    {V : LayoutView} (hg : V.Geometric) (P : Params) {p : PrimTy}
    (i : Idx Γ (.val p)) (v : p.Denote) {e : WExpr} (he : e.Words)
    (hv : e.eval V.geometry P ws = some (PrimTy.word p v)) :
    ∃ ws' m', (WStmt.set (Evm.lvl base i) e).run V.geometry P ws = some ws' ∧
      Evm.run (WStmt.set (Evm.lvl base i) e).toEvm m = .ok m' 0 ∧
      Assigned base (TEnv.set i v env) (Evm.lvl base i) ws ws' m m' := by
  obtain ⟨r, hr, _, hc⟩ := WExpr.toEvm_run hg P he hm
  obtain rfl : r = PrimTy.word p v := Option.some.inj (hr.symm.trans hv)
  refine ⟨_, _, ?_, ?_, store_sim hl hm i v⟩
  · simp only [WStmt.run, hv, Option.map_some]
  · simp only [WStmt.toEvm, Evm.run, hc]; rfl

theorem int_word_eq (v : PrimTy.int.Denote) : PrimTy.word .int v = Evm.toWord v.val := by
  have hr := v.property
  simp only [PrimTy.inRange, decide_eq_true_eq] at hr
  change -(Evm.H : Int) ≤ v.val ∧ v.val < Evm.H at hr
  have hW := Evm.W_eq; have hH := Evm.H_pos
  have hw : (2 ^ 256 : Int) = (Evm.W : Int) := by
    simp only [Evm.W, Int.natCast_pow, Int.cast_ofNat_Int]
  simp only [PrimTy.word, Evm.toWord, hw]
  split
  · rw [Int.emod_eq_of_lt] <;> omega
  · rw [← Int.add_emod_right v.val (Evm.W : Int), Int.emod_eq_of_lt] <;> omega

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
  | int => rw [int_word_eq]; exact Evm.ReprV.int_word v

theorem repr_word_unique {p : PrimTy} {v : p.Denote} {w : Evm.Word}
    (h : Evm.ReprV p v w) : w = ew (PrimTy.word p v) := by
  have hc := repr_word p v
  cases p with
  | bool => exact h.trans hc.symm
  | uint =>
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, hb, hv⟩ := hc
    rw [hb]; congr 1; apply Fin.ext
    exact Int.ofNat_inj.mp (ha.symm.trans hv)
  | int =>
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, hb, hv⟩ := hc
    rw [hb]; congr 1; apply Fin.ext
    exact Evm.sgn_inj a.isLt b.isLt (ha.symm.trans hv)

def decodeLocal (p : PrimTy) (n : Nat) : Option p.Denote :=
  if n < 2 ^ 256 then PrimTy.ofWord? p (uintOfNat n) else none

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
    obtain ⟨a, ha, hv⟩ := repr_word .int v
    have hn : a.val = PrimTy.word .int v := by
      rw [show a = ⟨PrimTy.word .int v % Evm.W, Nat.mod_lt _ Evm.W_pos⟩ from
        Evm.Word.val.inj ha.symm]
      exact Nat.mod_eq_of_lt hw
    have hs : Evm.sgn (PrimTy.word .int v) = v.val := by rw [← hn, ← hv]
    simp only [PrimTy.ofWord?, uintOfNat_val hw]
    have hlt : ((PrimTy.word .int v : Nat) : Int) < 2 ^ 255 ↔ PrimTy.word .int v < Evm.H := by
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

def evalLocalBin (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (a b : Nat) : Option Nat := do
  let x ← decodeLocal p a
  let y ← decodeLocal p b
  (op.evalT hacc x y).map (PrimTy.word (op.ret p))

theorem evalLocalBin_word (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (a b : p.Denote) : evalLocalBin p op hacc (PrimTy.word p a) (PrimTy.word p b) =
      (op.evalT hacc a b).map (PrimTy.word (op.ret p)) := by
  simp only [evalLocalBin, decodeLocal_word]
  rfl

/-- At `uint`: `arithInt`, then the unsigned range check (overflow, zero divisor, wrap). -/
theorem evalLocalBin_uint_arith (op : BinOp) (ha : op.isArith = true)
    (hacc : op.accepts .uint = true) (a b : PrimTy.uint.Denote) :
    evalLocalBin .uint op hacc (PrimTy.word .uint a) (PrimTy.word .uint b) =
      ((op.arithInt a.val b.val).bind (PrimTy.ofInt? .uint)).map (PrimTy.word .uint) := by
  rw [evalLocalBin_word]
  cases op <;> first | exact absurd ha (by decide) | rfl

/-- At `int`: `arithInt`, then the signed range check (including `min / -1`). -/
theorem evalLocalBin_int_arith (op : BinOp) (ha : op.isArith = true)
    (hacc : op.accepts .int = true) (a b : PrimTy.int.Denote) :
    evalLocalBin .int op hacc (PrimTy.word .int a) (PrimTy.word .int b) =
      ((op.arithInt a.val b.val).bind (PrimTy.ofInt? .int)).map (PrimTy.word .int) := by
  rw [evalLocalBin_word]
  cases op <;> first | exact absurd ha (by decide) | rfl

/-- The unsigned range check on a natural result: the number, or failure past `2^256`. -/
theorem uint_ofNat_word (n : Nat) : (PrimTy.ofInt? .uint (n : Int)).map (PrimTy.word .uint) =
    if n < 2 ^ 256 then some n else none := by
  simp only [PrimTy.ofInt?, PrimTy.inRange, decide_eq_true_eq]
  by_cases h : n < 2 ^ 256
  · rw [dif_pos ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr h⟩, if_pos h]
    exact congrArg some (Int.toNat_natCast n)
  · rw [dif_neg (fun hc => h (Int.ofNat_lt.mp hc.2)), if_neg h]; rfl

def uintOfWord (a : Nat) (h : a < 2 ^ 256) : PrimTy.uint.Denote :=
  ⟨a, by simp only [PrimTy.inRange, decide_eq_true_eq]; exact ⟨Int.natCast_nonneg a, Int.ofNat_lt.mpr h⟩⟩

theorem evalLocalBin_uint_raw (op : BinOp) (ha : op.isArith = true)
    (hacc : op.accepts .uint = true) {a b : Nat} (hA : a < 2 ^ 256) (hB : b < 2 ^ 256) :
    evalLocalBin .uint op hacc a b =
      ((op.arithInt a b).bind (PrimTy.ofInt? .uint)).map (PrimTy.word .uint) := by
  have h := evalLocalBin_uint_arith op ha hacc (uintOfWord a hA) (uintOfWord b hB)
  rwa [show PrimTy.word .uint (uintOfWord a hA) = a from Int.toNat_natCast a,
    show PrimTy.word .uint (uintOfWord b hB) = b from Int.toNat_natCast b] at h

theorem evalLocalBin_uint_add {a b : Nat} (hA : a < 2 ^ 256) (hB : b < 2 ^ 256) :
    evalLocalBin .uint .add rfl a b = if a + b < 2 ^ 256 then some (a + b) else none := by
  rw [evalLocalBin_uint_raw .add rfl rfl hA hB]
  have h : BinOp.add.arithInt (a : Int) b = some ((a + b : Nat) : Int) := by
    rw [Int.natCast_add]; rfl
  rw [h, Option.bind_some]
  exact uint_ofNat_word (a + b)

/-- Wrapping unsigned addition never fails and reduces modulo `2^256`. -/
theorem evalLocalBin_uint_addW {a b : Nat} (hA : a < 2 ^ 256) (hB : b < 2 ^ 256) :
    evalLocalBin .uint .addW rfl a b = some ((a + b) % 2 ^ 256) := by
  rw [evalLocalBin_uint_raw .addW rfl rfl hA hB]
  have h : BinOp.addW.arithInt (a : Int) b = some (((a + b) % 2 ^ 256 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_add]; rfl
  rw [h, Option.bind_some, uint_ofNat_word, if_pos (Nat.mod_lt _ (by decide))]

theorem local_bin_tail {p : PrimTy} {op : BinOp} (hop : Evm.binInFrag op p = true)
    (hand : op ≠ .and) (hor : op ≠ .or) (hacc : op.accepts p = true) (a b : p.Denote)
    (m : Evm.Machine) : Evm.run (Evm.binTail p op)
      { m with stack := ew (PrimTy.word p b) :: ew (PrimTy.word p a) :: m.stack } =
      match evalLocalBin p op hacc (PrimTy.word p a) (PrimTy.word p b) with
      | none => .revert
      | some r => .ok (m.push (ew r)) 0 := by
  have ht := Evm.tail_simT hop hand hor hacc (repr_word p a) (repr_word p b) m
  rw [evalLocalBin_word]
  rcases Evm.ValOutT.opt_cases ht with ⟨v, w, hv, hr, ho⟩ | ⟨hv, ho⟩
  · rw [hv, ho, repr_word_unique hr] <;> rfl
  · rw [hv, ho] <;> rfl

def evalLocalNeg (a : Nat) : Option Nat := do
  let x ← decodeLocal .int a
  (UnOp.neg.evalT rfl x).map (PrimTy.word .int)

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

def runLocalBin (p : PrimTy) (op : BinOp) (hacc : op.accepts p = true)
    (dst lhs rhs : Nat) (ws : WState) : Option WState :=
  (evalLocalBin p op hacc (ws.locals lhs) (ws.locals rhs)).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

theorem runLocalBin_set (G : Geometry) (P : Params) (p : PrimTy) (op : BinOp)
    (hacc : op.accepts p = true) (dst lhs rhs : Nat) (ws : WState) :
    runLocalBin p op hacc dst lhs rhs ws = (evalLocalBin p op hacc (ws.locals lhs)
      (ws.locals rhs)).bind (fun r => (WStmt.set dst (.lit r)).run G P ws) := by
  unfold runLocalBin
  cases evalLocalBin p op hacc (ws.locals lhs) (ws.locals rhs) <;> rfl

def localBinCode (p : PrimTy) (op : BinOp) (dst lhs rhs : Nat) : List Evm.Instr :=
  [ .mload lhs, .mload rhs ] ++ Evm.binTail p op ++ [.mstore dst]

theorem local_bin_assign (hl : LocalRel base env ws) (hm : SimB ws m) {p : PrimTy} {op : BinOp}
    (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p)) :
    match op.evalT hacc (TEnv.get lhs env) (TEnv.get rhs env) with
    | none => runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ws = none ∧
        Evm.run (localBinCode p op (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs)) m = .revert
    | some v => ∃ ws' m', runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ws = some ws' ∧
        Evm.run (localBinCode p op (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs)) m = .ok m' 0 ∧
        Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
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
    exact ⟨_, _, rfl, by rw [Evm.run_append_ok ht]; rfl, store_sim hl hm dst v⟩

def runLocalNeg (dst src : Nat) (ws : WState) : Option WState :=
  (evalLocalNeg (ws.locals src)).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

def localNegCode (dst src : Nat) : List Evm.Instr :=
  [.mload src] ++ Evm.negCode ++ [.mstore dst]

/-- A typed signed negation into a local and its word and EVM executions agree,
including the checked failure at the minimum integer. `src` may alias `dst`. -/
theorem local_neg_assign (hl : LocalRel base env ws) (hm : SimB ws m)
    (dst src : Idx Γ (.val .int)) :
    match UnOp.neg.evalT rfl (TEnv.get src env) with
    | none => runLocalNeg (Evm.lvl base dst) (Evm.lvl base src) ws = none ∧
        Evm.run (localNegCode (Evm.lvl base dst) (Evm.lvl base src)) m = .revert
    | some v => ∃ ws' m', runLocalNeg (Evm.lvl base dst) (Evm.lvl base src) ws = some ws' ∧
        Evm.run (localNegCode (Evm.lvl base dst) (Evm.lvl base src)) m = .ok m' 0 ∧
        Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  have ht := local_neg_tail (TEnv.get src env) m
  have hw : evalLocalNeg (PrimTy.word .int (TEnv.get src env)) =
      (UnOp.neg.evalT rfl (TEnv.get src env)).map (PrimTy.word .int) := by
    simp only [evalLocalNeg, decodeLocal_word]; rfl
  have hload : Evm.run [.mload (Evm.lvl base src)] m =
      .ok (m.push (ew (PrimTy.word .int (TEnv.get src env)))) 0 := local_read_evm hl hm src
  simp only [localNegCode, List.append_assoc, Evm.run_append_ok hload]
  simp only [runLocalNeg, hl .int src, hw]
  rw [hw] at ht
  cases hv : UnOp.neg.evalT rfl (TEnv.get src env) with
  | none =>
    simp only [hv, Option.map_none] at ht
    exact ⟨rfl, Evm.run_append_revert ht⟩
  | some v =>
    simp only [hv, Option.map_some] at ht
    exact ⟨_, _, rfl, by rw [Evm.run_append_ok ht]; rfl, store_sim hl hm dst v⟩

end Solidity.WordLevel
