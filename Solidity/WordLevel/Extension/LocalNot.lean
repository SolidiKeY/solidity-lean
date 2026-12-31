import Solidity.WordLevel.Extension.LocalArithmetic
import Solidity.Evm.MemoryExpr

/-!
Unary operators other than negation on typed locals: `!b` at `bool`, `~x` at `uint`,
and the conversions `int(x)`, `uint(x)`. `UnOp` has no further operator, and the EVM
compiler covers all four; for a conversion its operator code is empty, the word being
the same. Negation is in `LocalArithmetic.lean`.
-/

namespace Solidity.WordLevel

variable {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
  {ws : WState} {m : Evm.Machine} {p : PrimTy} {op : UnOp}

def evalLocalUn (p : PrimTy) (op : UnOp) (hacc : op.accepts p = true) (a : Nat) : Option Nat := do
  let x ← decodeLocal p a
  (op.evalT hacc x).map (PrimTy.word (op.ret p))

theorem evalLocalUn_word (hacc : op.accepts p = true) (a : p.Denote) :
    evalLocalUn p op hacc (PrimTy.word p a) =
      (op.evalT hacc a).map (PrimTy.word (op.ret p)) := by
  simp only [evalLocalUn, decodeLocal_word]; rfl

/-- The operator's own code: what `Evm.compileVal` appends to the operand's code. -/
abbrev unTail (op : UnOp) : List Evm.Instr := Evm.Memory.unaryCode op []

theorem compileVal_unop (hacc : op.accepts p = true) (x : Val C Γ p) :
    Evm.compileVal base (.unop op hacc rfl x) = Evm.compileVal base x ++ unTail op := by
  cases op <;> simp only [Evm.compileVal, unTail, Evm.Memory.unaryCode, List.nil_append]

/-- The EVM tail computes the word evaluation, on any stack and machine. -/
theorem local_un_tail (hop : op ≠ .neg) (hacc : op.accepts p = true) (a : p.Denote)
    (m : Evm.Machine) : Evm.run (unTail op) (m.push (ew (PrimTy.word p a))) =
      match evalLocalUn p op hacc (PrimTy.word p a) with
      | none => .revert
      | some r => .ok (m.push (ew r)) 0 := by
  have ht : Evm.ValOutT (op.ret p) (TRes.ofOpt (op.evalT hacc a))
      (Evm.run (unTail op) (m.push (ew (PrimTy.word p a)))) m := by
    cases op <;> cases p <;> first
      | exact absurd rfl hop
      | exact absurd hacc (by decide)
      | exact Evm.bnot_simT (repr_word .uint a) m
      | exact Evm.toInt_simT (repr_word .uint a) m
      | exact Evm.toUint_simT (repr_word .int a) m
      | exact .inl ⟨!a, _, rfl, repr_word .bool (!a), by cases a <;> rfl⟩
  rw [evalLocalUn_word]
  rcases Evm.ValOutT.opt_cases ht with ⟨v, w, hv, hr, ho⟩ | ⟨hv, ho⟩
  · rw [hv, ho, repr_word_unique hr] <;> rfl
  · rw [hv, ho] <;> rfl

/-! ### The words computed -/

theorem evalLocalUn_not (b : Bool) :
    evalLocalUn .bool .not rfl (PrimTy.word .bool b) = some (1 - PrimTy.word .bool b) := by
  cases b <;> rfl

/-- `~x` complements all 256 bits. -/
theorem evalLocalUn_bnot {a : Nat} (hA : a < 2 ^ 256) :
    evalLocalUn .uint .bnot rfl a = some (2 ^ 256 - 1 - a) := by
  have h := evalLocalUn_word (op := .bnot) rfl (uintOfWord a hA)
  rw [show PrimTy.word .uint (uintOfWord a hA) = a from Int.toNat_natCast a] at h
  rw [h]
  change (PrimTy.ofInt? .uint (((2 ^ 256 : Nat) : Int) - 1 - (a : Int))).map _ = _
  rw [show ((2 ^ 256 : Nat) : Int) - 1 - (a : Int) = ((2 ^ 256 - 1 - a : Nat) : Int) by omega]
  exact (uint_ofNat_word _).trans (if_pos (by omega))

/-- A conversion between `uint` and `int` keeps the word. -/
theorem evalLocalUn_conv (hop : op = .toInt ∨ op = .toUint) (hacc : op.accepts p = true)
    (a : p.Denote) : evalLocalUn p op hacc (PrimTy.word p a) = some (PrimTy.word p a) := by
  have hne : op ≠ .neg := by rcases hop with rfl | rfl <;> decide
  have ht := local_un_tail hne hacc a Evm.Machine.init
  rw [show unTail op = [] by rcases hop with rfl | rfl <;> rfl] at ht
  rw [evalLocalUn_word] at ht ⊢
  cases hv : op.evalT hacc a with
  | none => rw [hv] at ht; cases ht
  | some v =>
    rw [hv] at ht
    injection ht with hs _
    injection congrArg (fun m => m.stack.head?) hs with hw
    injection hw with hw
    have hn : PrimTy.word p a % 2 ^ 256 = PrimTy.word (op.ret p) v % 2 ^ 256 := Fin.mk.inj hw
    rw [Nat.mod_eq_of_lt (PrimTy.word_lt p a), Nat.mod_eq_of_lt (PrimTy.word_lt _ v)] at hn
    exact congrArg some hn.symm

/-! ### No failure, and undoing -/

theorem un_evalT_total (hop : op ≠ .neg) (hacc : op.accepts p = true) (a : p.Denote) :
    ∃ v, op.evalT hacc a = some v := by
  have h : ∃ r, evalLocalUn p op hacc (PrimTy.word p a) = some r := by
    match op, p, hacc, a with
    | .neg, _, _, _ => exact absurd rfl hop
    | .not, .bool, _, a => exact ⟨_, evalLocalUn_not a⟩
    | .bnot, .uint, _, a => exact ⟨_, evalLocalUn_bnot (PrimTy.word_lt .uint a)⟩
    | .toInt, .uint, h, a => exact ⟨_, evalLocalUn_conv (.inl rfl) h a⟩
    | .toUint, .int, h, a => exact ⟨_, evalLocalUn_conv (.inr rfl) h a⟩
  obtain ⟨r, hr⟩ := h
  rw [evalLocalUn_word] at hr
  obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨v, hv⟩

/-- The operator that undoes `op`: `op` itself, except that the two conversions, which cannot
be applied twice because they change the type, undo each other. -/
def unUndo : UnOp → UnOp
  | .toInt => .toUint
  | .toUint => .toInt
  | op => op

theorem unUndo_accepts (hacc : op.accepts p = true) : (unUndo op).accepts (op.ret p) = true := by
  cases op <;> first | exact hacc | rfl

/-- `!!b = b`, `~~x = x`, `uint(int(x)) = x` and `int(uint(x)) = x`, as words. -/
theorem evalLocalUn_undo (hop : op ≠ .neg) (hacc : op.accepts p = true) (a : p.Denote) :
    (evalLocalUn p op hacc (PrimTy.word p a)).bind
      (evalLocalUn (op.ret p) (unUndo op) (unUndo_accepts hacc)) = some (PrimTy.word p a) := by
  by_cases hc : op = .toInt ∨ op = .toUint
  · have hw := evalLocalUn_conv hc hacc a
    obtain ⟨v, hv⟩ := un_evalT_total hop hacc a
    have hr := hw
    rw [evalLocalUn_word, hv] at hr
    rw [hw, Option.bind_some, ← Option.some.inj hr]
    exact evalLocalUn_conv (by rcases hc with rfl | rfl <;> decide) (unUndo_accepts hacc) v
  · match op, p, hacc, a with
    | .neg, _, _, _ => exact absurd rfl hop
    | .toInt, _, _, _ => exact absurd (.inl rfl) hc
    | .toUint, _, _, _ => exact absurd (.inr rfl) hc
    | .not, .bool, _, a => cases a <;> rfl
    | .bnot, .uint, _, a =>
      have hA := PrimTy.word_lt .uint a
      rw [evalLocalUn_bnot hA, Option.bind_some]
      exact (evalLocalUn_bnot (by omega)).trans (congrArg some (by omega))

theorem evalLocalUn_not_twice (b : Bool) : (evalLocalUn .bool .not rfl (PrimTy.word .bool b)).bind
    (evalLocalUn .bool .not rfl) = some (PrimTy.word .bool b) :=
  evalLocalUn_undo (op := .not) (p := .bool) (by decide) rfl b

theorem evalLocalUn_bnot_twice (a : PrimTy.uint.Denote) :
    (evalLocalUn .uint .bnot rfl (PrimTy.word .uint a)).bind (evalLocalUn .uint .bnot rfl) =
      some (PrimTy.word .uint a) :=
  evalLocalUn_undo (op := .bnot) (by decide) rfl a

/-! ### Assignments -/

def runLocalUn (p : PrimTy) (op : UnOp) (hacc : op.accepts p = true) (dst src : Nat)
    (ws : WState) : Option WState :=
  (evalLocalUn p op hacc (ws.locals src)).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

def localUnCode (op : UnOp) (dst src : Nat) : List Evm.Instr :=
  [.mload src] ++ unTail op ++ [.mstore dst]

theorem localUnCode_run (hm : SimB ws m) (hop : op ≠ .neg) (hacc : op.accepts p = true)
    {src : Nat} (dst : Nat) {a : p.Denote} (hs : ws.locals src = PrimTy.word p a) {r : Nat}
    (hr : evalLocalUn p op hacc (PrimTy.word p a) = some r) :
    Evm.run (localUnCode op dst src) m = .ok { m with mem := Evm.upd m.mem dst (ew r) } 0 := by
  have hload : Evm.run [.mload src] m = .ok (m.push (ew (PrimTy.word p a))) 0 := by
    change Evm.Out.ok (m.push (m.mem src)) 0 = _
    rw [hm.locals, hs]
  have ht := local_un_tail hop hacc a m
  rw [hr] at ht
  rw [localUnCode, List.append_assoc, Evm.run_append_ok hload, Evm.run_append_ok ht]
  rfl

/-- `x = !y`, `x = ~y`, `x = int(y)` and `x = uint(y)` on typed locals agree with their word
and EVM executions. `src` may alias `dst`. The failure case never occurs
(`local_un_succeeds`). -/
theorem local_un_assign (hl : LocalRel base env ws) (hm : SimB ws m) (hop : op ≠ .neg)
    (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p))) (src : Idx Γ (.val p)) :
    match op.evalT hacc (TEnv.get src env) with
    | none => runLocalUn p op hacc (Evm.lvl base dst) (Evm.lvl base src) ws = none ∧
        Evm.run (localUnCode op (Evm.lvl base dst) (Evm.lvl base src)) m = .revert
    | some v => ∃ ws' m', runLocalUn p op hacc (Evm.lvl base dst) (Evm.lvl base src) ws = some ws' ∧
        Evm.run (localUnCode op (Evm.lvl base dst) (Evm.lvl base src)) m = .ok m' 0 ∧
        Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  obtain ⟨v, hv⟩ := un_evalT_total hop hacc (TEnv.get src env)
  have hw := evalLocalUn_word hacc (TEnv.get src env)
  rw [hv] at hw ⊢
  exact ⟨_, _, by rw [runLocalUn, hl p src, hw]; rfl,
    localUnCode_run hm hop hacc _ (hl p src) hw, store_sim hl hm dst v⟩

/-- These assignments never revert: the typed, word and EVM executions all succeed. -/
theorem local_un_succeeds (hl : LocalRel base env ws) (hm : SimB ws m) (hop : op ≠ .neg)
    (hacc : op.accepts p = true) (dst : Idx Γ (.val (op.ret p))) (src : Idx Γ (.val p)) :
    ∃ v ws' m', op.evalT hacc (TEnv.get src env) = some v ∧
      runLocalUn p op hacc (Evm.lvl base dst) (Evm.lvl base src) ws = some ws' ∧
      Evm.run (localUnCode op (Evm.lvl base dst) (Evm.lvl base src)) m = .ok m' 0 ∧
      Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  obtain ⟨v, hv⟩ := un_evalT_total hop hacc (TEnv.get src env)
  have h := local_un_assign hl hm hop hacc dst src
  rw [hv] at h
  obtain ⟨ws', m', h⟩ := h
  exact ⟨v, ws', m', hv, h⟩

/-- Storing `op y` in `x` and then the undoing operator of `x` back in `y` changes no local but
`x`. -/
theorem local_un_undo_assign (hl : LocalRel base env ws) (hm : SimB ws m) (hop : op ≠ .neg)
    (hacc : op.accepts p = true) (x : Nat) (y : Idx Γ (.val p)) :
    ∃ r, (runLocalUn p op hacc x (Evm.lvl base y) ws).bind
        (runLocalUn (op.ret p) (unUndo op) (unUndo_accepts hacc) (Evm.lvl base y) x) =
        some { ws with locals := fun z => if z = Evm.lvl base y then ws.locals z else
          if z = x then r else ws.locals z } ∧
      Evm.run (localUnCode op x (Evm.lvl base y) ++ localUnCode (unUndo op) (Evm.lvl base y) x) m =
        .ok { m with mem := fun z => if z = Evm.lvl base y then m.mem z else
          if z = x then ew r else m.mem z } 0 := by
  obtain ⟨v, hv⟩ := un_evalT_total hop hacc (TEnv.get y env)
  have hw := evalLocalUn_word hacc (TEnv.get y env)
  have hu := evalLocalUn_undo hop hacc (TEnv.get y env)
  rw [hv, Option.map_some] at hw
  rw [hw, Option.bind_some] at hu
  have hop' : unUndo op ≠ .neg := by cases op <;> first | exact absurd rfl hop | decide
  have hs : SimB { ws with locals := fun z => if z = x then PrimTy.word (op.ret p) v else ws.locals z }
      { m with mem := Evm.upd m.mem x (ew (PrimTy.word (op.ret p) v)) } := by
    refine ⟨hm.phys, fun z => ?_, fun z => ?_⟩ <;> by_cases hz : z = x
    · simp only [Evm.upd, if_pos hz]
    · simp only [Evm.upd, if_neg hz]; exact hm.locals z
    · simp only [if_pos hz]; exact PrimTy.word_lt _ v
    · simp only [if_neg hz]; exact hm.bound z
  refine ⟨PrimTy.word (op.ret p) v, ?_, ?_⟩
  · simp only [runLocalUn, hl p y, hw, Option.map_some, Option.bind_some, if_true, hu]
    congr 2; funext z
    by_cases hz : z = Evm.lvl base y
    · simp only [if_pos hz]; rw [hz, hl p y]
    · simp only [if_neg hz]
  · rw [Evm.run_append_ok (localUnCode_run hm hop hacc x (hl p y) hw),
      localUnCode_run hs hop' (unUndo_accepts hacc) _ (if_pos rfl) hu]
    congr 2; funext z
    by_cases hz : z = Evm.lvl base y
    · simp only [Evm.upd, if_pos hz]; rw [hz, hm.locals, hl p y]
    · simp only [Evm.upd, if_neg hz]

/-- `x = !x; x = !x;` and `x = ~x; x = ~x;` restore the whole word and machine state. -/
theorem local_un_twice_assign (hl : LocalRel base env ws) (hm : SimB ws m)
    (hop : op = .not ∨ op = .bnot) (hacc : op.accepts p = true) (x : Idx Γ (.val p)) :
    (runLocalUn p op hacc (Evm.lvl base x) (Evm.lvl base x) ws).bind
        (runLocalUn p op hacc (Evm.lvl base x) (Evm.lvl base x)) = some ws ∧
      Evm.run (localUnCode op (Evm.lvl base x) (Evm.lvl base x) ++
        localUnCode op (Evm.lvl base x) (Evm.lvl base x)) m = .ok m 0 := by
  have hne : op ≠ .neg := by rcases hop with rfl | rfl <;> decide
  have same {α : Type} (f : Nat → α) (r : α) : (fun z => if z = Evm.lvl base x then f z else
      if z = Evm.lvl base x then r else f z) = f := by
    funext z; split <;> rfl
  obtain ⟨r, hw, he⟩ := local_un_undo_assign hl hm hne hacc (Evm.lvl base x) x
  rw [same] at hw he
  match op, p, hop, hacc with
  | .not, .bool, _, _ => exact ⟨hw, he⟩
  | .bnot, .uint, _, _ => exact ⟨hw, he⟩

end Solidity.WordLevel
