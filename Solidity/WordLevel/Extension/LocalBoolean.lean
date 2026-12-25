import Solidity.WordLevel.Extension.LocalArithmetic
import Solidity.Evm.MemoryExpr

/-!
Short-circuit `&&`/`||` and `!` on typed Boolean locals, word level and EVM code. The code
shapes are the existing `Evm.Memory.binaryCode` and `Evm.Memory.unaryCode`; the source's
`BinOp.shortT` says when the left operand decides. The right operand is a parameter: word
code and EVM code with an explicit agreement hypothesis (`RightAgrees`), needed only when
the left operand does not decide.
-/

namespace Solidity.WordLevel

variable {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
  {ws : WState} {m : Evm.Machine}

/-- The typed result of `x op t`, as `Val.evalT` runs a binary operator: `t` (`none` is a
failure) counts only when `x` does not decide. -/
def evalShortT (op : BinOp) (hacc : op.accepts .bool = true) (x : PrimTy.bool.Denote)
    (t : Option PrimTy.bool.Denote) : Option (op.ret .bool).Denote :=
  match op.shortT x with
  | some r => some r
  | none => t.bind (op.evalT hacc x)

/-- `right` is run only when the word `a` does not decide `op`. -/
def evalLocalShort (op : BinOp) (hacc : op.accepts .bool = true) (a : Nat)
    (right : WState → Option Nat) (ws : WState) : Option Nat := do
  let x ← decodeLocal .bool a
  match op.shortT x with
  | some r => some (PrimTy.word (op.ret .bool) r)
  | none => (right ws).bind (evalLocalBin .bool op hacc a)

def runLocalShort (op : BinOp) (hacc : op.accepts .bool = true) (dst lhs : Nat)
    (right : WState → Option Nat) (ws : WState) : Option WState :=
  (evalLocalShort op hacc (ws.locals lhs) right ws).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

def localShortCode (op : BinOp) (dst lhs : Nat) (right : List Evm.Instr) : List Evm.Instr :=
  Evm.Memory.binaryCode .bool op [.mload lhs] right ++ [.mstore dst]

/-- Word code `right` and EVM code `code` both compute `t` here: both give the word of its
value, or `right` fails and `code` reverts. -/
def RightAgrees {p : PrimTy} (t : Option p.Denote) (right : WState → Option Nat)
    (code : List Evm.Instr) (ws : WState) (m : Evm.Machine) : Prop :=
  match t with
  | none => right ws = none ∧ Evm.run code m = .revert
  | some v => right ws = some (PrimTy.word p v) ∧
      Evm.run code m = .ok (m.push (ew (PrimTy.word p v))) 0

theorem RightAgrees.cast {p q : PrimTy} (h : p = q) {t : Option p.Denote}
    {right : WState → Option Nat} {code : List Evm.Instr} (ha : RightAgrees t right code ws m) :
    RightAgrees (h ▸ t : Option q.Denote) right code ws m := by
  subst h; exact ha

/-- The jump: a deciding left operand leaves its word and skips `right`; otherwise `right`
runs on the initial machine. -/
theorem short_code_run {op : BinOp} (hop : op = .and ∨ op = .or) (x : PrimTy.bool.Denote)
    {left : List Evm.Instr} (right : List Evm.Instr)
    (hl : Evm.run left m = .ok (m.push (ew (PrimTy.word .bool x))) 0) :
    Evm.run (Evm.Memory.binaryCode .bool op left right) m =
      match op.shortT x with
      | some r => .ok (m.push (ew (PrimTy.word (op.ret .bool) r))) 0
      | none => Evm.run right m := by
  rcases hop with rfl | rfl <;>
    simp only [Evm.Memory.binaryCode, List.append_assoc, Evm.run_append_ok hl] <;> cases x
  · exact Evm.exec_length ([.pop] ++ right) _
  · rfl
  · rfl
  · exact Evm.exec_length ([.pop] ++ right) _

/-- When the left operand does not decide, the result is the right operand. -/
theorem short_eval_right {op : BinOp} (hop : op = .and ∨ op = .or)
    (hacc : op.accepts .bool = true) {x : PrimTy.bool.Denote} (hx : op.shortT x = none)
    (y : PrimTy.bool.Denote) : ∃ r, op.evalT hacc x y = some r ∧
      PrimTy.word (op.ret .bool) r = PrimTy.word .bool y := by
  rcases hop with rfl | rfl <;> cases x <;>
    first | exact absurd hx (by decide) | exact ⟨y, by cases y <;> rfl, rfl⟩

/-- A deciding left operand: nothing is asked of `right` or `code`, and the assignment
succeeds. `dst` may alias `lhs`. -/
theorem local_short_decided (hl : LocalRel base env ws) (hm : SimB ws m) {op : BinOp}
    (hop : op = .and ∨ op = .or) (hacc : op.accepts .bool = true)
    (dst : Idx Γ (.val (op.ret .bool))) (lhs : Idx Γ (.val .bool)) {r : (op.ret .bool).Denote}
    (hx : op.shortT (TEnv.get lhs env) = some r)
    (right : WState → Option Nat) (code : List Evm.Instr) :
    ∃ ws' m', runLocalShort op hacc (Evm.lvl base dst) (Evm.lvl base lhs) right ws = some ws' ∧
      Evm.run (localShortCode op (Evm.lvl base dst) (Evm.lvl base lhs) code) m = .ok m' 0 ∧
      Assigned base (TEnv.set dst r env) (Evm.lvl base dst) ws ws' m m' := by
  have hc := short_code_run hop _ code (local_read_evm hl hm lhs)
  simp only [hx] at hc
  refine ⟨_, _, ?_, ?_, store_sim hl hm dst r⟩
  · simp only [runLocalShort, evalLocalShort, hl .bool lhs, decodeLocal_word, Option.bind_eq_bind,
      Option.bind_some, hx, Option.map_some]
  · rw [localShortCode]
    exact (Evm.run_append_ok hc).trans rfl

/-- The general rule. If the left operand decides, the assignment succeeds and the agreement
hypothesis is not used; otherwise it succeeds, or fails and reverts, with the right operand. -/
theorem local_short_assign (hl : LocalRel base env ws) (hm : SimB ws m) {op : BinOp}
    (hop : op = .and ∨ op = .or) (hacc : op.accepts .bool = true)
    (dst : Idx Γ (.val (op.ret .bool))) (lhs : Idx Γ (.val .bool))
    {t : Option PrimTy.bool.Denote} {right : WState → Option Nat} {code : List Evm.Instr}
    (ha : op.shortT (TEnv.get lhs env) = none → RightAgrees t right code ws m) :
    match evalShortT op hacc (TEnv.get lhs env) t with
    | none => runLocalShort op hacc (Evm.lvl base dst) (Evm.lvl base lhs) right ws = none ∧
        Evm.run (localShortCode op (Evm.lvl base dst) (Evm.lvl base lhs) code) m = .revert
    | some v => ∃ ws' m',
        runLocalShort op hacc (Evm.lvl base dst) (Evm.lvl base lhs) right ws = some ws' ∧
        Evm.run (localShortCode op (Evm.lvl base dst) (Evm.lvl base lhs) code) m = .ok m' 0 ∧
        Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  cases hx : op.shortT (TEnv.get lhs env) with
  | some r =>
    simp only [evalShortT, hx]
    exact local_short_decided hl hm hop hacc dst lhs hx right code
  | none =>
    have hc := short_code_run hop _ code (local_read_evm hl hm lhs)
    have hr := ha hx
    simp only [hx] at hc
    simp only [evalShortT, hx, runLocalShort, evalLocalShort, hl .bool lhs, decodeLocal_word,
      Option.bind_eq_bind, Option.bind_some, localShortCode]
    cases t with
    | none => exact ⟨by rw [hr.1]; rfl, Evm.run_append_revert (hc.trans hr.2)⟩
    | some y =>
      obtain ⟨r, he, hw⟩ := short_eval_right hop hacc hx y
      simp only [Option.bind_some, he]
      refine ⟨_, _, ?_, ?_, store_sim hl hm dst r⟩
      · rw [hr.1, Option.bind_some, evalLocalBin_word, he]; rfl
      · exact (Evm.run_append_ok (hc.trans hr.2)).trans (by rw [← hw]; rfl)

/-- The right operand is a Boolean local. `dst` may alias either operand. -/
theorem local_short_local_assign (hl : LocalRel base env ws) (hm : SimB ws m) {op : BinOp}
    (hop : op = .and ∨ op = .or) (hacc : op.accepts .bool = true)
    (dst : Idx Γ (.val (op.ret .bool))) (lhs rhs : Idx Γ (.val .bool)) :
    ∃ v ws' m', op.evalT hacc (TEnv.get lhs env) (TEnv.get rhs env) = some v ∧
      runLocalShort op hacc (Evm.lvl base dst) (Evm.lvl base lhs)
        (fun s => some (s.locals (Evm.lvl base rhs))) ws = some ws' ∧
      Evm.run (localShortCode op (Evm.lvl base dst) (Evm.lvl base lhs)
        [.mload (Evm.lvl base rhs)]) m = .ok m' 0 ∧
      Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  have h := local_short_assign hl hm hop hacc dst lhs (t := some (TEnv.get rhs env))
    (right := fun s => some (s.locals (Evm.lvl base rhs))) (code := [.mload (Evm.lvl base rhs)])
    fun _ => ⟨congrArg some (hl .bool rhs), local_read_evm hl hm rhs⟩
  have he : ∃ v, op.evalT hacc (TEnv.get lhs env) (TEnv.get rhs env) = some v ∧
      evalShortT op hacc (TEnv.get lhs env) (some (TEnv.get rhs env)) = some v := by
    generalize TEnv.get lhs env = x
    generalize TEnv.get rhs env = y
    rcases hop with rfl | rfl <;> cases x <;> cases y <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨v, he, hs⟩ := he
  rw [hs] at h
  obtain ⟨ws', m', h⟩ := h
  exact ⟨v, ws', m', he, h⟩

/-! ### A checked operation and a comparison as the right operand: `x op y cmp z` -/

def evalLocalBinCmp (p : PrimTy) (op cmp : BinOp) (hacc : op.accepts p = true)
    (hcmp : cmp.accepts (op.ret p) = true) (x y z : Nat) (ws : WState) : Option Nat :=
  (evalLocalBin p op hacc (ws.locals x) (ws.locals y)).bind fun r =>
    evalLocalBin (op.ret p) cmp hcmp r (ws.locals z)

def localBinCmpCode (p : PrimTy) (op cmp : BinOp) (x y z : Nat) : List Evm.Instr :=
  [.mload x, .mload y] ++ Evm.binTail p op ++ ([.mload z] ++ Evm.binTail (op.ret p) cmp)

theorem local_bin_cmp_agrees (hl : LocalRel base env ws) (hm : SimB ws m) {p : PrimTy}
    {op cmp : BinOp} (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (hcop : Evm.binInFrag cmp (op.ret p) = true)
    (hcand : cmp ≠ .and) (hcor : cmp ≠ .or) (hcmp : cmp.accepts (op.ret p) = true)
    (x y : Idx Γ (.val p)) (z : Idx Γ (.val (op.ret p))) :
    RightAgrees ((op.evalT hacc (TEnv.get x env) (TEnv.get y env)).bind fun r =>
        cmp.evalT hcmp r (TEnv.get z env))
      (evalLocalBinCmp p op cmp hacc hcmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z))
      (localBinCmpCode p op cmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z)) ws m := by
  have ht := local_bin_tail hop hand hor hacc (TEnv.get x env) (TEnv.get y env) m
  have hload : Evm.run [.mload (Evm.lvl base x), .mload (Evm.lvl base y)] m =
      .ok { m with stack := (ew (PrimTy.word p (TEnv.get y env)) ::
        ew (PrimTy.word p (TEnv.get x env)) :: m.stack) } 0 := by
    rw [← hl p x, ← hl p y, ← hm.locals, ← hm.locals]; rfl
  have hw : evalLocalBinCmp p op cmp hacc hcmp (Evm.lvl base x) (Evm.lvl base y)
      (Evm.lvl base z) ws = ((op.evalT hacc (TEnv.get x env) (TEnv.get y env)).bind fun r =>
        cmp.evalT hcmp r (TEnv.get z env)).map (PrimTy.word (cmp.ret (op.ret p))) := by
    simp only [evalLocalBinCmp, hl p x, hl p y, hl _ z, evalLocalBin_word]
    cases op.evalT hacc (TEnv.get x env) (TEnv.get y env) with
    | none => rfl
    | some r => exact evalLocalBin_word _ cmp hcmp r _
  rw [evalLocalBin_word] at ht
  cases hv : op.evalT hacc (TEnv.get x env) (TEnv.get y env) with
  | none =>
    simp only [hv, Option.map_none] at ht
    refine ⟨by rw [hw, hv]; rfl, ?_⟩
    rw [localBinCmpCode, List.append_assoc, Evm.run_append_ok hload]
    exact Evm.run_append_revert ht
  | some r =>
    simp only [hv, Option.map_some] at ht
    have hz : Evm.run [.mload (Evm.lvl base z)] (m.push (ew (PrimTy.word (op.ret p) r))) =
        .ok { m with stack := (ew (PrimTy.word (op.ret p) (TEnv.get z env)) ::
          ew (PrimTy.word (op.ret p) r) :: m.stack) } 0 := by
      rw [← hl _ z, ← hm.locals]; rfl
    have hc := local_bin_tail hcop hcand hcor hcmp r (TEnv.get z env) m
    rw [evalLocalBin_word] at hc
    have hrun : Evm.run (localBinCmpCode p op cmp (Evm.lvl base x) (Evm.lvl base y)
        (Evm.lvl base z)) m = Evm.run (Evm.binTail (op.ret p) cmp)
          { m with stack := (ew (PrimTy.word (op.ret p) (TEnv.get z env)) ::
            ew (PrimTy.word (op.ret p) r) :: m.stack) } := by
      rw [localBinCmpCode, List.append_assoc, Evm.run_append_ok hload, Evm.run_append_ok ht,
        Evm.run_append_ok hz]
    rw [hv] at hw
    simp only [Option.bind_some] at hw ⊢
    cases hb : cmp.evalT hcmp r (TEnv.get z env) with
    | none => simp only [hb, Option.map_none] at hc hw; exact ⟨hw, hrun.trans hc⟩
    | some b => simp only [hb, Option.map_some] at hc hw; exact ⟨hw, hrun.trans hc⟩

/-- `dst = lhs sc (x op y cmp z)`, with `sc` one of `&&`, `||`: a failing `x op y` reverts
only when `lhs` does not decide. -/
theorem local_short_bin_cmp_assign (hl : LocalRel base env ws) (hm : SimB ws m) {sc : BinOp}
    (hsc : sc = .and ∨ sc = .or) (hscc : sc.accepts .bool = true)
    (dst : Idx Γ (.val (sc.ret .bool))) (lhs : Idx Γ (.val .bool)) {p : PrimTy}
    {op cmp : BinOp} (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (hcop : Evm.binInFrag cmp (op.ret p) = true)
    (hcand : cmp ≠ .and) (hcor : cmp ≠ .or) (hcmp : cmp.accepts (op.ret p) = true)
    (hb : cmp.ret (op.ret p) = .bool)
    (x y : Idx Γ (.val p)) (z : Idx Γ (.val (op.ret p))) :
    match evalShortT sc hscc (TEnv.get lhs env)
      (hb ▸ (op.evalT hacc (TEnv.get x env) (TEnv.get y env)).bind fun r =>
        cmp.evalT hcmp r (TEnv.get z env)) with
    | none => runLocalShort sc hscc (Evm.lvl base dst) (Evm.lvl base lhs)
          (evalLocalBinCmp p op cmp hacc hcmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z))
          ws = none ∧
        Evm.run (localShortCode sc (Evm.lvl base dst) (Evm.lvl base lhs)
          (localBinCmpCode p op cmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z))) m = .revert
    | some v => ∃ ws' m', runLocalShort sc hscc (Evm.lvl base dst) (Evm.lvl base lhs)
          (evalLocalBinCmp p op cmp hacc hcmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z))
          ws = some ws' ∧
        Evm.run (localShortCode sc (Evm.lvl base dst) (Evm.lvl base lhs)
          (localBinCmpCode p op cmp (Evm.lvl base x) (Evm.lvl base y) (Evm.lvl base z))) m =
          .ok m' 0 ∧
        Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' :=
  local_short_assign hl hm hsc hscc dst lhs fun _ =>
    (local_bin_cmp_agrees hl hm hop hand hor hacc hcop hcand hcor hcmp x y z).cast hb

/-! ### Negation -/

def evalLocalNot (a : Nat) : Option Nat := do
  let x ← decodeLocal .bool a
  (UnOp.not.evalT rfl x).map (PrimTy.word .bool)

def runLocalNot (dst src : Nat) (ws : WState) : Option WState :=
  (evalLocalNot (ws.locals src)).map fun r =>
    { ws with locals := fun x => if x = dst then r else ws.locals x }

def localNotCode (dst src : Nat) : List Evm.Instr :=
  Evm.Memory.unaryCode .not [.mload src] ++ [.mstore dst]

/-- `dst = !src`, which never fails. `src` may alias `dst`. -/
theorem local_not_assign (hl : LocalRel base env ws) (hm : SimB ws m)
    (dst src : Idx Γ (.val .bool)) :
    ∃ v ws' m', UnOp.not.evalT rfl (TEnv.get src env) = some v ∧
      runLocalNot (Evm.lvl base dst) (Evm.lvl base src) ws = some ws' ∧
      Evm.run (localNotCode (Evm.lvl base dst) (Evm.lvl base src)) m = .ok m' 0 ∧
      Assigned base (TEnv.set dst v env) (Evm.lvl base dst) ws ws' m m' := by
  have hload := local_read_evm hl hm src
  have hc : Evm.run (Evm.Memory.unaryCode .not [.mload (Evm.lvl base src)]) m =
      .ok (m.push (ew (PrimTy.word .bool (!TEnv.get src env : Bool)))) 0 := by
    rw [Evm.Memory.unaryCode]
    refine (Evm.run_append_ok hload).trans ?_
    generalize TEnv.get src env = x
    cases x <;> rfl
  refine ⟨(!TEnv.get src env : Bool), _, _, rfl, ?_, ?_, store_sim hl hm dst _⟩
  · simp only [runLocalNot, evalLocalNot, hl .bool src, decodeLocal_word]; rfl
  · rw [localNotCode]; exact (Evm.run_append_ok hc).trans rfl

end Solidity.WordLevel
