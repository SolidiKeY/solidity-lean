import Solidity.Examples.Benchmark.Algorithms.LinearSearch
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of linear search

`find` and `findGuarded` of `Examples/Benchmark/Algorithms/LinearSearch.lean`. Both return the
first index of `xs` holding `key`, or `xs.length` (`find_run`, `findGuarded_run`), so they agree
on every array and key (`find_eq_findGuarded`), and the port's three `ensures` hold.

**Exhaustion.** The diamond of a `TotalSpec` accepts an exhausted run. Here none is: the run
theorems give the final state itself, by induction on the turns that remain (`search_loop`).

**`requires`.** A state of the model may leave the parameter `xs` unset, which no Solidity caller
does; both functions then revert at `xs.length`. So `requires true` is refuted (`true_not_total`)
and `requires` is the port's own premise, `xs` set (`Fml.refInputs`). At the box `requires true`
holds (`TotalSpec.boxTrue`).

**Frame.** The run theorems give the caller's state with the result pushed: storage, heap, ledger
and environment kept. The frame formula says that the ledger is kept: the contract declares no
state variable to compare, and a formula has no snapshot of the heap.
-/

namespace Solidity.Examples.TotalSpecs.LinearSearch

open Solidity.Examples.Benchmark.Algorithms.LinearSearch
open scoped Scoped
open Semantics (lookupBy)
local instance : InContract := ⟨LinearSearch⟩

/-- The type `uint[]`. -/
abbrev Arr : RefTy := .array (.prim .uint)
/-- The parameters `xs` and `key`, the last one first. -/
abbrev Ps : Ctx := [.val .uint, .mem Arr]
/-- The frame of an `ensures`: the result, the snapshots, the parameters. -/
abbrev Es : Ctx := .val .uint :: .oldNet :: .old :: Ps

/-- The calls the elaborated callees are taken from. -/
def findCall : Fml LinearSearch Ps :=
  cdlIn![uint[] memory xs, uint key]{ [ uint z = find(xs, key); ] true }
def guardedCall : Fml LinearSearch Ps :=
  cdlIn![uint[] memory xs, uint key]{ [ uint z = findGuarded(xs, key); ] true }

/-! ## The first index -/

/-- The elements of a memory array. -/
def elems {H : HTy} (hp : Heap H) (r : HRef H Arr) : List PrimTy.uint.Denote :=
  MObj.elems .dyn (hp.get r)
/-- The first index of `l` holding `key`, or the length of `l`. -/
def first (l : List PrimTy.uint.Denote) (key : PrimTy.uint.Denote) : Nat :=
  l.findIdx fun x => x.1 == key.1

section Search
variable {H : HTy} (hp : Heap H) (r : HRef H Arr) (key : PrimTy.uint.Denote)

theorem first_lt : first (elems hp r) key < 2 ^ 256 :=
  Nat.lt_of_le_of_lt List.findIdx_le_length (hp.len_dyn_lt r)

/-- `first` of a memory array, a `uint`: what both functions return. -/
def firstU : PrimTy.uint.Denote := Solidity.lenU (first (elems hp r) key) (first_lt hp r key)
theorem firstU_le : (firstU hp r key).1 ≤ (hp.lenU r).1 := Int.ofNat_le.2 List.findIdx_le_length

variable {hp r key}

/-- Below the first index no element is `key`. -/
theorem index_before {i : PrimTy.uint.Denote} (h : i.1 < (firstU hp r key).1) :
    ∃ x : PrimTy.uint.Denote, hp.index r .dyn i = some x ∧ x.1 ≠ key.1 := by
  have h' : i.1.toNat < first (elems hp r) key := (Int.toNat_lt (CloseS.uintRange i).1).2 h
  have hl := Nat.lt_of_lt_of_le h' List.findIdx_le_length
  exact ⟨(elems hp r)[i.1.toNat], List.getElem?_eq_getElem hl,
    by simpa using List.not_of_lt_findIdx h'⟩
/-- At the first index, if it is not the length, the element is `key`. -/
theorem index_first (h : (firstU hp r key).1 < (hp.lenU r).1) :
    ∃ x : PrimTy.uint.Denote, hp.index r .dyn (firstU hp r key) = some x ∧ x.1 = key.1 :=
  have hl : first (elems hp r) key < (elems hp r).length := Int.ofNat_lt.1 h
  ⟨(elems hp r)[first (elems hp r) key], List.getElem?_eq_getElem hl,
    by simpa using List.findIdx_getElem (w := hl)⟩
end Search

/-! ## Runs, a statement at a time -/

section Steps
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}

theorem cons_run {τ : State C Γ₁} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (h : Stmt.runSt σ s = .ok τ) : Prog.runSt σ (.cons s P) = Prog.runSt τ P := by
  rw [Prog.runSt_cons, h]; rfl

theorem ite_run {c : Val C Γ .bool} {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} {b : Bool}
    (h : c.evalT σ = .ok b) : Stmt.runSt σ (.ite c t e) =
      if boolT b then (Prog.runSt σ t).map (State.drop t.ext)
      else (Prog.runSt σ e).map (State.drop e.ext) := by
  rw [Stmt.runSt_ite, h]; rfl
theorem and_run {a b : Val C Γ .bool} {v w : Bool} {h : BinOp.accepts .and .bool = true}
    {hq : PrimTy.bool = BinOp.ret .and .bool} (ha : a.evalT σ = .ok v)
    (hb : v = true → b.evalT σ = .ok w) : (Val.binop .and h hq a b).evalT σ = .ok (v && w) := by
  show ((a.evalT σ).bind _ : TRes Bool) = _
  rw [ha]
  cases v with
  | false => rfl
  | true => show ((b.evalT σ).bind _ : TRes Bool) = _; rw [hb rfl]; rfl
theorem loop_next {a : LoopAnn C Γ} {c : Val C Γ .bool} {body : Prog C Γ Γ₁} {τ : State C Γ}
    (hc : c.evalT σ = .ok true) (hb : (Prog.runSt σ body).map (State.drop body.ext) = .ok τ) :
    Stmt.runSt σ (.loop a c body) = Stmt.runSt τ (.loop a c body) := by
  rw [Stmt.runSt_loop_unfold, hc, hb]; rfl
theorem loop_exit {a : LoopAnn C Γ} {c : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (hc : c.evalT σ = .ok false) : Stmt.runSt σ (.loop a c body) = .ok σ := by
  rw [Stmt.runSt_loop_unfold, hc]; rfl

/-- A loop whose turn at an index `i` with `xs[i] ≠ key` steps `head i` to `head (i + 1)` runs from
`head 0` as from `head` of the first index, by induction on the number `n` of turns that remain. -/
theorem search_loop {H : HTy} {hp : Heap H} {r : HRef H Arr} {key : PrimTy.uint.Denote}
    {a : LoopAnn C Γ} {c : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (head : PrimTy.uint.Denote → State C Γ)
    (turn : ∀ i j x : PrimTy.uint.Denote, hp.index r .dyn i = some x → x.1 ≠ key.1 →
      i.1 < (hp.lenU r).1 → PrimTy.uint.ofInt? (i.1 + 1) = some j → c.evalT (head i) = .ok true ∧
        (Prog.runSt (head i) body).map (State.drop body.ext) = .ok (head j)) :
    Stmt.runSt (head (PrimTy.dflt .uint)) (.loop a c body) =
      Stmt.runSt (head (firstU hp r key)) (.loop a c body) := by
  have go : ∀ (n : Nat) (i : PrimTy.uint.Denote), i.1 + n = (firstU hp r key).1 →
      Stmt.runSt (head i) (.loop a c body) =
        Stmt.runSt (head (firstU hp r key)) (.loop a c body) := by
    intro n; induction n with
    | zero => intro i h; rw [show i = _ from Subtype.ext ((Int.add_zero _).symm.trans h)]
    | succ n ih =>
      intro i h
      have hi : i.1 < (firstU hp r key).1 := by omega
      obtain ⟨x, hx, hne⟩ := index_before hi
      have h₀ := CloseS.uintRange i
      have h₁ := CloseS.uintRange (firstU hp r key)
      have t := turn i ⟨i.1 + 1, CloseS.inRange_uint_of (by omega) (by omega)⟩ x hx hne
        (Int.lt_of_lt_of_le hi (firstU_le hp r key)) (dif_pos _)
      exact (loop_next t.1 t.2).trans (ih _ (by show i.1 + 1 + (n : Int) = _; omega))
  exact go (first (elems hp r) key) _ (Int.zero_add _)

theorem run_drop {body : Prog C Γ Γ₁} {τ : State C Γ₁} (e : Ext Γ₂ Γ₁)
    (h : Prog.runSt σ body = .ok τ) :
    (Prog.run σ body).map (fun o => o.st.drop e) = .ok (τ.drop e) := by
  revert h; unfold Prog.runSt
  cases Prog.run σ body with
  | error => exact nofun
  | ok o => intro h; cases h; rfl
theorem run_error {body : Prog C Γ Γ₁} {e : THalt} (h : Prog.runSt σ body = .error e) :
    Prog.run σ body = .error e := by
  revert h; unfold Prog.runSt
  cases Prog.run σ body with
  | error => intro h; cases h; rfl
  | ok o => exact nofun
/-- `i++;` of a `uint` local, in range. -/
theorem inc_run {i : Idx Γ (.val .uint)} {j : PrimTy.uint.Denote} {h : PrimTy.uint.isNumeric = true}
    (hj : PrimTy.uint.ofInt? ((TEnv.get i σ.env : PrimTy.uint.Denote).1 + 1) = some j) :
    Stmt.runSt σ (.incDec .postInc h (.local i)) = .ok (σ.setLocal i j) := by
  show Except.map _ (((((TRes.ofOpt (PrimTy.uint.ofInt?
    ((TEnv.get i σ.env : PrimTy.uint.Denote).1 + 1))).bind _ : TRes _)).bind _ : TRes _)) = _
  rw [hj]; rfl
end Steps

/-! ## Both functions -/

/-- What a call of a function on `(xs, key)` leaves in the callee's frame: the body, entered as the
call enters it, its own locals popped (`FunContract`'s run). -/
def outcome {Γ Γ' Γf : Ctx} (ret : CallRet Γ [.val .uint] Γ')
    (body : Prog LinearSearch ([.val .uint] ++ Ps) Γf) (σ : State LinearSearch Ps) :
    TRes (State LinearSearch (.val .uint :: Ps)) :=
  (Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext

/-- **A body searches**: with `xs` set it ends, the state it was entered in with the first index
holding `key`, or the length, as its result; with `xs` unset (no Solidity caller passes that) it
reverts at the read of `xs.length`. -/
structure Searches {Γ Γ' Γf : Ctx} (ret : CallRet Γ [.val .uint] Γ')
    (body : Prog LinearSearch ([.val .uint] ++ Ps) Γf) : Prop where
  returns : ∀ (σ : State LinearSearch Ps) (r : HRef σ.H Arr), σ.env.2.1 = some r →
    outcome ret body σ = .ok (σ.push (t := .val .uint) (firstU σ.heap r σ.env.1))
  unset : ∀ σ : State LinearSearch Ps, σ.env.2.1 = none →
    Prog.run (ret.enterT σ).st body = .error .revert

/-- **`find`** returns the first index holding `key`, or the length. The lowered loop
`while (!ret && i < xs.length) { if (xs[i] == key) { result = i; ret = true; } if (!ret) { i++; } }`
is followed by `if (ret) { } else { result = xs.length; }`. -/
theorem find_run : Searches (call_part% 1 findCall) (call_part% 2 findCall) := by
  refine ⟨fun σ r h => ?_, fun σ h => ?_⟩ <;>
    obtain ⟨st, H, hp, ⟨key, xs, ⟨⟩⟩, nt, sb, tx⟩ := σ
  case refine_2 =>
    obtain rfl : xs = none := h
    refine run_error ((cons_run rfl).trans ((cons_run rfl).trans ?_))
    rw [Prog.runSt_cons, Stmt.runSt_loop_unfold]; rfl
  change HRef H Arr at r
  obtain rfl : xs = some r := h
  let head (b : Bool) (i z : PrimTy.uint.Denote) :
      State LinearSearch (.val .bool :: .val .uint :: .val .uint :: Ps) :=
    ⟨st, H, hp, (b, i, z, key, some r, ()), nt, sb, tx⟩
  let z : PrimTy.uint.Denote := PrimTy.dflt .uint
  refine run_drop (τ := head (decide ((firstU hp r key).1 < (hp.lenU r).1)) (firstU hp r key)
    (firstU hp r key)) _ ((cons_run rfl).trans
      ((cons_run (τ := head false (PrimTy.dflt .uint) z) rfl).trans ?_))
  rw [Prog.runSt_cons, search_loop (hp := hp) (r := r) (key := key) (head false · z)
    fun i j x hx hne hi hj => ⟨?cond, ?turn⟩]
  case cond => exact congrArg Except.ok (decide_eq_true hi)
  case turn =>
    rw [Prog.runSt_cons, ite_run (b := false) (by
      show ((TRes.ofOpt (hp.index r .dyn i)).bind fun x : PrimTy.uint.Denote => _) = _
      rw [hx]; exact congrArg Except.ok (decide_eq_false hne))]
    show Except.map _ (Prog.runSt (head false i z) (.cons _ .nil)) = _
    rw [Prog.runSt_cons, ite_run (b := true) rfl]
    show Except.map _ (Except.bind (Except.map _ (Prog.runSt (head false i z) _)) _) = _
    rw [Prog.runSt_cons, inc_run (σ := head false i z) (i := .there .here) hj]; rfl
  by_cases hf : (firstU hp r key).1 < (hp.lenU r).1
  · obtain ⟨x, hx, hk⟩ := index_first hf
    rw [decide_eq_true hf, loop_next (τ := head true (firstU hp r key) (firstU hp r key))
      ?cond ?hit, loop_exit rfl]
    case cond => exact congrArg Except.ok (decide_eq_true hf)
    case hit =>
      rw [Prog.runSt_cons, ite_run (b := true) (by
        show ((TRes.ofOpt (hp.index r .dyn (firstU hp r key))).bind
          fun x : PrimTy.uint.Denote => _) = _
        rw [hx]; exact congrArg Except.ok (decide_eq_true hk))]
      rfl
    rfl
  · have e : firstU hp r key = hp.lenU r :=
      Subtype.ext (Int.le_antisymm (firstU_le hp r key) (Int.not_lt.1 hf))
    rw [decide_eq_false hf, loop_exit ?cond, e]
    case cond => exact congrArg Except.ok (decide_eq_false hf)
    rfl

/-- **`findGuarded`** returns the first index holding `key`, or the length. -/
theorem findGuarded_run : Searches (call_part% 1 guardedCall) (call_part% 2 guardedCall) := by
  refine ⟨fun σ r h => ?_, fun σ h => ?_⟩ <;>
    obtain ⟨st, H, hp, ⟨key, xs, ⟨⟩⟩, nt, sb, tx⟩ := σ
  case refine_2 =>
    obtain rfl : xs = none := h
    refine run_error ((cons_run rfl).trans ?_)
    rw [Prog.runSt_cons, Stmt.runSt_loop_unfold]; rfl
  change HRef H Arr at r
  obtain rfl : xs = some r := h
  let head (i z : PrimTy.uint.Denote) : State LinearSearch (.val .uint :: .val .uint :: Ps) :=
    ⟨st, H, hp, (i, z, key, some r, ()), nt, sb, tx⟩
  let z : PrimTy.uint.Denote := PrimTy.dflt .uint
  refine run_drop (τ := head (firstU hp r key) (firstU hp r key)) _
    ((cons_run (τ := head (PrimTy.dflt .uint) z) rfl).trans ?_)
  rw [Prog.runSt_cons, search_loop (hp := hp) (r := r) (key := key) (head · z)
    (fun i j x hx hne hi hj => ⟨?cond, ?turn⟩), loop_exit ?stop]
  case cond =>
    refine and_run (v := true) (w := true) (congrArg Except.ok (decide_eq_true hi)) fun _ => ?_
    show ((TRes.ofOpt (hp.index r .dyn i)).bind fun x : PrimTy.uint.Denote => _) = _
    rw [hx]; exact congrArg (Except.ok <| !·) (decide_eq_false hne)
  case turn =>
    show Except.map _ (Prog.runSt (head i z) _) = .ok (head j z)
    rw [Prog.runSt_cons, inc_run (σ := head i z) (i := .here) hj]; rfl
  case stop =>
    by_cases hf : (firstU hp r key).1 < (hp.lenU r).1
    · refine and_run (v := true) (w := false) (congrArg Except.ok (decide_eq_true hf)) fun _ => ?_
      obtain ⟨x, hx, hk⟩ := index_first hf
      show ((TRes.ofOpt (hp.index r .dyn (firstU hp r key))).bind
        fun x : PrimTy.uint.Denote => _) = _
      rw [hx]; exact congrArg (Except.ok <| !·) (decide_eq_true hk)
    · exact and_run (v := false) (w := false) (congrArg Except.ok (decide_eq_false hf)) nofun
  rfl

/-- **Both functions agree**: from every state they end in the same state, the same result
included, or both revert (`xs` unset). -/
theorem find_eq_findGuarded (σ : State LinearSearch Ps) :
    outcome (call_part% 1 findCall) (call_part% 2 findCall) σ =
      outcome (call_part% 1 guardedCall) (call_part% 2 guardedCall) σ := by
  cases h : σ.env.2.1 with
  | none => unfold outcome; rw [find_run.unset σ h, findGuarded_run.unset σ h]; rfl
  | some r => exact (find_run.returns σ r h).trans (findGuarded_run.returns σ r h).symm

/-! ## The clauses, at any frame that holds `xs`, `key` and the result -/

section Clauses
variable {C : Contract} {Γ : Ctx} (x : Idx Γ (.mem Arr)) (k i : Idx Γ (.val .uint))

/-- `xs.length`. -/
abbrev lenOf : Val C Γ .uint := .mlen (.var x rfl) rfl
/-- `xs[i]`. -/
abbrev readAt : Val C Γ .uint := .readMem (.index .dyn (.var x rfl) (.simple (.local i)))
/-- `\result <= xs.length`. -/
abbrev clause₁ : Fml C Γ :=
  .isBool (Val.binop (p := .uint) .le rfl rfl (.simple (.local i)) (lenOf x)).lower true
/-- `\result < xs.length -> xs[\result] == key`. -/
abbrev clause₂ : Fml C Γ :=
  .imp (.isBool (Val.binop (p := .uint) .lt rfl rfl (.simple (.local i)) (lenOf x)).lower true)
    (.eq (readAt x i).lower (.pvV k))
/-- `\forall uint j; j < \result -> xs[j] != key`. -/
abbrev clause₃ : Fml C Γ :=
  .all (.user "j") .uint (.imp (.isBool (Val.binop (p := .uint) .lt rfl rfl
    (.simple (.local .here)) (.simple (.local i.there))).lower true)
      (.not (.eq (readAt x.there .here).lower (.pvV k.there))))

variable (σ : State C Γ) {x} {r : HRef σ.H Arr} (h : TEnv.get x σ.env = some r)

/-- A comparison as a clause reads it. -/
theorem cmp_iff {c : Val C Γ .bool} {p : Prop} [Decidable p] (e : c.evalT σ = .ok (decide p)) :
    holds σ (.isBool c.lower true) ↔ p :=
  (holds_eq_of_eval (Val.lower_eval_ok c σ e) rfl).trans decide_eq_true_iff

include h
theorem len_run : (lenOf x).evalT σ = .ok (σ.heap.lenU r) := by
  show ((MPath.mvalT σ (.var x rfl)).bind _ : TRes _) = _
  unfold MPath.mvalT; rw [h]; rfl
/-- `xs[i]` as a clause reads it: the element, or nothing out of bounds. -/
theorem read_eval : (readAt x i).lower.eval σ = σ.heap.index r .dyn (TEnv.get i σ.env) := by
  have a := Val.lower_evalT σ (readAt x i)
  have e : (readAt x i).evalT σ = TRes.ofOpt (σ.heap.index r .dyn (TEnv.get i σ.env)) := by
    show (((MPath.mvalT σ (.var x rfl)).bind _ : TRes _).bind _ : TRes _) = _
    unfold MPath.mvalT; rw [h]; rfl
  rw [e] at a
  revert a
  cases σ.heap.index r .dyn (TEnv.get i σ.env) <;> exact fun a => a

theorem clause₁_iff : holds σ (clause₁ x i) ↔
    (TEnv.get i σ.env : PrimTy.uint.Denote).1 ≤ (σ.heap.lenU r).1 :=
  cmp_iff σ (by show ((lenOf x).evalT σ).bind _ = _; rw [len_run σ h]; rfl)
theorem clause₂_iff : holds σ (clause₂ x k i) ↔
    ((TEnv.get i σ.env : PrimTy.uint.Denote).1 < (σ.heap.lenU r).1 →
      σ.heap.index r .dyn (TEnv.get i σ.env) = some (TEnv.get k σ.env)) :=
  imp_congr (cmp_iff σ (by show ((lenOf x).evalT σ).bind _ = _; rw [len_run σ h]; rfl))
    (Iff.of_eq (congrArg (· = _) (read_eval i σ h)))
theorem clause₃_iff : holds σ (clause₃ x k i) ↔
    ∀ j : PrimTy.uint.Denote, j.1 < (TEnv.get i σ.env : PrimTy.uint.Denote).1 →
      σ.heap.index r .dyn j ≠ some (TEnv.get k σ.env) :=
  forall_congr' fun j => imp_congr (cmp_iff (σ.push (t := .val .uint) j) rfl)
    (not_congr (Iff.of_eq (congrArg (· = _)
      (read_eval (x := x.there) .here (σ.push (t := .val .uint) j) h))))
/-- What both functions return satisfies the three clauses. -/
theorem clauses_first (hi : TEnv.get i σ.env = firstU σ.heap r (TEnv.get k σ.env)) :
    holds σ (.and (clause₁ x i) (.and (clause₂ x k i) (clause₃ x k i))) := by
  refine ⟨(clause₁_iff i σ h).2 ?_, (clause₂_iff k i σ h).2 ?_, (clause₃_iff k i σ h).2 ?_⟩ <;>
    rw [hi]
  · exact firstU_le ..
  · intro hf
    obtain ⟨x, hx, hk⟩ := index_first hf
    rw [hx, Subtype.ext hk]
  · intro j hj e
    obtain ⟨x, hx, hne⟩ := index_before hj
    exact hne (congrArg Subtype.val (Option.some.inj (hx.symm.trans e)))
end Clauses

/-! ## The total specifications -/

/-- `requires`: `xs` is set, the port's premise on its inputs (`Fml.refInputs`). -/
abbrev req : Fml LinearSearch Ps := Fml.refInputs LinearSearch Ps
/-- The port's three `ensures`: `\result <= xs.length`, -/
abbrev ens₁ : Fml LinearSearch Es :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{ res <= xs.length }
/-- `\result < xs.length -> xs[\result] == key`, and -/
abbrev ens₂ : Fml LinearSearch Es :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{ res < xs.length → xs[res] = key }
/-- `\forall uint j; j < \result -> xs[j] != key`. -/
abbrev ens₃ : Fml LinearSearch Es :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{ ∀ uint j; (j < res → xs[j] != key) }
/-- The ledger is kept. -/
abbrev frame : Fml LinearSearch Es :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{ ∀ uint a; net(a) = net(oldNet, a) }
/-- `xs` and `key` in the frame of an `ensures`. -/
abbrev xsE : Idx Es (.mem Arr) := .there (.there (.there (.there .here)))
abbrev keyE : Idx Es (.val .uint) := .there (.there (.there .here))

theorem req_iff (σ : State LinearSearch Ps) : holds σ req ↔ ∃ r, σ.env.2.1 = some r := by
  obtain ⟨st, H, hp, ⟨key, xs, ⟨⟩⟩, nt, sb, tx⟩ := σ
  cases xs with
  | none => exact ⟨fun h => (h.of_none rfl).elim nofun nofun, nofun⟩
  | some r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => Upd.afterT_intro nofun fun _ _ _ => trivial⟩

section Totals
variable {Γ Γ' Γf : Ctx} {ret : CallRet Γ [.val .uint] Γ'}
  {body : Prog LinearSearch ([.val .uint] ++ Ps) Γf}

/-- A body that searches meets the port's three `ensures`, and keeps the ledger. -/
theorem Searches.total (h : Searches ret body) :
    TotalSpec ret body req (.and ens₁ (.and ens₂ ens₃)) frame := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨r, hr⟩ := (req_iff σ).1 hσ
    show Modality.diamond.afterRunTR _ (outcome ret body σ)
    rw [h.returns σ r hr]
    refine ⟨⟨clauses_first (x := xsE) keyE .here (State.withOlds [.val .uint] σ.net σ.storage
      (σ.push (t := .val .uint) (firstU σ.heap r σ.env.1))) (r := r) hr rfl, fun a => ?_⟩, nofun⟩
    exact (holds_eq_of_eval (p := .bool)
      (x := decide ((lookupBy a σ.net).getD 0 = (lookupBy a σ.net).getD 0)) (y := true) rfl rfl).2
      (decide_eq_true rfl)
  · refine ⟨.revert, h.unset σ ?_, .inl rfl⟩
    cases e : σ.env.2.1 with
    | none => rfl
    | some r => exact absurd ((req_iff σ).2 ⟨r, e⟩) hσ
/-- With `requires true` it has no total specification: with `xs` unset it reverts. -/
theorem Searches.not_total_true (h : Searches ret body) (ens frame : Fml LinearSearch Es) :
    ¬ TotalSpec ret body .tt ens frame :=
  TotalSpec.not_of_reverts ((State.init _).withEnv (Γ := []) (PrimTy.dflt .uint, none, ()))
    trivial ⟨.revert, h.unset _ rfl, .inl rfl⟩

/-- A call of a function that searches: the caller's state, the first index in its result. -/
theorem Searches.call (h : Searches ret body) {f : Name} {args : Args LinearSearch Γ Ps}
    {σ : State LinearSearch Γ} {a : TEnv LinearSearch σ.H Ps} {r : HRef σ.H Arr}
    (ha : args.evalT σ = .ok a) (hr : a.2.1 = some r) :
    Stmt.runSt σ (.call f args ret body) =
      .ok (σ.withEnv (ret.leaveT σ.env (firstU σ.heap r a.1, ()))) := by
  have hs := h.returns (σ.withEnv a) r hr
  show (TRun.call args ret body.ext body.runR σ).map _ = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map _ = _
  unfold outcome at hs; unfold TRun.callFrom
  revert hs
  show (Except.map _ (body.runR _) = _ → _)
  cases body.runR (ret.enterT (σ.withEnv a)).st with
  | error => exact nofun
  | ok o =>
    intro hs
    obtain ⟨⟨st, H', hp, env, nt, sb, tx⟩, ext⟩ := o
    obtain ⟨st₀, H₀, hp₀, env₀, nt₀, sb₀, tx₀⟩ := σ
    replace hs := Except.ok.inj hs
    simp only [State.drop, State.push, State.withEnv, State.mk.injEq] at hs
    obtain ⟨rfl, rfl, hh, he, rfl, rfl, rfl⟩ := hs
    cases hh
    replace he := eq_of_heq he
    show Except.ok (State.withEnv (⟨st, H', hp, env, nt, sb, tx⟩ : State LinearSearch Γf)
      (ret.leaveT (TEnv.wk _ Γ env₀) (TEnv.take [.val .uint] (TEnv.drop body.ext env)))) = _
    rw [he, TEnv.wk_self]; rfl
end Totals

/-- **`find`, total**: with `xs` set it returns, with the port's three `ensures`. -/
theorem find_total : TotalSpec (call_part% 1 findCall) (call_part% 2 findCall)
    req (.and ens₁ (.and ens₂ ens₃)) frame := find_run.total
/-- **`findGuarded`, total**: the same specification. -/
theorem findGuarded_total : TotalSpec (call_part% 1 guardedCall) (call_part% 2 guardedCall)
    req (.and ens₁ (.and ens₂ ens₃)) frame := findGuarded_run.total
/-- **Counterexample**: `requires true` is false for both, whatever `ensures` and frame. -/
theorem true_not_total (ens frame : Fml LinearSearch Es) :
    ¬ TotalSpec (call_part% 1 findCall) (call_part% 2 findCall) .tt ens frame ∧
    ¬ TotalSpec (call_part% 1 guardedCall) (call_part% 2 guardedCall) .tt ens frame :=
  ⟨find_run.not_total_true ens frame, findGuarded_run.not_total_true ens frame⟩

/-- The port's `correctnessTarget`, which it leaves unknown, is valid. -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  intro σ xs key hpre
  cases xs with
  | none => exact absurd hpre.1 fun h => (Upd.afterT.of_none h rfl).elim nofun nofun
  | some r =>
    have call {Γ : Ctx} : Searches (.rets (Γ := Γ) (.snoc .nil .uint (.fresh "se" 5)))
        (call_part% 2 findCall) := ⟨find_run.returns, find_run.unset⟩
    refine (holds_modal_iff _ _ _ _).2 ?_
    rw [cons_run rfl, cons_run rfl, cons_run rfl]
    erw [cons_run (call.call (r := r) (a := (key, some r, ()))
      (σ := ((((σ.push (t := .mem Arr) (some r)).push (t := .val .uint) key).push (t := .val .uint)
        (PrimTy.dflt .uint)).push (t := .mem Arr) (some r)).push (t := .val .uint) key) rfl rfl)]
    refine And.intro (clauses_first (x := .there (.there (.there (.there (.there .here)))))
      (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
      (((((((σ.push (t := .mem Arr) (some r)).push (t := .val .uint) key).push (t := .val .uint)
        (firstU σ.heap r key)).push (t := .mem Arr) (some r)).push (t := .val .uint) key)).push
          (t := .val .uint) (firstU σ.heap r key)) (r := r) rfl rfl) nofun

/-! ## Control -/

/-- `7`. -/
abbrev seven : PrimTy.uint.Denote := ⟨7, by decide⟩
/-- The memory that holds the one array `[7, 7]`. -/
def twice : State LinearSearch [] :=
  { State.init LinearSearch with
    H := [Arr], heap := (⟨[seven, seven], by decide⟩, ()), env := () }
/-- `xs`: the array of `twice`. -/
def twiceRef : HRef twice.H Arr := ⟨0, rfl⟩
/-- The frame of the `ensures` clauses: `xs = [7, 7]`, `key = 7`, and `res`. -/
def twiceAt (res : PrimTy.uint.Denote) : State LinearSearch Es :=
  .withOlds [.val .uint] twice.net twice.storage
    (((twice.push (t := .mem Arr) (some twiceRef)).push (t := .val .uint) seven).push
      (t := .val .uint) res)
theorem twice_elems : elems twice.heap twiceRef = [seven, seven] := MObj.elems_dyn _
theorem twice_index (i : PrimTy.uint.Denote) :
    twice.heap.index twiceRef .dyn i = [seven, seven][i.1.toNat]? :=
  congrArg (·[i.1.toNat]?) twice_elems

/-- **Control**: `[7, 7]` holds the key twice; the second index satisfies the first two clauses
and not the third. -/
theorem second_index_fails :
    holds (twiceAt ⟨1, by decide⟩) ens₁ ∧ holds (twiceAt ⟨1, by decide⟩) ens₂ ∧
      ¬ holds (twiceAt ⟨1, by decide⟩) ens₃ := by
  refine ⟨(clause₁_iff (x := xsE) .here (twiceAt _) (r := twiceRef) rfl).2 ?_,
    (clause₂_iff (x := xsE) keyE .here (twiceAt _) (r := twiceRef) rfl).2 fun _ => twice_index _,
    fun h => (clause₃_iff (x := xsE) keyE .here (twiceAt _) (r := twiceRef) rfl).1 h
      ⟨0, by decide⟩ (by decide) (twice_index _)⟩
  show (1 : Int) ≤ ((elems twice.heap twiceRef).length : Nat)
  rw [twice_elems]; decide
/-- The first index there is `0`, what both return (`find_run`, `findGuarded_run`). -/
theorem twice_first : firstU twice.heap twiceRef seven = ⟨0, by decide⟩ :=
  Subtype.ext (congrArg (fun l => (first l seven : Int)) twice_elems)

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [
    ``find_run, ``findGuarded_run, ``find_eq_findGuarded, ``find_total, ``findGuarded_total,
    ``true_not_total, ``correctnessTarget_valid,
    ``second_index_fails, ``twice_first] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.LinearSearch
