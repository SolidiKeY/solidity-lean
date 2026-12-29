import Solidity.Calculus.SpecCollections.Symbols
import Solidity.Examples.Benchmark.Algorithms.Sum
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# The array sum returns the exact sum or reverts

A total specification of `sum` (`Examples/Benchmark/Algorithms/Sum.lean`) at run level: its
`requires`, that the elements sum below `2 ^ 256`, has no clause to name it (the specification
language has no sequence fold), so the two halves are stated over states: `RunSpec`, the halves
of `TotalSpec` with predicates for clauses, which gives the `TotalSpec` at predicates that are
clauses (`RunSpec.totalSpec`).

* `values`: the numbers the heap holds at the array, the sequence of `memSeqV`
  (`memSeqV_values`).
* `body_run`: the body's run as one equation, by induction on the elements left (`loop_run`):
  the frame with the sum returned, or a revert where the sum does not fit.
* `sum_total`: the two halves, for every frame; `sum_natural`: the port's `NaturalSpec`.
* `sum_keeps`: a run that returns keeps the storage, the heap, the ledger, the balance and
  the transaction.
* `call_returns`, `call_reverts`: a call statement, in any context and with any form of return
  that takes one `uint` (every `CallRet Γ [.val .uint] Γ'`), leaves the sum there where it fits
  and reverts where it does not; `call_assigns`: `x = sum(xs);` changes only the local `x`.
* `pair_reverts`, `pair_call_reverts`: `[2 ^ 255, 2 ^ 255]` sums to exactly `2 ^ 256` and
  reverts; `pair_returns`: with the second element one less, the sum is returned.

**Exhaustion.** The diamond of a `TotalSpec` accepts a run that ends `exhausted`; `RunSpec`
does not. Its normal half asks for a state and its other half for a revert, so no run here is
exhausted, panics or diverges. The model has no gas: a chain may run out of it on a long array.

The port's own rows stay as they are: its surface specification still has no sequence fold.
-/

namespace Solidity.Examples.TotalSpecs.Sum

open scoped Scoped
open Solidity.Examples.Benchmark.Algorithms.Sum Support
open CloseS (uintOf uintOf_val ofInt?_uint)

local instance : InContract := ⟨Sum⟩

/-! ## Total specifications over states -/

section RunSpec
variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- The two halves of a total specification, `requires` a predicate of the entry frame and
`ensures` one of it and the frame left: where `req` holds the body returns with `ens`, where
it fails the body reverts. -/
structure RunSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (req : State C ps → Prop) (ens : State C ps → State C (rs ++ ps) → Prop) : Prop where
  normal : ∀ σ, req σ → ∃ τ,
    (Prog.run (ret.enterT σ).st body).map (fun o => o.st.drop body.ext) = .ok τ ∧ ens σ τ
  revert : ∀ σ, ¬ req σ → ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧
    (e = .revert ∨ ∃ d, e = .revertWith d)

/-- At predicates that are clauses it gives the `TotalSpec`, which also accepts exhaustion. -/
theorem RunSpec.totalSpec {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : RunSpec ret body (holds · req)
      fun σ τ => holds (τ.withOlds rs σ.net σ.storage) (.and ens frame)) :
    TotalSpec ret body req ens frame := by
  refine ⟨fun σ hσ => ?_, h.revert⟩
  obtain ⟨τ, hτ, he⟩ := h.normal σ hσ
  rw [hτ]
  exact ⟨he, nofun⟩

end RunSpec

/-! ## The array's values -/

abbrev Arr : RefTy := .array (.prim .uint)
/-- `sum`'s parameters. -/
abbrev Pars : Ctx := [.mem Arr]

/-- The numbers the heap holds at a `uint[] memory` reference, in order. -/
def values {H : HTy} (hp : Heap H) (r : HRef H Arr) : List Nat :=
  (MObj.elems .dyn (hp.get r)).map fun v : PrimTy.uint.Denote => v.1.toNat

/-- They are the sequence the specification collections read there (`memSeqV`). -/
theorem memSeqV_values {H : HTy} (hp : Heap H) (r : HRef H Arr) :
    (SpecCollections.memSeqV .dyn hp r.id).map
      (List.map fun v : PrimTy.uint.Denote => v.1.toNat) = some (values hp r) := by
  simp only [SpecCollections.memSeqV, HRef.ofId?_self, Option.map_some]; rfl

theorem values_length_lt {H : HTy} (hp : Heap H) (r : HRef H Arr) :
    (values hp r).length < 2 ^ 256 := by
  unfold values; rw [List.length_map]; exact hp.len_dyn_lt r

/-! ## Words -/

theorem uintOf_nat {n : Nat} (h : n < 2 ^ 256) : (uintOf n).1 = n :=
  uintOf_val ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr h⟩

theorem ofInt_nat (n : Nat) : PrimTy.ofInt? .uint (n : Int) =
    if n < 2 ^ 256 then some (uintOf n) else none := by
  rw [ofInt?_uint]
  simp only [show (0 ≤ (n : Int) ∧ (n : Int) < Semantics.uintBound) ↔ n < 2 ^ 256 from
    (and_iff_right (Int.natCast_nonneg n)).trans Int.ofNat_lt]

theorem add_word {s : Nat} (hs : s < 2 ^ 256) (w : PrimTy.uint.Denote) :
    compoundT .add .uint (uintOf s).1 w.1 =
      if s + w.1.toNat < 2 ^ 256 then some (uintOf (s + w.1.toNat : Nat)) else none := by
  rw [← ofInt_nat, uintOf_nat hs, Int.natCast_add, Int.toNat_of_nonneg (uint_bounds w).1]; rfl

theorem bump_word {i : Nat} (hi : i + 1 < 2 ^ 256) :
    bumpT .postInc .uint (uintOf i).1 = some (uintOf (i + 1 : Nat)) := by
  rw [uintOf_nat (by omega)]
  exact (ofInt_nat (i + 1)).trans (if_pos hi)

-- Unfolded, these compare numerals near `2 ^ 256` in unary.
attribute [local irreducible] CloseS.uintOf compoundT bumpT

/-! ## The loop -/

/-- A call of `sum`, elaborated for its body and return. -/
def sumCall : Fml Sum Pars := cdlIn![uint[] memory xs]{ [ uint r = sum(xs); ] true }
/-- `sum`'s body, as a call runs it. -/
abbrev body := call_part% 2 sumCall
/-- `sum`'s return. -/
abbrev ret := call_part% 1 sumCall

/-- `i`, `s`, the return variable, `xs`. -/
abbrev Loop : Ctx := .val .uint :: .val .uint :: .val .uint :: Pars

/-- `i < xs.length` -/
def cond : Val Sum Loop .bool :=
  .binop .lt rfl rfl (.simple (.local .here))
    (.mlen (.var (.there (.there (.there .here))) rfl) rfl)

/-- `s += xs[i]; i++;` -/
def turn : Prog Sum Loop Loop :=
  .cons (.opAssign .add rfl rfl (.local (.there .here))
      (.readMem (.index .dyn (.var (.there (.there (.there .here))) rfl) (.simple (.local .here)))))
    (.cons (.incDec .postInc rfl (.local .here)) .nil)

/-- The callee's frame `σ` in the loop, at `i` and `s`. -/
def frame (σ : State Sum Pars) (i s : PrimTy.uint.Denote) : Out Sum σ.H Loop :=
  ⟨((σ.push (t := .val .uint) (PrimTy.dflt .uint)).push (t := .val .uint) s).push
    (t := .val .uint) i, List.prefix_refl _⟩

def head (σ : State Sum Pars) (i s : Nat) : Out Sum σ.H Loop := frame σ (uintOf i) (uintOf s)

theorem add_run {σ : State Sum Pars} {e : Val Sum Loop .uint} {i s w : PrimTy.uint.Denote}
    (he : e.evalT (frame σ i s).st = .ok w) :
    Stmt.run (frame σ i s).st (.opAssign .add rfl rfl (.local (.there .here)) e) =
      match compoundT .add .uint s.1 w.1 with
      | some t => .ok (frame σ i t)
      | none => .error .revert := by
  show (Val.evalT _ _ >>= fun x => OpLoc.storeT _ .add (.local (.there .here)) x) = _
  rw [he]
  show (TRes.ofOpt (compoundT .add .uint s.1 w.1) >>= _) = _
  cases compoundT .add .uint s.1 w.1 <;> rfl

theorem inc_run {σ : State Sum Pars} {i j s : PrimTy.uint.Denote}
    (h : bumpT .postInc .uint i.1 = some j) :
    Stmt.run (frame σ i s).st (.incDec .postInc rfl (.local .here)) = .ok (frame σ j s) := by
  show ((TRes.ofOpt (bumpT .postInc .uint i.1) >>= _) >>= _) = _
  rw [h]; rfl

/-- The loop's condition and iteration, as `Stmt.run_loop` states them. -/
def test (σ : State Sum Pars) (o : Out Sum σ.H Loop) : TRes Bool := cond.evalT o.st

def iter (σ : State Sum Pars) (o : Out Sum σ.H Loop) : TRes (Out Sum σ.H Loop) :=
  (Prog.run o.st turn).map fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩

theorem iter_ok {σ : State Sum Pars} {i j s t : PrimTy.uint.Denote}
    (h : Prog.run (frame σ i s).st turn = .ok (frame σ j t)) :
    iter σ (frame σ i s) = .ok (frame σ j t) := by
  rw [iter, h]; rfl

section Loop
variable {σ : State Sum Pars} {r : HRef σ.H Arr} (hr : σ.env.1 = some r)
include hr

theorem cond_eval {i : Nat} (s : Nat) (hi : i < 2 ^ 256) :
    cond.evalT (head σ i s).st = .ok (decide (i < (values σ.heap r).length)) := by
  unfold cond head frame
  simp only [Val.evalT, MPath.mvalT, TEnv.get, State.push, hr]
  show TRes.ofOpt (some (decide ((uintOf i).1 < ((σ.heap.len r .dyn : Nat) : Int)))) = _
  rw [uintOf_nat hi]
  simp only [TRes.ofOpt, values, List.length_map, Heap.len, Int.ofNat_lt]

/-- One iteration adds the element, or reverts where the addition overflows. -/
theorem turn_run {i s v : Nat} (hi : i + 1 < 2 ^ 256) (hs : s < 2 ^ 256)
    (hv : (values σ.heap r)[i]? = some v) :
    Prog.run (head σ i s).st turn =
      if s + v < 2 ^ 256 then .ok (head σ (i + 1) (s + v)) else .error .revert := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : PrimTy.uint.Denote,
      (MObj.elems .dyn (σ.heap.get r))[i]? = some w ∧ w.1.toNat = v := by
    rw [values, List.getElem?_map] at hv; exact Option.map_eq_some_iff.mp hv
  have hread : (Val.readMem (.index .dyn (.var (.there (.there (.there .here))) rfl)
      (.simple (.local .here))) : Val Sum Loop .uint).evalT (head σ i s).st = .ok w := by
    unfold head frame
    simp only [Val.evalT, MLoc.addrT, MPath.mvalT, TEnv.get, State.push, hr]
    show TRes.ofOpt ((MObj.elems .dyn (σ.heap.get r))[(uintOf i).1.toNat]?) = _
    rw [uintOf_nat (by omega), Int.toNat_natCast, hw]; rfl
  have hop := add_run hread
  rw [add_word hs w] at hop
  unfold turn
  rcases Nat.lt_or_ge (s + w.1.toNat) (2 ^ 256) with h | h
  · rw [if_pos h] at hop ⊢
    exact (Prog.run_cons_ok hop).trans (congrArg _ (Prog.run_cons_ok (inc_run (bump_word hi))))
  · rw [if_neg (Nat.not_lt.mpr h)] at hop ⊢
    exact Taclets.LoopRun.run_cons_error hop

/-- **The loop from `i` and `s`**, `n` elements left: it ends with their sum added to `s`, or
reverts where that does not fit: prefix sums only grow, so one addition overflows. -/
theorem loop_run (n : Nat) : ∀ i s : Nat, i + n = (values σ.heap r).length → s < 2 ^ 256 →
    TLoop.run (iter σ) (test σ) (head σ i s) =
      if s + ((values σ.heap r).drop i).sum < 2 ^ 256 then
        .ok (head σ (values σ.heap r).length (s + ((values σ.heap r).drop i).sum))
      else .error .revert := by
  have hl := values_length_lt σ.heap r
  induction n with
  | zero =>
    intro i s hn hs
    obtain rfl : i = (values σ.heap r).length := hn
    have hc : test σ (head σ _ s) = _ := cond_eval hr s hl
    rw [decide_eq_false (Nat.lt_irrefl _)] at hc
    rw [TLoop.run_unfold, TLoop.step, hc, List.drop_length, List.sum_nil, Nat.add_zero, if_pos hs]
  | succ n ih =>
    intro i s hn hs
    have hi : i < (values σ.heap r).length := by omega
    have hc : test σ (head σ i s) = _ := cond_eval hr s (Nat.lt_trans hi hl)
    rw [decide_eq_true hi] at hc
    have ht := turn_run hr (Nat.lt_of_le_of_lt hi hl) hs (List.getElem?_eq_getElem hi)
    rw [TLoop.run_unfold, List.drop_eq_getElem_cons hi, List.sum_cons, ← Nat.add_assoc]
    rcases Nat.lt_or_ge (s + (values σ.heap r)[i]) (2 ^ 256) with h | h
    · rw [if_pos h] at ht
      rw [Taclets.LoopRun.step_of hc (iter_ok ht)]
      exact ih (i + 1) _ (by omega) h
    · rw [if_neg (Nat.not_lt.mpr h)] at ht
      rw [TLoop.step, hc, iter, ht, if_neg (Nat.not_lt.mpr (Nat.le_trans h (Nat.le_add_right _ _)))]
      rfl
end Loop

/-! ## The body -/

/-- The loop, then `return s;`. -/
abbrev rest (a : LoopAnn Sum Loop) : Prog Sum Loop Loop :=
  .cons (.loop a cond turn)
    (.cons (.assignLocal (.there (.there .here)) (.simple (.local (.there .here)))) .nil)

theorem rest_run {σ : State Sum Pars} (a : LoopAnn Sum Loop) {i s : PrimTy.uint.Denote}
    {R : TRes (Out Sum σ.H Loop)} (h : TLoop.run (iter σ) (test σ) (frame σ i s) = R) :
    (Prog.run (frame σ i s).st (rest a)).map (·.st) =
      R.map fun o => o.st.setLocal (.there (.there .here)) (TEnv.get (.there .here) o.st.env) := by
  have hl : Stmt.run (frame σ i s).st (.loop a cond turn) = R := h
  cases R with
  | ok o => rw [Prog.run_cons_ok hl]; rfl
  | error e => rw [Taclets.LoopRun.run_cons_error hl]; rfl

/-- `uint s = 0; uint i = 0;` enter the loop's frame. -/
theorem decls_run {σ : State Sum Pars} (x y : Var) (P : Prog Sum Loop Loop) :
    (Prog.run (ret.enterT σ).st (.cons (.declLocal .uint x (some (.simple (.lit 0 rfl))))
      (.cons (.declLocal .uint y (some (.simple (.lit 0 rfl)))) P))).map (·.st) =
    (Prog.run (frame σ (PrimTy.ofLit .uint 0 rfl) (PrimTy.ofLit .uint 0 rfl)).st P).map (·.st) := by
  have h₁ : Stmt.run (ret.enterT σ).st (.declLocal .uint x (some (.simple (.lit 0 rfl)))) =
    .ok ⟨(ret.enterT σ).st.push (t := .val .uint) (PrimTy.ofLit .uint 0 rfl),
      List.prefix_refl _⟩ := rfl
  have h₂ : Stmt.run ((ret.enterT σ).st.push (t := .val .uint) (PrimTy.ofLit .uint 0 rfl))
      (.declLocal .uint y (some (.simple (.lit 0 rfl)))) =
    .ok (frame σ (PrimTy.ofLit .uint 0 rfl) (PrimTy.ofLit .uint 0 rfl)) := rfl
  rw [Prog.run_cons_ok h₁, Prog.run_cons_ok h₂]
  cases Prog.run (frame σ (PrimTy.ofLit .uint 0 rfl) (PrimTy.ofLit .uint 0 rfl)).st P <;> rfl

/-- A loop's outcome carried through the body. -/
theorem body_of_loop {σ : State Sum Pars} {R : TRes (Out Sum σ.H Loop)}
    (h : TLoop.run (iter σ) (test σ)
      (frame σ (PrimTy.ofLit .uint 0 rfl) (PrimTy.ofLit .uint 0 rfl)) = R) :
    (Prog.run (ret.enterT σ).st body).map (·.st) =
      R.map fun o => o.st.setLocal (.there (.there .here)) (TEnv.get (.there .here) o.st.env) :=
  (decls_run _ _ (rest _)).trans (rest_run _ h)

/-- What the body leaves, its own locals dropped. -/
abbrev left (σ : State Sum Pars) : TRes (State Sum (.val .uint :: Pars)) :=
  (Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext

theorem left_eq (σ : State Sum Pars) :
    left σ = ((Prog.run (ret.enterT σ).st body).map (·.st)).map (State.drop body.ext) := by
  cases h : Prog.run (ret.enterT σ).st body <;> simp only [left, h, Except.map]

/-- **The body's run**: the entry frame with the sum in the return variable, or a revert. -/
theorem body_run {σ : State Sum Pars} {r : HRef σ.H Arr} (hr : σ.env.1 = some r) :
    left σ = if (values σ.heap r).sum < 2 ^ 256 then
        .ok (σ.push (t := .val .uint) (uintOf (values σ.heap r).sum))
      else .error .revert := by
  have hl := loop_run hr _ 0 0 (Nat.zero_add _) (by decide)
  have hz : PrimTy.ofLit .uint 0 rfl = uintOf (0 : Nat) :=
    Subtype.ext (uintOf_nat (by decide)).symm
  rw [List.drop_zero, Nat.zero_add, head, ← hz] at hl
  rw [left_eq, body_of_loop hl]
  rcases Nat.lt_or_ge (values σ.heap r).sum (2 ^ 256) with h | h
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg (Nat.not_lt.mpr h), if_neg (Nat.not_lt.mpr h)]; rfl

/-- An unset reference reverts at `xs.length`; no statement leaves one (`LTy.TDenote`). -/
theorem body_run_unset {σ : State Sum Pars} (hr : σ.env.1 = none) : left σ = .error .revert := by
  have hc (i s) : test σ (frame σ i s) = .error .revert := by
    unfold test cond frame
    simp only [Val.evalT, MPath.mvalT, TEnv.get, State.push, hr]; rfl
  rw [left_eq, body_of_loop (R := .error .revert) (by rw [TLoop.run_unfold, TLoop.step, hc])]
  rfl

theorem run_revert {σ : State Sum Pars} (h : left σ = .error .revert) :
    Prog.run (ret.enterT σ).st body = .error .revert := by
  unfold left at h
  cases hb : Prog.run (ret.enterT σ).st body with
  | ok o => rw [hb] at h; cases h
  | error e => rw [hb] at h; cases h; rfl

/-! ## The total specification -/

/-- `requires`: `xs` is set and its elements sum below `2 ^ 256`. -/
def Fits (σ : State Sum Pars) : Prop :=
  ∃ r : HRef σ.H Arr, σ.env.1 = some r ∧ (values σ.heap r).sum < 2 ^ 256

/-- `ensures`: the result is the sum of the elements (`NaturalSpec`), and nothing else of the
entry frame changed: storage, heap, ledger, balance, transaction and `xs`. -/
def SumOf (σ : State Sum Pars) (τ : State Sum (.val .uint :: Pars)) : Prop :=
  ∃ (r : HRef σ.H Arr) (v : PrimTy.uint.Denote), σ.env.1 = some r ∧
    NaturalSpec (values σ.heap r) v.1.toNat ∧ τ = σ.push (t := .val .uint) v

theorem uintOf_natural {l : List Nat} (h : l.sum < 2 ^ 256) :
    NaturalSpec l (uintOf l.sum).1.toNat := by
  rw [NaturalSpec, uintOf_nat h, Int.toNat_natCast]

/-- **`sum` returns the exact sum or reverts**: the two halves, at every frame. -/
theorem sum_total : RunSpec ret body Fits SumOf where
  normal σ h := by
    obtain ⟨r, hr, hs⟩ := h
    exact ⟨_, (body_run hr).trans (if_pos hs), r, _, hr, uintOf_natural hs, rfl⟩
  revert σ h := by
    refine ⟨.revert, run_revert ?_, .inl rfl⟩
    cases hr : σ.env.1 with
    | none => exact body_run_unset hr
    | some r => exact (body_run hr).trans (if_neg fun hs => h ⟨r, hr, hs⟩)

/-- A run that returns meets the port's `NaturalSpec`, with no premise on the sum. -/
theorem sum_natural {σ : State Sum Pars} {r : HRef σ.H Arr} (hr : σ.env.1 = some r)
    {τ : State Sum (.val .uint :: Pars)} (h : left σ = .ok τ) :
    NaturalSpec (values σ.heap r) (τ.env.1 : PrimTy.uint.Denote).1.toNat := by
  rw [body_run hr] at h
  rcases Nat.lt_or_ge (values σ.heap r).sum (2 ^ 256) with hs | hs
  · rw [if_pos hs] at h; cases h; exact uintOf_natural hs
  · rw [if_neg (Nat.not_lt.mpr hs)] at h; cases h

/-- **A run that returns keeps** the storage, the heap with its typing, the ledger, the
balance and the transaction. -/
theorem sum_keeps {σ : State Sum Pars} {τ : State Sum (.val .uint :: Pars)} (h : left σ = .ok τ) :
    τ.storage = σ.storage ∧ (⟨τ.H, τ.heap⟩ : (H : HTy) × Heap H) = ⟨σ.H, σ.heap⟩ ∧
      τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance ∧ τ.tx = σ.tx := by
  cases hr : σ.env.1 with
  | none => rw [body_run_unset hr] at h; cases h
  | some r =>
    rw [body_run hr] at h
    rcases Nat.lt_or_ge (values σ.heap r).sum (2 ^ 256) with hs | hs
    · rw [if_pos hs] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg (Nat.not_lt.mpr hs)] at h; cases h

/-! ## At a call -/

section Call
variable {Γ Γ' : Ctx} {σ : State Sum Γ} {args : Args Sum Γ Pars} {r : HRef σ.H Arr}

/-- Every way a call takes one `uint` (`CallRet`: assigned to a local, discarded, or left in the
caller's context) enters the callee's frame alike. -/
theorem enterT_eq (q : CallRet Γ [.val .uint] Γ') (τ : State Sum Pars) :
    q.enterT τ = ret.enterT τ := by
  cases q with
  | val => rfl
  | rets bs => cases bs with | snoc bs => cases bs; rfl

/-- **The call returns the sum where it fits**, whatever form of return takes it: the caller's
locals are what `CallRet.leaveT` makes of the sum, and nothing else changed. -/
theorem call_returns (ha : args.evalT σ = .ok (some r, ())) (hs : (values σ.heap r).sum < 2 ^ 256)
    (f : Name) (q : CallRet Γ [.val .uint] Γ') :
    Stmt.run σ (.call f args q body) =
      .ok ⟨σ.withEnv (q.leaveT σ.env (uintOf (values σ.heap r).sum, ())), List.prefix_refl _⟩ := by
  have hb := (body_run (σ := σ.withEnv (Δ := Pars) (some r, ())) rfl).trans (if_pos hs)
  show TRun.call (rs := [.val .uint]) args q body.ext body.runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom q body.ext body.runR σ (q.enterT (σ.withEnv (Δ := Pars) (some r, ()))) = _
  rw [enterT_eq]
  show (Prog.run (ret.enterT (σ.withEnv (Δ := Pars) (some r, ()))).st body >>= _) = _
  unfold left at hb
  revert hb
  cases Prog.run (ret.enterT (σ.withEnv (Δ := Pars) (some r, ()))).st body with
  | error e => intro hb; cases hb
  | ok o =>
    intro hb
    have key : ∀ (τ : State Sum (.val .uint :: Pars)) (e : σ.H <+: τ.H),
        τ = (σ.withEnv (Δ := Pars) (some r, ())).push (t := .val .uint)
          (uintOf (values σ.heap r).sum) →
        (⟨τ.withEnv (q.leaveT (TEnv.wk e Γ σ.env) (TEnv.take [.val .uint] τ.env)), e⟩ :
          Out Sum σ.H Γ') =
          ⟨σ.withEnv (q.leaveT σ.env (uintOf (values σ.heap r).sum, ())), List.prefix_refl _⟩ := by
      rintro _ e rfl
      rw [TEnv.wk_self]; rfl
    exact congrArg Except.ok (key (o.st.drop body.ext) o.ext (Except.ok.inj hb))

/-- `x = sum(xs);` where the sum fits: only the local `x` changes, to the sum. -/
theorem call_assigns (ha : args.evalT σ = .ok (some r, ())) (hs : (values σ.heap r).sum < 2 ^ 256)
    (f : Name) (y : Var) (x : Idx Γ (.val .uint)) :
    Stmt.run σ (.call f args (.val .uint y (some x)) body) =
      .ok ⟨σ.setLocal x (uintOf (values σ.heap r).sum), List.prefix_refl _⟩ :=
  call_returns ha hs f _

/-- **The call reverts whenever the sum does not fit**, whatever form of return takes it. -/
theorem call_reverts (ha : args.evalT σ = .ok (some r, ()))
    (hs : ¬ (values σ.heap r).sum < 2 ^ 256) (f : Name) (q : CallRet Γ [.val .uint] Γ') :
    Stmt.run σ (.call f args q body) = .error .revert := by
  have hb := run_revert ((body_run (σ := σ.withEnv (Δ := Pars) (some r, ())) rfl).trans (if_neg hs))
  show TRun.call (rs := [.val .uint]) args q body.ext body.runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom q body.ext body.runR σ (q.enterT (σ.withEnv (Δ := Pars) (some r, ()))) = _
  rw [enterT_eq]
  show (Prog.run (ret.enterT (σ.withEnv (Δ := Pars) (some r, ()))).st body >>= _) = _
  rw [hb]; rfl

end Call

/-! ## Control: a sum of exactly `2 ^ 256` -/

/-- A fresh array `[a, b]` in the parameter `xs`, over the initial storage. -/
def pair (a b : Nat) : State Sum Pars :=
  (State.init Sum).allocPush (R := Arr) ⟨[uintOf a, uintOf b],
    Nat.lt_of_le_of_lt (Nat.le_refl 2) (by decide)⟩

theorem pair_values {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ∃ r : HRef (pair a b).H Arr, (pair a b).env.1 = some r ∧ values (pair a b).heap r = [a, b] := by
  refine ⟨_, rfl, ?_⟩
  unfold values pair
  rw [State.allocPush_get, MObj.elems_dyn]
  show List.map _ [uintOf a, uintOf b] = _
  simp only [List.map_cons, List.map_nil, uintOf_nat ha, uintOf_nat hb, Int.toNat_natCast]

/-- `[2 ^ 255, 2 ^ 255]` sums to exactly `2 ^ 256`, one more than fits, and `sum` reverts. -/
theorem pair_reverts : ∃ r, (pair (2 ^ 255) (2 ^ 255)).env.1 = some r ∧
    values (pair (2 ^ 255) (2 ^ 255)).heap r = [2 ^ 255, 2 ^ 255] ∧
    (values (pair (2 ^ 255) (2 ^ 255)).heap r).sum = 2 ^ 256 ∧
    Prog.run (ret.enterT (pair (2 ^ 255) (2 ^ 255))).st body = .error .revert := by
  obtain ⟨r, hr, hv⟩ := pair_values (a := 2 ^ 255) (b := 2 ^ 255) (by decide) (by decide)
  have hs : (values (pair (2 ^ 255) (2 ^ 255)).heap r).sum = 2 ^ 256 := by rw [hv]; decide
  exact ⟨r, hr, hv, hs, run_revert ((body_run hr).trans (if_neg (by rw [hs]; decide)))⟩

/-- The call `sum(xs)` on it reverts, with any form of return. -/
theorem pair_call_reverts {Γ' : Ctx} (f : Name) (x : Var) (q : CallRet Pars [.val .uint] Γ') :
    Stmt.run (pair (2 ^ 255) (2 ^ 255))
      (.call f (.snocMemory .nil Arr x (.var .here rfl)) q body) = .error .revert := by
  obtain ⟨r, hr, _, hs, _⟩ := pair_reverts
  exact call_reverts (r := r)
    (by simp only [Args.evalT, MPath.mvalT, TEnv.get, hr]; rfl) (by rw [hs]; decide) f q

/-- One less in the second element fits: the sum `2 ^ 256 - 1` is returned. -/
theorem pair_returns : left (pair (2 ^ 255) (2 ^ 255 - 1)) =
    .ok ((pair (2 ^ 255) (2 ^ 255 - 1)).push (t := .val .uint) (uintOf (2 ^ 256 - 1 : Nat))) := by
  obtain ⟨r, hr, hv⟩ := pair_values (a := 2 ^ 255) (b := 2 ^ 255 - 1) (by decide) (by decide)
  have hs : (values (pair (2 ^ 255) (2 ^ 255 - 1)).heap r).sum = 2 ^ 256 - 1 := by rw [hv]; decide
  rw [body_run hr, hs]; exact if_pos (by decide)

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``RunSpec.totalSpec, ``memSeqV_values, ``loop_run, ``body_run, ``sum_total,
      ``sum_natural, ``sum_keeps, ``call_returns, ``call_assigns, ``call_reverts,
      ``pair_reverts, ``pair_call_reverts, ``pair_returns] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.Sum
