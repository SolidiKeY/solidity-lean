import Solidity.Examples.Benchmark.Algorithms.FindIndex
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# First negative element: both scans are total and agree

`firstNegative` and `firstNegativeGuarded` of `Examples/Benchmark/Algorithms/FindIndex.lean`,
on the typed runs of their lowered bodies.

* `firstNegative_finds`, `firstNegativeGuarded_finds`: from an array the body returns
  `firstNeg`, the first index with a negative element or the length, and keeps the rest of the
  frame (`Ends`), by induction on the remaining length (`run_loop`).  An early `return` sets a
  flag and a result slot; `Inv` says that a set flag means the slot holds the answer.
* **Exhaustion**: the runs end in `.ok`, so on an array neither function exhausts or reverts.
  The diamond of `TotalSpec` alone would accept exhaustion.
* `finds_total`: the total specifications, `ensures` as in the port.  With `requires true` they
  are **false** (`true_not_total`): a `TotalSpec` ranges over every typed frame, also one whose
  memory parameter is unset, where `xs.length` reverts.  `requires xs.length >= 0` holds
  exactly of a set array (`isSet_iff`), and every call passes one (`args_isSet`).
* **Frame**: the frame formula `ledgerKept` keeps the ledger.  The contract has no state variable
  to compare with `old`, and formulas have no old heap; `Finds.returns` states that storage and
  heap are kept too.
* `correctnessTarget_valid`: the target the port leaves unknown is valid.
* `same_run`: both functions end alike on every frame.  `controls`: two concrete arrays.
-/

namespace Solidity.Examples.TotalSpecs.FindIndex

open scoped Scoped
open Taclets
open Solidity.Examples.Benchmark.Algorithms.FindIndex
local instance : InContract := ⟨FindIndex⟩

/-- Calls the two bodies are read from (`call_part%`). -/
def scanCall : Fml FindIndex [] :=
  dl!{ [ int[] memory a = new int[](0); uint n = firstNegative(a); ] true }
@[inherit_doc scanCall]
def guardedCall : Fml FindIndex [] :=
  dl!{ [ int[] memory a = new int[](0); uint n = firstNegativeGuarded(a); ] true }
/-- The lowered bodies. -/
abbrev scan := call_part% 2 scanCall
@[inherit_doc scan]
abbrev guarded := call_part% 2 guardedCall

/-- An `int[] memory` local. -/
abbrev Ints : LTy := .mem (.array (.prim .int))
/-- A frame of the callee: its parameter, the array. -/
abbrev Entry := State FindIndex [Ints]
/-- A reference to an `int[]`. -/
abbrev Ref (H : HTy) := HRef H (.array (.prim .int))
/-- The frame a call enters: the array, and the return variable at its default. -/
abbrev enter (σ : Entry) : State FindIndex [.val .uint, Ints] :=
  σ.push (t := .val .uint) (PrimTy.dflt .uint)
/-- The elements of the array `r`. -/
def elems {H : HTy} (hp : Heap H) (r : Ref H) : List PrimTy.int.Denote :=
  MObj.elems .dyn (hp.get r)
/-- The first index with a negative element, or the length. -/
def firstNeg (l : List PrimTy.int.Denote) : Nat := l.findIdx fun v => decide (v.1 < 0)
theorem firstNeg_le (l) : firstNeg l ≤ l.length := List.findIdx_le_length

section First
variable {l : List PrimTy.int.Denote} {i : Nat} {v : PrimTy.int.Denote}
theorem firstNeg_here (hi : i ≤ firstNeg l) (hv : l[i]? = some v) (h : v.1 < 0) :
    i = firstNeg l := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  refine Nat.le_antisymm hi (Nat.le_of_not_lt fun e => ?_)
  exact of_decide_eq_false (by simpa using List.not_of_lt_findIdx e) h
theorem firstNeg_next (hi : i ≤ firstNeg l) (hv : l[i]? = some v) (h : ¬ v.1 < 0) :
    i + 1 ≤ firstNeg l := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  refine Nat.lt_of_le_of_ne hi fun e => h ?_
  subst e; exact of_decide_eq_true (List.findIdx_getElem (w := hl))
end First
/-- `n` as a `uint`. -/
def ix (n : Nat) (h : n < 2 ^ 256) : PrimTy.uint.Denote := ⟨n, PrimTy.inRange_uint_of_lt h⟩
/-- The value both functions return. -/
def result {H : HTy} (hp : Heap H) (r : Ref H) : PrimTy.uint.Denote :=
  ix (firstNeg (elems hp r)) (Nat.lt_of_le_of_lt (firstNeg_le _) (hp.len_dyn_lt r))
/-- A final frame: `result` pushed on the entry frame `σ`; storage, heap, ledger, balance,
transaction and parameter are `σ`'s. -/
def Ends {Γ : Ctx} (h : Ext [.val .uint, Ints] Γ) (σ : Entry) (r : Ref σ.H)
    (τ : State FindIndex Γ) : Prop := τ.drop h = σ.push (t := .val .uint) (result σ.heap r)
/-- Both halves at run level: from a set array the body returns the first negative index and
keeps the rest (`Ends`), from an unset one it reverts. -/
structure Finds {Γf : Ctx} (body : Prog FindIndex [.val .uint, Ints] Γf) : Prop where
  returns : ∀ (σ : Entry) (r : Ref σ.H), σ.env.1 = some r →
    ∃ o, Prog.run (enter σ) body = .ok o ∧ Ends body.ext σ r o.st
  unset : ∀ σ : Entry, σ.env.1 = none → Prog.run (enter σ) body = .error .revert

section Reads
variable {Γ : Ctx} {σ : State FindIndex Γ} {k : Idx Γ Ints} {j : Idx Γ (.val .uint)}
  {r : Ref σ.H}
/-- `xs[j]`. -/
abbrev readV (k : Idx Γ Ints) (j : Idx Γ (.val .uint)) : Val FindIndex Γ .int :=
  .readMem (.index .dyn (.var k rfl) (.simple (.local j)))
/-- `j < xs.length` and `j <= xs.length`. -/
abbrev lenV (op : BinOp) (k : Idx Γ Ints) (j : Idx Γ (.val .uint))
    (h : op.accepts .uint = true := by rfl) (hr : op.ret .uint = .bool := by rfl) :
    Val FindIndex Γ .bool := .binop op h hr (.simple (.local j)) (.mlen (.var k rfl) rfl)

theorem len_eval (hr : TEnv.get k σ.env = some r) :
    (Val.mlen (.var k rfl) rfl : Val FindIndex Γ .uint).evalT σ = .ok (σ.heap.lenU r) := by
  simp only [Val.evalT, MPath.mvalT, hr]; rfl
theorem lt_le_eval (hr : TEnv.get k σ.env = some r) :
    (lenV .lt k j).evalT σ = .ok (decide ((TEnv.get j σ.env).1 < (elems σ.heap r).length)) ∧
    (lenV .le k j).evalT σ = .ok (decide ((TEnv.get j σ.env).1 ≤ (elems σ.heap r).length)) := by
  constructor <;> (simp only [Val.evalT, MPath.mvalT, hr]; rfl)
theorem lt_unset (hr : TEnv.get k σ.env = none) : (lenV .lt k j).evalT σ = .error .revert := by
  simp only [Val.evalT, MPath.mvalT, hr]; rfl

/-- `a && b` past a true `a`. -/
theorem and_eval {a b : Val FindIndex Γ .bool} {x : TRes Bool} (ha : a.evalT σ = .ok true)
    (hb : b.evalT σ = x) : (Val.binop .and rfl rfl a b : Val FindIndex Γ .bool).evalT σ = x := by
  rw [Val.evalT, ha, ← hb]
  show (b.evalT σ >>= fun y : Bool => (.ok (true && y) : TRes Bool)) = _
  rcases b.evalT σ with _ | _ | _ <;> rfl
/-- `a && b` where `a` halts. -/
theorem and_error {a b : Val FindIndex Γ .bool} {e : THalt} (ha : a.evalT σ = .error e) :
    (Val.binop .and rfl rfl a b : Val FindIndex Γ .bool).evalT σ = .error e := by
  rw [Val.evalT, ha]; rfl
variable (hr : TEnv.get k σ.env = some r) {v : PrimTy.int.Denote}
  (hv : (elems σ.heap r)[(TEnv.get j σ.env).1.toNat]? = some v)
include hr hv
theorem read_eval : (readV k j).evalT σ = .ok v := by
  simp only [Val.evalT, MLoc.addrT, MPath.mvalT, hr, Simple.evalT]
  exact congrArg TRes.ofOpt hv
theorem neg_eval : (Val.binop .lt rfl rfl (readV k j) (.simple (.lit 0 rfl)) :
    Val FindIndex Γ .bool).evalT σ = .ok (decide (v.1 < 0)) := by
  rw [Val.evalT, read_eval hr hv]; rfl
theorem nonneg_eval : (Val.binop .ge rfl rfl (readV k j) (.simple (.lit 0 rfl)) :
    Val FindIndex Γ .bool).evalT σ = .ok (decide (0 ≤ v.1)) := by
  rw [Val.evalT, read_eval hr hv]; rfl
end Reads

/-- `i++` below the bound. -/
theorem inc_run {Γ : Ctx} (σ : State FindIndex Γ) (j : Idx Γ (.val .uint)) {n : Nat}
    (h : n + 1 < 2 ^ 256) (hj : (TEnv.get j σ.env).1 = n) : Stmt.run σ (.incDec .postInc rfl
      (.local j)) = .ok ⟨σ.setLocal j (ix (n + 1) h), List.prefix_refl _⟩ := by
  have e : bumpT .postInc .uint (PrimTy.key (p := .uint) (TEnv.get j σ.env)) =
      some (ix (n + 1) h) := by
    show PrimTy.ofInt? .uint ((TEnv.get j σ.env).1 + 1) = _
    rw [hj, show (n : Int) + 1 = ((n + 1 : Nat) : Int) from rfl]
    generalize n + 1 = m at h
    simp only [PrimTy.ofInt?, PrimTy.inRange_uint_of_lt h, ↓reduceDIte]; rfl
  show (OpLoc.bumpT σ .postInc (.local j) >>= fun a => pure a.1) = _
  simp only [OpLoc.bumpT, e]; rfl

section Runs
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ} {Q : State C Γ₂ → Prop}
/-- A statement that returns, then the rest. -/
theorem run_cons {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o : Out C σ.H Γ₁}
    (h : Stmt.run σ s = .ok o) (hP : ∃ o', Prog.run o.st P = .ok o' ∧ Q o'.st) :
    ∃ o', Prog.run σ (.cons s P) = .ok o' ∧ Q o'.st := by
  obtain ⟨o', h', hq⟩ := hP
  exact ⟨_, by rw [Prog.run_cons_ok h, h']; rfl, hq⟩
/-- A loop body's end: the invariant again, the measure below `n`. -/
def Next (h : Ext Γ Γ₁) (rank : State C Γ → Nat) (I : State C Γ → Prop) (n : Nat)
    (τ : State C Γ₁) : Prop := I (τ.drop h) ∧ rank (τ.drop h) < n
variable {a : LoopAnn C Γ} {c : Val C Γ .bool} {body : Prog C Γ Γ₁} {P : Prog C Γ Γ₂}
/-- A loop whose guard and body return under `I`, `rank` decreasing, then the rest. -/
theorem run_loop (rank : State C Γ → Nat) (I : State C Γ → Prop) (hI : I σ)
    (cond : ∀ τ, I τ → ∃ b, c.evalT τ = .ok b)
    (iter : ∀ τ, I τ → c.evalT τ = .ok true →
      ∃ o, Prog.run τ body = .ok o ∧ Next body.ext rank I (rank τ) o.st)
    (exit : ∀ τ, I τ → c.evalT τ = .ok false → ∃ o, Prog.run τ P = .ok o ∧ Q o.st) :
    ∃ o, Prog.run σ (.cons (.loop a c body) P) = .ok o ∧ Q o.st := by
  obtain ⟨o, ho, hG⟩ := Stmt.loop_terminates_of_wellFounded σ a c body Nat.lt_wfRel.wf rank
    (I := I) (G := fun τ => I τ ∧ c.evalT τ = .ok false) hI
    (fun τ h => by obtain ⟨b, hb⟩ := cond τ h; cases b <;> simp only [hb, true_or, or_true])
    iter (fun τ h hc => ⟨h, hc⟩)
  exact run_cons ho (exit _ hG.1 hG.2)

/-- A loop whose first guard halts. -/
theorem loop_error {e : THalt} (h : c.evalT σ = .error e) :
    Stmt.run σ (.loop a c body) = .error e := by
  rw [Stmt.run_loop, TLoop.run_unfold]; simp only [TLoop.step, h]
end Runs

/-- The locals of the two loops. -/
abbrev ScanSt := State FindIndex [.val .bool, .val .uint, .val .uint, Ints]
@[inherit_doc ScanSt]
abbrev GuardSt := State FindIndex [.val .uint, .val .uint, Ints]
/-- The frame of `firstNegative` in its loop: the return flag, `i`, the result slot. -/
abbrev scanAt (σ : Entry) (ret : Bool) (i slot : PrimTy.uint.Denote) : ScanSt :=
  σ.withEnv (Δ := [.val .bool, .val .uint, .val .uint, Ints]) (ret, i, slot, σ.env)
/-- The loop invariant: no negative element before `i`, and once the flag is set, `i` is the
first negative index and the result slot holds it. -/
def Inv (σ : Entry) (r : Ref σ.H) (τ : ScanSt) : Prop :=
  ∃ (ret : Bool) (i : Nat) (hi : i < 2 ^ 256) (slot : PrimTy.uint.Denote),
    τ = scanAt σ ret (ix i hi) slot ∧ i ≤ firstNeg (elems σ.heap r) ∧
      (ret = true → i = firstNeg (elems σ.heap r) ∧ slot = ix i hi)
/-- What is left to scan: nothing past an early `return`. -/
def left (σ : Entry) (r : Ref σ.H) (τ : ScanSt) : Nat :=
  if boolT (TEnv.get .here τ.env) then 0
    else (elems σ.heap r).length - (TEnv.get (.there .here) τ.env).1.toNat
/-- The guard `!ret && i < xs.length` before a `return`. -/
theorem scan_guard {σ : Entry} {r : Ref σ.H} (hr : σ.env.1 = some r) {i slot} :
    (Val.binop .and rfl rfl (.unop .not rfl rfl (.simple (.local .here)))
      (lenV .lt (.there (.there (.there .here))) (.there .here))).evalT (scanAt σ false i slot) =
      .ok (decide (i.1 < (elems σ.heap r).length)) :=
  and_eval rfl (lt_le_eval (σ := scanAt σ false i slot) (k := .there (.there (.there .here))) hr).1

/-- `firstNegative` returns the first negative index, by induction on the remaining length. -/
theorem firstNegative_finds : Finds scan where
  returns σ r hr := by
    have hL : (elems σ.heap r).length < 2 ^ 256 := σ.heap.len_dyn_lt r
    have hF := firstNeg_le (elems σ.heap r)
    refine run_cons rfl <| run_cons rfl <| run_loop
      (σ := scanAt σ false (ix 0 (by decide)) (PrimTy.dflt .uint)) (left σ r) (Inv σ r)
      ⟨false, 0, by decide, _, rfl, Nat.zero_le _, nofun⟩ ?_ ?_ ?_
    · rintro _ ⟨ret, i, hi, slot, rfl, -⟩
      cases ret; exact ⟨_, scan_guard hr⟩; exact ⟨false, rfl⟩
    · rintro _ ⟨ret, i, hi, slot, rfl, hle, hret⟩ hc
      cases ret; rotate_left; · cases hc
      rw [scan_guard hr] at hc
      have hi' : i < (elems σ.heap r).length :=
        Int.ofNat_lt.1 (of_decide_eq_true (Except.ok.inj hc))
      have hv := List.getElem?_eq_getElem hi'
      generalize (elems σ.heap r)[i] = v at hv
      have hg := neg_eval (σ := scanAt σ false (ix i hi) slot)
        (k := .there (.there (.there .here))) (j := .there .here) hr hv
      by_cases hn : v.1 < 0
      · have hx := firstNeg_here hle hv hn
        refine run_cons (o := ⟨scanAt σ true (ix i hi) (ix i hi), List.prefix_refl _⟩) ?_
          (run_cons rfl ⟨_, rfl, ⟨true, i, hi, _, rfl, hle, fun _ => ⟨hx, rfl⟩⟩, ?_⟩)
        · rw [LoopRun.run_ite, LoopRun.ite_of_true
            (hg.trans (congrArg _ (decide_eq_true hn)))]; rfl
        · exact Nat.sub_pos_of_lt hi'
      · have hx := firstNeg_next hle hv hn
        refine run_cons (o := ⟨scanAt σ false (ix i hi) slot, List.prefix_refl _⟩) ?_
          (run_cons (o := ⟨scanAt σ false (ix (i + 1) (by omega)) slot, List.prefix_refl _⟩) ?_
            ⟨_, rfl, ⟨false, i + 1, _, _, rfl, hx, nofun⟩, ?_⟩)
        · rw [LoopRun.run_ite, LoopRun.ite_of_false
            (hg.trans (congrArg _ (decide_eq_false hn)))]; rfl
        · rw [LoopRun.run_ite, LoopRun.ite_of_true rfl]
          show (Prog.run _ (.cons _ .nil)).map _ = _
          rw [Prog.run_cons_ok (inc_run _ (.there .here) (by omega) rfl)]; rfl
        · exact Nat.sub_succ_lt_self _ _ hi'
    · rintro _ ⟨ret, i, hi, slot, rfl, hle, hret⟩ hc
      cases ret; rotate_left; · obtain ⟨rfl, rfl⟩ := hret rfl; exact ⟨_, rfl, rfl⟩
      rw [scan_guard hr] at hc
      have hi' : ¬ i < (elems σ.heap r).length := fun h =>
        of_decide_eq_false (Except.ok.inj hc) (Int.ofNat_lt.2 h)
      refine run_cons (o := ⟨scanAt σ false (ix i hi) (σ.heap.lenU r), List.prefix_refl _⟩) ?_
        ⟨_, rfl, ?_⟩
      · rw [LoopRun.run_ite, LoopRun.ite_of_false rfl]
        show (Prog.run _ (.cons _ .nil)).map _ = _
        rw [Prog.run_cons_ok (show Stmt.run _ _ = .ok _ by
          show TRun.assignLocal _ _ _ = _; rw [TRun.assignLocal, len_eval
            (σ := scanAt σ false (ix i hi) slot) (k := .there (.there (.there .here))) hr]
          rfl)]; rfl
      · show σ.push (t := .val .uint) _ = σ.push (t := .val .uint) _
        exact congrArg _ (Subtype.ext (Int.ofNat_inj.2 (show (elems σ.heap r).length = _ by omega)))
  unset σ hr := by
    rw [Prog.run_cons_ok rfl, Prog.run_cons_ok rfl, LoopRun.run_cons_error (loop_error ?_)]; rfl
    exact and_eval rfl (lt_unset (k := .there (.there (.there .here))) hr)

/-- The frame of `firstNegativeGuarded` in its loop: `i`, the result slot. -/
abbrev guardedAt (σ : Entry) (i slot : PrimTy.uint.Denote) : GuardSt :=
  σ.withEnv (Δ := [.val .uint, .val .uint, Ints]) (i, slot, σ.env)
/-- The loop invariant: no negative element before `i`. -/
def GInv (σ : Entry) (r : Ref σ.H) (τ : GuardSt) : Prop :=
  ∃ (i : Nat) (hi : i < 2 ^ 256) (slot : PrimTy.uint.Denote),
    τ = guardedAt σ (ix i hi) slot ∧ i ≤ firstNeg (elems σ.heap r)

/-- The guard `i < xs.length && xs[i] >= 0`: true exactly before the first negative index. -/
theorem guarded_guard {σ : Entry} {r : Ref σ.H} (hr : σ.env.1 = some r)
    {i : Nat} {hi : i < 2 ^ 256} {slot : PrimTy.uint.Denote} (hle : i ≤ firstNeg (elems σ.heap r)) :
    (Val.binop .and rfl rfl (lenV .lt (.there (.there .here)) .here) (.binop .ge rfl rfl
      (readV (.there (.there .here)) .here) (.simple (.lit 0 rfl)))).evalT
        (guardedAt σ (ix i hi) slot) = .ok (decide (i < firstNeg (elems σ.heap r))) := by
  have h := (lt_le_eval (σ := guardedAt σ (ix i hi) slot) (k := .there (.there .here))
    (j := .here) hr).1
  by_cases hl : i < (elems σ.heap r).length
  · have hv := List.getElem?_eq_getElem hl
    generalize (elems σ.heap r)[i] = v at hv
    refine (and_eval (h.trans (congrArg _ (decide_eq_true (Int.ofNat_lt.2 hl))))
      (nonneg_eval (σ := guardedAt σ (ix i hi) slot) (k := .there (.there .here)) (j := .here)
        hr hv)).trans ?_
    have := firstNeg_here hle hv
    exact congrArg _ (decide_eq_decide.2 ⟨fun _ => firstNeg_next hle hv (by omega), by omega⟩)
  · have := firstNeg_le (elems σ.heap r)
    rw [Val.evalT, h.trans (congrArg _ (decide_eq_false fun h => hl (Int.ofNat_lt.1 h))),
      decide_eq_false (by omega)]; rfl

/-- `firstNegativeGuarded` returns the first negative index, by the same induction. -/
theorem firstNegativeGuarded_finds : Finds guarded where
  returns σ r hr := by
    have hL : (elems σ.heap r).length < 2 ^ 256 := σ.heap.len_dyn_lt r
    have hF := firstNeg_le (elems σ.heap r)
    refine run_cons rfl <| run_loop (σ := guardedAt σ (ix 0 (by decide)) (PrimTy.dflt .uint))
      (fun τ => (elems σ.heap r).length - (TEnv.get .here τ.env).1.toNat) (GInv σ r)
      ⟨0, by decide, _, rfl, Nat.zero_le _⟩ ?_ ?_ ?_
    · rintro _ ⟨i, hi, slot, rfl, hle⟩
      exact ⟨_, guarded_guard hr hle⟩
    · rintro _ ⟨i, hi, slot, rfl, hle⟩ hc
      rw [guarded_guard hr hle] at hc
      have hi' : i < firstNeg (elems σ.heap r) := of_decide_eq_true (Except.ok.inj hc)
      exact run_cons (inc_run _ .here (by omega) rfl)
        ⟨_, rfl, ⟨i + 1, _, slot, rfl, hi'⟩, Nat.sub_succ_lt_self _ _ (by omega)⟩
    · rintro _ ⟨i, hi, slot, rfl, hle⟩ hc
      rw [guarded_guard hr hle] at hc
      obtain rfl := Nat.le_antisymm hle (Nat.le_of_not_lt (of_decide_eq_false (Except.ok.inj hc)))
      exact ⟨_, rfl, rfl⟩
  unset σ hr := by
    rw [Prog.run_cons_ok rfl, LoopRun.run_cons_error (loop_error ?_)]; rfl
    exact and_error (lt_unset (k := .there (.there .here)) hr)

/-- `xs.length >= 0`: holds exactly of a set array. -/
abbrev isSet : Fml FindIndex [Ints] := cdlIn![int[] memory se1]{ se1.length >= 0 }
/-- The port's three `ensures`. -/
abbrev ensures : Fml FindIndex [.val .uint, .oldNet, .old, Ints] :=
  cdlIn![int[] memory se1, old, oldNet, uint n]{
    n <= se1.length ∧ (n < se1.length → se1[n] < 0) ∧ (∀ uint j; (j < n → se1[j] >= 0)) }
/-- The frame: every address keeps its net transfer. -/
abbrev ledgerKept : Fml FindIndex [.val .uint, .oldNet, .old, Ints] :=
  cdlIn![int[] memory se1, old, oldNet, uint n]{ ∀ address a; net(a) = net(oldNet, a) }
/-- A lowered condition holds where the condition is true. -/
theorem holds_val {Γ : Ctx} {σ : State FindIndex Γ} (c : Val FindIndex Γ .bool) {b : Bool}
    (h : c.evalT σ = .ok b) : holds σ (Fml.isBool c.lower true) ↔ b = true :=
  holds_eq_of_eval (Val.lower_eval_ok c σ h) rfl

/-- An unset array has no length to compare. -/
theorem isSet_iff (σ : Entry) : holds σ isSet ↔ σ.env.1 ≠ none := by
  refine ⟨fun h hn => ?_, fun h => ?_⟩
  · have h' : (((TEnv.get .here σ.env).map (·.id)).bind _).bind _ = some true := h
    rw [show TEnv.get .here σ.env = none from hn] at h'; cases h'
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
    refine (holds_val (.binop .ge rfl rfl (.mlen (E := .prim .int) (.var .here rfl) rfl)
      (.simple (.lit 0 rfl))) (b := decide ((0 : Int) ≤ (σ.heap.lenU r).1)) ?_).2
        (decide_eq_true (Int.natCast_nonneg _))
    rw [Val.evalT, len_eval (k := .here) hr]; rfl

/-- The port's three `ensures` of the array local `k` and the result local `n`. -/
abbrev ensAt {Γ : Ctx} (k : Idx Γ Ints) (n : Idx Γ (.val .uint)) : Fml FindIndex Γ :=
  .and (.isBool (lenV .le k n).lower true) (.and (.imp (.isBool (lenV .lt k n).lower true)
      (.isBool (Val.lower (.binop .lt rfl rfl (readV k n) (.simple (.lit 0 rfl)))) true))
    (.all (.user "j") .uint (.imp (.isBool (Val.lower (.binop (p := .uint) .lt rfl rfl
        (.simple (.local .here)) (.simple (.local (.there n))))) true)
      (.isBool (Val.lower (.binop .ge rfl rfl (readV (.there k) .here) (.simple (.lit 0 rfl))))
        true))))

/-- They hold where the result local is `result`. -/
theorem ensAt_holds {Γ : Ctx} {τ : State FindIndex Γ} {k : Idx Γ Ints} {n : Idx Γ (.val .uint)}
    {r : Ref τ.H} (hr : TEnv.get k τ.env = some r) (hn : TEnv.get n τ.env = result τ.heap r) :
    holds τ (ensAt k n) := by
  have hF := firstNeg_le (elems τ.heap r)
  have hi : ((TEnv.get n τ.env).1 : Int) = firstNeg (elems τ.heap r) := congrArg Subtype.val hn
  refine ⟨(holds_val _ (lt_le_eval hr).2).2 (decide_eq_true (hi ▸ Int.ofNat_le.2 hF)),
    fun h => ?_, fun v h => ?_⟩
  · have h := of_decide_eq_true ((holds_val _ (lt_le_eval hr).1).1 h)
    have hl : firstNeg (elems τ.heap r) < (elems τ.heap r).length := Int.ofNat_lt.1 (hi ▸ h)
    refine (holds_val _ (neg_eval hr (v := (elems τ.heap r)[firstNeg (elems τ.heap r)]) ?_)).2
      (List.findIdx_getElem (w := hl))
    rw [hi]; exact List.getElem?_eq_getElem hl
  · have h := of_decide_eq_true ((holds_val (σ := τ.push (t := .val .uint) v)
      (.binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.simple (.local (.there n))))
      (b := decide (v.1 < (TEnv.get n τ.env).1)) rfl).1 h)
    have hl : v.1.toNat < firstNeg (elems τ.heap r) := by have := PrimTy.uint_nonneg v; omega
    refine (holds_val _ (nonneg_eval (σ := τ.push (t := .val .uint) v) (k := .there k) (j := .here)
      hr (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hl hF)))).2 ?_
    simpa using List.not_of_lt_findIdx hl

/-- `requires xs.length >= 0` (`isSet`), the port's three `ensures`; a revert otherwise. -/
theorem Finds.total {Γ Γ' Γf : Ctx} {ret : CallRet Γ [.val .uint] Γ'}
    {body : Prog FindIndex ([.val .uint] ++ [Ints]) Γf} (h : Finds body)
    (hret : ∀ σ : Entry, ret.enterT σ = ⟨enter σ, List.prefix_refl _⟩) :
    TotalSpec ret body isSet ensures ledgerKept := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩ <;> rw [hret]
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 ((isSet_iff σ).1 hσ)
    obtain ⟨o, ho, he⟩ := h.returns σ r hr
    rw [show Prog.run _ body = _ from ho]
    refine ⟨(?_ : holds ((o.st.drop body.ext).withOlds _ σ.net σ.storage) _), nofun⟩
    rw [he]; exact ⟨ensAt_holds (k := .there (.there (.there .here))) (n := .here) hr rfl,
      fun _ => congrArg some (decide_eq_true rfl)⟩
  · exact ⟨_, h.unset σ (Classical.byContradiction fun hn => hσ ((isSet_iff σ).2 hn)), .inl rfl⟩

/-- **The total specifications** of both functions. -/
theorem finds_total : TotalSpec (call_part% 1 scanCall) scan isSet ensures ledgerKept ∧
    TotalSpec (call_part% 1 guardedCall) guarded isSet ensures ledgerKept :=
  ⟨firstNegative_finds.total fun _ => rfl, firstNegativeGuarded_finds.total fun _ => rfl⟩
/-- **Counterexample**: `requires true` fails for both, at an unset parameter. -/
theorem true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 scanCall) scan cdlIn![int[] memory se1]{ true } ens frame ∧
    ¬ TotalSpec (call_part% 1 guardedCall) guarded cdlIn![int[] memory se1]{ true } ens frame :=
  ⟨TotalSpec.not_of_reverts ((State.init FindIndex).push (t := Ints) none) trivial
      ⟨_, firstNegative_finds.unset _ rfl, .inl rfl⟩,
    TotalSpec.not_of_reverts ((State.init FindIndex).push (t := Ints) none) trivial
      ⟨_, firstNegativeGuarded_finds.unset _ rfl, .inl rfl⟩⟩

/-- What `requires true` loses, no call reaches: evaluated arguments pass a set array. -/
theorem args_isSet {Γ : Ctx} {σ : State FindIndex Γ} (args : Args FindIndex Γ [Ints])
    {a : TEnv FindIndex σ.H [Ints]} (ha : args.evalT σ = .ok a) : holds (σ.withEnv a) isSet := by
  refine (isSet_iff _).2 ?_
  cases args with
  | snocMemory as R x e =>
    have ha : (as.evalT σ >>= fun r => e.mvalT σ >>= fun v => pure (some v, r)) = .ok a := ha
    cases h : as.evalT σ <;> cases h' : e.mvalT σ <;> rw [h] at ha <;> try rw [h'] at ha
    all_goals cases ha
    exact nofun

/-- **Both functions agree** on every frame: one final state on a set array, one revert on an
unset one. -/
theorem same_run (σ : Entry) :
    (Prog.run (enter σ) scan).map (fun o => o.st.drop scan.ext) =
      (Prog.run (enter σ) guarded).map (fun o => o.st.drop guarded.ext) := by
  cases hr : σ.env.1 with
  | none => rw [firstNegative_finds.unset σ hr, firstNegativeGuarded_finds.unset σ hr]; rfl
  | some r =>
    obtain ⟨o, ho, h⟩ := firstNegative_finds.returns σ r hr
    obtain ⟨o', ho', h'⟩ := firstNegativeGuarded_finds.returns σ r hr
    rw [ho, ho']; exact congrArg Except.ok (h.trans h'.symm)

/-- A call from any caller: the result is pushed, all else kept. -/
theorem Finds.call {Γ Γf : Ctx} {body : Prog FindIndex ([.val .uint] ++ [Ints]) Γf}
    (h : Finds body) {τ : State FindIndex Γ} {r : Ref τ.H} (f : Name) (x : Var)
    {args : Args FindIndex Γ [Ints]} (ha : args.evalT τ = .ok (some r, ())) :
    ∃ o, Stmt.run τ (.call f args (.rets (.snoc .nil .uint x)) body) = .ok o ∧
      o.st = τ.push (t := .val .uint) (result τ.heap r) := by
  obtain ⟨⟨st, e⟩, ho, hd⟩ := h.returns (τ.withEnv (Δ := [Ints]) (some r, ())) r rfl
  refine ⟨⟨st.withEnv (TEnv.append [.val .uint] (TEnv.take [.val .uint] (TEnv.drop body.ext st.env))
    (TEnv.wk e Γ τ.env)), e⟩, ?_, ?_⟩
  · show TRun.call args _ body.ext body.runR τ = _
    rw [TRun.call_eq, ha, ok_bind, TRun.callFrom, show body.runR ((CallRet.rets
      (.snoc .nil .uint x)).enterT (τ.withEnv (Δ := [Ints]) (some r, ()))).st = _ from ho]
    rfl
  · obtain ⟨s, H, hp, env, n, b, t⟩ := st
    simp only [Ends, State.drop, State.push, State.withEnv, State.mk.injEq] at hd
    obtain ⟨rfl, rfl, ⟨⟩, henv, rfl, rfl, rfl⟩ := hd
    show State.withEnv _ (TEnv.append _ (TEnv.take _ (TEnv.drop body.ext env)) _) = _
    rw [eq_of_heq henv, TEnv.wk_self]; rfl

/-- **The port's `correctnessTarget` is valid** (`⊨ᶠ`, not the derivation `⊢` of a census row). -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  intro σ xs _
  match xs with
  | none => exact ⟨trivial, nofun⟩
  | some r =>
    have hrun : ∀ {Γ₁ : Ctx} {P : Prog FindIndex [Ints] Γ₁} {φ : Fml FindIndex Γ₁},
        (∃ o, Prog.run (σ.push (t := Ints) (some r)) P = .ok o ∧ holds o.st φ) →
          holds (σ.push (t := Ints) (some r)) (.modal .box P .nil φ) := by
      rintro _ _ _ ⟨o, ho, hφ⟩
      rw [holds_modal_iff, Prog.runSt, ho]; exact ⟨hφ, nofun⟩
    refine hrun (run_cons (Q := (holds · _)) rfl (run_cons (Q := (holds · _)) rfl ?_))
    obtain ⟨⟨_, _⟩, hc, rfl⟩ := firstNegative_finds.call "firstNegative" (.fresh "se" 3)
      (τ := ((σ.push (t := Ints) (some r)).push (t := .val .uint) (PrimTy.dflt .uint)).push
        (t := Ints) (some r)) (r := r)
      (args := .snocMemory .nil _ (.fresh "mv" 2) (.var .here rfl)) rfl
    refine run_cons (Q := (holds · _)) hc ⟨_, rfl, ?_⟩
    exact ensAt_holds (k := .there (.there (.there .here))) (n := .there (.there .here))
      (r := r) rfl rfl

/-- A frame whose array holds `l`. -/
def entry (l : List PrimTy.int.Denote) (h : l.length < 2 ^ 256) : Entry :=
  { storage := Storage.init FindIndex, H := [.array (.prim .int)],
    heap := ((⟨l, h⟩ : {l : List PrimTy.int.Denote // l.length < 2 ^ 256}), ()),
    env := (some ⟨0, rfl⟩, ()) }
/-- The body returns `n` on the array `l`. -/
def Gives {Γf : Ctx} (body : Prog FindIndex [.val .uint, Ints] Γf) (l : List PrimTy.int.Denote)
    (n : Nat) : Prop := ∀ h, ∃ o, Prog.run (enter (entry l h)) body = .ok o ∧
      (TEnv.get .here (o.st.drop body.ext).env).1 = n
theorem Finds.gives {Γf : Ctx} {body : Prog FindIndex [.val .uint, Ints] Γf} (h : Finds body)
    (l) : Gives body l (firstNeg l) := fun hl => by
  obtain ⟨o, ho, hd⟩ := h.returns (entry l hl) ⟨0, rfl⟩ rfl
  refine ⟨o, ho, hd ▸ ?_⟩
  show ((firstNeg (elems (entry l hl).heap _) : Nat) : Int) = _
  rw [elems, MObj.elems_dyn]; rfl
/-- **Controls**: on the empty array both return `0`, the length; on `[3, -1, -2]` both return
`1`, `firstNegative` from inside the loop. -/
theorem controls : Gives scan [] 0 ∧ Gives guarded [] 0 ∧
    Gives scan [⟨3, rfl⟩, ⟨-1, rfl⟩, ⟨-2, rfl⟩] 1 ∧
    Gives guarded [⟨3, rfl⟩, ⟨-1, rfl⟩, ⟨-2, rfl⟩] 1 :=
  ⟨firstNegative_finds.gives _, firstNegativeGuarded_finds.gives _,
    firstNegative_finds.gives _, firstNegativeGuarded_finds.gives _⟩

/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.finds_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finds_total
/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms true_not_total
/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.args_isSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms args_isSet
/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_run
/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.correctnessTarget_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms correctnessTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.FindIndex.controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms controls

end Solidity.Examples.TotalSpecs.FindIndex
