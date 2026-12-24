import Solidity.Examples.Benchmark.Algorithms.BinarySearch
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Termination

/-!
# Binary search never reverts, and is correct on sorted arrays

Total specifications of `search` and `lowerBound` (`Benchmark/Algorithms/BinarySearch.lean`).
* Every array, sorted or not: where `lo < hi <= xs.length`, as the invariants keep it, the
  midpoint lies in `[lo, hi)` (`mid_eval`) and no turn of either loop reverts (`search_turn`,
  `lowerBound_turn`); both bodies return, by the measure `hi - lo`
  (`search_returns`, `lowerBound_returns`).
* A sorted array: `search` returns an index of `key`, or the length when `key` is absent
  (`Found`); `lowerBound` returns the leftmost insertion point (`Leftmost`).
* `search_total`, `lowerBound_total`: sortedness is a premise of `ensures`. `requires` says only
  that `xs` is an array: a frame's memory parameter may also be unset, where the bodies revert,
  so a literal `requires true` is false (`not_total_true`). Every call meets it (`requires_at_call`).
* `sorted_not_total`: sortedness as `requires` is not total.
* `search_correct`: the port's `correctnessTarget` is valid.

Exhaustion: a diamond accepts an exhausted run (`Modality.afterRunTR`), so the specifications
alone do not exclude one. The run theorems do: their runs are `.ok`. The specifications' `frame`
is `true`; that only locals change is in the run theorems.
-/

namespace Solidity.Examples.TotalSpecs.BinarySearch

open Solidity.Examples.Benchmark.Algorithms.BinarySearch
open Support
open scoped Scoped

local instance : InContract := ⟨BinarySearch⟩

/-- A `uint` value. -/
abbrev U := PrimTy.uint.Denote

/-- The type of `xs`. -/
abbrev Arr : RefTy := .array (.prim .uint)

/-- The parameters `(uint[] memory xs, uint key)`, the last one first. -/
abbrev Params : Ctx := [.val .uint, .mem Arr]

def searchCall : Fml BinarySearch [] :=
  dl!{ [ uint[] memory xs; uint key; uint r; r = search(xs, key); ] true }
def lowerBoundCall : Fml BinarySearch [] :=
  dl!{ [ uint[] memory xs; uint key; uint r; r = lowerBound(xs, key); ] true }

/-- The lowered body of `search`: an early `return` sets a flag and the result slot. -/
def searchBody := call_part% 2 searchCall
/-- The lowered body of `lowerBound`. -/
def lowerBoundBody := call_part% 2 lowerBoundCall

/-- The first loop of a program: its guard and body. -/
elab "loop_part% " i:num P:term : term => do
  let mut p ← Lean.Meta.whnf (← Lean.Elab.Term.elabTerm P none)
  while p.isAppOf ``Prog.cons do
    let s ← Lean.Meta.whnf p.getAppArgs[p.getAppArgs.size - 2]!
    if s.isAppOf ``Stmt.loop then return s.getAppArgs[s.getAppArgs.size - 3 + i.getNat]!
    p ← Lean.Meta.whnf p.getAppArgs.back!
  throwError "loop_part%: no loop"

def searchAnn := loop_part% 0 searchBody
def searchGuard := loop_part% 1 searchBody
def searchTurn := loop_part% 2 searchBody
def lowerAnn := loop_part% 0 lowerBoundBody
def lowerGuard := loop_part% 1 lowerBoundBody
def lowerTurn := loop_part% 2 lowerBoundBody

/-- The elements of the array `r` names in `σ`'s memory. -/
def elems {Γ : Ctx} (σ : State BinarySearch Γ) (r : HRef σ.H Arr) : List U :=
  MObj.elems .dyn (σ.heap.get r)

theorem ofInt_some {n : Int} (h0 : 0 ≤ n)
    (h1 : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    ∃ m : U, PrimTy.uint.ofInt? n = some m ∧ m.1 = n := by
  have h := CloseS.inRange_uint_of h0 h1
  exact ⟨⟨n, h⟩, dif_pos h, rfl⟩

abbrev SCtx : Ctx := [.val .bool, .val .uint, .val .uint, .val .uint, .val .uint, .mem Arr]
abbrev LCtx : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint, .mem Arr]

/-- `search`'s loop head: `σ`'s storage, ledger and memory, the locals as given. -/
def sHead {Γ : Ctx} (σ : State BinarySearch Γ) (r : HRef σ.H Arr) (key : U) (f : Bool) (lo hi ret : U) :
    State BinarySearch SCtx :=
  σ.withEnv (show TEnv BinarySearch σ.H SCtx from (f, hi, lo, ret, key, some r, ()))

/-- `lowerBound`'s loop head. -/
def lHead {Γ : Ctx} (σ : State BinarySearch Γ) (r : HRef σ.H Arr) (key : U) (lo hi ret : U) :
    State BinarySearch LCtx :=
  σ.withEnv (show TEnv BinarySearch σ.H LCtx from (hi, lo, ret, key, some r, ()))

section Steps
variable {Γ Γ' : Ctx} {σ : State BinarySearch Γ}

theorem runSt_decl {p : PrimTy} {x : Var} {e : Val BinarySearch Γ p} {v : p.Denote}
    {P : Prog BinarySearch (.val p :: Γ) Γ'} (h : e.evalT σ = .ok v) :
    Prog.runSt σ (.cons (.declLocal p x (some e)) P) = Prog.runSt (σ.push (t := .val p) v) P := by
  rw [Prog.runSt_declLocal_cons, h]; rfl

theorem runSt_assign {p : PrimTy} {i : Idx Γ (.val p)} {e : Val BinarySearch Γ p} {v : p.Denote}
    {P : Prog BinarySearch Γ Γ'} (h : e.evalT σ = .ok v) :
    Prog.runSt σ (.cons (.assignLocal i e) P) = Prog.runSt (σ.setLocal i v) P := by
  rw [Prog.runSt_cons, Stmt.runSt_assignLocal, h]; rfl

theorem runSt_ite {Γ₁ Γ₂ : Ctx} {c : Val BinarySearch Γ .bool} {b : Bool}
    {T : Prog BinarySearch Γ Γ₁} {E : Prog BinarySearch Γ Γ₂} {P : Prog BinarySearch Γ Γ'}
    (h : c.evalT σ = .ok b) :
    Prog.runSt σ (.cons (.ite c T E) P) =
      (if b then (Prog.runSt σ T).map (State.drop T.ext) else (Prog.runSt σ E).map (State.drop E.ext)).bind
        (Prog.runSt · P) := by
  rw [Prog.runSt_cons, Stmt.runSt_ite, h]; rfl

/-- A turn whose test `c` holds: the midpoint `m` declared, then one local set. -/
theorem runSt_turn {p q : PrimTy} {x : Var} {e : Val BinarySearch Γ p} {m : p.Denote}
    {c : Val BinarySearch (.val p :: Γ) .bool} {i : Idx (.val p :: Γ) (.val q)}
    {d : Val BinarySearch (.val p :: Γ) q} {v : q.Denote} {Γ₂ : Ctx}
    {E : Prog BinarySearch (.val p :: Γ) Γ₂} (he : e.evalT σ = .ok m)
    (hc : c.evalT (σ.push (t := .val p) m) = .ok true)
    (hd : d.evalT (σ.push (t := .val p) m) = .ok v) :
    Prog.runSt σ (.cons (.declLocal p x (some e)) (.cons (.ite c (.cons (.assignLocal i d) .nil) E) .nil)) =
      .ok ((σ.push (t := .val p) m).setLocal i v) := by
  rw [runSt_decl he, runSt_ite hc, if_pos rfl, runSt_assign hd]; rfl

/-- **The midpoint**: where `lo < hi`, `lo + (hi - lo) / 2` is evaluated without a
revert and lies in `[lo, hi)`. -/
theorem mid_eval (σ : State BinarySearch Γ) (lo hi : Idx Γ (.val .uint))
    (h : (TEnv.get lo σ.env : U).1 < (TEnv.get hi σ.env : U).1) :
    ∃ m : U, ((TEnv.get lo σ.env : U).1 ≤ m.1 ∧ m.1 < (TEnv.get hi σ.env : U).1) ∧
      Val.evalT σ (p := .uint) (.binop .add rfl rfl (.simple (.local lo)) (.binop .div rfl rfl
        (.binop .sub rfl rfl (.simple (.local hi)) (.simple (.local lo)))
        (.simple (.lit 2 rfl)))) = .ok m := by
  have hl := CloseS.uintRange (TEnv.get lo σ.env)
  have hh := CloseS.uintRange (TEnv.get hi σ.env)
  obtain ⟨d, hd, hd'⟩ := ofInt_some (n := (TEnv.get hi σ.env : U).1 - (TEnv.get lo σ.env : U).1)
    (by omega) (by omega)
  obtain ⟨q, hq, hq'⟩ := ofInt_some (n := Int.tdiv d.1 2)
    (by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega)
    (by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega)
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hq'
  obtain ⟨m, hm, hm'⟩ := ofInt_some (n := (TEnv.get lo σ.env : U).1 + q.1) (by omega) (by omega)
  refine ⟨m, by omega, ?_⟩
  have e1 : BinOp.evalT .sub (p := .uint) rfl (TEnv.get hi σ.env) (TEnv.get lo σ.env) = some d := hd
  have e2 : BinOp.evalT .div (p := .uint) rfl d (PrimTy.ofLit .uint 2 rfl) = some q := hq
  have e3 : BinOp.evalT .add (p := .uint) rfl (TEnv.get lo σ.env) q = some m := hm
  simp only [Val.evalT, Simple.evalT, BinOp.shortT, bind, Except.bind, e1, e2, e3, TRes.ofOpt]

theorem succ_eval (σ : State BinarySearch Γ) (i : Idx Γ (.val .uint)) {m : U}
    (h : PrimTy.uint.ofInt? ((TEnv.get i σ.env : U).1 + 1) = some m) :
    Val.evalT σ (p := .uint) (.binop .add rfl rfl (.simple (.local i)) (.simple (.lit 1 rfl))) = .ok m := by
  have e : BinOp.evalT .add (p := .uint) rfl (TEnv.get i σ.env) (PrimTy.ofLit .uint 1 rfl) = some m := h
  simp only [Val.evalT, Simple.evalT, BinOp.shortT, bind, Except.bind, e, TRes.ofOpt]

theorem lt_eval {e : Val BinarySearch Γ .uint} {v : U} (h : e.evalT σ = .ok v)
    {y : Simple BinarySearch Γ .uint} : Val.evalT σ (p := .bool) (.binop .lt rfl rfl e (.simple y)) =
      .ok (decide (v.1 < (y.evalT σ).1)) := by
  simp only [Val.evalT, h, BinOp.shortT, bind, Except.bind]; rfl

theorem lt_eval' {e : Val BinarySearch Γ .uint} {v : U} (h : e.evalT σ = .ok v)
    {x : Simple BinarySearch Γ .uint} : Val.evalT σ (p := .bool) (.binop .lt rfl rfl (.simple x) e) =
      .ok (decide ((x.evalT σ).1 < v.1)) := by
  simp only [Val.evalT, h, BinOp.shortT, bind, Except.bind]; rfl

end Steps

variable {Γ : Ctx} (σ : State BinarySearch Γ) (r : HRef σ.H Arr) (key : U)

/-- **No operation of `search`'s loop body reverts**, sorted or not: from a head with
`lo < hi <= xs.length` the turn returns, its midpoint `m` in `[lo, hi)`. -/
theorem search_turn (lo hi ret : U) (h : lo.1 < hi.1) (hn : hi.1 ≤ (elems σ r).length) :
    ∃ m v : U, (lo.1 ≤ m.1 ∧ m.1 < hi.1) ∧ (elems σ r)[m.1.toNat]? = some v ∧
      ∃ f' lo' hi' ret', (Prog.runSt (sHead σ r key false lo hi ret) searchTurn).map
          (State.drop searchTurn.ext) = .ok (sHead σ r key f' lo' hi' ret') ∧
        ((v.1 < key.1 ∧ f' = false ∧ lo'.1 = m.1 + 1 ∧ hi' = hi) ∨
         (key.1 < v.1 ∧ f' = false ∧ lo' = lo ∧ hi' = m) ∨
         (v = key ∧ f' = true ∧ lo' = lo ∧ hi' = hi ∧ ret' = m)) := by
  obtain ⟨m, hm, he⟩ := mid_eval (sHead σ r key false lo hi ret)
    (.there (.there .here)) (.there .here) h
  replace hm : lo.1 ≤ m.1 ∧ m.1 < hi.1 := hm
  have hl := CloseS.uintRange lo
  have hh := CloseS.uintRange hi
  obtain ⟨v, hv⟩ : ∃ v, (elems σ r)[m.1.toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨m, v, hm, hv, ?_⟩
  obtain ⟨m', h1, h2⟩ := ofInt_some (n := m.1 + 1) (by omega) (by omega)
  let τ := (sHead σ r key false lo hi ret).push (t := .val .uint) m
  have rd : Val.evalT τ (p := .uint) (.readMem (.index .dyn (.var (.there (.there (.there (.there
      (.there (.there .here)))))) rfl) (.simple (.local .here)))) = .ok v := by
    show TRes.ofOpt (elems σ r)[m.1.toNat]? = _
    rw [hv]; rfl
  have c1 := lt_eval rd (y := .local (.there (.there (.there (.there (.there .here))))))
  have c2 := lt_eval' rd (x := .local (.there (.there (.there (.there (.there .here))))))
  by_cases hc : v.1 < key.1
  · refine ⟨false, m', hi, ret, ?_, .inl ⟨hc, rfl, h2, rfl⟩⟩
    exact congrArg (Except.map _) (runSt_turn he (c1.trans (congrArg Except.ok (decide_eq_true hc)))
      (succ_eval τ .here h1))
  have c1 := c1.trans (congrArg Except.ok (decide_eq_false hc))
  by_cases hc' : key.1 < v.1
  · refine ⟨false, lo, m, ret, ?_, .inr (.inl ⟨hc', rfl, rfl, rfl⟩)⟩
    exact congrArg (Except.map _) ((runSt_decl he).trans ((runSt_ite c1).trans
      (congrArg (Except.bind · _) (congrArg (Except.map _) (runSt_ite (c2.trans
        (congrArg Except.ok (decide_eq_true hc'))))))))
  · refine ⟨true, lo, hi, m, ?_, .inr (.inr ⟨Subtype.ext (by omega), rfl, rfl, rfl, rfl⟩)⟩
    exact congrArg (Except.map _) ((runSt_decl he).trans ((runSt_ite c1).trans
      (congrArg (Except.bind · _) (congrArg (Except.map _) (runSt_ite (c2.trans
        (congrArg Except.ok (decide_eq_false hc'))))))))

theorem search_guard (f : Bool) (lo hi ret : U) :
    searchGuard.evalT (sHead σ r key f lo hi ret) = .ok (!f && decide (lo.1 < hi.1)) := by
  cases f <;> rfl

/-- **No operation of `lowerBound`'s loop body reverts**, sorted or not, from a head with
`lo < hi <= xs.length`; its midpoint `m` lies in `[lo, hi)`. -/
theorem lowerBound_turn (lo hi ret : U) (h : lo.1 < hi.1) (hn : hi.1 ≤ (elems σ r).length) :
    ∃ m v : U, (lo.1 ≤ m.1 ∧ m.1 < hi.1) ∧ (elems σ r)[m.1.toNat]? = some v ∧
      ∃ lo' hi', (Prog.runSt (lHead σ r key lo hi ret) lowerTurn).map
          (State.drop lowerTurn.ext) = .ok (lHead σ r key lo' hi' ret) ∧
        ((v.1 < key.1 ∧ lo'.1 = m.1 + 1 ∧ hi' = hi) ∨ (key.1 ≤ v.1 ∧ lo' = lo ∧ hi' = m)) := by
  obtain ⟨m, hm, he⟩ := mid_eval (lHead σ r key lo hi ret) (.there .here) .here h
  replace hm : lo.1 ≤ m.1 ∧ m.1 < hi.1 := hm
  have hl := CloseS.uintRange lo
  have hh := CloseS.uintRange hi
  obtain ⟨v, hv⟩ : ∃ v, (elems σ r)[m.1.toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨m, v, hm, hv, ?_⟩
  obtain ⟨m', h1, h2⟩ := ofInt_some (n := m.1 + 1) (by omega) (by omega)
  let τ := (lHead σ r key lo hi ret).push (t := .val .uint) m
  have rd : Val.evalT τ (p := .uint) (.readMem (.index .dyn (.var (.there (.there (.there (.there
      (.there .here))))) rfl) (.simple (.local .here)))) = .ok v := by
    show TRes.ofOpt (elems σ r)[m.1.toNat]? = _
    rw [hv]; rfl
  have c1 := lt_eval rd (y := .local (.there (.there (.there (.there .here)))))
  by_cases hc : v.1 < key.1
  · refine ⟨m', hi, ?_, .inl ⟨hc, h2, rfl⟩⟩
    exact congrArg (Except.map _) (runSt_turn he (c1.trans (congrArg Except.ok (decide_eq_true hc)))
      (succ_eval τ .here h1))
  · refine ⟨lo, m, ?_, .inr ⟨by omega, rfl, rfl⟩⟩
    exact congrArg (Except.map _) ((runSt_decl he).trans (runSt_ite (c1.trans
      (congrArg Except.ok (decide_eq_false hc)))))

/-! ## The loops, by the measure `hi - lo` -/

/-- Sorted, equal neighbours allowed. -/
def Sorted (l : List U) : Prop :=
  ∀ (i j : Nat) (a b : U), i < j → l[i]? = some a → l[j]? = some b → a.1 ≤ b.1

/-- A loop whose turns return in the invariant with a smaller measure returns. -/
theorem loop_returns {Γ Γ₁ : Ctx} {σ : State BinarySearch Γ} {a : LoopAnn BinarySearch Γ}
    {c : Val BinarySearch Γ .bool} {body : Prog BinarySearch Γ Γ₁} (rank : State BinarySearch Γ → Nat)
    {I : State BinarySearch Γ → Prop} (hI : I σ) (hc : ∀ τ, I τ → ∃ b, c.evalT τ = .ok b)
    (ht : ∀ τ, I τ → c.evalT τ = .ok true → ∃ τ', (Prog.runSt τ body).map (State.drop body.ext) = .ok τ' ∧
      I τ' ∧ rank τ' < rank τ) :
    ∃ τ, Stmt.runSt σ (.loop a c body) = .ok τ ∧ I τ ∧ c.evalT τ = .ok false := by
  obtain ⟨o, ho, h⟩ := Stmt.loop_terminates_of_wellFounded σ a c body Nat.lt_wfRel.wf rank
    (G := fun τ => I τ ∧ c.evalT τ = .ok false) hI
    (fun τ hτ => by obtain ⟨b, hb⟩ := hc τ hτ; cases b <;> simp [hb])
    (fun τ hτ hb => by
      obtain ⟨τ', h, hI', hr⟩ := ht τ hτ hb
      unfold Prog.runSt at h
      cases e : Prog.run τ body with
      | error => rw [e] at h; cases h
      | ok o => rw [e] at h; cases h; exact ⟨o, rfl, hI', hr⟩)
    fun τ hτ hb => ⟨hτ, hb⟩
  exact ⟨o.st, by unfold Stmt.runSt; rw [ho]; rfl, h⟩

/-- `search`'s loop invariant: the bounds and a returned index's key for every array, the
prefix below and the suffix above `key` for a sorted one. -/
def SearchInv (l : List U) (f : Bool) (lo hi ret : U) : Prop :=
  (lo.1 ≤ hi.1 ∧ hi.1 ≤ l.length) ∧ (f = true → l[ret.1.toNat]? = some key) ∧
  (Sorted l → ∀ (j : Nat) (v : U), l[j]? = some v → ((j : Int) < lo.1 → v.1 < key.1) ∧
    (hi.1 ≤ j → key.1 < v.1))

theorem search_loop (lo hi ret : U) (h : SearchInv key (elems σ r) false lo hi ret) :
    ∃ f lo' hi' ret', Stmt.runSt (sHead σ r key false lo hi ret)
        (.loop searchAnn searchGuard searchTurn) = .ok (sHead σ r key f lo' hi' ret') ∧
      SearchInv key (elems σ r) f lo' hi' ret' ∧ (f = false → hi'.1 ≤ lo'.1) := by
  obtain ⟨τ, hτ, ⟨f, lo', hi', ret', rfl, hI⟩, hg⟩ := loop_returns (a := searchAnn)
    (c := searchGuard) (body := searchTurn) (σ := sHead σ r key false lo hi ret)
    (fun τ => bif TEnv.get (.here : Idx SCtx (.val .bool)) τ.env then 0 else
      ((TEnv.get (.there .here : Idx SCtx (.val .uint)) τ.env : U).1 -
        (TEnv.get (.there (.there .here) : Idx SCtx (.val .uint)) τ.env : U).1).toNat)
    (I := fun τ => ∃ f lo hi ret, τ = sHead σ r key f lo hi ret ∧ SearchInv key (elems σ r) f lo hi ret)
    ⟨_, _, _, _, rfl, h⟩
    (by rintro _ ⟨f, lo, hi, ret, rfl, -⟩; exact ⟨_, search_guard σ r key f lo hi ret⟩)
    (by
      rintro _ ⟨f, lo, hi, ret, rfl, ⟨hb, hk, hs⟩⟩ hg
      rw [search_guard] at hg
      have hg : (!f && decide (lo.1 < hi.1)) = true := Except.ok.inj hg
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
      obtain ⟨rfl, hlt⟩ := hg
      obtain ⟨m, v, hm, hv, f', lo', hi', ret', hrun, hcase⟩ := search_turn σ r key lo hi ret hlt hb.2
      refine ⟨_, hrun, ⟨_, _, _, _, rfl, ?_⟩, ?_⟩
      · have h0 := CloseS.uintRange lo
        rcases hcase with ⟨hc, rfl, e, rfl⟩ | ⟨hc, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · refine ⟨by omega, nofun, fun S j w hw => ⟨fun hj => ?_, (hs S j w hw).2⟩⟩
          rcases Nat.lt_trichotomy j m.1.toNat with h | rfl | h
          · have := S j _ w v h hw hv; omega
          · rw [hv] at hw; cases hw; exact hc
          · omega
        · refine ⟨by omega, nofun, fun S j w hw => ⟨(hs S j w hw).1, fun hj => ?_⟩⟩
          rcases Nat.lt_trichotomy j hi'.1.toNat with h | rfl | h
          · omega
          · rw [hv] at hw; cases hw; exact hc
          · have := S _ j v w h hv hw; omega
        · exact ⟨hb, fun _ => hv, hs⟩
      · show (bif f' then 0 else (hi'.1 - lo'.1).toNat) < (hi.1 - lo.1).toNat
        rcases hcase with ⟨_, rfl, e, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, _⟩ <;>
          simp only [cond_true, cond_false] <;> omega)
  refine ⟨f, lo', hi', ret', hτ, hI, ?_⟩
  rintro rfl
  rw [search_guard] at hg
  exact Int.not_lt.1 (of_decide_eq_false (Except.ok.inj hg))

/-- `lowerBound`'s loop invariant. -/
def LowerInv (l : List U) (lo hi : U) : Prop :=
  (lo.1 ≤ hi.1 ∧ hi.1 ≤ l.length) ∧
  (Sorted l → ∀ (j : Nat) (v : U), l[j]? = some v → ((j : Int) < lo.1 → v.1 < key.1) ∧
    (hi.1 ≤ j → key.1 ≤ v.1))

theorem lowerBound_loop (lo hi ret : U) (h : LowerInv key (elems σ r) lo hi) :
    ∃ lo' hi', Stmt.runSt (lHead σ r key lo hi ret)
        (.loop lowerAnn lowerGuard lowerTurn) = .ok (lHead σ r key lo' hi' ret) ∧
      LowerInv key (elems σ r) lo' hi' ∧ hi'.1 ≤ lo'.1 := by
  have guard (lo hi : U) : lowerGuard.evalT (lHead σ r key lo hi ret) = .ok (decide (lo.1 < hi.1)) := rfl
  obtain ⟨τ, hτ, ⟨lo', hi', rfl, hI⟩, hg⟩ := loop_returns (a := lowerAnn)
    (c := lowerGuard) (body := lowerTurn) (σ := lHead σ r key lo hi ret)
    (fun τ => ((TEnv.get (.here : Idx LCtx (.val .uint)) τ.env : U).1 -
        (TEnv.get (.there .here : Idx LCtx (.val .uint)) τ.env : U).1).toNat)
    (I := fun τ => ∃ lo hi, τ = lHead σ r key lo hi ret ∧ LowerInv key (elems σ r) lo hi)
    ⟨_, _, rfl, h⟩ (by rintro _ ⟨lo, hi, rfl, -⟩; exact ⟨_, guard lo hi⟩)
    (by
      rintro _ ⟨lo, hi, rfl, ⟨hb, hs⟩⟩ hg
      have hlt := of_decide_eq_true (Except.ok.inj ((guard lo hi).symm.trans hg))
      obtain ⟨m, v, hm, hv, lo', hi', hrun, hcase⟩ := lowerBound_turn σ r key lo hi ret hlt hb.2
      have h0 := CloseS.uintRange lo
      refine ⟨_, hrun, ⟨_, _, rfl, ?_⟩, ?_⟩
      · rcases hcase with ⟨hc, e, rfl⟩ | ⟨hc, rfl, rfl⟩
        · refine ⟨by omega, fun S j w hw => ⟨fun hj => ?_, (hs S j w hw).2⟩⟩
          rcases Nat.lt_trichotomy j m.1.toNat with h | rfl | h
          · have := S j _ w v h hw hv; omega
          · rw [hv] at hw; cases hw; exact hc
          · omega
        · refine ⟨by omega, fun S j w hw => ⟨(hs S j w hw).1, fun hj => ?_⟩⟩
          rcases Nat.lt_trichotomy j hi'.1.toNat with h | rfl | h
          · omega
          · rw [hv] at hw; cases hw; exact hc
          · have := S _ j v w h hv hw; omega
      · show (hi'.1 - lo'.1).toNat < (hi.1 - lo.1).toNat
        rcases hcase with ⟨_, e, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega)
  exact ⟨lo', hi', hτ, hI, Int.not_lt.1 (of_decide_eq_false (Except.ok.inj ((guard lo' hi').symm.trans hg)))⟩

/-! ## The calls' bodies -/

/-- A frame of the parameters `xs` (set to `r`) and `key`, as a call enters it: the result
slot on top. -/
def entered (ret : U) : State BinarySearch (.val .uint :: Params) :=
  σ.withEnv (show TEnv BinarySearch σ.H (.val .uint :: Params) from (ret, key, some r, ()))

/-- What `search` returns: at most the length; the length, or an index holding `key`; and on
a sorted array the length only if `key` is absent. -/
def Found (l : List U) (ret : U) : Prop :=
  ret.1 ≤ l.length ∧ (ret.1 < l.length → l[ret.1.toNat]? = some key) ∧
  (Sorted l → ret.1 = l.length → ∀ (j : Nat) (v : U), l[j]? = some v → v ≠ key)

/-- **`search` always returns**, on every array (`Found`), and changes nothing but its locals. -/
theorem search_returns (ret₀ : U) : ∃ f lo hi ret,
    Prog.runSt (entered σ r key ret₀) searchBody = .ok (sHead σ r key f lo hi ret) ∧
      Found key (elems σ r) ret := by
  let zero : U := ⟨0, rfl⟩
  have hn : (σ.heap.lenU r).1 = (elems σ r).length := rfl
  obtain ⟨f, lo, hi, ret, hrun, ⟨hb, hk, hs⟩, hx⟩ := search_loop σ r key zero (σ.heap.lenU r) ret₀
    ⟨⟨(CloseS.uintRange _).1, Int.le_of_eq hn⟩, nofun, fun _ j v hv =>
      ⟨fun hj => absurd hj (by show ¬ (j : Int) < 0; omega), fun hj => by
        have := (List.getElem?_eq_some_iff.1 hv).1; omega⟩⟩
  have start : Prog.runSt (entered σ r key ret₀) searchBody = _ :=
    (runSt_decl (v := zero) rfl).trans <| (runSt_decl (v := σ.heap.lenU r) rfl).trans <|
      (runSt_decl (p := .bool) (v := (false : Bool)) rfl).trans <|
      (Prog.runSt_cons _ _ _).trans (congrArg (Except.bind · _) hrun)
  cases f with
  | true =>
    have h := (List.getElem?_eq_some_iff.1 (hk rfl)).1
    have := CloseS.uintRange ret
    exact ⟨_, _, _, _, start.trans (runSt_ite (b := true) rfl), by omega, fun _ => hk rfl,
      fun _ e => by omega⟩
  | false =>
    refine ⟨false, lo, hi, σ.heap.lenU r, start.trans ((runSt_ite (b := false) rfl).trans rfl), Int.le_of_eq hn,
      fun h => by omega, fun S _ j v hv => ?_⟩
    have hx := hx rfl
    rintro rfl
    have := hs S j v hv
    by_cases hj : (j : Int) < lo.1
    · exact Int.lt_irrefl _ (this.1 hj)
    · exact Int.lt_irrefl _ (this.2 (by omega))

/-- The leftmost insertion point: elements below it are smaller than `key`, the rest are not. -/
def Leftmost (l : List U) (ret : U) : Prop :=
  ret.1 ≤ l.length ∧ (Sorted l → ∀ (j : Nat) (v : U), l[j]? = some v →
    ((j : Int) < ret.1 → v.1 < key.1) ∧ (ret.1 ≤ j → key.1 ≤ v.1))

/-- **`lowerBound` always returns**, on a sorted array the leftmost insertion point. -/
theorem lowerBound_returns (ret₀ : U) : ∃ lo hi ret,
    Prog.runSt (entered σ r key ret₀) lowerBoundBody = .ok (lHead σ r key lo hi ret) ∧
      Leftmost key (elems σ r) ret := by
  let zero : U := ⟨0, rfl⟩
  have hn : (σ.heap.lenU r).1 = (elems σ r).length := rfl
  obtain ⟨lo, hi, hrun, ⟨hb, hs⟩, hx⟩ := lowerBound_loop σ r key zero (σ.heap.lenU r) ret₀
    ⟨⟨(CloseS.uintRange _).1, Int.le_of_eq hn⟩, fun _ j v hv =>
      ⟨fun hj => absurd hj (by show ¬ (j : Int) < 0; omega), fun hj => by
        have := (List.getElem?_eq_some_iff.1 hv).1; omega⟩⟩
  refine ⟨lo, hi, lo, (runSt_decl (v := zero) rfl).trans <| (runSt_decl (v := σ.heap.lenU r) rfl).trans <|
    (Prog.runSt_cons _ _ _).trans <| (congrArg (Except.bind · _) hrun).trans
      (runSt_assign (v := lo) rfl), by omega, fun S j v hv => ⟨(hs S j v hv).1, fun hj => (hs S j v hv).2 (by omega)⟩⟩

/-! ## Total specifications -/

variable {Γ' : Ctx} {ret : CallRet Γ [.val .uint] Γ'}

/-- However the caller receives the one `uint`, the body is entered with it at `0`. -/
theorem enterT_uint (ret : CallRet Γ [.val .uint] Γ') (σ : State BinarySearch Params) :
    (ret.enterT σ).st = σ.push (t := .val .uint) (PrimTy.dflt .uint) := by
  cases ret with
  | val => rfl
  | rets bs => cases bs with | snoc bs _ _ => cases bs; rfl

/-- `requires`: `xs` is an array.  A frame's memory parameter may also be unset, as no
call leaves it (`requires_at_call`); no condition on the elements. -/
abbrev isArray : Fml BinarySearch Params := Fml.refInputs BinarySearch Params

abbrev Post : Ctx := [.val .uint] ++ (Olds ++ Params)

def searchEnsures : Fml BinarySearch Post :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{
    (∀ uint i; ∀ uint j; (i < j ∧ j < xs.length → xs[i] <= xs[j])) →
      res <= xs.length ∧ (res < xs.length → xs[res] == key) ∧
        (res == xs.length → (∀ uint j; (j < xs.length → xs[j] != key))) }

def sortedReq : Fml BinarySearch Params :=
  cdlIn![uint[] memory xs, uint key]{ ∀ uint i; ∀ uint j; (i < j ∧ j < xs.length → xs[i] <= xs[j]) }


section Read
variable {Γ : Ctx} {σ : State BinarySearch Γ} {i : Idx Γ (.mem Arr)} {r : HRef σ.H Arr}

theorem len_denote (h : TEnv.get i σ.env = some r) :
    (Tm.app2 .mlen (.app0 .memory) (.pvI i) : Tm BinarySearch Γ _).denote σ = some (σ.heap.lenU r) := by
  simp only [Tm.denote, Tm.eval, h]
  exact σ.glob.memT.lenId_ref r

theorem read_denote (h : TEnv.get i σ.env = some r) (k : Idx Γ (.val .uint)) :
    (Tm.app2 .read (.app0 .memory) (.app2 (.mat .dyn) (.pvI i) (.pvV k)) : Tm BinarySearch Γ (.val .uint)).denote σ =
      (elems σ r)[(TEnv.get k σ.env : U).1.toNat]? := by
  have e : σ.glob.memT.readT (T := .prim .uint) (.index r.id .dyn (TEnv.get k σ.env)) =
      σ.heap.index r .dyn (TEnv.get k σ.env) := by
    simp only [Grown.readT, MAddrT.resolve]
    rw [show HRef.ofId? σ.glob.memT.H' Arr r.id = some r from HRef.ofId?_self r]
    rfl
  simp only [Tm.denote, Tm.eval, h]
  exact e

end Read

theorem holds_isArray {σ : State BinarySearch Params} :
    holds σ isArray ↔ ∃ r : HRef σ.H Arr, σ.env.2.1 = some r := by
  obtain ⟨st, H, hp, ⟨k, x, u⟩, a, b, c⟩ := σ
  cases x with
  | none => exact ⟨fun h => (Upd.afterT.of_noExh h (by rfl) (by rfl)).elim, fun ⟨_, h⟩ => nomatch h⟩
  | some r =>
    exact ⟨fun _ => ⟨r, rfl⟩, fun _ => Upd.afterT_introX (fun h => nomatch h) fun _ _ _ => trivial⟩

/-- The formula's reading of a sorted array is `Sorted`. -/
theorem sorted_iff {l : List U} (hl : l.length < 2 ^ 256) : Sorted l ↔ ∀ (n : Int) (_ : 0 ≤ n)
    (_ : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (k : Int) (_ : 0 ≤ k)
    (_ : k < 115792089237316195423570985008687907853269984665640564039457584007913129639936),
    decide (n < k) = true → decide (k < l.length) = true → (Option.bind l[n.toNat]? fun x => Option.bind l[k.toNat]? fun b =>
      some (decide (x.1 ≤ b.1))) = some true := by
  constructor
  · intro S n h0 _ k _ _ hnk hk
    replace hnk := of_decide_eq_true hnk
    replace hk := of_decide_eq_true hk
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    have := S n.toNat k.toNat _ _ (by omega) (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))
    simp only [Option.bind_some, this, decide_true]
  · intro H i j a b hij ha hb
    have hj := (List.getElem?_eq_some_iff.1 hb).1
    have := H i (by omega) (by omega) j (by omega) (by omega)
      (decide_eq_true (by omega)) (decide_eq_true (by omega))
    simp only [Int.toNat_natCast, ha, hb, Option.bind_some, Option.some.injEq, decide_eq_true_eq] at this
    exact this

theorem sorted_holds {σ : State BinarySearch Params} {r : HRef σ.H Arr} (h : σ.env.2.1 = some r) :
    holds σ sortedReq ↔ Sorted (elems σ r) := by
  unfold sortedReq
  sol_close_eval
  have L (v w : U) := len_denote (σ := (σ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there .here))) (r := r) h
  have R (v w : U) := read_denote (σ := (σ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there .here))) (r := r) h
  simp only [L, R, Option.bind_some, Option.some.injEq]
  exact (sorted_iff (σ.heap.len_dyn_lt r)).symm

theorem searchEnsures_holds {τ : State BinarySearch Post} {r : HRef τ.H Arr}
    (h : τ.env.2.2.2.2.1 = some r) (hf : Sorted (elems τ r) → Found τ.env.2.2.2.1 (elems τ r) τ.env.1) :
    holds τ searchEnsures := by
  unfold searchEnsures
  sol_close_eval
  have L (v w : U) := len_denote (σ := (τ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) h
  have R (v w : U) := read_denote (σ := (τ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) h
  have L1 (v : U) := len_denote (σ := τ.push (t := .val .uint) v)
    (i := .there (.there (.there (.there (.there .here))))) (r := r) h
  have R1 (v : U) := read_denote (σ := τ.push (t := .val .uint) v)
    (i := .there (.there (.there (.there (.there .here))))) (r := r) h
  have L0 := len_denote (σ := τ) (i := .there (.there (.there (.there .here)))) (r := r) h
  have R0 := read_denote (σ := τ) (i := .there (.there (.there (.there .here)))) (r := r) h
  simp only [L, R, L1, R1, L0, R0, Option.bind_some, Option.some.injEq]
  intro S
  replace S := (sorted_iff (τ.heap.len_dyn_lt r)).2 S
  obtain ⟨h1, h2, h3⟩ := hf S
  exact ⟨decide_eq_true h1, fun h => h2 (of_decide_eq_true h), fun e n _ _ _ he =>
    h3 S (congrArg Subtype.val e) _ _ he rfl⟩

/-- A total specification from the runs: the body returns from a set `xs`, and reverts from an
unset one. -/
theorem total_of_returns {Γf : Ctx} {body : Prog BinarySearch (.val .uint :: Params) Γf}
    {ens : Fml BinarySearch Post}
    (hr : ∀ (σ : State BinarySearch Params) (r : HRef σ.H Arr), σ.env.2.1 = some r →
      ∃ τ, Prog.runSt (σ.push (t := .val .uint) (PrimTy.dflt .uint)) body = .ok τ ∧
        holds ((τ.drop body.ext).withOlds [.val .uint] σ.net σ.storage) ens)
    (hu : ∀ σ : State BinarySearch Params, σ.env.2.1 = none →
      Prog.runSt (σ.push (t := .val .uint) (PrimTy.dflt .uint)) body = .error .revert) :
    TotalSpec ret body isArray ens .tt := by
  unfold Prog.runSt at hr hu
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩ <;> rw [enterT_uint]
  · obtain ⟨r, h⟩ := holds_isArray.1 hσ
    obtain ⟨τ, hτ, hp⟩ := hr σ r h
    cases e : Prog.run (σ.push (t := .val .uint) (PrimTy.dflt .uint)) body with
    | error => rw [e] at hτ; cases hτ
    | ok o => rw [e] at hτ; cases hτ; exact ⟨⟨hp, trivial⟩, nofun⟩
  · have h := hu σ (by
      cases h : σ.env.2.1 with
      | none => rfl
      | some r => exact absurd (holds_isArray.2 ⟨r, h⟩) hσ)
    cases e : Prog.run (σ.push (t := .val .uint) (PrimTy.dflt .uint)) body with
    | error x => rw [e] at h; cases h; exact ⟨_, rfl, .inl rfl⟩
    | ok o => rw [e] at h; cases h

/-- **`search`'s total specification**: no call reverts, and on a sorted array it returns an
index of `key`, or the length when `key` is absent. `ensures` reads `xs` after the run. That the
call returns, and the first two clauses for an unsorted array, are `search_returns`. -/
theorem search_total : TotalSpec ret searchBody isArray searchEnsures .tt := by
  refine total_of_returns ?_ ?_
  · rintro ⟨st, H, hp, ⟨k, x, u⟩, a, b, c⟩ r h
    change HRef H Arr at r
    change x = some r at h
    subst h
    obtain ⟨f, lo, hi, ret, hrun, hf⟩ := search_returns
      (State.mk (Γ := Params) st H hp (k, some r, ()) a b c) r k ⟨0, rfl⟩
    exact ⟨_, hrun, searchEnsures_holds (r := r) rfl fun _ => hf⟩
  · rintro ⟨st, H, hp, ⟨k, x, u⟩, a, b, c⟩ h
    change x = none at h
    subst h
    rfl

def lowerBoundEnsures : Fml BinarySearch Post :=
  cdlIn![uint[] memory xs, uint key, old, oldNet, uint res]{
    (∀ uint i; ∀ uint j; (i < j ∧ j < xs.length → xs[i] <= xs[j])) →
      res <= xs.length ∧ (∀ uint j; (j < res → xs[j] < key)) ∧
        (∀ uint j; (res <= j ∧ j < xs.length → key <= xs[j])) }

theorem lowerBoundEnsures_holds {τ : State BinarySearch Post} {r : HRef τ.H Arr}
    (h : τ.env.2.2.2.2.1 = some r) (hf : Leftmost τ.env.2.2.2.1 (elems τ r) τ.env.1) :
    holds τ lowerBoundEnsures := by
  unfold lowerBoundEnsures
  sol_close_eval
  have L (v w : U) := len_denote (σ := (τ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) h
  have R (v w : U) := read_denote (σ := (τ.push (t := .val .uint) v).push (t := .val .uint) w)
    (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) h
  have L1 (v : U) := len_denote (σ := τ.push (t := .val .uint) v)
    (i := .there (.there (.there (.there (.there .here))))) (r := r) h
  have R1 (v : U) := read_denote (σ := τ.push (t := .val .uint) v)
    (i := .there (.there (.there (.there (.there .here))))) (r := r) h
  have L0 := len_denote (σ := τ) (i := .there (.there (.there (.there .here)))) (r := r) h
  simp only [L, R, L1, R1, L0, Option.bind_some, Option.some.injEq]
  intro S
  replace S := (sorted_iff (τ.heap.len_dyn_lt r)).2 S
  obtain ⟨h1, h2⟩ := hf
  refine ⟨decide_eq_true h1, fun n n0 _ hn => ?_, fun n n0 _ hn hl => ?_⟩
  · replace hn : n < τ.env.1.1 := of_decide_eq_true hn
    have g : (elems τ r)[n.toNat]? = some _ := List.getElem?_eq_getElem (by omega)
    show Option.bind (elems τ r)[n.toNat]? _ = _
    rw [g]
    exact congrArg some (decide_eq_true ((h2 S _ _ g).1 (by omega)))
  · replace hn : τ.env.1.1 ≤ n := of_decide_eq_true hn
    replace hl : n < (elems τ r).length := of_decide_eq_true hl
    have g : (elems τ r)[n.toNat]? = some _ := List.getElem?_eq_getElem (by omega)
    show Option.bind (elems τ r)[n.toNat]? _ = _
    rw [g]
    exact congrArg some (decide_eq_true ((h2 S _ _ g).2 (by omega)))

/-- **`lowerBound`'s total specification.** -/
theorem lowerBound_total : TotalSpec ret lowerBoundBody isArray lowerBoundEnsures .tt := by
  refine total_of_returns ?_ ?_
  · rintro ⟨st, H, hp, ⟨k, x, u⟩, a, b, c⟩ r h
    change HRef H Arr at r
    change x = some r at h
    subst h
    obtain ⟨lo, hi, ret, hrun, hf⟩ := lowerBound_returns
      (State.mk (Γ := Params) st H hp (k, some r, ()) a b c) r k ⟨0, rfl⟩
    exact ⟨_, hrun, lowerBoundEnsures_holds (r := r) rfl hf⟩
  · rintro ⟨st, H, hp, ⟨k, x, u⟩, a, b, c⟩ h
    change x = none at h
    subst h
    rfl

/-- A call's memory argument is set: `requires` holds wherever the arguments are read. -/
theorem requires_at_call {Γ : Ctx} {args : Args BinarySearch Γ Params} {σ : State BinarySearch Γ}
    {a : TEnv BinarySearch σ.H Params} (ha : args.evalT σ = .ok a) : holds (σ.withEnv a) isArray := by
  refine holds_isArray.2 ?_
  cases args with | snoc args _ _ e =>
  cases args with | snocMemory args _ _ p =>
  change ((args.evalT σ).bind fun q => (p.mvalT σ).bind fun v => .ok (some v, q)).bind
    (fun q => (e.evalT σ).bind fun v => .ok (v, q)) = .ok a at ha
  cases h1 : args.evalT σ <;> simp only [h1, Except.bind] at ha <;> try cases ha
  cases h2 : p.mvalT σ <;> simp only [h2] at ha <;> try cases ha
  cases h3 : e.evalT σ <;> simp only [h3] at ha <;> cases ha
  exact ⟨_, rfl⟩

/-! ## Controls -/

/-- A frame with `xs` unset, as no call enters one. -/
def unset : State BinarySearch Params :=
  (State.init BinarySearch).withEnv ((⟨0, rfl⟩ : U), none, ())

/-- **A literal `requires true` is false of both bodies**, whatever they ensure: from an unset
`xs` they revert. -/
theorem not_total_true (ens frame : Fml BinarySearch Post) :
    ¬ TotalSpec ret searchBody .tt ens frame ∧ ¬ TotalSpec ret lowerBoundBody .tt ens frame := by
  have h : ¬ holds unset isArray := fun h => by obtain ⟨_, h⟩ := holds_isArray.1 h; cases h
  exact ⟨TotalSpec.not_of_reverts unset trivial (search_total.revert unset h),
    TotalSpec.not_of_reverts unset trivial (lowerBound_total.revert unset h)⟩

/-- The object `[1, 0]`. -/
def unsortedObj : MObj [] Arr := (⟨[⟨1, rfl⟩, ⟨0, rfl⟩], by decide⟩ : {l : List U // l.length < 2 ^ 256})

/-- A frame with `xs = [1, 0]` and `key = 0`. -/
def unsorted : State BinarySearch Params :=
  let g := (State.init BinarySearch).alloc unsortedObj
  g.1.withEnv ((⟨0, rfl⟩ : U), some g.2, ())

def unsortedRef : HRef unsorted.H Arr := ((State.init BinarySearch).alloc unsortedObj).2

theorem unsorted_not_sorted : ¬ holds unsorted sortedReq := by
  rw [sorted_holds (r := unsortedRef) rfl]
  have e : elems unsorted unsortedRef = [⟨1, rfl⟩, ⟨0, rfl⟩] := by
    unfold elems; rw [MObj.elems_dyn]; rfl
  rw [e]
  exact fun S => absurd (S 0 1 ⟨1, rfl⟩ ⟨0, rfl⟩ (by decide) rfl rfl) (by decide)

/-- A body that returns on the unsorted array has no total specification requiring sortedness. -/
theorem not_total_of_returns {Γf : Ctx} {body : Prog BinarySearch (.val .uint :: Params) Γf}
    {τ : State BinarySearch Γf} {ens frame : Fml BinarySearch Post}
    (h : Prog.runSt (unsorted.push (t := .val .uint) (PrimTy.dflt .uint)) body = .ok τ) :
    ¬ TotalSpec ret body sortedReq ens frame := by
  intro ht
  obtain ⟨e, he, _⟩ := ht.revert unsorted unsorted_not_sorted
  rw [enterT_uint] at he
  unfold Prog.runSt at h
  rw [he] at h; cases h

/-- **With sortedness as `requires` neither specification is total**, whatever it ensures: an
unsorted array does not make the call revert. -/
theorem sorted_not_total (ens frame : Fml BinarySearch Post) :
    ¬ TotalSpec ret searchBody sortedReq ens frame ∧
      ¬ TotalSpec ret lowerBoundBody sortedReq ens frame := by
  obtain ⟨_, _, _, _, h, _⟩ := search_returns unsorted unsortedRef ⟨0, rfl⟩ ⟨0, rfl⟩
  obtain ⟨_, _, _, h', _⟩ := lowerBound_returns unsorted unsortedRef ⟨0, rfl⟩ ⟨0, rfl⟩
  exact ⟨not_total_of_returns h, not_total_of_returns h'⟩

/-! ## The port's target -/

/-- A call whose body changes only its locals leaves the caller its result alone. -/
theorem call_run {Γf : Ctx} {σ : State BinarySearch Γ} {f : Name} {args : Args BinarySearch Γ Params}
    {body : Prog BinarySearch (.val .uint :: Params) Γf} {a : TEnv BinarySearch σ.H Params}
    (ha : args.evalT σ = .ok a) {e : TEnv BinarySearch σ.H Γf}
    (h : Prog.runSt ((σ.withEnv a).push (t := .val .uint) (PrimTy.dflt .uint)) body = .ok (σ.withEnv e)) :
    Stmt.runSt σ (.call f args ret body) =
      .ok (σ.withEnv (ret.leaveT σ.env ((TEnv.drop body.ext e).1, ()))) := by
  have key : ∀ (s : State BinarySearch Γf) (p : σ.H <+: s.H), s = σ.withEnv e →
      s.withEnv (ret.leaveT (TEnv.wk p Γ σ.env) (TEnv.take [.val .uint] (TEnv.drop body.ext s.env))) =
        σ.withEnv (ret.leaveT σ.env ((TEnv.drop body.ext e).1, ())) := by
    rintro _ p rfl
    rw [show TEnv.wk p Γ σ.env = σ.env from TEnv.wk_self _ _ _]
    rfl
  rw [← enterT_uint ret] at h
  unfold Prog.runSt at h
  unfold Stmt.runSt
  show (TRun.call args ret body.ext body.runR σ).map _ = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map _ = _
  unfold TRun.callFrom
  cases he : Prog.run (ret.enterT (σ.withEnv a)).st body with
  | error => rw [he] at h; cases h
  | ok o =>
    rw [he] at h
    rw [show body.runR (ret.enterT (σ.withEnv a)).st = .ok o from he]
    exact congrArg Except.ok (key o.st _ (Except.ok.inj h))

theorem box_step {Γ₁ Γ₂ Γ₃ : Ctx} {σ : State BinarySearch Γ₁} {τ : State BinarySearch Γ₂}
    {s : Stmt BinarySearch Γ₁ Γ₂} {P : Prog BinarySearch Γ₂ Γ₃} {φ : Fml BinarySearch Γ₃}
    (h : Stmt.runSt σ s = .ok τ) (hp : holds τ (.modal .box P .nil φ)) :
    holds σ (.modal .box (.cons s P) .nil φ) := by
  rw [holds_modal_cons_iff, h]; exact ⟨hp, nofun⟩

/-- **The port's `correctnessTarget`**, recorded there as unknown, is valid. -/
theorem search_correct : ⊨ᶠ correctnessTarget := by
  intro σ v k h
  cases v with
  | none => exact (Upd.afterT.of_noExh h.1 (by rfl) (by rfl)).elim
  | some r =>
    refine box_step (Stmt.runSt_declLocal_none ..) (box_step (τ := (((σ.push (t := .mem Arr) (some r)).push
      (t := .val .uint) k).push (t := .val .uint) ⟨0, rfl⟩).push (t := .mem Arr) (some r)) rfl
      (box_step (Stmt.runSt_declLocal ..) ?_))
    obtain ⟨f, lo, hi, ret, hrun, hf⟩ := search_returns (((((σ.push (t := .mem Arr) (some r)).push
      (t := .val .uint) k).push (t := .val .uint) ⟨0, rfl⟩).push (t := .mem Arr) (some r)).push
      (t := .val .uint) k) r k ⟨0, rfl⟩
    refine box_step (call_run rfl hrun) ?_
    change holds (σ.withEnv (Δ := .val .uint :: .val .uint :: .mem Arr :: .val .uint :: Params)
      (ret, k, some r, ⟨0, rfl⟩, k, some r, ())) _
    let τ := σ.withEnv (Δ := .val .uint :: .val .uint :: .mem Arr :: .val .uint :: Params)
      (ret, k, some r, ret, k, some r, ())
    refine box_step (τ := τ) rfl ⟨?_, nofun⟩
    change holds τ _
    sol_close_eval
    have L0 := len_denote (σ := τ) (i := .there (.there (.there (.there (.there .here))))) (r := r) rfl
    have R0 := read_denote (σ := τ) (i := .there (.there (.there (.there (.there .here))))) (r := r) rfl
    have L1 (v : U) := len_denote (σ := τ.push (t := .val .uint) v)
      (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) rfl
    have R1 (v : U) := read_denote (σ := τ.push (t := .val .uint) v)
      (i := .there (.there (.there (.there (.there (.there .here)))))) (r := r) rfl
    simp only [L1, R1, L0, R0, Option.bind_some, Option.some.injEq]
    have S := (sorted_holds (σ := (σ.push (t := .mem Arr) (some r)).push (t := .val .uint) k) rfl).1 h.2.2.2
    obtain ⟨h1, h2, h3⟩ := hf
    exact ⟨decide_eq_true h1, fun h => h2 (of_decide_eq_true h), fun e n _ _ _ he =>
      h3 S (congrArg Subtype.val e) _ _ he rfl⟩

end Solidity.Examples.TotalSpecs.BinarySearch

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_turn

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_turn

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_returns

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_returns

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_total

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_total

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.requires_at_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.requires_at_call

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.not_total_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.not_total_true

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.sorted_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.sorted_not_total

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_correct
