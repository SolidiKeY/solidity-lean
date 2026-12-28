import Solidity.Examples.Benchmark.Algorithms.BinarySearch
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Termination

/-!
# Binary search never reverts, and is correct on sorted arrays

Runs of `search` and `lowerBound` (`Benchmark/Algorithms/BinarySearch.lean`).
* Every array, sorted or not: where `lo < hi <= xs.length`, as the invariants keep it, the
  midpoint lies in `[lo, hi)` (`mid_eval`) and no turn of either loop reverts (`search_turn`,
  `lowerBound_turn`); both bodies return, by the measure `hi - lo`
  (`search_returns`, `lowerBound_returns`).
* A sorted array: `search` returns an index of `key`, or the length when `key` is absent
  (`Found`); `lowerBound` returns the leftmost insertion point (`Leftmost`).

Exhaustion: the runs are `.ok`, so none is exhausted. The theorems take `xs` as a
set memory reference `r`.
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

end Solidity.Examples.TotalSpecs.BinarySearch

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_turn

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_turn

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.search_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.search_returns

/-- info: 'Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.TotalSpecs.BinarySearch.lowerBound_returns
