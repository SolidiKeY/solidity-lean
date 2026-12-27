import Solidity.Examples.Benchmark.Defi.ConstantProduct
import Solidity.Examples.TotalSpecs.Support

/-! # A total specification of the constant-product swap

`swap(amountIn, amountOut)` of `Benchmark/Defi/ConstantProduct.lean`.

- `swap_total`: the call returns with both new reserves exactly where `swapRequires` holds, and
  reverts otherwise. Clause arithmetic over `uint` is checked, so a checked product condition
  already says that both products fit (`swap_total_checked` has no separate bounds).
  `swapRequires` states the products over the unbounded `int`, where each bound is a clause.
- `arithmetic_returns`: with both old reserves and the new `reserve0` within `uint112`, no
  arithmetic operation of `swap` fails after its check `amountOut < reserve1`;
  `fits_reverts_iff`: the call then reverts exactly where one of its three `require`s is false.
- `swap_returns`, `swaps_keep`: at the diamond, one swap and two swaps in sequence return and do
  not lower the product; both calls go by `swap_total`.
- `no_zero_swap`, `no_lowering_swap`: no successful run with `amountIn` 0, or with a new product
  below the old one.
- `not_total_unbounded`: `swapRequires` without its two product bounds is not a total specification.
-/

namespace Solidity.Examples.TotalSpecs.ConstantProduct

open Solidity.Examples.Benchmark.Defi.ConstantProduct (ConstantProduct)
open scoped Scoped
local instance : InContract := ⟨ConstantProduct⟩

local notation "CP" => ConstantProduct
local notation "maxInt" => (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)
local notation "max112" => (5192296858534827628530496329220095 : Int)
local notation "chk" => PrimTy.uint.ofInt?

/-! ## The specification -/

/-- The call whose body the specification is about. -/
def swapCall : Fml CP [] := dl!{ [ swap(amountIn, amountOut); ] true }

abbrev Params : Ctx := [.val .uint, .val .uint]
/-- Terms over the unbounded `int`: their arithmetic never fails. -/
abbrev IntTm := Tm CP Params .kint
abbrev reserve (x : Name) (h : ConstantProduct.rootType x = some (.prim .uint) := by rfl) : IntTm :=
  .app1 .toInt (.app2 .find (.app0 .storage) (.app0 (.root x h)))
abbrev amountIn : IntTm := .app1 .toInt (.pvV (.there .here))
abbrev amountOut : IntTm := .app1 .toInt (.pvV .here)
abbrev maxUint : IntTm :=
  .app0 (.zlit 115792089237316195423570985008687907853269984665640564039457584007913129639935)
abbrev add (a b : IntTm) : IntTm := .app2 (.zbin .add rfl) a b
abbrev sub (a b : IntTm) : IntTm := .app2 (.zbin .sub rfl) a b
abbrev mul (a b : IntTm) : IntTm := .app2 (.zbin .mul rfl) a b
abbrev le (a b : IntTm) : Fml CP Params := .eq (.app2 (.zcmp .le rfl) a b) (.app0 (.lit (p := .bool) true))
abbrev oldProduct : IntTm := mul (reserve "reserve0") (reserve "reserve1")
abbrev newProduct : IntTm := mul (add (reserve "reserve0") amountIn) (sub (reserve "reserve1") amountOut)
/-- The success condition: the argument checks, the new `reserve0` within `uint`, both products
within `uint`, and the new product at least the old one. `se1` is `amountIn`, `se2` `amountOut`.
The bound on the old product is kept, though the last clause and the bound on the new one imply it. -/
abbrev swapRequires : Fml CP Params := cdlIn![uint se1, uint se2]{
  se1 > 0 ∧ se2 < reserve1 ∧
  se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - reserve0 ∧
  ‹le newProduct maxUint› ∧ ‹le oldProduct maxUint› ∧ ‹le oldProduct newProduct› }
/-- Both new reserves. -/
abbrev swapEnsures : Fml CP ([] ++ (Olds ++ Params)) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, reserve0) = find(old, reserve0) + se1 ∧
    find(storage, reserve1) = find(old, reserve1) - se2 }
/-- The two reserves are the whole storage; the ledger is not constrained. -/
abbrev swapFrame : Fml CP ([] ++ (Olds ++ Params)) := cdlIn![uint se1, uint se2, old, oldNet]{ true }
abbrev body := call_part% 2 swapCall

/-! ## The run -/

variable {Γ Γ₁ : Ctx}

abbrev Word := PrimTy.uint.Denote
/-- A frame of `swap`: reserves `x`, `y`, arguments `a`, `b`, the rest `τ`'s. -/
abbrev entry (τ : State CP []) (x y a b : Word) : State CP Params :=
  { τ with storage := .cons (.prim x) (.cons (.prim y) .nil), env := (b, a, ()) }

theorem reserves : (s : Storage CP) → ∃ x y : Word, s = .cons (.prim x) (.cons (.prim y) .nil)
  | .cons (.prim x) (.cons (.prim y) .nil) => ⟨x, y, rfl⟩

theorem entry_eq (σ : State CP Params) : ∃ τ x y a b, σ = entry τ x y a b := by
  obtain ⟨s, H, hp, ⟨b, a, ⟨⟩⟩, n, sb, t⟩ := σ
  obtain ⟨x, y, rfl⟩ := reserves s
  exact ⟨⟨.cons (.prim x) (.cons (.prim y) .nil), H, hp, (), n, sb, t⟩, x, y, a, b, rfl⟩

/-- `swapRequires`, over the integers. -/
def Succeeds (x y a b : Int) : Prop :=
  0 < a ∧ b < y ∧ a ≤ maxInt - x ∧ (x + a) * (y - b) ≤ maxInt ∧ x * y ≤ maxInt ∧
    x * y ≤ (x + a) * (y - b)

theorem word_range (w : Word) : 0 ≤ w.1 ∧ w.1 ≤ maxInt := by
  have h0 := PrimTy.uint_nonneg w; have h1 := Decide.uint_lt w; omega

theorem word_of {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ maxInt) : ∃ w : Word, chk n = some w ∧ w.1 = n :=
  Decide.uint_ofInt?_some h0 (by omega)

theorem word_val {n : Int} {w : Word} (h : chk n = some w) : w.1 = n := Decide.ofInt?_ival h

theorem no_word {n : Int} (h : chk n = none) (h0 : 0 ≤ n) (h1 : n ≤ maxInt) : False :=
  let ⟨_, h', _⟩ := word_of h0 h1; nomatch h.symm.trans h'

theorem run_require {β : Type} {c : Val CP Γ .bool} {P : Prog CP Γ Γ₁} {σ : State CP Γ}
    {f : State CP Γ₁ → β} (r : Option Bool) (h : c.evalT σ = TRes.ofOpt r) :
    (Prog.runSt σ (.cons (.require c) P)).map f =
      TRes.ofOpt r >>= fun b => if b then (Prog.runSt σ P).map f else .error .revert := by
  match r with
  | none => rw [Prog.runSt_cons, Stmt.runSt]; show Except.map f (((TRun.require c σ).map _).bind _) = _
            unfold TRun.require; rw [h]; rfl
  | some false => rw [Prog.runSt_require_false h]; rfl
  | some true => rw [Prog.runSt_require_true h]; rfl

theorem run_decl {β : Type} {n : Var} {e : Val CP Γ .uint} {P : Prog CP (.val .uint :: Γ) Γ₁}
    {σ : State CP Γ} {f : State CP Γ₁ → β} (r : Option Word) (h : e.evalT σ = TRes.ofOpt r) :
    (Prog.runSt σ (.cons (.declLocal .uint n (some e)) P)).map f =
      TRes.ofOpt r >>= fun w => (Prog.runSt (σ.push (t := .val .uint) w) P).map f := by
  rw [Prog.runSt_declLocal_cons, h]; cases r <;> rfl

/-- How the call ends: with both new reserves where the success condition holds, else in a revert. -/
abbrev Ends (τ : State CP []) (x y a b : Word) (r : TRes (State CP Params)) : Prop :=
  (Succeeds x.1 y.1 a.1 b.1 ∧ ∃ u v, chk (x.1 + a.1) = some u ∧ chk (y.1 - b.1) = some v ∧
      r = .ok (entry τ u v a b)) ∨
    (¬ Succeeds x.1 y.1 a.1 b.1 ∧ r = .error .revert)

/-- The typed run of the body, computed. -/
theorem run_swap (τ x y a b) :
    Ends τ x y a b ((Prog.run (entry τ x y a b) body).map fun o => o.st.drop body.ext) := by
  rw [show (Prog.run (entry τ x y a b) body).map _ = (Prog.runSt (entry τ x y a b) body).map (State.drop body.ext) by
    unfold Prog.runSt; cases Prog.run (entry τ x y a b) body <;> rfl]
  have := word_range x; have := word_range y; have := word_range a; have := word_range b
  refine (congrArg (Ends τ x y a b) (run_require (some (decide (0 < a.1))) rfl)).mpr ?_
  by_cases h1 : 0 < a.1; case neg => rw [decide_eq_false h1]; exact .inr ⟨fun s => h1 s.1, rfl⟩
  rw [decide_eq_true h1]
  refine (congrArg (Ends τ x y a b) (run_require (some (decide (b.1 < y.1))) rfl)).mpr ?_
  by_cases h2 : b.1 < y.1; case neg => rw [decide_eq_false h2]; exact .inr ⟨fun s => h2 s.2.1, rfl⟩
  rw [decide_eq_true h2]
  refine (congrArg (Ends τ x y a b) (run_decl (chk (x.1 + a.1)) rfl)).mpr ?_
  cases hu : chk (x.1 + a.1) with
  | none => exact .inr ⟨fun s => no_word hu (by omega) (by have := s.2.2.1; omega), rfl⟩
  | some u =>
  refine (congrArg (Ends τ x y a b) (run_decl (chk (y.1 - b.1)) rfl)).mpr ?_
  cases hv : chk (y.1 - b.1) with
  | none => exact (no_word hv (by omega) (by omega)).elim
  | some v =>
  refine (congrArg (Ends τ x y a b) (run_require ((chk (u.1 * v.1)).bind fun p =>
    (chk (x.1 * y.1)).bind fun q => some (decide (q.1 ≤ p.1))) ?_)).mpr ?_
  · show (TRes.ofOpt (chk (u.1 * v.1)) >>= fun p =>
      TRes.ofOpt (chk (x.1 * y.1)) >>= fun q => .ok (decide (q.1 ≤ p.1))) = _
    cases chk (u.1 * v.1) with | none => rfl | some p => cases chk (x.1 * y.1) <;> rfl
  have := word_range u; have := word_range v
  unfold Ends Succeeds
  rw [← word_val hu, ← word_val hv]
  cases hp : chk (u.1 * v.1) with
  | none => exact .inr ⟨fun s => no_word hp (Int.mul_nonneg (by omega) (by omega)) s.2.2.2.1, rfl⟩
  | some p =>
  cases hq : chk (x.1 * y.1) with
  | none => exact .inr ⟨fun s => no_word hq (Int.mul_nonneg (by omega) (by omega)) s.2.2.2.2.1, rfl⟩
  | some q =>
  have := word_range p; have := word_range q; have := word_val hu
  rw [← word_val hp, ← word_val hq]
  by_cases h3 : q.1 ≤ p.1
  · exact .inl ⟨⟨h1, h2, by omega, by omega, by omega, h3⟩, u, v,
      (by rw [word_val hu]; exact hu), (by rw [word_val hv]; exact hv), by
      show (TRes.ofOpt (some (decide (q.1 ≤ p.1))) >>= _) = _; rw [decide_eq_true h3]; rfl⟩
  · exact .inr ⟨fun s => h3 s.2.2.2.2.2, by
      show (TRes.ofOpt (some (decide (q.1 ≤ p.1))) >>= _) = _; rw [decide_eq_false h3]; rfl⟩

/-- The call reverts, with no other halt, where the success condition fails. -/
theorem run_revert {τ x y a b} (hs : ¬ Succeeds x.1 y.1 a.1 b.1) :
    Prog.run (entry τ x y a b) body = .error .revert := by
  have ⟨_, h⟩ := (run_swap τ x y a b).resolve_left fun h => hs h.1
  revert h
  cases Prog.run (entry τ x y a b) body with
  | ok o => exact nofun
  | error e => exact fun h => by cases h; rfl

/-- A `requires` that says `Succeeds` gives a total specification. -/
theorem total_of_iff {req : Fml CP Params}
    (h : ∀ τ x y a b, holds (entry τ x y a b) req ↔ Succeeds x.1 y.1 a.1 b.1) :
    TotalSpec (CallRet.none (Γ := Γ)) body req swapEnsures swapFrame := by
  constructor
  · intro σ hq
    obtain ⟨τ, x, y, a, b, rfl⟩ := entry_eq σ
    obtain ⟨-, u, v, hu, hv, hr⟩ := (run_swap τ x y a b).resolve_right fun hn => hn.1 ((h ..).1 hq)
    show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run (entry τ x y a b) body))
    exact cast (congrArg _ hr.symm) ⟨⟨⟨hu.symm, hv.symm⟩, trivial⟩, nofun⟩
  · intro σ hq
    obtain ⟨τ, x, y, a, b, rfl⟩ := entry_eq σ
    exact ⟨.revert, run_revert (fun hs => hq ((h ..).2 hs)), .inl rfl⟩

theorem some_true {p q : Prop} [Decidable p] (h : p ↔ q) : (some (decide p) = some true) ↔ q := by simp [h]

theorem room_iff {x a : Word} :
    ((chk (maxInt - x.1)).bind fun w => some (decide (a.1 ≤ w.1))) = some true ↔ a.1 ≤ maxInt - x.1 := by
  have := word_range x
  obtain ⟨w, hw, ew⟩ := word_of (n := maxInt - x.1) (by omega) (by omega)
  rw [hw]
  exact some_true (by rw [ew])

theorem requires_iff (τ x y a b) : holds (entry τ x y a b) swapRequires ↔ Succeeds x.1 y.1 a.1 b.1 :=
  and_congr (some_true Iff.rfl) (and_congr (some_true Iff.rfl) (and_congr room_iff
    (and_congr (some_true Iff.rfl) (and_congr (some_true Iff.rfl) (some_true Iff.rfl)))))

/-- **The total specification of `swap`**, for a call in any context `Γ`. -/
theorem swap_total : TotalSpec (CallRet.none (Γ := Γ)) body swapRequires swapEnsures swapFrame :=
  total_of_iff requires_iff

/-! ## Reserves within `uint112` -/

theorem product_le {m n : Int} (hm : m ≤ max112) (h0 : 0 ≤ n) (hn : n ≤ max112) : m * n ≤ maxInt :=
  Int.le_trans (Int.mul_le_mul hm hn h0 (by decide)) (by decide)

theorem succeeds_of_fits {x y a b : Int} (hb : 0 ≤ b) (h0 : x + a ≤ max112) (h1 : y ≤ max112)
    (ha : 0 < a) (hby : b < y) (hk : x * y ≤ (x + a) * (y - b)) : Succeeds x y a b :=
  ⟨ha, hby, by omega, product_le h0 (by omega) (by omega), product_le (by omega) (by omega) h1, hk⟩

/-- With both old reserves and the new `reserve0` within `uint112`, the call reverts exactly where
one of its three `require`s is false. -/
theorem fits_reverts_iff (τ) {x y a b : Word} (h0 : x.1 + a.1 ≤ max112) (h1 : y.1 ≤ max112) :
    Prog.run (entry τ x y a b) body = .error .revert ↔
      ¬ (0 < a.1 ∧ b.1 < y.1 ∧ x.1 * y.1 ≤ (x.1 + a.1) * (y.1 - b.1)) := by
  refine ⟨fun h ⟨h2, h3, h4⟩ => ?_, fun h => run_revert fun hs => h ⟨hs.1, hs.2.1, hs.2.2.2.2.2⟩⟩
  obtain ⟨-, u, v, -, -, hr⟩ := (run_swap τ x y a b).resolve_right fun hn =>
    hn.1 (succeeds_of_fits (word_range b).1 h0 h1 h2 h3 h4)
  rw [h] at hr; cases hr

theorem decl_ok {n : Var} {e : Val CP Γ .uint} {P : Prog CP (.val .uint :: Γ) Γ₁}
    {σ : State CP Γ} {w : Word} (h : e.evalT σ = .ok w)
    (hP : ∃ τ, Prog.runSt (σ.push (t := .val .uint) w) P = .ok τ) :
    ∃ τ, Prog.runSt σ (.cons (.declLocal .uint n (some e)) P) = .ok τ := by
  rw [Prog.runSt_declLocal_cons, h]; exact hP

theorem diamond_returns {P : Prog CP Γ Γ₁} {σ : State CP Γ}
    (h : ∃ τ, Prog.runSt σ P = .ok τ) : holds σ (.modal .diamond P .nil .tt) := by
  obtain ⟨_, h⟩ := h; rw [holds_modal_iff, h]; exact ⟨trivial, nofun⟩

theorem checked_step {m : Option Word} {p : Int} {f : Int → Int} (hm : ∀ w, m = some w → w.1 = p) :
    ∀ w, (m.bind fun u => chk (f u.1)) = some w → w.1 = f p := by
  intro w h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  rw [word_val h, hm u hu]

/-- A comparison with a checked term, read over the integers. -/
theorem checked_cmp {m : Option Word} {p : Int} (r : Int → Prop) [∀ n, Decidable (r n)]
    (hm : ∀ w, m = some w → w.1 = p) (h : (m.bind fun w => some (decide (r w.1))) = some true) : r p := by
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
  exact hm w hw ▸ (some_true Iff.rfl).1 h

/-- **A condition a caller can check**: with both old reserves and the new `reserve0` within
`uint112`, and `amountOut` below `reserve1`, the four checked operations of `swap`, in its order, do
not fail. `amountIn` may be 0 and the product may drop. -/
theorem arithmetic_returns : ⊨ᶠ dl!{
    reserve0 <= 5192296858534827628530496329220095 → reserve1 <= 5192296858534827628530496329220095 →
    amountIn <= 5192296858534827628530496329220095 - reserve0 → amountOut < reserve1 →
    ⟨ uint x = reserve0 + amountIn; uint y = reserve1 - amountOut;
      uint p = x * y; uint q = reserve0 * reserve1; ⟩ true } := by
  intro σ b a h0 h1 h2 hb
  obtain ⟨s, H, hp, ⟨⟩, n, sb, t⟩ := σ
  obtain ⟨x, y, rfl⟩ := reserves s
  replace h0 : x.1 ≤ max112 := (some_true Iff.rfl).1 h0
  replace h1 : y.1 ≤ max112 := (some_true Iff.rfl).1 h1
  replace h2 : a.1 ≤ max112 - x.1 := checked_cmp (a.1 ≤ ·) (fun _ => word_val) h2
  have := word_range x; have := word_range y; have := word_range a; have := word_range b
  replace hb : b.1 < y.1 := (some_true Iff.rfl).1 hb
  obtain ⟨u, hu, eu⟩ := word_of (n := x.1 + a.1) (by omega) (by omega)
  obtain ⟨v, hv, ev⟩ := word_of (n := y.1 - b.1) (by omega) (by omega)
  obtain ⟨p, hp, -⟩ := word_of (Int.mul_nonneg (a := u.1) (b := v.1) (by omega) (by omega))
    (product_le (by omega) (by omega) (by omega))
  obtain ⟨q, hq, -⟩ := word_of (Int.mul_nonneg (a := x.1) (b := y.1) (by omega) (by omega))
    (product_le h0 (by omega) h1)
  exact diamond_returns (decl_ok (congrArg TRes.ofOpt hu) (decl_ok (congrArg TRes.ofOpt hv)
    (decl_ok (congrArg TRes.ofOpt hp) (decl_ok (congrArg TRes.ofOpt hq) ⟨_, rfl⟩))))

/-! ## Swaps at the diamond -/

theorem lands_upd {Γ Δ : Ctx} {m : Modality} {σ : State CP Γ} {U : Upd CP Γ Δ}
    {g : GlobT CP σ.H} {τ : State CP Δ} {φ : Fml CP Δ}
    (hl : U.Lands σ g τ) (h : holds τ φ) : holds σ (.upd m U φ) :=
  (Upd.afterT_lands_iff hl m _).2 h

theorem snap_lands (σ : State CP Γ) : (snapOld (C := CP)).Lands σ σ.globG σ.snap := by
  refine ⟨rfl, rfl, fun i => ?_⟩
  cases i with
  | here => rfl
  | there i => cases i with
    | here => rfl
    | there j => rfl

theorem checked_ge {m n : Option Word} {p : Int} {q : Int} (hm : ∀ w, m = some w → w.1 = p) (hn : ∀ w, n = some w → w.1 = q)
    (h : (m.bind fun u => n.bind fun v => some (decide (v.1 ≤ u.1))) = some true) : q ≤ p := by
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← hm u hu, ← hn v hv]
  exact (some_true Iff.rfl).1 h

theorem checked_mul {m n : Option Word} {p q : Int} (hm : ∀ w, m = some w → w.1 = p) (hn : ∀ w, n = some w → w.1 = q) :
    ∀ w, (m.bind fun u => n.bind fun v => chk (u.1 * v.1)) = some w → w.1 = p * q := by
  intro w h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  rw [word_val h, hm u hu, hn v hv]

/-- What a call by its contract leaves to prove, after symbolic execution of its
post goal: the rest `X` of every state the postcondition `E` allows. -/
theorem after_call {σ : State CP Γ} {i : Idx Γ (.val .uint)} {j : Idx (.val .uint :: Γ) (.val .uint)}
    {x₁ x₂ : Var} {a b : Word} {E : Fml CP (Olds ++ .val .uint :: .val .uint :: Γ)} {X : Fml CP Γ}
    (ha : TEnv.get i σ.env = a) (hb : ∀ v : Word, TEnv.get j (σ.push (t := .val .uint) v).env = b)
    (h : ∀ st nt sb, holds (State.havoc (State.snap ((σ.push (t := .val .uint) a).push (t := .val .uint) b)) st nt sb) E →
      holds (σ.havoc st nt sb) X) :
    holds σ (.bind .diamond x₁ (.val .uint) (.upd .diamond (.snoc .nil (.local .here (.val (.pvV i.there))))
      (.bind .diamond x₂ (.val .uint) (.upd .diamond (.snoc .nil (.local .here (.val (.pvV j.there))))
        (.upd .box snapOld (.havoc (.imp E (.upd .diamond (Upd.nil.pop Ext.refl.push.push.push.push) X)))))))) := by
  intro v
  have h₁ : (Tm.pvV (C := CP) i.there).eval (σ.push (t := .val .uint) v) = some a := congrArg some ha
  refine lands_upd (Upd.lands_snoc_local (Upd.lands_nil _) _ (r := .val (.pvV i.there)) (v := a) h₁) ?_
  intro w
  have h₂ : (Tm.pvV (C := CP) j.there).eval ((σ.push (t := .val .uint) a).push (t := .val .uint) w) = some b :=
    congrArg some (hb a)
  refine lands_upd (Upd.lands_snoc_local (Upd.lands_nil _) _ (r := .val (.pvV j.there)) (v := b) h₂) ?_
  exact lands_upd (snap_lands _) fun st nt sb he => lands_upd (Upd.lands_pop_nil _ _) (h st nt sb he)

/-- The post goal of the last call, from the reserves its postcondition gives. -/
theorem after_last {σ : State CP Γ} {args : Args CP Γ Params} {φ : Fml CP Γ}
    {u v a b : Word} (hs : σ.storage = .cons (.prim u) (.cons (.prim v) .nil)) (ha : args.evalT σ = .ok (b, a, ()))
    (h : ∀ (u' v' : Word) nt sb, u'.1 = u.1 + a.1 → v'.1 = v.1 - b.1 →
      holds (σ.havoc (.cons (.prim u') (.cons (.prim v') .nil)) nt sb) φ) :
    holds σ (Fml.callPost .nonpayable args (CallRet.none (Γ := Γ)) (.and swapEnsures swapFrame) .nil .nil φ .diamond) := by
  unfold Fml.callPost
  rw [holds_modal_iff, Args.runSt_declsThen, ha]
  refine ⟨lands_upd (snap_lands _) ?_, nofun⟩
  intro st nt sb he
  obtain ⟨u', v', rfl⟩ := reserves st
  obtain ⟨s, H, hp, e, n, sb₀, t⟩ := σ
  cases hs
  exact ⟨h u' v' nt sb (word_val he.1.1.symm) (word_val he.1.2.symm), nofun⟩

theorem product_kept {u v k : Word} (hu : u.1 ≤ max112) (hv : v.1 ≤ max112) (hk : k.1 ≤ u.1 * v.1) :
    ((chk (u.1 * v.1)).bind fun w => some (decide (k.1 ≤ w.1))) = some true := by
  have := word_range u; have := word_range v
  obtain ⟨w, hw, ew⟩ := word_of (Int.mul_nonneg (a := u.1) (b := v.1) (by omega) (by omega))
    (product_le hu (by omega) hv)
  rw [hw]
  exact (some_true Iff.rfl).2 (by omega)

/-- **One swap returns and keeps the product**, by `swap_total` at the diamond: the condition of
`arithmetic_returns`, the argument checks and the product condition. -/
theorem swap_returns : ⊨ᶠ dl!{
    reserve0 <= 5192296858534827628530496329220095 → reserve1 <= 5192296858534827628530496329220095 →
    amountIn <= 5192296858534827628530496329220095 - reserve0 → amountIn > 0 → amountOut < reserve1 →
    (reserve0 + amountIn) * (reserve1 - amountOut) >= reserve0 * reserve1 → k = reserve0 * reserve1 →
    ⟨ swap(amountIn, amountOut); ⟩ reserve0 * reserve1 >= k } := by
  total_contract .nonpayable swap_total
  all_goals
    intro σ k b a h0 h1 h2 h3 h4 h5 h6
    obtain ⟨s, H, hp, ⟨⟩, n, sb, t⟩ := σ
    obtain ⟨x, y, rfl⟩ := reserves s
    replace h1 : y.1 ≤ max112 := (some_true Iff.rfl).1 h1
    replace h2 : a.1 ≤ max112 - x.1 := checked_cmp (a.1 ≤ ·) (fun _ => word_val) h2
    replace h3 : 0 < a.1 := (some_true Iff.rfl).1 h3; replace h4 : b.1 < y.1 := (some_true Iff.rfl).1 h4
    replace h5 : x.1 * y.1 ≤ (x.1 + a.1) * (y.1 - b.1) :=
      checked_ge (checked_mul (fun _ => word_val) fun _ => word_val) (fun _ => word_val) h5
    replace h6 : k.1 = x.1 * y.1 := word_val h6.symm
  case pre =>
    exact ⟨(requires_iff ⟨.cons (.prim x) (.cons (.prim y) .nil), H, hp, (), n, sb, t⟩ x y a b).2
      (succeeds_of_fits (word_range b).1 (by omega) h1 h3 h4 h5), nofun⟩
  case post =>
    refine after_last (u := x) (v := y) (a := a) (b := b) rfl rfl fun u v nt sb' hu hv => ?_
    rw [← hu, ← hv] at h5
    exact product_kept (u := u) (v := v) (k := k) (by omega) (by have := word_range b; omega) (by omega)

/-- **Two swaps in sequence return and never lower the product**: the old reserves and `reserve0`
after both swaps are within `uint112`, and each swap meets the argument checks and the product
condition on the reserves it starts from. Both calls go by `swap_total`. -/
theorem swaps_keep : ⊨ᶠ dl!{
    reserve0 <= 5192296858534827628530496329220095 → reserve1 <= 5192296858534827628530496329220095 →
    a <= 5192296858534827628530496329220095 - reserve0 →
    c <= 5192296858534827628530496329220095 - reserve0 - a →
    a > 0 → b < reserve1 → c > 0 → d < reserve1 - b →
    (reserve0 + a) * (reserve1 - b) >= reserve0 * reserve1 →
    (reserve0 + a + c) * (reserve1 - b - d) >= (reserve0 + a) * (reserve1 - b) → k = reserve0 * reserve1 →
    ⟨ swap(a, b); swap(c, d); ⟩ reserve0 * reserve1 >= k } := by
  total_contract .nonpayable swap_total
  case pre =>
    intro σ k d b c a _ h1 h2 _ h4 h5 _ _ h8 _ _
    obtain ⟨s, H, hp, ⟨⟩, n, sb, t⟩ := σ
    obtain ⟨x, y, rfl⟩ := reserves s
    replace h1 : y.1 ≤ max112 := (some_true Iff.rfl).1 h1
    replace h2 : a.1 ≤ max112 - x.1 := checked_cmp (a.1 ≤ ·) (fun _ => word_val) h2
    replace h4 : 0 < a.1 := (some_true Iff.rfl).1 h4; replace h5 : b.1 < y.1 := (some_true Iff.rfl).1 h5
    replace h8 : x.1 * y.1 ≤ (x.1 + a.1) * (y.1 - b.1) :=
      checked_ge (checked_mul (fun _ => word_val) fun _ => word_val) (fun _ => word_val) h8
    exact ⟨(requires_iff ⟨.cons (.prim x) (.cons (.prim y) .nil), H, hp, (), n, sb, t⟩ x y a b).2
      (succeeds_of_fits (word_range b).1 (by omega) h1 h4 h5 h8), nofun⟩
  case post =>
    iterate 5 sol_step
    total_contract .nonpayable swap_total
    all_goals
      intro σ k d b c a _ h1 _ h3 h4 h5 h6 h7 h8 h9 h10
      obtain ⟨s, H, hp, ⟨⟩, n, sb, t⟩ := σ
      obtain ⟨x, y, rfl⟩ := reserves s
      replace h1 : y.1 ≤ max112 := (some_true Iff.rfl).1 h1
      replace h3 : c.1 ≤ max112 - x.1 - a.1 := checked_cmp (c.1 ≤ ·) (checked_step (f := (· - a.1)) fun _ => word_val) h3
      replace h4 : 0 < a.1 := (some_true Iff.rfl).1 h4; replace h5 : b.1 < y.1 := (some_true Iff.rfl).1 h5
      replace h8 : x.1 * y.1 ≤ (x.1 + a.1) * (y.1 - b.1) :=
        checked_ge (checked_mul (fun _ => word_val) fun _ => word_val) (fun _ => word_val) h8
      replace h6 : 0 < c.1 := (some_true Iff.rfl).1 h6
      replace h7 : d.1 < y.1 - b.1 := checked_cmp (d.1 < ·) (fun _ => word_val) h7
      replace h9 : (x.1 + a.1) * (y.1 - b.1) ≤ (x.1 + a.1 + c.1) * (y.1 - b.1 - d.1) :=
        checked_ge (checked_mul (checked_step (f := (· + c.1)) fun _ => word_val)
          (checked_step (f := (· - d.1)) fun _ => word_val)) (checked_mul (fun _ => word_val) fun _ => word_val) h9
      replace h10 : k.1 = x.1 * y.1 := word_val h10.symm
      refine after_call (a := a) (b := b) rfl (fun _ => rfl) fun st nt sb' he => ?_
      obtain ⟨u, v, rfl⟩ := reserves st
      have hu : u.1 = x.1 + a.1 := word_val he.1.1.symm; have hv : v.1 = y.1 - b.1 := word_val he.1.2.symm
      rw [← hu, ← hv] at h8 h9
      have := word_range b; have := word_range d
    case pre =>
      exact ⟨(requires_iff ⟨.cons (.prim u) (.cons (.prim v) .nil), H, hp, (), nt, sb', t⟩ u v c d).2
        (succeeds_of_fits (word_range d).1 (by omega) (by omega) h6 (by omega) h9), nofun⟩
    case post =>
      refine after_last (u := u) (v := v) (a := c) (b := d) rfl rfl fun u' v' nt' sb'' hu' hv' => ?_
      rw [← hu', ← hv'] at h9
      exact product_kept (u := u') (v := v') (k := k) (by omega) (by omega) (by omega)

/-! ## Calls with no successful run -/

/-- With `amountIn` 0, `swap` has no successful run. -/
theorem no_zero_swap : ⊨ᶠ dl!{ amountIn == 0 → [ swap(amountIn, amountOut); ] false } := by sol_prove

/-- Where the checked product condition is not true (an operation in it fails, or the new product is
below the old one), `swap` has no successful run. -/
theorem no_lowering_swap : ⊨ᶠ dl!{ ¬((reserve0 + amountIn) * (reserve1 - amountOut) >= reserve0 * reserve1) →
    [ swap(amountIn, amountOut); ] false } := by sol_prove

/-! ## Control: the product bounds -/

/-- `swapRequires` without its two product bounds. -/
abbrev unboundedRequires : Fml CP Params := cdlIn![uint se1, uint se2]{
  se1 > 0 ∧ se2 < reserve1 ∧
  se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - reserve0 ∧
  ‹le oldProduct newProduct› }

theorem unbounded_iff (τ x y a b) : holds (entry τ x y a b) unboundedRequires ↔
    0 < a.1 ∧ b.1 < y.1 ∧ a.1 ≤ maxInt - x.1 ∧ x.1 * y.1 ≤ (x.1 + a.1) * (y.1 - b.1) :=
  and_congr (some_true Iff.rfl) (and_congr (some_true Iff.rfl) (and_congr room_iff (some_true Iff.rfl)))

abbrev big : Word := ⟨2 ^ 200, by decide +kernel⟩

/-- Without the product bounds the specification is false: from reserves `2^200` the call
`swap(1, 0)` meets what is left of `requires`, and its product overflows, so it reverts. -/
theorem not_total_unbounded : ¬ TotalSpec (CallRet.none (Γ := Γ)) body unboundedRequires swapEnsures swapFrame :=
  TotalSpec.not_of_reverts (entry (State.init _) big big ⟨1, by decide +kernel⟩ ⟨0, by decide +kernel⟩)
    ((unbounded_iff ..).2 (by decide +kernel))
    ⟨.revert, run_revert fun h => absurd h.2.2.2.2.1 (by decide +kernel), .inl rfl⟩

/-- The success condition with the product condition in checked `uint` arithmetic. -/
def checkedRequires : Fml CP Params := cdlIn![uint se1, uint se2]{
  se1 > 0 ∧ se2 < reserve1 ∧ (reserve0 + se1) * (reserve1 - se2) >= reserve0 * reserve1 }

/-- The checked product condition is true only where every operation in it returns, so the bounds
on `reserve0` and on both products follow from it. -/
theorem swap_total_checked : TotalSpec (CallRet.none (Γ := Γ)) body checkedRequires swapEnsures swapFrame := by
  refine total_of_iff fun τ x y a b => (and_congr (some_true Iff.rfl) (and_congr (some_true Iff.rfl) Iff.rfl)).trans ?_
  show 0 < a.1 ∧ b.1 < y.1 ∧
    ((((chk (x.1 + a.1)).bind fun u => (chk (y.1 - b.1)).bind fun v => chk (u.1 * v.1)).bind fun p =>
      (chk (x.1 * y.1)).bind fun q => some (decide (q.1 ≤ p.1))) = some true) ↔ _
  constructor
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq]
    rintro ⟨h1, h2, p, ⟨u, hu, v, hv, hp⟩, q, hq, h⟩
    have := word_val hu; have ep := word_val hp; have := word_val hq
    have := word_range u; have := word_range p; have := word_range q
    rw [word_val hu, word_val hv] at ep
    exact ⟨h1, h2, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_⟩
    have := word_range x; have := word_range y; have := word_range b
    obtain ⟨u, hu, -⟩ := word_of (n := x.1 + a.1) (by omega) (by omega)
    obtain ⟨v, hv, -⟩ := word_of (n := y.1 - b.1) (by omega) (by omega)
    obtain ⟨p, hp, ep⟩ := word_of (Int.mul_nonneg (a := x.1 + a.1) (b := y.1 - b.1) (by omega) (by omega)) h4
    obtain ⟨q, hq, eq⟩ := word_of (Int.mul_nonneg (a := x.1) (b := y.1) (by omega) (by omega)) h5
    rw [← word_val hu, ← word_val hv] at hp
    simp only [hu, hv, hp, hq, Option.bind_some, ep, eq, h6, decide_true]

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``swap_total, ``fits_reverts_iff, ``arithmetic_returns, ``swap_returns, ``swaps_keep, ``no_zero_swap,
      ``no_lowering_swap, ``not_total_unbounded, ``swap_total_checked] do
    unless (← collectAxioms decl).all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axioms of {decl}"

end Solidity.Examples.TotalSpecs.ConstantProduct
