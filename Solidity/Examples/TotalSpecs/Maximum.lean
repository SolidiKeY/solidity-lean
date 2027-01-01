import Solidity.Examples.Benchmark.Algorithms.Maximum
import Solidity.Examples.TotalSpecs.Support

/-!
# A total specification of `maximum`

`maximum` of the port `Examples/Benchmark/Algorithms/Maximum.lean`, a prefix scan of a
`uint[] memory`, as a total specification whose `requires` is exactly `xs.length > 0`.

* `maximum_returns`: on a nonempty array the body returns an element that bounds every
  element, by induction on the remaining length (`scan`).
* `maximum_empty`, `empty_first_read`: on an empty array the body reverts, at `xs[0]`;
  `maximum_call_reverts` says it of the call statement.
* `maximum_total`: the `TotalSpec`, with the port's two `ensures`.
* `ensures_determine`: a value that meets both `ensures` is the returned one.
* `maximum_keeps`: a run that returns keeps the storage, the heap and the ledger.
* `maximum_true_not_total`: the control, `requires true`, refuted by an empty array.

The memory parameter is accepted: `requires` and `ensures` read `xs` in the heap.  A frame
formula cannot say that the heap is kept, since a contract snapshots the storage and the
ledger only (`Olds`).  Nor can it equate two storages, only values read from them, and the
port declares no state variable to read.  So `maxFrame` says that every net amount is kept,
and `maximum_keeps`, at run level, that the storage, the heap and the ledger are.

A memory local may be unset; it then has no length, `requires` fails, and `xs[0]` reverts.
`elems` reads it as `[]`, so each statement about an empty array covers it as well.

Exhaustion: the diamond accepts a run that ends `exhausted`, and `TotalSpec` with it.  That
is not used here: `maximum_returns` says the run is `.ok`.  `TotalSpec.ofValid'` takes no
loop, and the port's `spec_maximum` is a box, which says nothing of termination or reverts;
the run gives the bounds along with its end, so neither is used.
-/

namespace Solidity.Examples.TotalSpecs.Maximum

open scoped Scoped
open Solidity.Examples.Benchmark.Algorithms.Maximum
local instance : InContract := ⟨Maximum⟩

/-! ## The call, its frames and its array -/

def maxCall : Fml Maximum [] := dl!{ [ uint[] memory xs; uint r = maximum(xs); ] true }

/-- The body of `maximum`. -/
abbrev maxBody := call_part% 2 maxCall

/-- A local `uint[] memory xs`. -/
abbrev Arr : LTy := .mem (.array (.prim .uint))
abbrev U := PrimTy.uint.Denote

/-- `requires xs.length > 0;` -/
abbrev maxReq : Fml Maximum [Arr] := cdlIn![uint[] memory xs]{ xs.length > 0 }

/-- `ensures \forall uint j; j < xs.length -> xs[j] <= \result;` and
`ensures \exists uint j; j < xs.length && xs[j] == \result;`. -/
abbrev maxEns : Fml Maximum ([.val .uint] ++ (Olds ++ [Arr])) :=
  cdlIn![uint[] memory xs, old, oldNet, uint r]{
    (∀ uint j; (j < xs.length → xs[j] <= r)) ∧ (∃ uint j; (j < xs.length ∧ xs[j] = r)) }

/-- Every net amount is kept. -/
abbrev maxFrame : Fml Maximum ([.val .uint] ++ (Olds ++ [Arr])) :=
  cdlIn![uint[] memory xs, old, oldNet, uint r]{ ∀ uint a; net(a) = net(oldNet, a) }

/-- The elements of `xs`, none where it is unset. -/
def elems (σ : State Maximum [Arr]) : List U :=
  match (TEnv.get .here σ.env : Option (HRef σ.H (.array (.prim .uint)))) with
  | some r => MObj.elems .dyn (σ.heap.get r)
  | none => []

/-- The frame the call enters: `r` at its default, above `xs`. -/
abbrev enter (σ : State Maximum [Arr]) : State Maximum [.val .uint, Arr] :=
  (CallRet.enterT (call_part% 1 maxCall) σ).st

/-- The body's frame at the loop: `r`, `m`, `i` and `witness` above `xs`. -/
def frame (σ : State Maximum [Arr]) (r m i w : U) :
    State Maximum [.val .uint, .val .uint, .val .uint, .val .uint, Arr] :=
  σ.withEnv (w, (i, (m, (r, σ.env))))

/-! ## Reads -/

/-- `xs[s]` returns the element, or reverts out of bounds. -/
theorem read_elem {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr} {hm} {s : Simple Maximum Γ .uint}
    {r : HRef τ.H (.array (.prim .uint))} (hx : TEnv.get x τ.env = some r) :
    (Val.readMem (.index .dyn (.var x hm) (.simple s))).evalT τ =
      TRes.ofOpt (α := U) (MObj.elems .dyn (τ.heap.get r))[(s.evalT τ).1.toNat]? := by
  have hp : MPath.mvalT τ (.var x hm) = .ok r := by simp only [MPath.mvalT, hx]
  simp only [Val.evalT, MLoc.addrT, hp]; rfl

/-- `xs[s]` of an unset `xs` reverts. -/
theorem read_none {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr} {hm} {s : Simple Maximum Γ .uint}
    (hx : TEnv.get x τ.env = none) :
    (Val.readMem (.index .dyn (.var x hm) (.simple s))).evalT τ = .error .revert := by
  have hp : MPath.mvalT τ (.var x hm) = .error .revert := by simp only [MPath.mvalT, hx]
  simp only [Val.evalT, MLoc.addrT, hp]; rfl

/-- `xs.length`. -/
theorem length_elem {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr} {hm hp}
    {r : HRef τ.H (.array (.prim .uint))} (hx : TEnv.get x τ.env = some r) :
    (Val.mlen (p := .uint) (.var x hm) hp).evalT τ = .ok (τ.heap.lenU r) := by
  have hp : MPath.mvalT τ (.var x hm) = .ok r := by simp only [MPath.mvalT, hx]
  simp only [Val.evalT, hp]; rfl

/-- `s < b`, where `b` returns. -/
theorem lt_right {Γ : Ctx} {τ : State Maximum Γ} {s : Simple Maximum Γ .uint}
    {b : Val Maximum Γ .uint} {x y : U} {h₁ h₂} (hs : s.evalT τ = x)
    (hb : b.evalT τ = .ok y) :
    (Val.binop (p := .uint) (q := .bool) .lt h₁ h₂ (.simple s) b).evalT τ =
        .ok (decide (x.1 < y.1) : Bool) := by
  subst hs
  simp only [Val.evalT, hb]; rfl

/-- `xs` is unset, or a reference to its elements. -/
theorem elems_cases (σ : State Maximum [Arr]) :
    (TEnv.get .here σ.env = none ∧ elems σ = []) ∨
      ∃ r, TEnv.get .here σ.env = some r ∧ elems σ = MObj.elems .dyn (σ.heap.get r) := by
  unfold elems
  cases h : (TEnv.get .here σ.env : Option (HRef σ.H (.array (.prim .uint)))) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some r => exact .inr ⟨r, rfl, rfl⟩

/-! ## The run -/

/-- `xs[0]` of an empty array reverts. -/
theorem read_first {σ : State Maximum [Arr]} (h : elems σ = []) {hm hr} :
    (Val.readMem (.index .dyn (.var (.there .here) hm) (.simple (.lit 0 hr)))).evalT (enter σ) =
      .error .revert := by
  rcases elems_cases σ with ⟨hn, _⟩ | ⟨r, hr, he⟩
  · exact read_none (τ := enter σ) (x := .there .here) hn
  · rw [read_elem (τ := enter σ) (x := .there .here) (r := r) hr,
      show MObj.elems .dyn ((enter σ).heap.get r) = [] from he ▸ h]; rfl

/-- `maximum` of an empty array reverts, read through its states. -/
theorem empty_runSt (σ : State Maximum [Arr]) (h : elems σ = []) :
    Prog.runSt (enter σ) maxBody = .error .revert := by
  unfold maxBody
  rw [Prog.runSt_declLocal_cons, read_first h]; rfl

/-- **The scan**, by induction on the remaining length `n`: a loop whose condition is
`i < xs.length` and whose turn sets `m` to the larger of `m` and `xs[i]` and increments `i`
returns, `m` an element that bounds every element, if it starts with `m` an element that bounds
the first `i`. -/
theorem scan (σ : State Maximum [Arr]) (r₀ : U) {Γ₁ : Ctx} (a : LoopAnn Maximum _)
    (c : Val Maximum _ .bool) (body : Prog Maximum _ Γ₁)
    (hc : ∀ m i w, c.evalT (frame σ r₀ m i w) = .ok (decide (i.1 < (elems σ).length)))
    (hb : ∀ m i w v, (elems σ)[i.1.toNat]? = some v → ∃ m' i' w',
      (Prog.runSt (frame σ r₀ m i w) body).map (State.drop body.ext) = .ok (frame σ r₀ m' i' w') ∧
        i'.1 = i.1 + 1 ∧ (m' = v ∧ m.1 < v.1 ∨ m' = m ∧ v.1 ≤ m.1)) :
    ∀ (n : Nat) (m i w : U), (elems σ).length - i.1.toNat = n → m ∈ elems σ →
      (∀ k v, k < i.1.toNat → (elems σ)[k]? = some v → v.1 ≤ m.1) →
      ∃ m' i' w', Stmt.runSt (frame σ r₀ m i w) (.loop a c body) = .ok (frame σ r₀ m' i' w') ∧
        m' ∈ elems σ ∧ ∀ v ∈ elems σ, v.1 ≤ m'.1 := by
  intro n
  induction n with
  | zero =>
    intro m i w hn hm hall
    have hi0 := PrimTy.uint_nonneg i
    refine ⟨m, i, w, ?_, hm, fun v hv => ?_⟩
    · rw [Stmt.runSt_loop_unfold, hc, decide_eq_false (by omega)]; rfl
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact hall k v (by omega) hk
  | succ n ih =>
    intro m i w hn hm hall
    have hi0 := PrimTy.uint_nonneg i
    have hlt : i.1.toNat < (elems σ).length := by omega
    have hv := List.getElem?_eq_getElem hlt
    obtain ⟨m₁, i₁, w₁, hrun, hi₁, hm₁⟩ := hb m i w _ hv
    have hstep : Stmt.runSt (frame σ r₀ m i w) (.loop a c body) =
        Stmt.runSt (frame σ r₀ m₁ i₁ w₁) (.loop a c body) := by
      rw [Stmt.runSt_loop_unfold, hc, decide_eq_true (by omega)]
      show Except.bind _ _ = _
      rw [hrun]; rfl
    rw [hstep]
    refine ih m₁ i₁ w₁ (by omega) ?_ fun k v hk hkv => ?_
    · rcases hm₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact List.getElem_mem hlt
      · exact hm
    · by_cases hki : k = i.1.toNat
      · subst hki
        obtain rfl := Option.some.inj (hkv.symm.trans hv)
        rcases hm₁ with ⟨rfl, _⟩ | ⟨rfl, h⟩
        · exact Int.le_refl _
        · exact h
      · have := hall k v (by omega) hkv
        rcases hm₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- The scan, then a continuation `f` that turns `m` into the frame `out m`. -/
theorem scan_then (σ : State Maximum [Arr]) (r₀ : U) {Γ₁ Γ₂ Γ₃ : Ctx} {a : LoopAnn Maximum _}
    {c : Val Maximum _ .bool} {body : Prog Maximum _ Γ₁}
    {f : State Maximum _ → TRes (State Maximum Γ₂)}
    {g : State Maximum Γ₂ → State Maximum Γ₃} {out : U → State Maximum Γ₃} {m i w : U}
    (hc : ∀ m i w, c.evalT (frame σ r₀ m i w) = .ok (decide (i.1 < (elems σ).length)))
    (hb : ∀ m i w v, (elems σ)[i.1.toNat]? = some v → ∃ m' i' w',
      (Prog.runSt (frame σ r₀ m i w) body).map (State.drop body.ext) = .ok (frame σ r₀ m' i' w') ∧
        i'.1 = i.1 + 1 ∧ (m' = v ∧ m.1 < v.1 ∨ m' = m ∧ v.1 ≤ m.1))
    (hf : ∀ m i w, (f (frame σ r₀ m i w)).map g = .ok (out m))
    (hm : m ∈ elems σ) (hall : ∀ k v, k < i.1.toNat → (elems σ)[k]? = some v → v.1 ≤ m.1) :
    ∃ v ∈ elems σ, (∀ x ∈ elems σ, x.1 ≤ v.1) ∧
      ((Stmt.runSt (frame σ r₀ m i w) (.loop a c body)).bind f).map g = .ok (out v) := by
  obtain ⟨m', i', w', hrun, hm', hall'⟩ := scan σ r₀ a c body hc hb _ m i w rfl hm hall
  exact ⟨m', hm', hall', by rw [hrun]; exact hf m' i' w'⟩

/-- `maximum` of a nonempty array returns, all but `r` as the call entered it. -/
theorem maximum_runSt (σ : State Maximum [Arr]) (h : elems σ ≠ []) :
    ∃ v ∈ elems σ, (∀ x ∈ elems σ, x.1 ≤ v.1) ∧
      (Prog.runSt (enter σ) maxBody).map (State.drop maxBody.ext) =
        .ok ((enter σ).setLocal .here v) := by
  rcases elems_cases σ with ⟨_, he⟩ | ⟨r, hr, he⟩
  · exact absurd he h
  have hlen : (elems σ).length < 2 ^ 256 := he ▸ σ.heap.len_dyn_lt r
  obtain ⟨v₀, vs, hvs⟩ := List.exists_cons_of_ne_nil h
  unfold maxBody
  rw [Prog.runSt_declLocal_cons, read_elem (τ := enter σ) (x := .there .here) (r := r) hr,
    show (MObj.elems .dyn ((enter σ).heap.get r))[((Simple.lit 0 (by decide) :
      Simple Maximum _ .uint).evalT (enter σ)).1.toNat]? = some v₀ from by
        rw [show MObj.elems .dyn ((enter σ).heap.get r) = _ from he.symm.trans hvs]; rfl]
  simp only [TRes.ofOpt, Except.bind]
  rw [Prog.runSt_declLocal_cons]
  simp only [Val.evalT, Except.bind]
  rw [Prog.runSt_declLocal_cons]
  simp only [Val.evalT, Except.bind]
  rw [Prog.runSt_cons]
  refine scan_then σ (PrimTy.dflt .uint) (m := v₀) (i := ⟨1, by decide⟩) (w := ⟨0, by decide⟩)
    ?hc ?hb (fun _ _ _ => rfl) (hvs ▸ List.mem_cons_self) (by
      intro k v hk hv
      obtain rfl : k = 0 := by
        have : (1 : Int).toNat = 1 := rfl
        simp only at hk; omega
      rw [hvs] at hv; cases hv; exact Int.le_refl _)
  case hc =>
    intro m i w
    rw [show (elems σ).length = (σ.heap.lenU r).1.toNat from by rw [he]; rfl]
    exact lt_right rfl (length_elem (τ := frame σ (PrimTy.dflt .uint) m i w) (r := r) hr)
  case hb =>
    intro m i w v hv
    rw [he] at hv
    have hread {hm} : (Val.readMem (.index .dyn (.var (.there (.there (.there (.there .here)))) hm)
        (.simple (.local (.there .here))))).evalT (frame σ (PrimTy.dflt .uint) m i w) =
          .ok v := by
      rw [read_elem (τ := frame σ (PrimTy.dflt .uint) m i w) (r := r) hr]
      exact congrArg TRes.ofOpt hv
    rw [Prog.runSt_cons, Stmt.runSt_ite]
    rw [lt_right (x := m) rfl hread]
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hi : PrimTy.uint.inRange (i.1 + 1) = true := by
      have h0 := PrimTy.uint_nonneg i
      have h1 : (MObj.elems .dyn (σ.heap.get r)).length < 2 ^ 256 := he ▸ hlen
      simp only [PrimTy.inRange, decide_eq_true_eq]; omega
    have hbump (m w : U) {hn} : Stmt.runSt (frame σ (PrimTy.dflt .uint) m i w)
        (.incDec .postInc hn (.local (.there .here))) =
          .ok (frame σ (PrimTy.dflt .uint) m ⟨i.1 + 1, hi⟩ w) := by
      show Except.map _ ((TRes.ofOpt (PrimTy.ofInt? .uint (i.1 + 1)) >>= _) >>= _) = _
      rw [show PrimTy.ofInt? .uint (i.1 + 1) = some ⟨i.1 + 1, hi⟩ from dif_pos hi]
      rfl
    by_cases hmv : m.1 < v.1
    · refine ⟨v, ⟨i.1 + 1, hi⟩, i, ?_, rfl, .inl ⟨rfl, hmv⟩⟩
      rw [decide_eq_true hmv]
      show Except.map _ (((Prog.runSt _ _).map _).bind _) = _
      rw [Prog.runSt_cons, Stmt.runSt_assignLocal, hread]
      show Except.map _ (Prog.runSt (frame σ (PrimTy.dflt .uint) v i i) _) = _
      rw [Prog.runSt_single, hbump]; rfl
    · refine ⟨m, ⟨i.1 + 1, hi⟩, w, ?_, rfl, .inr ⟨rfl, Int.not_lt.1 hmv⟩⟩
      rw [decide_eq_false hmv]
      show Except.map _ (Prog.runSt (frame σ (PrimTy.dflt .uint) m i w) _) = _
      rw [Prog.runSt_single, hbump]; rfl

/-! ## The formulas -/

/-- `xs.length` of a formula. -/
theorem denote_len {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr}
    {r : HRef τ.H (.array (.prim .uint))} (hx : TEnv.get x τ.env = some r) :
    Tm.denote τ (.app2 .mlen (.app0 .memory) (.pvI x)) = some (τ.heap.lenU r) := by
  have h := Val.lower_evalT τ (.mlen (p := .uint) (.var x rfl) rfl)
  rw [length_elem hx] at h
  exact h

/-- `xs[j]` of a formula. -/
theorem denote_read {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr} {j : Idx Γ (.val .uint)}
    {r : HRef τ.H (.array (.prim .uint))} (hx : TEnv.get x τ.env = some r) :
    Tm.denote τ (.app2 .read (.app0 .memory) (.app2 (.mat .dyn) (.pvI x) (.pvV j))) =
      (MObj.elems .dyn (τ.heap.get r))[(TEnv.get j τ.env : U).1.toNat]? := by
  have h := Val.lower_evalT τ (.readMem (.index .dyn (.var x rfl) (.simple (.local j))))
  rw [read_elem hx] at h
  show Tm.eval τ (Val.readMem (.index .dyn (.var x rfl) (.simple (.local j)))).lower = _
  revert h
  show TRes.AgreesO id (TRes.ofOpt
    (MObj.elems .dyn (τ.heap.get r))[(TEnv.get j τ.env : U).1.toNat]?) _ → _
  generalize (MObj.elems .dyn (τ.heap.get r))[(TEnv.get j τ.env : U).1.toNat]? = o
  cases o <;> exact id

/-- An unset `xs` has no length. -/
theorem denote_len_none {Γ : Ctx} {τ : State Maximum Γ} {x : Idx Γ Arr}
    (hx : TEnv.get x τ.env = none) :
    Tm.denote τ (.app2 .mlen (.app0 .memory) (.pvI x)) = none := by
  have h := Val.lower_evalT τ (.mlen (p := .uint) (.var x rfl) rfl)
  simp only [Val.evalT, MPath.mvalT, hx] at h
  exact h

/-- `requires` holds exactly of a nonempty array. -/
theorem req_iff (σ : State Maximum [Arr]) : holds σ maxReq ↔ elems σ ≠ [] := by
  sol_close_eval
  rcases elems_cases σ with ⟨hn, he⟩ | ⟨r, hr, he⟩
  · simp only [denote_len_none hn, he, Option.bind_none, reduceCtorEq, not_true_eq_false]
  · rw [denote_len hr, he, ← ne_eq, ← List.length_pos_iff]
    show some (decide ((0 : Int) < ((MObj.elems .dyn (σ.heap.get r)).length : Int))) = _ ↔ _
    simp only [Option.some.injEq, decide_eq_true_eq]; omega

/-- The two clauses over positions, over elements. -/
theorem bounds_iff (l : List U) (v : U) (hl : l.length < 2 ^ 256) :
    ((∀ (n : Int) (_ : 0 ≤ n)
        (_ : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936),
        some (decide (n < (l.length : Int))) = some true →
          (l[n.toNat]?.bind fun x => some (decide (x.1 ≤ v.1))) = some true) ∧
      ¬∀ (n : Int) (_ : 0 ≤ n)
        (_ : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936),
        some (decide (n < (l.length : Int))) = some true → ¬l[n.toNat]? = some v) ↔
    (∀ x ∈ l, x.1 ≤ v.1) ∧ v ∈ l := by
  simp only [Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx => ?_, Classical.byContradiction fun hv => h₂ fun n _ _ _ hn =>
      hv (List.mem_of_getElem? hn)⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    have := h₁ k (by omega) (by omega) (by omega)
    simpa only [Int.toNat_natCast, hk, Option.bind_some, Option.some.injEq, decide_eq_true_eq]
      using this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun n h0 _ hn => ?_, fun h => ?_⟩
    · have hlt : n.toNat < l.length := by omega
      simp only [List.getElem?_eq_getElem hlt, Option.bind_some, Option.some.injEq,
        decide_eq_true_eq]
      exact h₁ _ (List.getElem_mem hlt)
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h₂
      have hkl := (List.getElem?_eq_some_iff.1 hk).1
      exact h k (by omega) (by omega) (by omega) hk

/-- The two `ensures` hold of `v` exactly where it is an element that bounds every element. -/
theorem ens_iff (σ : State Maximum [Arr]) (v : U) (n s) :
    holds (((enter σ).setLocal .here v).withOlds [.val .uint] n s) maxEns ↔
      (∀ x ∈ elems σ, x.1 ≤ v.1) ∧ v ∈ elems σ := by
  generalize hR : ((∀ x ∈ elems σ, x.1 ≤ v.1) ∧ v ∈ elems σ) = R
  sol_close_eval
  subst hR
  rcases elems_cases σ with ⟨hn, he⟩ | ⟨r, hr, he⟩
  · have hl (j : U) := denote_len_none (x := .there (.there (.there (.there .here))))
      (τ := (((enter σ).setLocal .here v).withOlds [.val .uint] n s).push (t := .val .uint) j) hn
    simp only [hl, he, Option.bind_none, reduceCtorEq, false_implies, implies_true,
      not_true_eq_false, and_false, List.not_mem_nil]
  · have hl (j : U) := denote_len (x := .there (.there (.there (.there .here))))
      (τ := (((enter σ).setLocal .here v).withOlds [.val .uint] n s).push (t := .val .uint) j) hr
    have hd (j : U) := denote_read (x := .there (.there (.there (.there .here)))) (j := .here)
      (τ := (((enter σ).setLocal .here v).withOlds [.val .uint] n s).push (t := .val .uint) j) hr
    simp only [hl, hd, he]
    exact bounds_iff _ v (σ.heap.len_dyn_lt r)

/-! ## The statements -/

/-- A body's run, its locals popped, read through its states. -/
theorem run_map_drop {Γ Γ₁ : Ctx} (σ : State Maximum Γ) (P : Prog Maximum Γ Γ₁) :
    (Prog.run σ P).map (fun o => o.st.drop P.ext) =
      (Prog.runSt σ P).map (State.drop P.ext) := by
  unfold Prog.runSt; cases Prog.run σ P <;> rfl

/-- **On a nonempty array `maximum` returns**, not exhausted, an element that bounds every
element; the rest of the frame, storage and heap included, is as the call entered it. -/
theorem maximum_returns (σ : State Maximum [Arr]) (h : elems σ ≠ []) :
    ∃ v ∈ elems σ, (∀ x ∈ elems σ, x.1 ≤ v.1) ∧
      (Prog.run (enter σ) maxBody).map (fun o => o.st.drop maxBody.ext) =
        .ok ((enter σ).setLocal .here v) := by
  rw [run_map_drop]; exact maximum_runSt σ h

/-- **On an empty array `maximum` reverts.** -/
theorem maximum_empty (σ : State Maximum [Arr]) (h : elems σ = []) :
    Prog.run (enter σ) maxBody = .error .revert := by
  have h' := empty_runSt σ h
  unfold Prog.runSt at h'
  revert h'
  cases Prog.run (enter σ) maxBody with
  | ok _ => exact fun h' => nomatch h'
  | error e => exact fun h' => by cases h'; rfl

/-- How the first statement of a program halts, if it does. -/
def headHalt {Γ Γ₁ : Ctx} (σ : State Maximum Γ) : Prog Maximum Γ Γ₁ → Option THalt
  | .nil => none
  | .cons s _ => (s.run σ).halt?

/-- …at its first read: `uint m = xs[0];`, the first statement, reverts. -/
theorem empty_first_read (σ : State Maximum [Arr]) (h : elems σ = []) :
    headHalt (enter σ) maxBody = some .revert := by
  unfold maxBody
  show TRes.halt? (TRun.declLocal .uint (some _) (enter σ)) = _
  simp only [TRun.declLocal]
  rw [read_first h]; rfl

/-- A run that returns keeps the global part of the state: the storage, the heap, the ledger,
the balance and the transaction. -/
theorem maximum_keeps (σ : State Maximum [Arr]) {o} (h : Prog.run (enter σ) maxBody = .ok o) :
    o.st.glob = σ.glob := by
  by_cases he : elems σ = []
  · exact nomatch (maximum_empty σ he).symm.trans h
  · obtain ⟨v, _, _, hr⟩ := maximum_returns σ he
    rw [h] at hr
    exact congrArg State.glob (Except.ok.inj hr)

/-- **The total specification**: `requires xs.length > 0;`, the port's two `ensures` and every
net amount kept; a revert where `requires` fails. -/
theorem maximum_total :
    TotalSpec (call_part% 1 maxCall) (call_part% 2 maxCall) maxReq maxEns maxFrame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨_, maximum_empty σ ?_, .inl rfl⟩⟩
  · obtain ⟨v, hv, hall, hr⟩ := maximum_returns σ ((req_iff σ).1 hq)
    rw [show Except.map _ (Prog.run _ _) = _ from hr]
    refine ⟨⟨(ens_iff σ v ..).2 ⟨hall, hv⟩, ?_⟩, nofun⟩
    sol_close_eval
    exact fun _ _ _ => congrArg some (decide_eq_true rfl)
  · exact Classical.byContradiction fun he => hq ((req_iff σ).2 he)

/-- A call `r = maximum(…)` whose argument is an empty array reverts. -/
theorem maximum_call_reverts (f : Name) {args : Args Maximum _ [Arr]} {σ : State Maximum _}
    {a : TEnv Maximum σ.H [Arr]} (ha : args.evalT σ = .ok a) (h : elems (σ.withEnv a) = []) :
    ∃ e, Stmt.run σ (.call f args (call_part% 1 maxCall) maxBody) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  maximum_total.revert.call_reverts f ha fun hq => (req_iff _).1 hq h

/-- **The two `ensures` determine the result**: a value that meets both is the returned one. -/
theorem ensures_determine (σ : State Maximum [Arr]) (v : U)
    (h : holds (((enter σ).setLocal .here v).withOlds [.val .uint] σ.net σ.storage) maxEns) :
    (Prog.run (enter σ) maxBody).map (fun o => o.st.drop maxBody.ext) =
      .ok ((enter σ).setLocal .here v) := by
  obtain ⟨hall, hv⟩ := (ens_iff σ v ..).1 h
  obtain ⟨w, hw, hall', hr⟩ := maximum_returns σ (List.ne_nil_of_mem hv)
  rw [hr, show w = v from Subtype.ext (Int.le_antisymm (hall w hw) (hall' v hv))]

/-- The initial state with `xs` a new empty array. -/
def emptyArray : State Maximum [Arr] :=
  let a := (State.init Maximum).alloc (R := .array (.prim .uint)) ⟨[], by decide⟩
  a.1.push (t := Arr) (some a.2)

/-- **Control**: with `requires true` it is no total specification, whatever `ensures` and
frame, in particular the ones above: `maximum` of an empty array reverts. -/
theorem maximum_true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 maxCall) (call_part% 2 maxCall)
      cdlIn![uint[] memory xs]{ true } ens frame :=
  TotalSpec.not_of_reverts emptyArray trivial
    ⟨_, maximum_empty emptyArray (by unfold emptyArray; decide +kernel), .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_returns

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_empty

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.empty_first_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_first_read

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_keeps

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_total

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_call_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_call_reverts

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.ensures_determine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ensures_determine

/-- info: 'Solidity.Examples.TotalSpecs.Maximum.maximum_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_true_not_total

end Solidity.Examples.TotalSpecs.Maximum
