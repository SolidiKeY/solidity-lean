import Solidity.Examples.Benchmark.DataStructures.RingBuffer
import Solidity.Examples.TotalSpecs.Benchmarks
import Solidity.Theory.GovernanceLeaves.Snapshots

/-! Total specifications of the ring buffer's `push`, `count` and `last`
(`Examples/Benchmark/DataStructures/RingBuffer.lean`), a fixed storage array of
four slots, and their use: a push, then `last(0)`, returns the pushed value.
A `bytes32` is read as a `uint`, as the elaborator reads it.

`sol_symex; sol_close` leaves the normal halves open: it does not show that a
fixed array's read at a symbolic index below its length returns. `sol_prove`
does, but not that the checked `_count - i` returns under the diamond;
`last` therefore passes it `_count - i >= 1`, which `requires` implies. -/

namespace Solidity.Examples.TotalSpecs.RingBuffer

open Solidity.Examples.Benchmark.DataStructures.RingBuffer
open scoped Scoped
local instance : InContract := ⟨RingBuffer⟩

/-! ## Bodies with branches that halt only by a revert -/

/-- Straight-line code and branches whose every halt is a revert:
`Prog.revOnly` with declarations, `_count++` and `if`. -/
inductive Reverting {C : Contract} : {Γ Γ' : Ctx} → Prog C Γ Γ' → Prop where
  | nil {Γ : Ctx} : Reverting (.nil : Prog C Γ Γ)
  | own {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
      (hs : ∀ σ, (s.run σ).RevertOnly) (rest : Reverting P) : Reverting (.cons s P)
  | ite {Γ Γ₁ Γ₂ Γ₃ : Ctx} {c : Val C Γ .bool} {a : Prog C Γ Γ₁} {b : Prog C Γ Γ₂}
      {P : Prog C Γ Γ₃} (thn : Reverting a) (els : Reverting b) (rest : Reverting P) :
      Reverting (.cons (.ite c a b) P)

theorem Reverting.run {C : Contract} {Γ Γ' : Ctx} {P : Prog C Γ Γ'} (h : Reverting P) :
    ∀ σ, (Prog.run σ P).RevertOnly := by
  have seq {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
      (hs : ∀ σ, (s.run σ).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
      (Prog.run σ (.cons s P)).RevertOnly := by
    show (TRun.seq s.runR P.runR σ).RevertOnly
    have h := hs σ
    change (s.runR σ).RevertOnly at h
    unfold TRun.seq
    revert h
    cases s.runR σ with
    | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
    | error e => intro h e' he; cases he; exact h _ rfl
  induction h with
  | nil => exact fun _ => TRes.RevertOnly.ok _
  | own hs _ ih => exact seq hs ih
  | ite _ _ _ iha ihb ih =>
    refine seq (fun σ => (Val.evalT_revertOnly σ _).bind fun v => ?_) ih
    split
    · exact TRes.RevertOnly.map' (iha σ) _
    · exact TRes.RevertOnly.map' (ihb σ) _

theorem declLocal_revertOnly {C : Contract} {Γ : Ctx} (p : PrimTy) (x : Var)
    (e : Val C Γ p) (σ : State C Γ) : ((Stmt.declLocal p x (some e)).run σ).RevertOnly :=
  (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

theorem declLocal_none_revertOnly {C : Contract} {Γ : Ctx} (p : PrimTy) (x : Var)
    (σ : State C Γ) : ((Stmt.declLocal p x none : Stmt C Γ _).run σ).RevertOnly :=
  TRes.RevertOnly.ok _

theorem assignIncDec_revertOnly {C : Contract} {Γ : Ctx} {p : PrimTy} (i : Idx Γ (.val p))
    (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p) (hs : l.recvSimple = true)
    (σ : State C Γ) : ((Stmt.assignIncDec i op hp l hs).run σ).RevertOnly :=
  (OpLoc.bumpT_revertOnly σ op l).bind fun _ => TRes.RevertOnly.ok _

theorem assign_revertOnly {C : Contract} {Γ : Ctx} {T : Ty} (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) : ((Stmt.assign l r).run σ).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- Decides `Reverting` of a concrete body. -/
macro "reverting" : tactic => `(tactic| repeat first
  | exact Reverting.nil
  | refine Reverting.ite ?_ ?_ ?_
  | refine Reverting.own (fun σ => Stmt.run_revertOnly _ rfl σ) ?_
  | refine Reverting.own (declLocal_revertOnly _ _ _) ?_
  | refine Reverting.own (declLocal_none_revertOnly _ _) ?_
  | refine Reverting.own (assignIncDec_revertOnly _ _ _ _ _) ?_
  | refine Reverting.own (assign_revertOnly _ _) ?_)

/-- The exceptional half of a `Reverting` body from its box obligation, as in
`TotalSpec.ofValid'`. -/
theorem Reverting.revertSpec {C : Contract} {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} (hb : Reverting body)
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    RevertSpec ret body req := by
  intro σ hn
  have h' := FunContract.ofValid' hr σ hn
  have hr := hb.run (ret.enterT σ).st
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- A total specification at a call: it reads neither the caller's context nor
the names of the callee's locals, only the runs.  The frame is dropped. -/
theorem atCall {C : Contract} {Γ rs Γ' Δ Δ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {ret' : CallRet Δ rs Δ'} {body body' : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame)
    (hr : ∀ σ : State C ps, (ret'.enterT σ).st = (ret.enterT σ).st)
    (hb : ∀ σ, Prog.run σ body' = Prog.run σ body) (he : body'.ext = body.ext) :
    TotalSpec ret' body' req ens .tt := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · have hn := h.normal σ hq
    rw [hr, hb, he]
    revert hn
    cases Prog.run (ret.enterT σ).st body with
    | ok o => exact fun hn => ⟨⟨hn.1.1, trivial⟩, nofun⟩
    | error e => exact id
  · have hn := h.revert σ hq
    rw [hr, hb]; exact hn

/-! ## The specifications -/

/-- `x % 4`: the formula notation has no `%`. -/
abbrev mod4 {Γ : Ctx} (x : Tm RingBuffer Γ (.val .uint)) : Tm RingBuffer Γ (.val .uint) :=
  .app2 (.binop .mod rfl) x (.app0 (.lit (PrimTy.ofIntD .uint 4)))

/-- `k = c` read as `k = c % 4`. -/
@[reducible] def isSlot {Γ : Ctx} : Fml RingBuffer Γ → Fml RingBuffer Γ
  | .eq (p := .uint) k c => .eq k (mod4 c)
  | φ => φ

/-- `c = v` read as `find(s, _data[c % 4]) = v`. -/
@[reducible] def slotIs {Γ : Ctx} (s : Tm RingBuffer Γ .st) : Fml RingBuffer Γ → Fml RingBuffer Γ
  | .eq (p := .uint) c v =>
    .eq (.app2 .find s (.app2 (.at (.arr .fixed)) (.app0 (.root "_data" rfl)) (mod4 c))) v
  | φ => φ

def pushCall : Fml RingBuffer [] := dl!{ [ push(v); ] true }
def countCall : Fml RingBuffer [] := dl!{ [ uint r = count(); ] true }
def lastCall : Fml RingBuffer [] := dl!{ [ uint r = last(i); ] true }

/-- `_count == \old(_count) + 1 && _data[\old(_count) % 4] == value`. -/
abbrev pushEnsures := cdlIn![uint v, old, oldNet]{
  find(storage, _count) = find(old, _count) + 1 ∧
    ‹slotIs (.app0 .storage) cdlIn![uint v, old, oldNet]{ find(old, _count) = v }› }

/-- The other three slots are kept. -/
abbrev pushFrame := cdlIn![uint v, old, oldNet]{
  ∀ uint k; (k < 4 ∧ ¬‹isSlot cdlIn![uint v, old, oldNet, uint k]{ k = find(old, _count) }› →
    find(storage, _data[k]) = find(old, _data[k])) }

/-- `requires _count < type(uint).max;`, `pushEnsures` and `pushFrame`; a
revert otherwise. -/
theorem push_total :
    TotalSpec (call_part% 1 pushCall) (call_part% 2 pushCall)
      cdlIn![uint v]{ _count < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      pushEnsures pushFrame := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 pushCall) ?_,
    Reverting.revertSpec (args := call_part% 0 pushCall) (by reverting) ?_⟩
  · apply Proves.fmlValid; sol_prove
  · sol_symex; sol_close

/-- `requires true; ensures \result == min(_count, 4);`, the storage kept. -/
theorem count_total :
    TotalSpec (call_part% 1 countCall) (call_part% 2 countCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{
        (find(old, _count) < 4 → r = find(old, _count)) ∧ (find(old, _count) >= 4 → r = 4) }
      cdlIn![old, oldNet, uint r]{
        find(storage, _count) = find(old, _count) ∧
          (∀ uint j; (j < 4 → find(storage, _data[j]) = find(old, _data[j]))) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 countCall) ?_, fun _ h => (h trivial).elim⟩
  apply Proves.fmlValid; sol_prove

/-- `\old(_data[(_count - i - 1) % 4]) == r`. -/
abbrev lastEnsures := slotIs (.pvS (.there (.there .here)))
  cdlIn![uint i, old, oldNet, uint r]{ find(old, _count) - i - 1 = r }

/-- The storage is kept. -/
abbrev lastFrame := cdlIn![uint i, old, oldNet, uint r]{
  find(storage, _count) = find(old, _count) ∧
    (∀ uint j; (j < 4 → find(storage, _data[j]) = find(old, _data[j]))) }

/-- `last`'s `requires` bounds its subtractions. -/
theorem last_bound : ⊨ᶠ dl!{ i < _count ∧ i < 4 → _count - i >= 1 } := by
  sol_symex; sol_close

/-- `last` returns under its `requires` and the conclusion of `last_bound`. -/
theorem last_returns :
    FunContract (call_part% 1 lastCall) (call_part% 2 lastCall)
      cdlIn![uint i]{ (i < _count ∧ i < 4) ∧ _count - i >= 1 }
      (.and lastEnsures lastFrame) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 lastCall) ?_
  apply Proves.fmlValid; sol_prove; sol_leaf; sol_close

/-- `requires i < _count && i < 4;`, `lastEnsures` and `lastFrame`; a revert
otherwise. -/
theorem last_total :
    TotalSpec (call_part% 1 lastCall) (call_part% 2 lastCall)
      cdlIn![uint i]{ i < _count ∧ i < 4 } lastEnsures lastFrame := by
  refine ⟨fun σ h => last_returns σ ⟨h, last_bound (σ.withEnv ()) σ.env.1 h⟩,
    Reverting.revertSpec (args := call_part% 0 lastCall) (by reverting) ?_⟩
  apply Proves.fmlValid; sol_prove; sol_leaf; sol_spec_prep; all_goals first | omega | grind

/-- `last_steps` with the conclusion of `last_bound` as a further hypothesis. -/
theorem last_steps_bound : ⊨ᶠ dl!{ (i < _count ∧ i < 4) ∧ _count - i >= 1 →
    ⟨ uint a = _count - i; uint b = a - 1; uint k = b % 4; bytes32 r = _data[k]; ⟩
      (a = find(storage, _count) - i ∧ b = find(storage, _count) - i - 1 ∧ k < 4 ∧
        r = find(storage, _data[k])) } := by
  apply Proves.fmlValid; sol_prove

/-- Under `last`'s `requires` its two checked subtractions and its array
access succeed, each a statement of its own. -/
theorem last_steps : ⊨ᶠ dl!{ i < _count ∧ i < 4 →
    ⟨ uint a = _count - i; uint b = a - 1; uint k = b % 4; bytes32 r = _data[k]; ⟩
      (a = find(storage, _count) - i ∧ b = find(storage, _count) - i - 1 ∧ k < 4 ∧
        r = find(storage, _data[k])) } :=
  fun σ i h => last_steps_bound σ i ⟨h, last_bound σ i h⟩

/-- Where the counter in `s` is one more than in `s'` and `i` is `0`,
`find(s, _count) - i - 1` is `find(s', _count)`. -/
theorem index_eq {Γ Δ : Ctx} {σ : State RingBuffer Γ} {τ : State RingBuffer Δ}
    {s : Tm RingBuffer Γ .st} {s' : Tm RingBuffer Δ .st} {i : Tm RingBuffer Γ (.val .uint)}
    {st st' : Storage RingBuffer} (hs : s.denote σ = st.obs) (hs' : s'.denote τ = st'.obs)
    (hi : i.denote σ = some (PrimTy.ofIntD .uint 0))
    (hc : ((st.find (SRef.ofRoot "_count" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view.val =
      ((st'.find (SRef.ofRoot "_count" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view.val + 1) :
    Tm.denote σ (.app2 (.binop .sub rfl) (.app2 (.binop .sub rfl)
        (.app2 .find s (.app0 (.root "_count" rfl))) i) (.app0 (.lit (PrimTy.ofIntD .uint 1)))) =
      Tm.denote τ (.app2 .find s' (.app0 (.root "_count" rfl))) := by
  simp only [Tm.denote, Op2.denote, Op0.denote, hs, hs', hi, GovernanceLeaves.word_eq_getD]
  generalize ((st.find (SRef.ofRoot "_count" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view = c at *
  generalize ((st'.find (SRef.ofRoot "_count" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view = d at *
  have hd := PrimTy.uint_nonneg d
  have e (n : PrimTy.uint.Denote) (a b : PrimTy.uint.Denote) (h : a.val - n.val = b.val) :
      binopT .sub rfl a (some n) = some b := by
    show PrimTy.uint.ofInt? (a.val - n.val) = some b
    rw [h]; simp [PrimTy.ofInt?, b.2]; rfl
  exact Option.bind_eq_some_iff.2 ⟨c, e _ c c (by show c.val - 0 = c.val; omega),
    e _ c d (by show c.val - 1 = d.val; omega)⟩

/-- `find(s, _data[i % 4])` reads only the values of `s` and `i`. -/
theorem slot_congr {Γ Δ : Ctx} {σ : State RingBuffer Γ} {τ : State RingBuffer Δ}
    {s : Tm RingBuffer Γ .st} {s' : Tm RingBuffer Δ .st} {i : Tm RingBuffer Γ (.val .uint)}
    {i' : Tm RingBuffer Δ (.val .uint)} (hs : s.denote σ = s'.denote τ)
    (hi : i.denote σ = i'.denote τ) :
    Tm.denote σ (.app2 .find s (.app2 (.at (.arr .fixed)) (.app0 (.root "_data" rfl)) (mod4 i))) =
      Tm.denote τ
        (.app2 .find s' (.app2 (.at (.arr .fixed)) (.app0 (.root "_data" rfl)) (mod4 i'))) := by
  simp only [Tm.denote, Op2.denote, hs, hi]; rfl

/-! ## Use -/

/-- Where `push`'s `requires` holds, `push(v)` then `last(0)` returns, with
`v`: both calls by their total specifications. -/
theorem push_last : ⊨ᶠ dl!{ _count < 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    ⟨ push(v); r = last(0); ⟩ r == v } := by
  total_contract .nonpayable (atCall push_total ?frame ?run ?ext)
  case frame | run => exact fun _ => rfl
  case ext => rfl
  · sol_symex; sol_close
  · iterate 3 sol_step
    total_contract .view (atCall last_total ?frame ?run ?ext)
    case frame | run => exact fun _ => rfl
    case ext => rfl
    · sol_symex; sol_spec_prep
      have h := ‹(0 : Int) ≤ _ + 1 → _›
      have h := h (Int.add_nonneg (PrimTy.uint_nonneg _) (by decide)) (by omega)
      exact h ▸ Int.lt_add_one_iff.2 (PrimTy.uint_nonneg _)
    · sol_symex; sol_spec_prep
      rename_i _ _ _ _ _ x3 st nt _ _ _ hc _ h1 x2 _ _ _ x1 x _ _ _ h2 _ _
      have e := (h2.symm.trans (slot_congr ?_ ?_)).trans h1
      · exact congrArg Subtype.val (Option.some.inj e)
      · exact congrArg Storage.obs (congrFun (congrFun x.locV_eq _) (.there .here))
      · exact index_eq (congrArg Storage.obs (congrFun (congrFun x.locV_eq _) (.there .here)))
          (congrArg Storage.obs (congrFun (congrFun x3.locV_eq _) (.there .here)))
          (congrArg some (congrFun (congrFun x.locV_eq _) (.there (.there .here))))
          (hc (Int.add_nonneg (PrimTy.uint_nonneg _) (by decide)) (by omega))

/-! ## Control -/

/-- `⟨ _count -= _count; _count += type(uint).max; ⟩`: a full counter is reached. -/
theorem fill : ⊨ᶠ dl!{
    ⟨ _count -= _count; _count += 115792089237316195423570985008687907853269984665640564039457584007913129639935; ⟩
      ¬_count < 115792089237316195423570985008687907853269984665640564039457584007913129639935 } := by
  sol_symex; sol_close

/-- With `requires true` the push specification is not total: at a full
counter `_count++` reverts. -/
theorem push_true_not_total :
    ¬ TotalSpec (call_part% 1 pushCall) (call_part% 2 pushCall) cdlIn![uint v]{ true }
      pushEnsures pushFrame := by
  obtain ⟨τ, hτ⟩ := Benchmarks.AlwaysReverts.exists_of_diamond rfl _ (fill (State.init _))
  let σ : State RingBuffer [.val .uint] := τ.push (t := .val .uint) (PrimTy.dflt .uint)
  exact TotalSpec.not_of_reverts σ trivial (push_total.revert σ hτ)

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.push_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_total

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.count_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_total

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.last_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_total

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.last_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_steps

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.push_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_last

/-- info: 'Solidity.Examples.TotalSpecs.RingBuffer.push_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_true_not_total

end Solidity.Examples.TotalSpecs.RingBuffer
