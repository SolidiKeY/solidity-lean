import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.Benchmark.Inheritance.ConstructorOrder
import Solidity.Examples.Benchmark.Inheritance.ModifierOrder

/-! Evaluation order observed by pushes, from any starting array: `f` pushes its
argument onto `uint[] x`, so `x` records the order in which `f` is called.

A push onto `2^256 - 1` elements halts with `exhausted`, not a revert (decision
15).  So `f` never reverts, and with its `ensures` and frame it has a total
specification exactly for a `requires` that holds everywhere (`f_totalSpec_iff`):
`f_total` takes `true`.  For the condition under which the push returns,
`x.length < 2^256 - 1`, the run returns with both (`f_exact_normal`) and the total
specification is false (`f_exact_not_total`); otherwise it is exhausted (`f_run`).

Each constructor is one sequence of pushes (`pushAll_spec`, `constructor_appends`):
the base arguments in linearization order, then for `D` the modifiers' arguments
as written and the body; not the order of the header (`header_differs`). -/

namespace Solidity.Examples.TotalSpecs.ConstructorOrder

open Solidity.Examples.TotalSpecs.Support

/-! ## A sequence of pushes -/

section Pushes

variable {C : Contract} {x : Name} (h : C.rootType x = some (.ref (.array (.prim .uint))))

/-- The live elements of the `uint[]` state variable `x`. -/
def elems (st : Storage C) : List Int :=
  (SVal.view (st.get h) : ArrView (.prim .uint)).elems.toList.map fun v =>
    (SVal.view (T := .prim .uint) v : {n : Int // PrimTy.uint.inRange n = true}).1

/-- `x.push(v);` for each `v` of `vs` in turn, exhausted at a full array. -/
def pushAll (vs : List PrimTy.uint.Denote) (st : Storage C) : TRes (Storage C) :=
  vs.foldlM (fun st v =>
    if st.full (.ofRoot x h) = true then .error .exhausted
    else TRes.ofOpt (st.push (.ofRoot x h) fun _ => some (.prim v))) st

/-- `x.length`, as the array holds it. -/
theorem elems_length (st : Storage C) :
    (elems h st).length = (SVal.view (st.get h) : ArrView (.prim .uint)).n := by
  rw [elems, List.length_map, SVec.length_toList]

theorem elems_lt (st : Storage C) : (elems h st).length < 2 ^ 256 := by
  rw [elems_length]; exact ArrView.hn _

/-- A push is exhausted exactly where the length after it is no `uint`. -/
theorem full_iff (st : Storage C) :
    st.full (.ofRoot x h) = true ↔ ¬ (elems h st).length + 1 < 2 ^ 256 := by
  rw [elems_length]
  show (!decide _) = true ↔ _
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- One push, where it fits: the value behind the elements that were there. -/
theorem push_elems (v : PrimTy.uint.Denote) (st : Storage C)
    (hn : (elems h st).length + 1 < 2 ^ 256) :
    ∃ st', st.push (.ofRoot x h) (fun _ => some (.prim v)) = some st' ∧
      elems h st' = elems h st ++ [v.1] := by
  rw [elems_length] at hn
  refine ⟨_, dif_pos hn, ?_⟩
  unfold elems
  rw [SFields.get_set_same]
  show List.map _ (SVec.ofList _).toList = _
  rw [SVec.toList_ofList, List.map_append]
  rfl

/-- **A sequence of pushes**, from any array: where the last length is a
`uint` it returns, the values appended in order behind the elements that were
there; otherwise it is exhausted. -/
theorem pushAll_spec : (vs : List PrimTy.uint.Denote) → (st : Storage C) →
    ((elems h st).length + vs.length < 2 ^ 256 →
      ∃ st', pushAll h vs st = .ok st' ∧ elems h st' = elems h st ++ vs.map (·.1)) ∧
    (¬ (elems h st).length + vs.length < 2 ^ 256 → pushAll h vs st = .error .exhausted)
  | [], st => ⟨fun _ => ⟨st, rfl, (List.append_nil _).symm⟩, fun hn => absurd (elems_lt h st) hn⟩
  | v :: vs, st => by
    rw [List.length_cons]
    by_cases hf : (elems h st).length + 1 < 2 ^ 256
    · obtain ⟨st₁, h₁, e₁⟩ := push_elems h v st hf
      have hs : pushAll h (v :: vs) st = pushAll h vs st₁ := by
        unfold pushAll
        rw [List.foldlM_cons, if_neg (fun hc => (full_iff h st).1 hc hf), h₁]; rfl
      have ih := pushAll_spec vs st₁
      rw [hs]; rw [e₁, List.length_append, List.length_singleton] at ih
      refine ⟨fun hn => ?_, fun hn => ih.2 (by omega)⟩
      obtain ⟨st₂, h₂, e₂⟩ := ih.1 (by omega)
      exact ⟨st₂, h₂, by rw [e₂, List.append_assoc]; rfl⟩
    · refine ⟨fun hn => by omega, fun _ => ?_⟩; unfold pushAll
      rw [List.foldlM_cons, if_pos ((full_iff h st).2 hf)]; rfl

/-- Every `uint` is the length of some array, the full one included. -/
theorem exists_length (N : Nat) (hN : N < 2 ^ 256) :
    ∃ st : Storage C, (elems h st).length = N := by
  refine ⟨(Storage.init C).set h (.array (SVec.ofList (List.replicate N
    (.prim (PrimTy.dflt .uint)))) .nil (by rwa [List.length_replicate])), ?_⟩
  rw [elems_length, SFields.get_set_same]; exact List.length_replicate

/-- The result `r` of a run from `σ` leaves the storage, or halts, as the
pushes of `vs` do. -/
def PushesAt {Γ Γ' : Ctx} (σ : State C Γ) (r : TRes (Out C σ.H Γ'))
    (vs : List PrimTy.uint.Denote) : Prop :=
  r.map (·.st.storage) = pushAll h vs σ.storage

variable {h} {Γ Γ₁ Γ₂ : Ctx}

/-- What `pushAll_spec` says of the storage, for a run. -/
theorem PushesAt.result {σ : State C Γ} {r : TRes (Out C σ.H Γ₁)} {vs : List PrimTy.uint.Denote}
    (hr : PushesAt h σ r vs) :
    ((elems h σ.storage).length + vs.length < 2 ^ 256 →
      ∃ o, r = .ok o ∧ elems h o.st.storage = elems h σ.storage ++ vs.map (·.1)) ∧
    (¬ (elems h σ.storage).length + vs.length < 2 ^ 256 → r = .error .exhausted) := by
  have hs := pushAll_spec h vs σ.storage
  unfold PushesAt at hr
  rw [← hr] at hs
  cases r with
  | error e => exact ⟨fun hn => (nomatch (hs.1 hn).choose_spec.1), fun hn => by cases hs.2 hn; rfl⟩
  | ok o =>
    refine ⟨fun hn => ?_, fun hn => nomatch hs.2 hn⟩
    obtain ⟨_, he, e⟩ := hs.1 hn
    cases he; exact ⟨o, rfl, e⟩

/-- A statement's pushes, then the rest's. -/
theorem PushesAt.cons {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    {vs ws : List PrimTy.uint.Denote} (hs : PushesAt h σ (s.run σ) vs)
    (hP : ∀ τ : State C Γ₁, PushesAt h τ (Prog.run τ P) ws) :
    PushesAt h σ (Prog.run σ (.cons s P)) (vs ++ ws) := by
  unfold PushesAt at hs ⊢
  rw [show pushAll h (vs ++ ws) σ.storage = pushAll h vs σ.storage >>= pushAll h ws from
    List.foldlM_append .., ← hs]
  show (TRun.seq s.runR P.runR σ).map _ = _
  unfold TRun.seq Stmt.run
  cases s.runR σ with
  | error e => rfl
  | ok o =>
    refine Eq.trans ?_ (hP o.st)
    show ((P.runR o.st).map _).map _ = (P.runR o.st).map _
    cases P.runR o.st <;> rfl

/-- A call pushes what its body pushes. -/
theorem PushesAt.call {ps rs Γf : Ctx} {σ : State C Γ} {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ₁} {body : Prog C (rs ++ ps) Γf} {vs : List PrimTy.uint.Denote}
    {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (hs : (ret.enterT (σ.withEnv a)).st.storage = σ.storage)
    (hb : PushesAt h _ (Prog.run (ret.enterT (σ.withEnv a)).st body) vs) :
    PushesAt h σ (Stmt.run σ (.call f args ret body)) vs := by
  unfold PushesAt at hb ⊢
  rw [← hs, ← hb]
  show (TRun.call args ret body.ext body.runR σ).map _ = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom ret body.ext body.runR σ _).map _ = _
  unfold TRun.callFrom Prog.run
  cases body.runR (ret.enterT (σ.withEnv a)).st <;> rfl

/-- `x.push(e);` changes the storage only, by one push. -/
theorem run_push {e : Src C Γ (.prim .uint)} {hd} {σ : State C Γ} {v : PrimTy.uint.Denote}
    (hv : e.valueT σ = .ok (.prim v)) :
    Stmt.run σ (.push (.loc (.root x h)) (some e) hd) =
      (pushAll h [v] σ.storage).map fun st => ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  show TRun.push (.loc (.root x h)) (some e) σ = _
  unfold TRun.push pushAll; dsimp only
  rw [hv, List.foldlM_cons]
  show (if σ.storage.full (.ofRoot x h) = true then _ else _) =
    Except.map _ ((if σ.storage.full (.ofRoot x h) = true then _ else _) >>= _)
  split
  · rfl
  · simp only [Option.getD_some, SVal.strip_prim]
    cases σ.storage.push (.ofRoot x h) fun _ => some (.prim v) <;> rfl

/-- `f(v)`, whose body is `x.push(v);` and a rest that pushes nothing, pushes `v`. -/
theorem PushesAt.callPush {Γf : Ctx} {σ : State C Γ} {v : PrimTy.uint.Denote} {f : Name} {hd}
    {args : Args C Γ [.val .uint]} {ret : CallRet Γ [.val .uint] Γ₁} {P : Prog C _ Γf}
    (ha : args.evalT σ = .ok ((v, ()) : TEnv C σ.H [.val .uint]))
    (hs : (ret.enterT (σ.withEnv (Δ := [.val .uint]) (v, ()))).st.storage = σ.storage)
    (hv : (Src.val (Val.simple (p := .uint) (.local (.there .here)))).valueT
      (ret.enterT (σ.withEnv (Δ := [.val .uint]) (v, ()))).st = .ok (.prim v))
    (hP : ∀ τ, PushesAt h τ (Prog.run τ P) []) :
    PushesAt h σ (Stmt.run σ (.call f args ret (.cons (.push (.loc (.root x h))
      (some (.val (.simple (.local (.there .here))))) hd) P))) [v] := by
  refine .call ha hs (.cons (vs := [v]) (ws := []) ?_ hP)
  unfold PushesAt; rw [run_push hv]
  cases pushAll h [v] _ <;> rfl

/-- Two runs that push different values, as many, where they fit: both return,
and leave different arrays. -/
theorem PushesAt.differ {σ : State C Γ} {r : TRes (Out C σ.H Γ₁)} {r' : TRes (Out C σ.H Γ₂)}
    {vs ws : List PrimTy.uint.Denote} (hr : PushesAt h σ r vs) (hr' : PushesAt h σ r' ws)
    (hl : ws.length = vs.length) (hne : vs.map (·.1) ≠ ws.map (·.1))
    (hn : (elems h σ.storage).length + vs.length < 2 ^ 256) :
    ∃ o o', r = .ok o ∧ r' = .ok o' ∧ elems h o'.st.storage = elems h σ.storage ++ ws.map (·.1) ∧
      elems h o.st.storage ≠ elems h o'.st.storage := by
  obtain ⟨o, h₁, e⟩ := hr.result.1 hn
  obtain ⟨o', h₂, e'⟩ := hr'.result.1 (hl ▸ hn)
  exact ⟨o, o', h₁, h₂, e', fun he => hne (List.append_cancel_left ((e.symm.trans he).trans e'))⟩

/-! ## What `x.length` and `x[k]` read -/

/-- `x.length` read in the storage `s`. -/
theorem eval_length {σ : State C Γ} {s : Tm C Γ .st} {st : Storage C} (hs : s.eval σ = some st) :
    (Tm.app2 .len s (.app0 (.root x h))).eval σ = some (lenU _ (elems_lt h st)) := by
  show (s.eval σ).bind _ = _
  rw [hs]; show some (lenU _ _) = _
  congr 2; exact (elems_length h st).symm

/-- A checked `a + 1` that fits. -/
theorem eval_succ {σ : State C Γ} {a : Tm C Γ (.val .uint)} {n m : PrimTy.uint.Denote} {h1}
    (ha : a.eval σ = some n) (hm : m.1 = n.1 + 1) :
    (Tm.app2 (.binop .add rfl) a (.app0 (.lit (PrimTy.uint.ofLit 1 h1)))).eval σ = some m := by
  rw [Tm.eval_binop, ha, Option.bind_some, CloseS.binopT_uint]
  exact (dif_pos (hm ▸ m.2)).trans (congrArg some (Subtype.ext hm.symm))

/-- `x[k]` read in the storage `s`, `k` below the length of `x` in the
current storage (which an index is checked against) and in `s`. -/
theorem eval_elem {σ : State C Γ} {s : Tm C Γ .st} {k : Tm C Γ (.val .uint)} {st : Storage C}
    {n m : PrimTy.uint.Denote} (hs : s.eval σ = some st) (hk : k.eval σ = some n)
    (hc : n.1.toNat < (elems h σ.storage).length)
    (he : (elems h st)[n.1.toNat]? = some m.1) :
    (Tm.app2 .find s (.app2 (.at (.arr .dyn)) (.app0 (.root x h)) k)).eval σ = some m := by
  rw [elems_length] at hc
  have ha : (Tm.app2 (.at (.arr .dyn)) (.app0 (.root x h)) k).eval σ =
      some ((SRef.ofRoot x h).index (.arr .dyn) n) := by
    show (k.eval σ).bind _ = _
    rw [hk]; exact congrArg (fun o : Option Unit => o.bind fun _ => some _) (if_pos hc)
  rw [Tm.eval_find, hs, ha]; unfold elems at he
  rw [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨w, hw, hm⟩ := he
  have hf : st.find ((SRef.ofRoot x h).index (.arr .dyn) n) = some w := by
    have hp : ((SRef.ofRoot x h).index (.arr .dyn) n).path = .at n .nil := by
      simp only [SRef.index, SRef.append, SRef.ofRoot, Path.index_dyn, Path.append]
    show SVal.find (st.get h) ((SRef.ofRoot x h).index (.arr .dyn) n).path = _
    rw [hp, SVal.find_eq_findM]
    generalize st.get h = a at hw ⊢
    cases a with
    | array e sh hn =>
      have hw : e.toList[n.1.toNat]? = some w := hw
      simp only [SVal.findM, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1, hw]
  show (st.find _).bind _ = _
  rw [hf]; exact congrArg some (Subtype.ext hm)

end Pushes

/-- One run step: a declaration or a call that pushes nothing, or a call of `f`. -/
local macro "push_steps" : tactic => `(tactic| repeat' first
  | refine PushesAt.cons (vs := []) rfl fun _ => ?_
  | refine PushesAt.cons (vs := [_]) (.callPush rfl rfl rfl fun _ => rfl) fun _ => ?_
  | exact rfl)

/-! ## `contract X is D, C, B, A { constructor() A(f(1)) C(f(2)) B(f(3)) D(f(4)) {} }` -/

namespace ConstructorOrder

open Solidity.Examples.Benchmark.Inheritance.ConstructorOrder
open scoped Scoped
local instance : InContract := ⟨X⟩

theorem hx : X.rootType "x" = some (.ref (.array (.prim .uint))) := rfl

def fCall : Fml X [] := dl!{ [ f(v); ] true }

/-- `x.length < type(uint).max`: the push returns. -/
def exact : Fml X [.val .uint] :=
  cdlIn![uint se1]{ x.length < 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- `x.length == \old(x.length) + 1 && x[\old(x.length)] == _x && \result == 0` -/
def ens : Fml X [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint se1, old, oldNet, uint se2]{
    find(storage, x.length) = find(old, x.length) + 1 ∧
      find(storage, x[find(old, x.length)]) = se1 ∧ se2 = 0 }

/-- `\forall uint k; k < \old(x.length) -> x[k] == \old(x[k])` -/
def frame : Fml X [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint se1, old, oldNet, uint se2]{
    ∀ uint k; (k < find(old, x.length) → find(storage, x[k]) = find(old, x[k])) }

/-- `exact` is the condition under which one more element fits. -/
theorem holds_exact (σ : State X [.val .uint]) :
    holds σ exact ↔ (elems hx σ.storage).length + 1 < 2 ^ 256 := by
  refine (holds_eq_of_eval (p := .bool) (x := decide ((elems hx σ.storage).length <
    (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)))
    (y := true) ?_ rfl).trans ?_
  · refine (Tm.eval_binop σ .lt rfl _ _).trans ?_
    rw [eval_length rfl]; rfl
  · rw [decide_eq_true_iff]; omega

/-- The frame `f`'s body is entered with: the argument, and the result at `0`. -/
abbrev entry (σ : State X [.val .uint]) : State X [.val .uint, .val .uint] :=
  ((call_part% 1 fCall).enterT σ).st

/-- **The run of `f(_x)`'s body** from any array: it returns with `_x` appended
and the result `0` exactly where the push fits, and is exhausted otherwise. -/
theorem f_run (σ : State X [.val .uint]) :
    ((elems hx σ.storage).length + 1 < 2 ^ 256 →
      ∃ st, Prog.run (entry σ) (call_part% 2 fCall) =
          .ok ⟨(entry σ).withStorage st, List.prefix_refl _⟩ ∧
        elems hx st = elems hx σ.storage ++ [σ.env.1.1]) ∧
    (¬ (elems hx σ.storage).length + 1 < 2 ^ 256 →
      Prog.run (entry σ) (call_part% 2 fCall) = .error .exhausted) := by
  have hs := pushAll_spec hx [σ.env.1] σ.storage
  rw [show Prog.run (entry σ) (call_part% 2 fCall) = (pushAll hx [σ.env.1] σ.storage).map
      fun st => ⟨(entry σ).withStorage st, List.prefix_refl _⟩ by
    show TRun.seq (Stmt.runR (.push (.loc (.root "x" hx))
      (some (.val (.simple (.local (.there .here))))) rfl)) (Prog.runR .nil) (entry σ) = _
    unfold TRun.seq
    rw [show Stmt.runR _ (entry σ) = _ from run_push (h := hx) (v := σ.env.1) rfl]
    show _ = (pushAll hx [σ.env.1] (entry σ).storage).map _
    cases pushAll hx [σ.env.1] (entry σ).storage <;> rfl]
  refine ⟨fun hn => ?_, fun hn => by rw [hs.2 hn]; rfl⟩
  obtain ⟨st, h₁, h₂⟩ := hs.1 hn
  exact ⟨st, by rw [h₁]; rfl, h₂⟩

/-- The elements of `\old(x)`. -/
abbrev olds (σ : State X [.val .uint, .oldNet, .old, .val .uint]) : List Int :=
  elems hx (TEnv.get (.there (.there .here)) σ.env : Storage X)

/-- `ensures` and the frame, read off the elements. -/
theorem holds_ens (σ : State X [.val .uint, .oldNet, .old, .val .uint])
    (he : elems hx σ.storage = olds σ ++ [σ.env.2.2.2.1.1])
    (hr : σ.env.1 = uintOfNat 0) : holds σ (.and ens frame) := by
  have hl := congrArg List.length he
  rw [List.length_append, List.length_singleton] at hl
  have hlt := elems_lt hx σ.storage
  refine ⟨⟨(holds_eq_of_eval (eval_length rfl) (y := lenU _ hlt) ?_).2 rfl,
    (holds_eq_of_eval (eval_elem (m := σ.env.2.2.2.1) rfl (eval_length rfl) ?_ ?_) rfl).2 rfl,
    congrArg some hr⟩, fun k hk => ?_⟩
  · refine eval_succ (eval_length rfl) (n := lenU _ _) ?_
    show ((elems hx σ.storage).length : Int) = ((olds σ).length : Nat) + 1
    omega
  · show (olds σ).length < _; omega
  · show (elems hx σ.storage)[(olds σ).length]? = _
    rw [he]; exact List.getElem?_concat_length
  · have hk : k.1 < ((olds σ).length : Int) := by
      refine of_decide_eq_true ((holds_eq_of_eval (p := .bool) (y := true) ?_ rfl).1 hk)
      refine (Tm.eval_binop _ .lt rfl _ _).trans ?_
      rw [eval_length rfl]; rfl
    have hn : k.1.toNat < (olds σ).length := by have := PrimTy.uint_nonneg k; omega
    obtain ⟨m, hm⟩ : ∃ m : PrimTy.uint.Denote, (olds σ)[k.1.toNat]? = some m.1 := by
      rw [List.getElem?_eq_getElem hn]
      have hg := List.getElem_mem hn
      unfold olds elems at hg ⊢
      obtain ⟨w, _, hw⟩ := List.mem_map.1 hg
      exact ⟨SVal.view w, congrArg some hw.symm⟩
    have hc : k.1.toNat < (elems hx σ.storage).length := by omega
    refine (holds_eq_of_eval (eval_elem (n := k) rfl rfl (by exact hc) ?_)
      (eval_elem (n := k) rfl rfl (by exact hc) hm)).2 rfl
    show (elems hx σ.storage)[k.1.toNat]? = _
    rw [he, List.getElem?_append_left hn, hm]

/-- A `requires` of a total specification of `f` holds in every state,
whatever it ensures: `f` never reverts. -/
theorem requires_holds {req : Fml X [.val .uint]}
    {ens frame : Fml X [.val .uint, .oldNet, .old, .val .uint]}
    (ht : TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) req ens frame)
    (σ : State X [.val .uint]) : holds σ req := by
  refine Classical.byContradiction fun hq => ?_
  obtain ⟨e, he, hr⟩ := ht.revert σ hq
  by_cases hn : (elems hx σ.storage).length + 1 < 2 ^ 256
  · obtain ⟨_, h, _⟩ := (f_run σ).1 hn
    cases h.symm.trans he
  · cases ((f_run σ).2 hn).symm.trans he
    rcases hr with h | ⟨_, h⟩ <;> cases h

/-- **When `f` has a total specification**, with `ensures` and the frame:
exactly for a `requires` that holds in every state. -/
theorem f_totalSpec_iff (req : Fml X [.val .uint]) :
    TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) req ens frame ↔ ∀ σ, holds σ req := by
  refine ⟨requires_holds, fun hq => ⟨fun σ _ => ?_, fun σ h => absurd (hq σ) h⟩⟩
  by_cases hn : (elems hx σ.storage).length + 1 < 2 ^ 256
  · obtain ⟨st, h, he⟩ := (f_run σ).1 hn
    rw [show Prog.run _ _ = _ from h]
    exact ⟨holds_ens _ he rfl, nofun⟩
  · rw [show Prog.run _ _ = _ from (f_run σ).2 hn]
    exact ⟨show Modality.diamond.onTHalt .exhausted from rfl, nofun⟩

/-- `requires true; ensures x.length == \old(x.length) + 1 &&
x[\old(x.length)] == _x && \result == 0;`, every earlier element kept,
where `f` returns; on a full array the diamond accepts its exhaustion (`f_run`). -/
theorem f_total :
    TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) cdlIn![uint se1]{ true } ens frame :=
  (f_totalSpec_iff _).2 fun _ => trivial

/-- Where the push fits, `f` returns with `ensures` and the frame. -/
theorem f_exact_normal (σ : State X [.val .uint]) (hσ : holds σ exact) :
    ∃ o, Prog.run (entry σ) (call_part% 2 fCall) = .ok o ∧
      holds ((o.st.drop .refl).withOlds [.val .uint] σ.net σ.storage) (.and ens frame) := by
  have ⟨_, h, he⟩ := (f_run σ).1 ((holds_exact σ).1 hσ); exact ⟨_, h, holds_ens _ he rfl⟩

/-- **Counterexample**: the condition under which the push returns is no
`requires` of a total specification of `f`, whatever it ensures: a full array
violates it, and there `f` is exhausted, not reverted. -/
theorem f_exact_not_total (ens frame : Fml X [.val .uint, .oldNet, .old, .val .uint]) :
    ¬ TotalSpec (call_part% 1 fCall) (call_part% 2 fCall) exact ens frame := by
  intro ht
  obtain ⟨st, hl⟩ := exists_length hx (2 ^ 256 - 1) (by omega)
  have h := (holds_exact _).1 (requires_holds ht
    (((State.init X).withStorage st).push (t := .val .uint) (uintOfNat 0)))
  have h : (elems hx st).length + 1 < 2 ^ 256 := h
  omega

/-! ### The constructor -/

/-- `constructor() A(f(1)) C(f(2)) B(f(3)) D(f(4)) {}`, linearized. -/
def linearized : Prog X [] [] := sol[X]{ constructor(); }

/-- The arguments in the order the header writes them. -/
def header := sol[X]{
  A_constructor(f(1)); C_constructor(f(2)); B_constructor(f(3)); D_constructor(f(4)); }

theorem linearized_pushes (σ : State X []) :
    PushesAt hx σ (Prog.run σ linearized) ([1, 3, 2, 4].map uintOfNat) := by
  refine .cons (vs := [1, 3, 2, 4].map uintOfNat) (ws := []) (.call rfl rfl ?_) fun _ => rfl
  push_steps

theorem header_pushes (σ : State X []) :
    PushesAt hx σ (Prog.run σ header) ([1, 2, 3, 4].map uintOfNat) := by
  unfold header; push_steps

/-- **The constructor**, from any array: where four more elements fit it returns
with `1, 3, 2, 4` appended in this order behind the elements that were there;
otherwise it is exhausted. -/
theorem constructor_appends (σ : State X []) :
    ((elems hx σ.storage).length + 4 < 2 ^ 256 →
      ∃ o, Prog.run σ linearized = .ok o ∧ elems hx o.st.storage = elems hx σ.storage ++ [1, 3, 2, 4]) ∧
    (¬ (elems hx σ.storage).length + 4 < 2 ^ 256 → Prog.run σ linearized = .error .exhausted) :=
  (linearized_pushes σ).result

/-- Control: from any array with room, the header's order leaves another array. -/
theorem header_differs (σ : State X []) (hn : (elems hx σ.storage).length + 4 < 2 ^ 256) :
    ∃ o o', Prog.run σ linearized = .ok o ∧ Prog.run σ header = .ok o' ∧
      elems hx o'.st.storage = elems hx σ.storage ++ [1, 2, 3, 4] ∧
      elems hx o.st.storage ≠ elems hx o'.st.storage :=
  (linearized_pushes σ).differ (header_pushes σ) rfl (by decide) hn

end ConstructorOrder

/-! ## `contract D is A, B, C { constructor() m2(f(1)) B(f(2)) m1(f(3)) C(f(4)) m3(f(5)) A(f(6)) { f(7); } }` -/

namespace ModifierOrder

open Solidity.Examples.Benchmark.Inheritance.ModifierOrder
open scoped Scoped
local instance : InContract := ⟨D⟩

theorem hx : D.rootType "x" = some (.ref (.array (.prim .uint))) := rfl

/-- `D`'s constructor, linearized: base arguments, then modifiers, then the body. -/
def linearized : Prog D [] [] := sol[D]{ constructor(); }

/-- The arguments in the order the header writes them, then the body.  The
modifiers' bodies are `_;`, so only their arguments run. -/
def header := sol[D]{
  uint p2 = f(1); B_constructor(f(2)); uint p1 = f(3); C_constructor(f(4)); uint p3 = f(5);
  A_constructor(f(6)); f(7); }

theorem linearized_pushes (σ : State D []) :
    PushesAt hx σ (Prog.run σ linearized) ([4, 2, 6, 1, 3, 5, 7].map uintOfNat) := by
  refine .cons (vs := [4, 2, 6, 1, 3, 5, 7].map uintOfNat) (ws := []) (.call rfl rfl ?_) fun _ => rfl
  push_steps

theorem header_pushes (σ : State D []) :
    PushesAt hx σ (Prog.run σ header) ([1, 2, 3, 4, 5, 6, 7].map uintOfNat) := by
  unfold header; push_steps

/-- **The constructor**, from any array: where seven more elements fit it returns
with `4, 2, 6, 1, 3, 5, 7` appended in this order behind the elements that were
there; otherwise it is exhausted. -/
theorem constructor_appends (σ : State D []) :
    ((elems hx σ.storage).length + 7 < 2 ^ 256 →
      ∃ o, Prog.run σ linearized = .ok o ∧ elems hx o.st.storage = elems hx σ.storage ++ [4, 2, 6, 1, 3, 5, 7]) ∧
    (¬ (elems hx σ.storage).length + 7 < 2 ^ 256 → Prog.run σ linearized = .error .exhausted) :=
  (linearized_pushes σ).result

/-- Control: from any array with room, the header's order leaves another array. -/
theorem header_differs (σ : State D []) (hn : (elems hx σ.storage).length + 7 < 2 ^ 256) :
    ∃ o o', Prog.run σ linearized = .ok o ∧ Prog.run σ header = .ok o' ∧
      elems hx o'.st.storage = elems hx σ.storage ++ [1, 2, 3, 4, 5, 6, 7] ∧
      elems hx o.st.storage ≠ elems hx o'.st.storage :=
  (linearized_pushes σ).differ (header_pushes σ) rfl (by decide) hn

end ModifierOrder

/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.pushAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushAll_spec
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ConstructorOrder.f_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ConstructorOrder.f_total
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ConstructorOrder.f_exact_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ConstructorOrder.f_exact_normal
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ConstructorOrder.f_exact_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ConstructorOrder.f_exact_not_total
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ConstructorOrder.constructor_appends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ConstructorOrder.constructor_appends
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ConstructorOrder.header_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ConstructorOrder.header_differs
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ModifierOrder.constructor_appends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ModifierOrder.constructor_appends
/-- info: 'Solidity.Examples.TotalSpecs.ConstructorOrder.ModifierOrder.header_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ModifierOrder.header_differs

end Solidity.Examples.TotalSpecs.ConstructorOrder
