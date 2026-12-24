import Solidity.Examples.Benchmark.DataStructures.Queue
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun
import Solidity.Tools.Counterexample

/-!
# Total specifications of the two-index queue, with its int128 wrap

Total specifications of the benchmark port's `pushBack`, `popFront` and `front`.  The model bounds
an `int128` state variable by 256 bits only (`State`, and the layout premises of `spec!{…}`), so a
clause that needs an `int128` index says so inside `ensures`.  Without such a premise the port's
obligations of `pushBack` and `popFront` are false (`pushBack_port_refuted`,
`popFront_port_refuted`); with it they hold (`pushBack_port`, `popFront_port`).
-/

namespace Solidity.Examples.TotalSpecs.Queue

open scoped Scoped
open Solidity.Examples.Benchmark.DataStructures.Queue
open Solidity.Taclets.LoopRun (run_cons_error ite_of_false ite_of_true)

local instance : InContract := ⟨Queue⟩

def pushCall : Fml Queue [] := dl!{ [ pushBack(v); ] true }
def popCall : Fml Queue [] := dl!{ [ popFront(); ] true }
def frontCall : Fml Queue [] := dl!{ [ front(); ] true }

/-! ## Statements that return, one at a time -/

section Steps
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}

theorem step {o : Out C σ.H Γ₁} {o' : Out C o.st.H Γ₂} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (h : s.run σ = .ok o) (h' : Prog.run o.st P = .ok o') :
    Prog.run σ (.cons s P) = .ok ⟨o'.st, o.ext.trans o'.ext⟩ := by
  rw [Prog.run_cons_ok h, h']; rfl
theorem run_decl {p : PrimTy} (x : Var) {v : Val C Γ p} {a : p.Denote} (h : v.evalT σ = .ok a) :
    Stmt.run σ (.declLocal p x (some v)) = .ok ⟨σ.push (t := .val p) a, List.prefix_refl _⟩ := by
  show TRun.declLocal p (some v) σ = _
  simp only [TRun.declLocal, h, bind, Except.bind, pure, Except.pure]
theorem run_assignLocal {p : PrimTy} (i : Idx Γ (.val p)) {v : Val C Γ p} {a : p.Denote}
    (h : v.evalT σ = .ok a) :
    Stmt.run σ (.assignLocal i v) = .ok ⟨σ.setLocal i a, List.prefix_refl _⟩ := by
  show TRun.assignLocal i v σ = _
  simp only [TRun.assignLocal, h, bind, Except.bind, pure, Except.pure]
theorem run_assign {p : PrimTy} {l : Loc C Γ (.prim p)} {v : Val C Γ p} {a : p.Denote}
    {r : SRef C (.prim p)} {st : Storage C} (hv : v.evalT σ = .ok a) (hl : l.resolveT σ = .ok r)
    (hs : σ.storage.save r (.prim a) = some st) :
    Stmt.run σ (.assign l (.val v)) = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  show TRun.assign l (.val v) σ = _
  simp only [TRun.assign, Src.valueT, Storage.write, SVal.isPrim, hv, hl, hs, bind, Except.bind,
    pure, Except.pure, TRes.ofOpt]
  rfl
theorem eval_binop {p : PrimTy} {op : BinOp} (h : op.accepts p = true) {a b : Val C Γ p}
    {x y : p.Denote} {z : (op.ret p).Denote} (ha : a.evalT σ = .ok x) (hs : op.shortT x = none)
    (hb : b.evalT σ = .ok y) (hz : op.evalT h x y = some z) :
    (Val.binop op h rfl a b).evalT σ = .ok z := by
  simp only [Val.evalT, ha, hs, hb, hz, bind, Except.bind]; rfl
theorem eval_unop {p : PrimTy} {op : UnOp} (h : op.accepts p = true) {a : Val C Γ p}
    {x : p.Denote} {z : (op.ret p).Denote} (ha : a.evalT σ = .ok x)
    (hz : op.evalT h x = some z) : (Val.unop op h rfl a).evalT σ = .ok z := by
  simp only [Val.evalT, ha, hz, bind, Except.bind]; rfl
theorem enter_nil {Γ' ps : Ctx} (ret : CallRet Γ [] Γ') (τ : State C ps) :
    ret.enterT τ = ⟨τ, List.prefix_refl _⟩ := by
  cases ret with
  | none => rfl
  | rets bs => cases bs; rfl
theorem enter_val {Γ' ps : Ctx} {p : PrimTy} (ret : CallRet Γ [.val p] Γ') (τ : State C ps) :
    ret.enterT τ = ⟨τ.push (t := .val p) (PrimTy.dflt p), List.prefix_refl _⟩ := by
  cases ret with
  | val => rfl
  | rets bs => cases bs with | snoc bs => cases bs; rfl
end Steps

/-! ## The `unchecked` increment at `int128` -/

theorem uint_ret {n : Int} (h : 0 ≤ n ∧ n < Semantics.uintBound) :
    ∃ a, PrimTy.uint.ofInt? n = some a ∧ a.1 = n :=
  ⟨_, by rw [CloseS.ofInt?_uint, if_pos h], CloseS.uintOf_val h⟩
theorem int_some {n : Int} (h : -Semantics.intBound ≤ n ∧ n < Semantics.intBound) :
    PrimTy.int.ofInt? n = some (CloseS.intOf n) := by rw [CloseS.ofInt?_int, if_pos h]
theorem int_range (x : PrimTy.int.Denote) :
    -Semantics.intBound ≤ x.1 ∧ x.1 < Semantics.intBound := by simpa [PrimTy.inRange] using x.2
theorem mod_range (n : Int) :
    0 ≤ n % Semantics.uintBound ∧ n % Semantics.uintBound < Semantics.uintBound := by
  rw [CloseS.uintBound_eq]; omega

/-- What `unchecked { e + 1 }` is at `int128` (`inc_eval`). -/
def wrapInc (e : PrimTy.int.Denote) : PrimTy.int.Denote :=
  CloseS.intOf ((e.1 + 1 + 170141183460469231731687303715884105728) %
    340282366920938463463374607431768211456 - 170141183460469231731687303715884105728)

/-- **The increment of an `int128` value**: the successor below `type(int128).max`, and
`type(int128).min` at it. -/
theorem wrapInc_int128 (e : PrimTy.int.Denote) :
    (-170141183460469231731687303715884105728 ≤ e.1 →
      e.1 < 170141183460469231731687303715884105727 → (wrapInc e).1 = e.1 + 1) ∧
    (e.1 = 170141183460469231731687303715884105727 →
      (wrapInc e).1 = -170141183460469231731687303715884105728) := by
  rw [wrapInc, CloseS.intOf_val (by rw [CloseS.intBound_eq]; omega)]; omega

/-- `int128(((w +% 1) +% 2^127) % 2^128 -% 2^127)`: what the elaborator writes for
`unchecked { e + 1 }`, `w` the word of `e`. -/
def incVal {Γ : Ctx} : Val Queue (.val .uint :: Γ) .int :=
  .unop .toInt rfl rfl (.binop .subW rfl rfl (.binop .mod rfl rfl (.binop .addW rfl rfl
    (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))
    (.simple (.lit 170141183460469231731687303715884105728 rfl)))
    (.simple (.lit 340282366920938463463374607431768211456 rfl)))
    (.simple (.lit 170141183460469231731687303715884105728 rfl)))

theorem inc_eval {Γ : Ctx} (σ : State Queue Γ) {e : PrimTy.int.Denote} {w : PrimTy.uint.Denote}
    (hw : w.1 = e.1 % Semantics.uintBound) :
    incVal.evalT (σ.push (t := .val .uint) w) = .ok (wrapInc e) := by
  obtain ⟨a, ha, va⟩ := uint_ret (mod_range (w.1 + 1))
  obtain ⟨b, hb, vb⟩ := uint_ret (mod_range (a.1 + 170141183460469231731687303715884105728))
  have hm := Int.tmod_eq_emod_of_nonneg (b := 340282366920938463463374607431768211456)
    (show 0 ≤ b.1 by rw [vb]; exact (mod_range _).1)
  obtain ⟨c, hc, vc⟩ := uint_ret (n := b.1.tmod 340282366920938463463374607431768211456)
    (by rw [hm, CloseS.uintBound_eq]; omega)
  obtain ⟨d, hd, vd⟩ := uint_ret (mod_range (c.1 - 170141183460469231731687303715884105728))
  refine eval_unop rfl (eval_binop rfl (eval_binop rfl (eval_binop rfl (eval_binop rfl
    (x := w) rfl rfl rfl ha) rfl rfl hb) rfl rfl hc) rfl rfl hd) ?_
  show PrimTy.int.ofInt? (if d.1 < Semantics.intBound then d.1 else d.1 - Semantics.uintBound) = _
  have h : (if d.1 < Semantics.intBound then d.1 else d.1 - Semantics.uintBound) =
      (e.1 + 1 + 170141183460469231731687303715884105728) %
        340282366920938463463374607431768211456 - 170141183460469231731687303715884105728 := by
    rw [hm] at vc; rw [CloseS.uintBound_eq] at *; rw [CloseS.intBound_eq]
    split <;> omega
  rw [h, int_some (by rw [CloseS.intBound_eq]; omega)]; rfl

/-- **What the model evaluates `unchecked { e + 1 }` to** (`wrapInc_int128`). -/
theorem inc_int128 {Γ : Ctx} (σ : State Queue Γ) {e : PrimTy.int.Denote} {w : PrimTy.uint.Denote}
    (hw : w.1 = e.1 % Semantics.uintBound) :
    ∃ r, incVal.evalT (σ.push (t := .val .uint) w) = .ok r ∧
      (-170141183460469231731687303715884105728 ≤ e.1 →
        e.1 < 170141183460469231731687303715884105727 → r.1 = e.1 + 1) ∧
      (e.1 = 170141183460469231731687303715884105727 →
        r.1 = -170141183460469231731687303715884105728) := ⟨_, inc_eval σ hw, wrapInc_int128 e⟩

/-! ## Reads and writes of the queue's words -/

abbrev endRef : SRef Queue (.prim .int) := SRef.ofRoot "_end" rfl
abbrev beginRef : SRef Queue (.prim .int) := SRef.ofRoot "_begin" rfl
abbrev slot (k : PrimTy.int.Denote) : SRef Queue (.prim .uint) :=
  (SRef.ofRoot "_data" (T := .ref (.mapping .int (.prim .uint))) rfl).index .map k
abbrev slotLoc {Γ : Ctx} (i : Idx Γ (.val .int)) : Loc Queue Γ (.prim .uint) :=
  .index .map (.loc (.root "_data" rfl)) (.simple (.local i))

def wordAt {p : PrimTy} (st : Storage Queue) (r : SRef Queue (.prim p)) : p.Denote :=
  ((st.find r).getD (.prim (PrimTy.dflt _))).view

section Words
variable {Γ : Ctx} {σ : State Queue Γ} {p q : PrimTy} {st st' : Storage Queue}

theorem slot_total (k : PrimTy.int.Denote) : (slot k).path.total = true :=
  CloseS.total_ofRoot_append _ _ _ (by simp only [Path.index, Path.total])
theorem slot_resolve {i : Idx Γ (.val .int)} {e : PrimTy.int.Denote} (h : TEnv.get i σ.env = e) :
    (slotLoc i).resolveT σ = .ok (slot e) := by subst h; rfl
theorem find_total (st : Storage Queue) (r : SRef Queue (.prim p))
    (h : r.path.total = true := by rfl) : st.find r = some (.prim (wordAt st r)) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st r h)
  cases v with | prim v => simp only [wordAt, hv]; rfl
theorem save_word (st : Storage Queue) (r : SRef Queue (.prim p)) (v : p.Denote)
    (h : r.path.total = true := by rfl) : ∃ st', st.save r (.prim v) = some st' :=
  Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total st r h _)
theorem read_same {r : SRef Queue (.prim p)} {v : p.Denote}
    (h : st.save r (.prim v) = some st') : wordAt st' r = v := by
  unfold wordAt; rw [Storage.find_save_same h]; rfl
theorem read_frame {r : SRef Queue (.prim p)} {v : SVal (.prim p)} {s : SRef Queue (.prim q)}
    (hd : Theory.diverges r.labels s.labels = true) (h : st.save r v = some st') :
    wordAt st' s = wordAt st s := by
  unfold wordAt; rw [Storage.find_save_frame hd h]

/-- The two writes of a queue operation, at a slot and at an index `r`, and what they keep. -/
theorem writes (st : Storage Queue) (e : PrimTy.int.Denote) (v : PrimTy.uint.Denote)
    (w : PrimTy.int.Denote) {r s : SRef Queue (.prim .int)} (ht : r.path.total = true)
    (hr : ¬ "_data" = r.root) (hs : ¬ "_data" = s.root) (hrs : ¬ r.root = s.root) :
    ∃ st1 st2, st.save (slot e) (.prim v) = some st1 ∧ st1.save r (.prim w) = some st2 ∧
      wordAt st2 (slot e) = v ∧ wordAt st2 r = w ∧ wordAt st2 s = wordAt st s ∧
      ∀ k, ¬ k = e → wordAt st2 (slot k) = wordAt st (slot k) := by
  have ne {T U : Ty} {r : SRef Queue T} {s : SRef Queue U} (h : ¬ r.root = s.root) :
      Theory.diverges r.labels s.labels = true := by
    simp only [SRef.labels, Theory.diverges, Semantics.Selector.root.injEq, h, if_false]
  obtain ⟨st1, h1⟩ := save_word st (slot e) v (slot_total _)
  obtain ⟨st2, h2⟩ := save_word st1 r w ht
  refine ⟨st1, st2, h1, h2, ?_, read_same h2, ?_, fun k hk => ?_⟩
  · rw [read_frame (ne (Ne.symm hr)) h2, read_same h1]
  · rw [read_frame (ne hrs) h2, read_frame (ne hs) h1]
  · rw [read_frame (ne (Ne.symm hr)) h2, read_frame ?_ h1]
    simp only [slot, CloseS.index_append, CloseS.labels_append, CloseS.labels_ofRoot,
      List.cons_append, List.nil_append, Theory.diverges, if_true]
    simp [Path.index, Path.labels, Theory.diverges, Ne.symm hk]
theorem eval_read {l : Loc Queue Γ (.prim p)} {r : SRef Queue (.prim p)}
    (hl : l.resolveT σ = .ok r) (h : r.path.total = true := by rfl) :
    (Val.read l).evalT σ = .ok (wordAt σ.storage r) := by
  simp only [Val.evalT, hl, find_total _ _ h, bind, Except.bind]; rfl
theorem run_delete {l : Loc Queue Γ (.prim p)} {r : SRef Queue (.prim p)}
    (hl : l.resolveT σ = .ok r) (hr : r.path.total = true)
    (hs : σ.storage.save r (.prim (PrimTy.dflt p)) = some st) :
    Stmt.run σ (.delete l) = .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  show TRun.delete l σ = _
  simp only [TRun.delete, hl, Storage.delete, find_total _ _ hr, SVal.defaultOf_prim, hs, bind,
    Except.bind, Option.bind_some, TRes.ofOpt, pure, Except.pure]

/-- `find(s, q)` in a formula. -/
theorem den_read {s : Tm Queue Γ .st} {t : Tm Queue Γ (.path (.prim p))} {r : SRef Queue (.prim p)}
    (hs : s.eval σ = some st) (hq : t.eval σ = some r) (h : r.path.total = true := by rfl) :
    (Tm.app2 .find s t).eval σ = some (wordAt st r) := by
  show Op2.eval σ.glob .find (s.eval σ) (t.eval σ) = _
  rw [Close.Op2.eval_find, hs, hq]
  show (st.find r).bind _ = _
  rw [find_total _ _ h]; rfl
theorem at_eval {t : Tm Queue Γ (.val .int)} {k : PrimTy.int.Denote} (h : t.eval σ = some k) :
    (Tm.app2 (.at .map) (.app0 (.root "_data" rfl)) t : Tm Queue Γ (.path (.prim .uint))).eval σ =
      some (slot k) := by
  show Op2.eval σ.glob (.at .map) _ (t.eval σ) = _
  rw [h]; rfl
theorem holds_true {t : Tm Queue Γ (.val .bool)} {c : Prop} [Decidable c]
    (h : t.eval σ = some (decide c)) : holds σ (.eq t (.app0 (.lit true))) ↔ c :=
  (holds_eq_of_eval h rfl).trans decide_eq_true_iff

variable {a b : Tm Queue Γ (.val .int)} {x y : PrimTy.int.Denote}
theorem holds_lt (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    holds σ (.eq (.app2 (.binop .lt rfl) a b) (.app0 (.lit true))) ↔ x.1 < y.1 := holds_true (by
  show Op2.eval σ.glob (.binop .lt rfl) (a.eval σ) (b.eval σ) = _
  rw [ha, hb]; rfl)
theorem holds_le (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    holds σ (.eq (.app2 (.binop .le rfl) a b) (.app0 (.lit true))) ↔ x.1 ≤ y.1 := holds_true (by
  show Op2.eval σ.glob (.binop .le rfl) (a.eval σ) (b.eval σ) = _
  rw [ha, hb]; rfl)
theorem holds_succ (ha : a.eval σ = some x) (hb : b.eval σ = some y)
    (hr : -Semantics.intBound ≤ y.1 + 1 ∧ y.1 + 1 < Semantics.intBound) :
    holds σ (.eq a (.app2 (.binop .add rfl) b (.app0 (.lit (PrimTy.int.ofLit 1 rfl))))) ↔
      x.1 = y.1 + 1 := by
  refine (holds_eq_of_eval ha (y := CloseS.intOf (y.1 + 1)) ?_).trans
    ⟨fun e => e ▸ CloseS.intOf_val hr, fun e => Subtype.ext (e.trans (CloseS.intOf_val hr).symm)⟩
  show Op2.eval σ.glob (.binop .add rfl) (b.eval σ) _ = _
  rw [hb]; exact int_some hr
end Words

attribute [local irreducible] wordAt wrapInc

/-- `unchecked { r = e + 1; }`, `e` the local on top. -/
theorem inc_steps {Γ : Ctx} (τ : State Queue (.val .int :: Γ)) (r : Name)
    (hr : Queue.rootType r = some (.prim .int)) {st : Storage Queue}
    (h : τ.storage.save (SRef.ofRoot r hr) (.prim (wrapInc (TEnv.get .here τ.env))) = some st) :
    ∃ o, Prog.run τ (.cons (.declLocal .uint (.fresh "se" 3)
        (some (.unop .toUint rfl rfl (.simple (.local .here)))))
      (.cons (.declLocal .int (.fresh "se" 4) (some incVal))
        (.cons (.assign (.root r hr) (.val (.simple (.local .here)))) .nil))) = .ok o ∧
      o.st.drop (.push (.push .refl)) = τ.withStorage st := by
  obtain ⟨w, hw, vw⟩ := uint_ret (mod_range (TEnv.get .here τ.env : PrimTy.int.Denote).1)
  exact ⟨_, step (run_decl _ (eval_unop rfl rfl hw)) (step (run_decl _ (inc_eval τ vw))
    (step (run_assign (r := SRef.ofRoot r hr) rfl rfl h) (Prog.run_nil _))), rfl⟩

/-! ## `pushBack` -/

/-- `ensures _data[\old(_end)] == value`, and `_end` advanced: the successor from
`type(int128).min` to below `type(int128).max`, `type(int128).min` at it, unsaid elsewhere. -/
def pushEns : Fml Queue ([] ++ (Olds ++ [.val .uint])) := cdlIn![uint se1, old, oldNet]{
    find(storage, _data[find(old, _end)]) = se1 ∧
      ((-170141183460469231731687303715884105728 <= find(old, _end) ∧
          find(old, _end) < 170141183460469231731687303715884105727) →
        find(storage, _end) = find(old, _end) + 1) ∧
      (find(old, _end) = 170141183460469231731687303715884105727 →
        find(storage, _end) = -170141183460469231731687303715884105728) }

/-- `assignable _data[_end], _end;`. -/
def pushFrame : Fml Queue ([] ++ (Olds ++ [.val .uint])) := cdlIn![uint se1, old, oldNet]{
    find(storage, _begin) = find(old, _begin) ∧
      (∀ int k; (¬ k = find(old, _end) → find(storage, _data[k]) = find(old, _data[k]))) }

theorem pushBack_run (σ : State Queue [.val .uint]) :
    let e := wordAt σ.storage endRef
    ∃ o st, Prog.run σ (call_part% 2 pushCall) = .ok o ∧
      o.st.drop (call_part% 2 pushCall).ext = σ.withStorage st ∧
      wordAt st (slot e) = σ.env.1 ∧ wordAt st endRef = wrapInc e ∧
      wordAt st beginRef = wordAt σ.storage beginRef ∧
      ∀ k, ¬ k = e → wordAt st (slot k) = wordAt σ.storage (slot k) := by
  intro e
  obtain ⟨st1, st2, h1, h2, hw⟩ := writes σ.storage e σ.env.1 (wrapInc e) (r := endRef)
    (s := beginRef) rfl (by decide) (by decide) (by decide)
  have ⟨o, ho, hd⟩ := inc_steps ((σ.push (t := .val .int) e).withStorage st1) "_end" rfl h2
  exact ⟨_, st2, step (run_decl _ (eval_read (r := endRef) rfl)) (step (run_assign
    (l := slotLoc .here) (v := .simple (.local (.there .here))) (a := σ.env.1) rfl
    (slot_resolve rfl) h1) ho), congrArg (State.drop (.push .refl)) hd, hw⟩

/-- **`pushBack` never reverts**: `requires true`, both `int128` cases of the increment. -/
theorem pushBack_total {Γ Γ' : Ctx} (ret : CallRet Γ [] Γ') :
    TotalSpec ret (call_part% 2 pushCall) cdlIn![uint se1]{ true } pushEns pushFrame := by
  refine ⟨fun σ _ => ?_, fun _ h => absurd trivial h⟩
  obtain ⟨o, st, ho, hd, hv, hn, hb, hk⟩ := pushBack_run σ
  rw [enter_nil ret, ho]
  refine ⟨?_, fun h => nomatch h⟩
  show holds (State.withOlds [] σ.net σ.storage (o.st.drop _)) (.and pushEns pushFrame)
  rw [hd]
  refine ⟨⟨(holds_eq_of_eval (den_read (st := st) rfl (at_eval (den_read (st := σ.storage)
      (r := endRef) rfl rfl)) (slot_total _)) rfl).2 hv, fun hr => ?_, fun hm => ?_⟩,
    (holds_eq_of_eval (den_read (st := st) (r := beginRef) rfl rfl)
      (den_read (st := σ.storage) (r := beginRef) rfl rfl)).2 hb, fun k hk' => ?_⟩
  · have hs := (wrapInc_int128 _).1 ((holds_le rfl (den_read (r := endRef) rfl rfl)).1 hr.1)
      ((holds_lt (den_read (r := endRef) rfl rfl) rfl).1 hr.2)
    exact (holds_succ (den_read (st := st) (r := endRef) rfl rfl) (den_read (r := endRef) rfl rfl)
      (hs ▸ int_range _)).2 (hn ▸ hs)
  · exact (holds_eq_of_eval (den_read (st := st) (r := endRef) rfl rfl) rfl).2 (Subtype.ext
      (hn ▸ (wrapInc_int128 _).2 (congrArg Subtype.val
        ((holds_eq_of_eval (den_read (st := σ.storage) (r := endRef) rfl rfl) rfl).1 hm))))
  · exact (holds_eq_of_eval (den_read (st := st) (r := slot k) rfl rfl (slot_total _))
      (den_read (st := σ.storage) (r := slot k) rfl rfl (slot_total _))).2 (hk k fun h =>
        hk' ((holds_eq_of_eval (a := .pvV .here) rfl (den_read (r := endRef) rfl rfl)).2 h))

/-! ## `popFront` and `front` -/
def popReq : Fml Queue [] := cdlIn![]{ _begin < _end }

/-- `ensures \result == \old(_data[_begin]) && _data[\old(_begin)] == 0`, and `_begin` advanced
to its successor where the old indices are `int128` values. -/
def popEns : Fml Queue ([.val .uint] ++ (Olds ++ [])) := cdlIn![old, oldNet, uint r]{
    r = find(old, _data[find(old, _begin)]) ∧ find(storage, _data[find(old, _begin)]) = 0 ∧
      ((-170141183460469231731687303715884105728 <= find(old, _begin) ∧
          find(old, _end) <= 170141183460469231731687303715884105727) →
        find(storage, _begin) = find(old, _begin) + 1) }

/-- `assignable _data[_begin], _begin;`. -/
def popFrame : Fml Queue ([.val .uint] ++ (Olds ++ [])) := cdlIn![old, oldNet, uint r]{
    find(storage, _end) = find(old, _end) ∧
      (∀ int k; (¬ k = find(old, _begin) → find(storage, _data[k]) = find(old, _data[k]))) }

theorem popReq_iff (σ : State Queue []) :
    holds σ popReq ↔ (wordAt σ.storage beginRef).1 < (wordAt σ.storage endRef).1 :=
  holds_lt (den_read (r := beginRef) rfl rfl) (den_read (r := endRef) rfl rfl)

/-- `requires` and an `int128` `_end` keep `_begin` below the maximum: no wrap. -/
theorem begin_below_max {σ : State Queue []} (h : holds σ popReq)
    (he : (wordAt σ.storage endRef).1 ≤ 170141183460469231731687303715884105727) :
    (wordAt σ.storage beginRef).1 < 170141183460469231731687303715884105727 :=
  Int.lt_of_lt_of_le ((popReq_iff σ).1 h) he

/-- `if (_end <= _begin) { revert Empty(); }`. -/
abbrev guard {Γ : Ctx} : Stmt Queue Γ Γ := .ite (.binop .le rfl rfl (.read (.root "_end" rfl))
  (.read (.root "_begin" rfl))) (.cons .revert .nil) (.nil : Prog Queue Γ Γ)

theorem guard_eval {Γ : Ctx} (σ : State Queue Γ) :
    (Val.binop .le rfl rfl (.read (.root "_end" rfl)) (.read (.root "_begin" rfl)) :
      Val Queue Γ .bool).evalT σ =
      .ok (decide ((wordAt σ.storage endRef).1 ≤ (wordAt σ.storage beginRef).1)) :=
  eval_binop rfl (eval_read (r := endRef) rfl) rfl (eval_read (r := beginRef) rfl) rfl

theorem guard_revert {σ : State Queue []} {Γ Γ' Γ₂ : Ctx} {P : Prog Queue [.val .uint] Γ₂}
    (ret : CallRet Γ [.val .uint] Γ') (h : ¬ holds σ popReq) :
    Prog.run (ret.enterT σ).st (.cons guard P) = .error .revert := by
  rw [enter_val ret]
  exact run_cons_error (ite_of_true ((guard_eval _).trans (congrArg _ (decide_eq_true
    (Int.not_lt.1 fun l => h ((popReq_iff σ).2 l))))))

/-- What `popFront` and `front` start with, before any rest: the guard passes, and
`int128 frontIndex = _begin; value = _data[frontIndex];`. -/
theorem front_steps (σ : State Queue [.val .uint])
    (hg : (wordAt σ.storage beginRef).1 < (wordAt σ.storage endRef).1) {Γ₂ : Ctx}
    {P : Prog Queue [.val .int, .val .uint] Γ₂}
    {o : Out Queue σ.H Γ₂} (ho : Prog.run ((σ.setLocal .here (wordAt σ.storage
      (slot (wordAt σ.storage beginRef)))).push (t := .val .int) (wordAt σ.storage beginRef)) P =
      .ok o) :
    ∃ x, Prog.run σ (.cons guard
      (.cons (.declLocal .int (.fresh "se" 2) (some (.read (.root "_begin" rfl))))
        (.cons (.assignLocal (.there .here) (.read (slotLoc .here))) P))) = .ok ⟨o.st, x⟩ :=
  ⟨_, step (o := ⟨σ, List.prefix_refl _⟩) (ite_of_false ((guard_eval σ).trans (congrArg _
    (decide_eq_false (Int.not_le.2 hg))))) (step (run_decl _ (eval_read (r := beginRef) rfl))
    (step (run_assignLocal _ (eval_read (slot_resolve rfl) (slot_total _))) ho))⟩

theorem popFront_run (σ : State Queue [.val .uint])
    (hg : (wordAt σ.storage beginRef).1 < (wordAt σ.storage endRef).1) :
    let e := wordAt σ.storage beginRef
    ∃ o st, Prog.run σ (call_part% 2 popCall) = .ok o ∧ o.st.drop (call_part% 2 popCall).ext =
        (σ.setLocal .here (wordAt σ.storage (slot e))).withStorage st ∧
      wordAt st (slot e) = PrimTy.dflt .uint ∧ wordAt st beginRef = wrapInc e ∧
      wordAt st endRef = wordAt σ.storage endRef ∧
      ∀ k, ¬ k = e → wordAt st (slot k) = wordAt σ.storage (slot k) := by
  intro e
  obtain ⟨st1, st2, h1, h2, hw⟩ := writes σ.storage e (PrimTy.dflt .uint) (wrapInc e)
    (r := beginRef) (s := endRef) rfl (by decide) (by decide) (by decide)
  have ⟨o, ho, hd⟩ := inc_steps (((σ.setLocal .here (wordAt σ.storage (slot e))).push
    (t := .val .int) e).withStorage st1) "_begin" rfl h2
  have ⟨_, hr⟩ := front_steps σ hg (step (run_delete (l := slotLoc .here) (slot_resolve rfl)
    (slot_total _) h1) ho)
  exact ⟨_, st2, hr, congrArg (State.drop (.push .refl)) hd, hw⟩

/-- **`popFront`** returns exactly where `_begin < _end`, and reverts elsewhere. -/
theorem popFront_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 popCall) popReq popEns popFrame := by
  refine ⟨fun σ hq => ?_, fun σ h => ⟨_, guard_revert ret h, .inl rfl⟩⟩
  obtain ⟨o, st2, ho, hd, hv, hn, hb, hk⟩ :=
    popFront_run (σ.push (t := .val .uint) _) ((popReq_iff σ).1 hq)
  rw [enter_val ret, ho]
  refine ⟨?_, fun h => nomatch h⟩
  show holds (State.withOlds [.val .uint] σ.net σ.storage (o.st.drop _)) (.and popEns popFrame)
  rw [hd]
  refine ⟨⟨(holds_eq_of_eval (a := .pvV .here) rfl (den_read (st := σ.storage) rfl
      (at_eval (den_read (r := beginRef) rfl rfl)) (slot_total _))).2 rfl,
    (holds_eq_of_eval (den_read (st := st2) rfl (at_eval (den_read (st := σ.storage)
      (r := beginRef) rfl rfl)) (slot_total _)) rfl).2 hv, fun hr => ?_⟩, ?_, fun k hk' => ?_⟩
  · have l := begin_below_max hq
      ((holds_le (den_read (st := σ.storage) (r := endRef) rfl rfl) rfl).1 hr.2)
    have hs := (wrapInc_int128 _).1 ((holds_le rfl (den_read (r := beginRef) rfl rfl)).1 hr.1) l
    exact (holds_succ (den_read (st := st2) (r := beginRef) rfl rfl)
      (den_read (r := beginRef) rfl rfl) (hs ▸ int_range _)).2 (hn ▸ hs)
  · exact (holds_eq_of_eval (den_read (st := st2) (r := endRef) rfl rfl)
      (den_read (st := σ.storage) (r := endRef) rfl rfl)).2 hb
  · exact (holds_eq_of_eval (den_read (st := st2) (r := slot k) rfl rfl (slot_total _))
      (den_read (st := σ.storage) (r := slot k) rfl rfl (slot_total _))).2 (hk k fun h =>
        hk' ((holds_eq_of_eval (a := .pvV .here) rfl (den_read (r := beginRef) rfl rfl)).2 h))

/-- `ensures \result == _data[_begin];`. -/
def frontEns : Fml Queue ([.val .uint] ++ (Olds ++ [])) := cdlIn![old, oldNet, uint r]{
    r = find(old, _data[find(old, _begin)]) }

/-- `assignable \nothing;`. -/
def frontFrame : Fml Queue ([.val .uint] ++ (Olds ++ [])) := cdlIn![old, oldNet, uint r]{
    find(storage, _begin) = find(old, _begin) ∧ find(storage, _end) = find(old, _end) ∧
      (∀ int k; find(storage, _data[k]) = find(old, _data[k])) }

theorem front_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 frontCall) popReq frontEns frontFrame := by
  refine ⟨fun σ hq => ?_, fun σ h => ⟨_, guard_revert ret h, .inl rfl⟩⟩
  obtain ⟨_, ho⟩ := front_steps (σ.push (t := .val .uint) _) ((popReq_iff σ).1 hq)
    (Prog.run_nil _)
  rw [enter_val ret, ho]
  exact ⟨⟨(holds_eq_of_eval (a := .pvV .here) (σ := σ.snap.push (t := .val .uint)
    (wordAt σ.storage (slot (wordAt σ.storage beginRef)))) rfl (den_read (st := σ.storage) rfl
    (at_eval (den_read (r := beginRef) rfl rfl)) (slot_total _))).2 rfl, rfl, rfl, fun _ => rfl⟩,
    fun h => nomatch h⟩

/-- Control: with `requires true` it is no total specification, an empty queue reverts. -/
theorem popFront_true_not_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    ¬ TotalSpec ret (call_part% 2 popCall) .tt popEns popFrame :=
  TotalSpec.not_of_reverts (State.init Queue) trivial ⟨_, guard_revert ret fun h =>
    absurd ((popReq_iff _).1 h) (by decide +kernel), .inl rfl⟩

/-! ## The port's box obligations -/

/-- `pushBack`'s obligation, from `pushBack_total`, where `_end` is at least
`type(int128).min` (the port's `requires` bounds it above). -/
theorem pushBack_port : ⊨ᶠ (Fml.imp cdlIn![]{
    -170141183460469231731687303715884105728 <= _end } pushBackTarget) := by
  unfold pushBackTarget
  total_contract .nonpayable (pushBack_total _) <;> try unfold pushEns pushFrame
  all_goals (sol_symex; sol_close)

/-- `popFront`'s obligation, from `popFront_total`, where the indices are `int128` values. -/
theorem popFront_port : ⊨ᶠ (Fml.imp cdlIn![]{
    -170141183460469231731687303715884105728 <= _begin ∧
      _end <= 170141183460469231731687303715884105727 } popFrontTarget) := by
  unfold popFrontTarget; sol_step
  total_contract .nonpayable (popFront_total _) <;> try unfold popEns popFrame
  all_goals (sol_symex; sol_close)

/-- The empty queue's slots, with the given indices. -/
def wild (b e : Int) : State Queue [] := State.ofStorage (.cons (.prim (PrimTy.ofIntD .int b))
  (.cons (.prim (PrimTy.ofIntD .int e)) (.cons (.map .nil (.prim (PrimTy.dflt .uint))) .nil)))

/-- The premises of a port obligation, at a closed state. -/
local macro "port_premises" : tactic => `(tactic| repeat first
  | sol_decl_facts
  | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
  | apply Fml.holds_and_intro)

/-- `pushBack`'s obligation is false: `_end = -2^127 - 2` meets its premises, and the increment
wraps to `2^127 - 1`. -/
theorem pushBack_port_refuted : ¬ (⊨ᶠ pushBackTarget) := by
  refine Fml.not_valid_of_peel [(.user "value", .uint (PrimTy.dflt .uint))]
    (wild 0 (-170141183460469231731687303715884105730))
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  port_premises

/-- `popFront`'s obligation is false in the same way, at `_begin = -2^127 - 2`, `_end = 0`. -/
theorem popFront_port_refuted : ¬ (⊨ᶠ popFrontTarget) := by
  refine Fml.not_valid_of_peel [] (wild (-170141183460469231731687303715884105730) 0)
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  port_premises

/-- info: 'Solidity.Examples.TotalSpecs.Queue.inc_int128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_int128
/-- info: 'Solidity.Examples.TotalSpecs.Queue.pushBack_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushBack_total
/-- info: 'Solidity.Examples.TotalSpecs.Queue.popFront_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popFront_total
/-- info: 'Solidity.Examples.TotalSpecs.Queue.front_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms front_total
/-- info: 'Solidity.Examples.TotalSpecs.Queue.popFront_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popFront_true_not_total
/-- info: 'Solidity.Examples.TotalSpecs.Queue.pushBack_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushBack_port
/-- info: 'Solidity.Examples.TotalSpecs.Queue.popFront_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popFront_port
/-- info: 'Solidity.Examples.TotalSpecs.Queue.pushBack_port_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushBack_port_refuted
/-- info: 'Solidity.Examples.TotalSpecs.Queue.popFront_port_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms popFront_port_refuted

end Solidity.Examples.TotalSpecs.Queue
