import Solidity.Examples.Stress.Subscriptions
import Solidity.Calculus.Lifetime
import Solidity.Calculus.RunFrameMem

/-!
# A transaction of `Subscriptions`, and what a proved box says about it

`Lifetime.System` takes closed calls, with literal arguments; the facts of `Keeps.lean` and
`Charge.lean` are boxes whose calls take locals. `Entry.closed` is the call with literals,
`Entry.run` relates the two runs, and `Entry.post` reads a proved box at a committed call.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
open Semantics Lifetime
local instance inEntry : InContract := ⟨Subscriptions⟩

/-- The locals `y`, `x`, `b`, `n`, and the watched payer `a` and plan `q`. -/
abbrev Vars : Ctx := [.val .uint, .val .uint, .val .bool, .val .uint, .val .uint, .val .uint]
/-- Their values. -/
structure Vals where
  (q a n : PrimTy.uint.Denote)
  b : PrimTy.bool.Denote := false
  x : PrimTy.uint.Denote := q
  y : PrimTy.uint.Denote := a
/-- `v` as locals over any heap. -/
def Vals.env (v : Vals) {H : HTy} : TEnv Subscriptions H Vars := (v.y, v.x, v.b, v.n, v.a, v.q, ())
/-- `v` as a literal. -/
def lit : {p : PrimTy} → p.Denote → Simple Subscriptions [] p
  | .uint, v => .lit v.1 v.2
  | .int, v => .lit v.1 v.2
  | .bool, v => .bool v
theorem lit_eval {σ : State Subscriptions []} : {p : PrimTy} → (v : p.Denote) → (lit v).evalT σ = v
  | .uint, _ | .int, _ | .bool, _ => rfl
/-- Arguments that are locals, as the literals `v` gives them. -/
def close {Γ : Ctx} (v : TEnv Subscriptions [] Γ) :
    {ps : Ctx} → Args Subscriptions Γ ps → Option (Args Subscriptions [] ps)
  | _, .nil => some .nil
  | _, .snoc args p x (.simple (.local i)) =>
    (close v args).map fun lits => .snoc lits p x (.simple (lit (TEnv.get i v)))
  | _, _ => none
theorem close_eval {Γ : Ctx} {v : TEnv Subscriptions [] Γ} {σ : State Subscriptions []} {ps : Ctx}
    (args : Args Subscriptions Γ ps) {lits : Args Subscriptions [] ps}
    (h : close v args = some lits) :
    lits.evalT σ = args.evalT (σ.withEnv (TEnv.wk List.nil_prefix Γ v)) := by
  revert lits
  fun_induction close v args with
  | case1 => rintro _ ⟨⟩; rfl
  | case2 ps args p x i ih =>
    intro lits h
    obtain ⟨as', h', rfl⟩ := Option.map_eq_some_iff.1 h
    have e := ih h'
    show (as'.evalT σ >>= fun r => _) = (args.evalT _ >>= fun r => _)
    rw [e]
    refine congrArg (_ >>= ·) (funext fun r => ?_)
    show (Except.ok ((lit (TEnv.get i v)).evalT σ, r) : TRes _) =
      Except.ok (TEnv.get i (TEnv.wk _ Γ v), r)
    rw [lit_eval, TEnv.get_wk]; rfl
  | case3 => intro _ h; cases h
/-- One internal call, its result dropped. -/
structure Entry (Γ : Ctx) where
  (ps rs Γf : Ctx) (f : Name) (args : Args Subscriptions Γ ps)
  ret : (Δ : Ctx) → CallRet Δ rs Δ
  body : Prog Subscriptions (rs ++ ps) Γf
  /-- Nothing of the result reaches the caller. -/
  dropped : ∀ {H : HTy} {Δ : Ctx} (e : TEnv Subscriptions H Δ) r, (ret Δ).leaveT e r = e
  same : ∀ {Δ Ξ : Ctx} (τ : State Subscriptions ps), (ret Δ).enterT τ = (ret Ξ).enterT τ
def Entry.prog {Γ : Ctx} (c : Entry Γ) : Prog Subscriptions Γ Γ :=
  .cons (.call c.f c.args (c.ret _) c.body) .nil
/-- The call with literals for its arguments. -/
def Entry.closed {Γ : Ctx} (c : Entry Γ) (v : TEnv Subscriptions [] Γ) : Prog Subscriptions [] [] :=
  match close v c.args with
  | some lits => .cons (.call c.f lits (c.ret _) c.body) .nil
  | none => .nil
/-- A call whose result is dropped reads its caller's locals in its arguments only. -/
theorem call_locals {Γ ps rs Γf : Ctx} {ret : (Δ : Ctx) → CallRet Δ rs Δ}
    (dropped : ∀ {H : HTy} {Δ : Ctx} (e : TEnv Subscriptions H Δ) r, (ret Δ).leaveT e r = e)
    (same : ∀ {Δ Ξ : Ctx} (τ : State Subscriptions ps), (ret Δ).enterT τ = (ret Ξ).enterT τ)
    (hb : Ext (rs ++ ps) Γf) (body : TStep Subscriptions (rs ++ ps) Γf)
    {args : Args Subscriptions Γ ps} {lits : Args Subscriptions [] ps} {σ : State Subscriptions []}
    {w : TEnv Subscriptions σ.H Γ} (h : lits.evalT σ = args.evalT (σ.withEnv w))
    {o : Out Subscriptions σ.H []} (run : TRun.call lits (ret _) hb body σ = .ok o) :
    TRun.call args (ret _) hb body (σ.withEnv w) =
      .ok ⟨o.st.withEnv (TEnv.wk o.ext Γ w), o.ext⟩ := by
  rw [TRun.call_eq] at *
  rw [← h]
  cases ha : lits.evalT σ with
  | error e => rw [ha] at run; cases run
  | ok a =>
    rw [ha] at run
    change TRun.callFrom (ret _) hb body σ _ = _ at run
    change TRun.callFrom (ret _) hb body (σ.withEnv w) ((ret _).enterT (σ.withEnv a)) = _
    rw [same (Ξ := [])]
    unfold TRun.callFrom at *
    change (body ((ret []).enterT (σ.withEnv a)).st >>= _) = _ at run
    change (body ((ret []).enterT (σ.withEnv a)).st >>= _) = _
    cases hr : body ((ret []).enterT (σ.withEnv a)).st with
    | error e => rw [hr] at run; cases run
    | ok o' =>
      rw [hr] at run
      cases run
      simp only [bind, Except.bind, pure, Except.pure, dropped]
      rfl
theorem run_one {Γ Δ : Ctx} (s : Stmt Subscriptions Γ Δ) (σ : State Subscriptions Γ) :
    Prog.run σ (.cons s .nil) = Stmt.run σ s := by
  show TRun.seq s.runR TRun.nil σ = _
  unfold TRun.seq Stmt.run
  cases s.runR σ <;> rfl
theorem Entry.run {Γ : Ctx} (c : Entry Γ) {v : TEnv Subscriptions [] Γ}
    (h : (close v c.args).isSome)
    {σ : State Subscriptions []}
    {o : Out Subscriptions σ.H []} (run : (c.closed v).run σ = .ok o) :
    c.prog.run (σ.withEnv (TEnv.wk List.nil_prefix Γ v)) =
      .ok ⟨o.st.withEnv (TEnv.wk o.ext Γ (TEnv.wk List.nil_prefix Γ v)), o.ext⟩ := by
  obtain ⟨lits, hl⟩ := Option.isSome_iff_exists.1 h
  unfold Entry.closed at run
  rw [hl] at run
  dsimp only at run
  unfold Entry.prog
  rw [run_one] at *
  exact call_locals c.dropped c.same _ _ (close_eval c.args hl) run
/-- `φ` under its quantifiers. -/
def matrix {C : Contract} : Fml C [] → Fml C Vars
  | .all _ .uint (.all _ .uint (.all _ .uint (.all _ .bool (.all _ .uint (.all _ .uint φ))))) => φ
  | _ => .tt
/-! The premises and conclusions of the facts. -/

abbrev next : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    subscriptions[q][a].nextCharge == n }
abbrev inactive : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    subscriptions[q][a].active == false }
/-- The state that reads `st` with the values `v`. -/
def reads (st : Storage Subscriptions) (v : TEnv Subscriptions [] Vars) :
    State Subscriptions Vars :=
  { storage := st, H := [], heap := Heap.empty, env := v }
/-- `subscriptions[q][a].nextCharge == n`. -/
def Next (s : World Subscriptions) (q a n : PrimTy.uint.Denote) : Prop :=
  holds (reads s.storage (Vals.env { q, a, n })) next
def Inactive (s : World Subscriptions) (q a : PrimTy.uint.Denote) : Prop :=
  holds (reads s.storage (Vals.env { q, a, n := a })) inactive
theorem ofState_storage {Γ : Ctx} (σ : State Subscriptions Γ) :
    (World.ofState σ).storage = σ.storage :=
  Storage.resetTransient_none _ rfl
theorem next_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) next ↔ Next (World.ofState σ) v.q v.a v.n := by
  unfold Next; rw [ofState_storage]; exact Iff.rfl
theorem inactive_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) inactive ↔ Inactive (World.ofState σ) v.q v.a := by
  unfold Inactive; rw [ofState_storage]; exact Iff.rfl
abbrev early : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    block.timestamp < n }
abbrev otherPlan : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    x != q }
abbrev otherPayer : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    y != a }
abbrev otherCaller : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    msg.sender != a }
abbrev lateOrNext : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (n < block.timestamp ∨ subscriptions[q][a].nextCharge == n) }
abbrev inTime : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (block.timestamp <= 18446744073709551615) }
abbrev periodEnd : Fml Subscriptions Vars := matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    (block.timestamp + plans[x].period == n) }
theorem early_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) early ↔ σ.tx.timestamp.1 < v.n.1 :=
  (show _ ↔ some (decide (σ.tx.timestamp.1 < v.n.1)) = some true from Iff.rfl).trans (by simp)
theorem inTime_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) inTime ↔ σ.tx.timestamp.1 ≤ 18446744073709551615 :=
  (show _ ↔ some (decide (σ.tx.timestamp.1 ≤ 18446744073709551615)) = some true
    from Iff.rfl).trans (by simp)
theorem otherPlan_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) otherPlan ↔ v.x ≠ v.q :=
  (show _ ↔ ¬ (some v.x = some v.q) from Iff.rfl).trans (by simp)
theorem otherPayer_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) otherPayer ↔ v.y ≠ v.a :=
  (show _ ↔ ¬ (some v.y = some v.a) from Iff.rfl).trans (by simp)
theorem otherCaller_iff {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} :
    holds (σ.withEnv v.env) otherCaller ↔ σ.tx.msgSender ≠ v.a :=
  (show _ ↔ ¬ (some σ.tx.msgSender = some v.a) from Iff.rfl).trans (by simp)
theorem late_or {Γ : Ctx} {σ : State Subscriptions Γ} {v : Vals} (early : σ.tx.timestamp.1 < v.n.1)
    (h : holds (σ.withEnv v.env) lateOrNext) : holds (σ.withEnv v.env) next := by
  refine Classical.byContradiction fun k =>
    (show ¬ (¬ (some (decide (v.n.1 < σ.tx.timestamp.1)) = some true) ∧ ¬ _) from h) ⟨?_, k⟩
  simp; omega
/-- The first call of a program, its result dropped. -/
def firstCall : {Γ Δ : Ctx} → Prog Subscriptions Γ Δ → Option (Entry Γ)
  | _, _, .cons (.call f args .none body) _ =>
    some ⟨_, _, _, f, args, fun _ => .none, body, fun _ _ => rfl, fun _ => rfl⟩
  | _, _, .cons (.call f args (.val p r _) body) _ =>
    some ⟨_, _, _, f, args, fun _ => .val p r none, body, fun _ _ => rfl, fun _ => rfl⟩
  | _, _, .cons (.call f args (.rets .nil) body) _ =>
    some ⟨_, _, _, f, args, fun _ => .rets .nil, body, fun _ _ => rfl, fun _ => rfl⟩
  | _, _, _ => none
/-- The program of a box under the six quantifiers. -/
def boxed (φ : Fml Subscriptions Vars) : (Δ : Ctx) × Prog Subscriptions Vars Δ :=
  match φ with
  | .modal _ P _ _ => ⟨_, P⟩
  | _ => ⟨_, .nil⟩
/-- A formula over the six locals, at the values `v`. -/
theorem at6 {φ : Fml Subscriptions Vars} {n₁ n₂ n₃ n₄ n₅ n₆ : Var}
    (d : ⊨ᶠ Fml.all n₁ .uint (.all n₂ .uint (.all n₃ .uint (.all n₄ .bool (.all n₅ .uint
      (.all n₆ .uint φ)))))) (v : Vals) (σ : State Subscriptions []) : holds (σ.withEnv v.env) φ :=
  d σ v.q v.a v.n v.b v.x v.y
/-- Two valuations that agree on the arguments make the same call. -/
theorem Entry.closed_eq {Γ : Ctx} (c : Entry Γ) {v w : TEnv Subscriptions [] Γ}
    (agree : close w c.args = close v c.args) : c.closed w = c.closed v := by
  unfold Entry.closed; rw [agree]
/-- A call keeps the sender and the block of its transaction. -/
theorem Entry.keeps_tx {Γ : Ctx} (c : Entry Γ) {v : TEnv Subscriptions [] Γ}
    (h : Prog.withinM .nonpayable c.prog = true) (lits : (close v c.args).isSome)
    {σ : State Subscriptions []} {o : Out Subscriptions σ.H []}
    (run : (c.closed v).run σ = .ok o) : o.st.tx = σ.tx :=
  (c.prog.run_frameM h 0 (c.run lits run)).1.tx
/-- What a box owes, at a committed call. -/
theorem Entry.post (c : Entry Vars) {φ : Fml Subscriptions Vars} (v : Vals) {w : Vals}
    (agree : close w.env c.args = close v.env c.args) (lits : (close v.env c.args).isSome)
    {σ : State Subscriptions []} {o : Out Subscriptions σ.H []}
    (run : (c.closed w.env).run σ = .ok o)
    (box : holds (σ.withEnv v.env) (.modal .box c.prog .nil φ)) : holds (o.st.withEnv v.env) φ := by
  rw [c.closed_eq agree] at run
  have r := c.run lits run
  change Modality.afterRunTR .box (holds · φ) (Prog.runFrames (σ.withEnv v.env) c.prog .nil) at box
  rw [show Prog.runFrames (σ.withEnv v.env) c.prog .nil = _ by
    unfold Prog.runFrames; rw [show Prog.run (σ.withEnv v.env) c.prog = _ from r]] at box
  exact box.1

section
variable {n₁ n₂ n₃ n₄ n₅ n₆ : Var} (c : Entry Vars)
  {K L φ : Fml Subscriptions Vars} (v : Vals) {w : Vals}
  {σ : State Subscriptions []} {o : Out Subscriptions σ.H []}
  (run : (c.closed w.env).run σ = .ok o)
  (agree : close w.env c.args = close v.env c.args) (lits : (close v.env c.args).isSome)
include agree lits run
/-- **A proved fact at a committed call.** -/
theorem Entry.fact
    (d : ⊨ᶠ Fml.all n₁ .uint (.all n₂ .uint (.all n₃ .uint (.all n₄ .bool (.all n₅ .uint
      (.all n₆ .uint (.imp K (.modal .box c.prog .nil φ))))))))
    (h : holds (σ.withEnv v.env) K) : holds (o.st.withEnv v.env) φ :=
  c.post v agree lits run (at6 d v σ h)
/-- The same with two premises. -/
theorem Entry.fact₂
    (d : ⊨ᶠ Fml.all n₁ .uint (.all n₂ .uint (.all n₃ .uint (.all n₄ .bool (.all n₅ .uint
      (.all n₆ .uint (.imp K (.imp L (.modal .box c.prog .nil φ)))))))))
    (h : holds (σ.withEnv v.env) K) (k : holds (σ.withEnv v.env) L) :
    holds (o.st.withEnv v.env) φ :=
  c.post v agree lits run (at6 d v σ h k)
end

/-! ## The calls -/

def setPriceCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ setPrice(x, y); ] true })).2).get rfl
def closePlanCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ closePlan(x); ] true })).2).get rfl
def subscribeCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ subscribe(x, y); ] true })).2).get rfl
def cancelCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ cancel(x); ] true })).2).get rfl
def cancelForCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ cancelFor(x, y); ] true })).2).get rfl
def chargeCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ charge(x, y); ] true })).2).get rfl
def isDueCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ isDue(x, y); ] true })).2).get rfl
def setFeeCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ setFee(x, y); ] true })).2).get rfl
def setPausedCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ setPaused(b); ] true })).2).get rfl
def transferOwnershipCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ transferOwnership(x); ] true })).2).get rfl
def acceptOwnershipCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ acceptOwnership(); ] true })).2).get rfl
def deployCall : Entry Vars :=
  (firstCall (boxed (matrix dl!{ ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ constructor(x, y, n); ] true })).2).get rfl

theorem low64_range (y : PrimTy.uint.Denote) :
    PrimTy.uint.inRange (y.1 % 18446744073709551616) = true := by
  have h := PrimTy.uint_nonneg y
  have k : (y.1 % 18446744073709551616).toNat < 2^256 := by omega
  have := PrimTy.inRange_uint_of_lt k
  rwa [Int.toNat_of_nonneg (by omega)] at this
/-- `uint64(y)` -/
def low64 (y : PrimTy.uint.Denote) : PrimTy.uint.Denote := ⟨_, low64_range y⟩
/-- The locals once `uint64(y)` is computed. -/
def Vals.cast (v : Vals) {H : HTy} : TEnv Subscriptions H (.val .uint :: Vars) := (low64 v.y, v.env)
/-- `createPlan(x, uint64(y));`: the cast, then the call. -/
def createPlanProg := (boxed (matrix dl!{
    ∀ uint q; ∀ uint a; ∀ uint n; ∀ bool b; ∀ uint x; ∀ uint y;
    [ createPlan(x, uint64(y)); ] true })).2
def firstStmt : {Γ Δ : Ctx} → Prog Subscriptions Γ Δ → (Ξ : Ctx) × Stmt Subscriptions Γ Ξ
  | _, _, .cons s _ => ⟨_, s⟩
  | _, _, .nil => ⟨_, .revert⟩
def afterFirst : {Γ Δ : Ctx} → Prog Subscriptions Γ Δ → (Ξ : Ctx) × Prog Subscriptions Ξ Δ
  | _, _, .cons _ P => ⟨_, P⟩
  | _, _, .nil => ⟨_, .nil⟩
def createPlanCall : Entry (.val .uint :: Vars) := (firstCall (afterFirst createPlanProg).2).get rfl
theorem cast_run (σ : State Subscriptions []) (v : Vals) :
   Stmt.run (σ.withEnv v.env) (firstStmt createPlanProg).2 =
     .ok ⟨σ.withEnv v.cast, List.prefix_refl _⟩ := by
  show TRun.declLocal .uint (some (Val.binop BinOp.mod rfl rfl (.simple (.local .here))
    (.simple (.lit 18446744073709551616 rfl)))) _ = _
  unfold TRun.declLocal
  simp only [Val.evalT, Simple.evalT]
  have e : BinOp.mod.evalT (p := .uint) rfl v.y (PrimTy.ofLit .uint 18446744073709551616 rfl) =
      some (low64 v.y) := by
    simp only [BinOp.evalT, BinOp.evalNum, BinOp.arithInt, PrimTy.ofLit]
    have h := PrimTy.uint_nonneg v.y
    have k := low64_range v.y
    simp [low64, PrimTy.ofInt?, Int.tmod_eq_emod_of_nonneg h, k]
  change (TRes.ofOpt
    (BinOp.mod.evalT (p := .uint) rfl v.y (PrimTy.ofLit .uint 18446744073709551616 rfl)) >>= _) = _
  rw [e]; rfl

/-- `Entry.post` for `createPlan`, whose period is cast first. -/
theorem createPlan_post {φ : Fml Subscriptions (.val .uint :: Vars)} (v : Vals) {w : Vals}
    {σ : State Subscriptions []} {o : Out Subscriptions σ.H []}
    (run : (createPlanCall.closed w.cast).run σ = .ok o)
    (agree : close w.cast createPlanCall.args = close v.cast createPlanCall.args)
    (box : holds (σ.withEnv v.env)
      (.modal .box (.cons (firstStmt createPlanProg).2 createPlanCall.prog) .nil φ)) :
    holds (o.st.withEnv v.cast) φ := by
  rw [createPlanCall.closed_eq agree] at run
  have r := createPlanCall.run rfl run
  have e := Prog.run_cons_ok (P := createPlanCall.prog) (cast_run σ v)
  replace e := e.trans (congrArg (Except.map _)
    (show Prog.run (σ.withEnv v.cast) createPlanCall.prog = _ from r))
  change Modality.afterRunTR .box (holds · φ) (Prog.runFrames (σ.withEnv v.env) _ .nil) at box
  rw [show Prog.runFrames (σ.withEnv v.env)
      (.cons (firstStmt createPlanProg).2 createPlanCall.prog) .nil = _ by
    unfold Prog.runFrames; rw [e]] at box
  exact box.1

end Solidity.Examples.Stress.Subscriptions
