import Solidity.Examples.Benchmark.Patterns.StateMachine
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the timed state machine

The port `Benchmark/Patterns/StateMachine.lean` records `bid` and `reveal` as unknown: the closer
does not read back a stage that a timed transition saved.  Here the bodies are run on the typed
semantics instead.

* `timed_run`, by cases `timed_cases`: the two timed transitions, from every typed state.  `&&`
  short-circuits, so a deadline is computed (and can overflow) only at its own stage.
* `bid_total`, `reveal_total`, `g_total`, `h_total`, `i_total`: where `requires` holds the call
  returns with the port's `ensures` and `creationTime` kept; elsewhere it reverts.
* `stage_never_lowered`: no successful call of the five lowers the stage.
* `bid_valid`, `reveal_valid`: the port's two unknown obligations are valid.
* `reveal_not_total`: `requires stage == 1` alone is not enough for `reveal`.
-/

namespace Solidity.Examples.TotalSpecs.StateMachine

open scoped Scoped
open Solidity.Examples.Benchmark.Patterns.StateMachine

local instance : InContract := ⟨StateMachine⟩

variable {Γ : Ctx}

local notation "Word" => PrimTy.uint.Denote
local notation "St" => State StateMachine
local notation "MAX" => (2 ^ 256 - 1 : Nat)

/-! ## States -/

/-- The word `n`. -/
def u (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩

/-- `stage` and `creationTime` as stored. -/
def stageOf (σ : St Γ) : Word :=
  match σ.storage with | .cons (.prim s) _ => s

@[inherit_doc stageOf]
def creationOf (σ : St Γ) : Word :=
  match σ.storage with | .cons _ (.cons (.prim c) _) => c

/-- `σ` with `stage` set to `s`, nothing else changed. -/
def setStage (σ : St Γ) (s : Word) : St Γ :=
  { σ with storage := match σ.storage with | .cons _ r => .cons (.prim s) r }

/-- The run that sets the stage, or reverts. -/
def ofStage (σ : St Γ) : Option Word → TRes (St Γ)
  | some s => .ok (setStage σ s)
  | none => .error .revert

theorem state_cases {P : St Γ → Prop}
    (h : ∀ s c H hp env net sb tx,
      P ⟨.cons (.prim s) (.cons (.prim c) .nil), H, hp, env, net, sb, tx⟩)
    (σ : St Γ) : P σ := by
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  match st with
  | .cons (.prim s) (.cons (.prim c) .nil) => exact h ..

theorem setStage_self : ∀ σ : St Γ, setStage σ (stageOf σ) = σ :=
  state_cases fun _ _ _ _ _ _ _ _ => rfl

theorem setStage_reads (s : Word) (o : Option Word) : ∀ σ : St Γ,
    ofStage (setStage σ s) o = ofStage σ o ∧
      stageOf (setStage σ s) = s ∧ creationOf (setStage σ s) = creationOf σ :=
  state_cases fun _ _ _ _ _ _ _ _ => ⟨by cases o <;> rfl, rfl, rfl⟩

theorem find_stage (h) : ∀ σ : St Γ,
    σ.storage.find (SRef.ofRoot (T := .prim .uint) "stage" h) = some (.prim (stageOf σ)) :=
  state_cases fun _ _ _ _ _ _ _ _ => rfl

theorem find_creation (h) : ∀ σ : St Γ, σ.storage.find
    (SRef.ofRoot (T := .prim .uint) "creationTime" h) = some (.prim (creationOf σ)) :=
  state_cases fun _ _ _ _ _ _ _ _ => rfl

/-! ## The timed transitions -/

/-- `nextStage();` as elaborated, its fresh locals `x` and `y`. -/
def next (x y : Var) : Stmt StateMachine Γ Γ :=
  .call "nextStage" .nil .none (.cons (.declLocal .uint x (some (.read (.root "stage" rfl))))
    (.cons (.declLocal .uint y
        (some (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))))
      (.cons (.assert (.binop .lt rfl rfl (.simple (.local .here)) (.simple (.lit 5 rfl))))
        (.cons (.assign (.root "stage" rfl) (.val (.simple (.local .here)))) .nil))))

/-- `if (stage == old && block.timestamp >= creationTime + len) { nextStage(); }`. -/
def move (old len : Int) (ho : PrimTy.uint.inRange old = true)
    (hl : PrimTy.uint.inRange len = true) (x y : Var) : Stmt StateMachine Γ Γ :=
  .ite (.binop .and rfl rfl
      (.binop .eqB rfl rfl (.read (.root "stage" rfl)) (.simple (.lit old ho)))
      (.binop .ge rfl rfl (.simple (.env .timestamp rfl))
        (.binop .add rfl rfl (.read (.root "creationTime" rfl)) (.simple (.lit len hl)))))
    (.cons (next x y) .nil) .nil

/-- What `move` does to the stage `s`, from the creation time `c` at the time `t`: the deadline
is computed only at the stage `old`, and `none` is its overflow. -/
def step (old len : Int) (new s c t : Word) : Option Word :=
  if s.1 = old then
    if c.1 + len < 2 ^ 256 then some (if c.1 + len ≤ t.1 then new else s) else none
  else some s

theorem inRange_iff {n : Int} : PrimTy.uint.inRange n = true ↔ 0 ≤ n ∧ n < 2 ^ 256 := by
  simp only [PrimTy.inRange, decide_eq_true_eq]
  omega

theorem next_run (x y : Var) {new : Word} (hn : new.1 < 5) :
    ∀ σ : St Γ, (stageOf σ).1 + 1 = new.1 →
      Stmt.runSt σ (next x y) = .ok (setStage σ new) := by
  obtain ⟨n, hr⟩ := new
  refine state_cases fun s c H hp env net sb tx h => ?_
  obtain rfl : s.1 + 1 = n := h
  have ha : PrimTy.uint.ofInt? (s.1 + 1) = some ⟨s.1 + 1, hr⟩ := dif_pos hr
  have hl : s.1 + 1 < 5 := hn
  have hf (h) : Storage.find (C := StateMachine) (.cons (.prim s) (.cons (.prim c) .nil))
      (SRef.ofRoot (T := .prim .uint) "stage" h) = some (.prim s) := rfl
  show (TRun.call _ _ _ _ _).map _ = _
  simp only [TRun.call, Args.evalT, ok_bind, TRun.seq, TRun.declLocal, TRun.assert, TRun.assign,
    Val.evalT, Loc.resolveT, Simple.evalT, BinOp.shortT, BinOp.evalT, BinOp.evalNum,
    BinOp.arithInt, PrimTy.ofLit, hf, TRes.ofOpt, SVal.view, pure, Except.pure, TEnv.get,
    CallRet.enterT, State.withEnv, State.push, Option.bind, ha, hl, decide_true, boolT,
    if_true, Src.valueT, Except.map, TRun.nil]
  exact congrArg (fun e => Except.ok (⟨.cons (.prim ⟨s.1 + 1, hr⟩) (.cons (.prim c) .nil),
    H, hp, e, net, sb, tx⟩ : St Γ)) (TEnv.wk_self _ Γ env)

theorem ofInt_add (x y : Word) : PrimTy.uint.ofInt? (x.1 + y.1) =
    if h : x.1 + y.1 < 2 ^ 256 then some ⟨x.1 + y.1, inRange_iff.2
      ⟨Int.add_nonneg (inRange_iff.1 x.2).1 (inRange_iff.1 y.2).1, h⟩⟩ else none := by
  by_cases h : x.1 + y.1 < 2 ^ 256
  · rw [dif_pos h]; exact dif_pos _
  · rw [dif_neg h]; exact dif_neg fun h' => h (inRange_iff.1 h').2

theorem move_run {old len : Int} {ho hl} {x y : Var} {new : Word}
    (hn : new.1 < 5) (h : old + 1 = new.1) (σ : St Γ) :
    Stmt.runSt σ (move old len ho hl x y) =
      ofStage σ (step old len new (stageOf σ) (creationOf σ) σ.tx.timestamp) := by
  simp only [move, step, Prog.runSt_cons, Stmt.runSt_ite, Val.evalT,
    Loc.resolveT, Simple.evalT, ok_bind, find_stage, find_creation, TRes.ofOpt, SVal.view, pure,
    Except.pure, BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.arithInt, PrimTy.ofLit, boolT,
    State.envVal, Option.bind, ofInt_add _ ⟨len, hl⟩]
  by_cases h0 : (stageOf σ).1 = old
  · by_cases h1 : (creationOf σ).1 + len < 2 ^ 256
    · by_cases h2 : (creationOf σ).1 + len ≤ σ.tx.timestamp.1
      · simp only [h0, h1, h2, if_true, dite_true, decide_true, ok_bind,
          BinOp.evalBool, Except.bind, next_run x y hn σ (by omega)]
        rfl
      · simp only [h0, h1, h2, if_true, if_false, dite_true, decide_true, decide_false, ok_bind,
          BinOp.evalBool, Except.bind, Prog.runSt_nil]
        exact congrArg Except.ok (setStage_self σ).symm
    · simp only [h0, h1, if_true, if_false, dite_false, decide_true]
      rfl
  · simp only [h0, if_false, decide_false, Except.bind, Prog.runSt_nil]
    exact congrArg Except.ok (setStage_self σ).symm

/-- The stage after both timed transitions; `none` is a revert. -/
def timed (s c t : Word) : Option Word :=
  (step 0 864000 (u 1) s c t).bind (step 1 1036800 (u 2) · c t)

theorem timed_eq (s c t : Word) : timed s c t =
    if s.1 = 0 then
      if c.1 + 864000 < 2 ^ 256 then
        if c.1 + 864000 ≤ t.1 then
          if c.1 + 1036800 < 2 ^ 256 then some (if c.1 + 1036800 ≤ t.1 then u 2 else u 1) else none
        else some s
      else none
    else if s.1 = 1 then
      if c.1 + 1036800 < 2 ^ 256 then some (if c.1 + 1036800 ≤ t.1 then u 2 else s) else none
    else some s := by
  have h1 : (u 1).1 = 1 := rfl
  by_cases h0 : s.1 = 0
  · by_cases ha : c.1 + 864000 < 2 ^ 256
    · by_cases hb : c.1 + 864000 ≤ t.1 <;>
        simp only [timed, step, h0, ha, hb, h1, if_true, if_false, Option.bind_some, Int.zero_ne_one]
    · simp only [timed, step, h0, ha, if_true, if_false, Option.bind_none]
  · simp only [timed, step, h0, if_false, Option.bind_some]

theorem runSt_moves {Γ' : Ctx} {h₀ h₁ h₂ h₃} {x y x' y' : Var} (P : Prog StateMachine Γ Γ')
    (σ : St Γ) :
    Prog.runSt σ (.cons (move 0 864000 h₀ h₁ x y) (.cons (move 1 1036800 h₂ h₃ x' y') P)) =
      (ofStage σ (timed (stageOf σ) (creationOf σ) σ.tx.timestamp)).bind (Prog.runSt · P) := by
  rw [Prog.runSt_cons, move_run (new := u 1) (by decide) (by decide), timed]
  cases step 0 864000 (u 1) (stageOf σ) (creationOf σ) σ.tx.timestamp with
  | none => rfl
  | some s =>
    show Prog.runSt (setStage σ s) _ = _
    rw [Prog.runSt_cons, move_run (new := u 2) (by decide) (by decide), (setStage_reads s _ σ).1,
      (setStage_reads s none σ).2.1, (setStage_reads s none σ).2.2]
    rfl

/-- The two `if`s of `timedTransitions`. -/
def timedCode : Prog StateMachine [] [] := sol{
  if (stage == Stages.AcceptingBlindedBids && block.timestamp >= creationTime + 10 days) {
    nextStage();
  }
  if (stage == Stages.RevealBids && block.timestamp >= creationTime + 12 days) {
    nextStage();
  } }

/-- **The timed transitions**, from every typed state. -/
theorem timed_run (σ : St []) :
    Prog.runSt σ timedCode = ofStage σ (timed (stageOf σ) (creationOf σ) σ.tx.timestamp) := by
  refine (runSt_moves .nil σ).trans ?_
  cases timed (stageOf σ) (creationOf σ) σ.tx.timestamp <;> rfl

/-- **The timed transitions by cases** on the old stage `s` and the time `t`, created at `c`: no
move (past the timed stages, or before the deadline of the stage), one move (`0 → 1` between the
deadlines, `1 → 2` from the second on), two moves (`0 → 2`), or a revert, exactly where a deadline
that is evaluated overflows: the second one at stage 0 only once the first has passed. -/
theorem timed_cases (σ : St []) {s c t : Int} (hs : (stageOf σ).1 = s) (hc : (creationOf σ).1 = c)
    (ht : σ.tx.timestamp.1 = t) :
    ((2 ≤ s ∨ (s = 0 ∧ c + 864000 < 2 ^ 256 ∧ t < c + 864000) ∨
        (s = 1 ∧ c + 1036800 < 2 ^ 256 ∧ t < c + 1036800)) → Prog.runSt σ timedCode = .ok σ) ∧
    (s = 0 ∧ c + 1036800 < 2 ^ 256 ∧ c + 864000 ≤ t ∧ t < c + 1036800 →
      Prog.runSt σ timedCode = .ok (setStage σ (u 1))) ∧
    ((s = 0 ∨ s = 1) ∧ c + 1036800 < 2 ^ 256 ∧ c + 1036800 ≤ t →
      Prog.runSt σ timedCode = .ok (setStage σ (u 2))) ∧
    (Prog.runSt σ timedCode = .error .revert ↔ (s = 0 ∧ 2 ^ 256 ≤ c + 864000) ∨
      (2 ^ 256 ≤ c + 1036800 ∧ (s = 1 ∨ (s = 0 ∧ c + 864000 ≤ t)))) := by
  have e (o) : ofStage σ o = .error .revert ↔ o = none := by cases o <;> simp [ofStage]
  have e' : Except.ok σ = ofStage σ (some (stageOf σ)) := congrArg _ (setStage_self σ).symm
  rw [e', timed_run, e, timed_eq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  all_goals repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (simp only [reduceCtorEq, true_iff, false_iff]; omega)

/-! ## The five functions -/

def bidCall : Fml StateMachine [] := dl!{ [ bid(); ] true }
def revealCall : Fml StateMachine [] := dl!{ [ reveal(); ] true }
def gCall : Fml StateMachine [] := dl!{ [ g(); ] true }
def hCall : Fml StateMachine [] := dl!{ [ h(); ] true }
def iCall : Fml StateMachine [] := dl!{ [ i(); ] true }

/-- `atStage(k)` and then `P`. -/
theorem atStage_run {Γ' : Ctx} {k : Int} {hk} {z : Var} (P : Prog StateMachine [.val .uint] Γ')
    (σ : St []) :
    Prog.runSt σ (.cons (.declLocal .uint z (some (.simple (.lit k hk))))
      (.cons (.ite (.binop .neB rfl rfl (.read (.root "stage" rfl)) (.simple (.local .here)))
        (.cons .revert .nil) .nil) P)) =
      if (stageOf σ).1 = k then Prog.runSt (σ.push (t := .val .uint) ⟨k, hk⟩) P
      else .error .revert := by
  have hs : stageOf (σ.push (t := .val .uint) (⟨k, hk⟩ : Word)) = stageOf σ := rfl
  rw [Prog.runSt_cons, Stmt.runSt_declLocal]
  show Prog.runSt (σ.push (t := .val .uint) (⟨k, hk⟩ : Word)) _ = _
  simp only [Prog.runSt_cons, Stmt.runSt_ite, Val.evalT, Loc.resolveT, Simple.evalT, ok_bind,
    find_stage, hs, TRes.ofOpt, SVal.view, pure, Except.pure, BinOp.shortT, BinOp.evalT,
    BinOp.evalNum, boolT, State.get_push_here]
  by_cases h : (stageOf σ).1 = k
  · simp only [h, decide_true, Bool.not_true, Except.bind, if_true, Prog.runSt_nil]
    rfl
  · simp only [h, decide_false, Bool.not_false, Except.bind, if_true, if_false]
    rfl

theorem rest_nil {k : Int} {hk : PrimTy.uint.inRange k = true} (σ : St [])
    (h : (stageOf σ).1 = k) : (Prog.runSt (σ.push (t := .val .uint) ⟨k, hk⟩) .nil).map
      (State.drop (.push .refl)) = .ok (setStage σ ⟨k, hk⟩) := by
  subst h
  exact congrArg Except.ok (setStage_self σ).symm

theorem rest_next {k : Int} {hk : PrimTy.uint.inRange k = true} {x y : Var}
    {new : Word} (hn : new.1 < 5) (h1 : k + 1 = new.1) (σ : St [])
    (h : (stageOf σ).1 = k) : (Prog.runSt (σ.push (t := .val .uint) ⟨k, hk⟩)
      (.cons (next x y) .nil)).map (State.drop (.push .refl)) = .ok (setStage σ new) := by
  rw [Prog.runSt_cons, next_run x y hn (σ.push (t := .val .uint) (⟨k, hk⟩ : Word))
    (show (stageOf σ).1 + 1 = new.1 by omega)]
  rfl

/-! ## Reading the clauses -/

section Atoms

variable {σ : St Γ} {a b : Tm StateMachine Γ (.val .uint)}
  {x y : Word}

theorem eq_iff (hx : a.eval σ = some x) (hy : b.eval σ = some y)
    (ha : a.agreeB = true := by rfl) (hb : b.agreeB = true := by rfl) :
    holds σ (.eq a b) ↔ x.1 = y.1 := by
  rw [holds_eq_of_agree ha hb, hx, hy, Option.some.injEq]
  exact Subtype.ext_iff

theorem lt_iff (hx : a.eval σ = some x) (hy : b.eval σ = some y) {h}
    (ha : (Tm.app2 (.binop .lt h) a b).agreeB = true := by rfl) :
    holds σ (.eq (.app2 (.binop .lt h) a b) (.app0 (.lit (p := .bool) true))) ↔ x.1 < y.1 := by
  rw [holds_eq_of_agree ha rfl]
  show (a.eval σ).bind (fun x => binopT .lt h x (b.eval σ)) = some true ↔ _
  rw [hx, hy]
  exact (Option.some.injEq ..).to_iff.trans decide_eq_true_iff

theorem le_iff (hx : a.eval σ = some x) (hy : b.eval σ = some y) {h}
    (ha : (Tm.app2 (.binop .le h) a b).agreeB = true := by rfl) :
    holds σ (.eq (.app2 (.binop .le h) a b) (.app0 (.lit (p := .bool) true))) ↔ x.1 ≤ y.1 := by
  rw [holds_eq_of_agree ha rfl]
  show (a.eval σ).bind (fun x => binopT .le h x (b.eval σ)) = some true ↔ _
  rw [hx, hy]
  exact (Option.some.injEq ..).to_iff.trans decide_eq_true_iff

/-- A checked sum of a clause, where it does not overflow. -/
theorem sum_eval (hx : a.eval σ = some x) (hy : b.eval σ = some y) (h : x.1 + y.1 < 2 ^ 256) {h'} :
    Tm.eval σ (.app2 (.binop .add h') a b) = some ⟨x.1 + y.1, inRange_iff.2
      ⟨Int.add_nonneg (inRange_iff.1 x.2).1 (inRange_iff.1 y.2).1, h⟩⟩ := by
  show (a.eval σ).bind (fun x => binopT .add h' x (b.eval σ)) = _
  rw [hx, hy]
  exact (ofInt_add x y).trans (dif_pos h)

end Atoms

theorem and_iff {p p' q q' : Prop} (h : p ↔ p') (h' : p' → (q ↔ q')) : p ∧ q ↔ p' ∧ q' :=
  ⟨fun ⟨a, b⟩ => ⟨h.1 a, (h' (h.1 a)).1 b⟩, fun ⟨a, b⟩ => ⟨h.2 a, (h' a).2 b⟩⟩

theorem or_iff {p p' q q' : Prop} (h : p ↔ p') (h' : q ↔ q') : ¬ (¬ p ∧ ¬ q) ↔ p' ∨ q' := by
  rw [h, h', Classical.not_and_iff_not_or_not, Classical.not_not, Classical.not_not]

theorem stage_eval (h) : ∀ σ : St Γ,
    Tm.eval σ (.app2 .find (.app0 .storage) (.app0 (.root "stage" h))) = some (stageOf σ) :=
  state_cases fun _ _ _ _ _ _ _ _ => rfl

theorem creation_eval (h) : ∀ σ : St Γ,
    Tm.eval σ (.app2 .find (.app0 .storage) (.app0 (.root "creationTime" h))) =
      some (creationOf σ) :=
  state_cases fun _ _ _ _ _ _ _ _ => rfl

/-! ## The total specifications -/

/-- `requires` of `bid`: stage 0 before the first deadline.  The first bound (`type(uint).max`
less `10 days`) keeps the checked sum of the second from overflowing; so in the next two. -/
def bidReq : Fml StateMachine [] := cdlIn![]{ stage == 0 ∧
  creationTime <= 115792089237316195423570985008687907853269984665640564039457584007913128775935 ∧
  block.timestamp < creationTime + 864000 }

/-- `requires` of `reveal`: stage 1 before the second deadline, or stage 0 between the two. -/
def revealReq : Fml StateMachine [] := cdlIn![]{
  creationTime <= 115792089237316195423570985008687907853269984665640564039457584007913128603135 ∧
  block.timestamp < creationTime + 1036800 ∧
  (stage == 1 ∨ (stage == 0 ∧ creationTime + 864000 <= block.timestamp)) }

/-- `requires` of `g`: stage 2, or stage 0 or 1 from the second deadline on. -/
def gReq : Fml StateMachine [] := cdlIn![]{ stage == 2 ∨ (stage <= 1 ∧
  creationTime <= 115792089237316195423570985008687907853269984665640564039457584007913128603135 ∧
  creationTime + 1036800 <= block.timestamp) }

theorem bidReq_iff (σ : St []) : holds σ bidReq ↔ (stageOf σ).1 = 0 ∧
    (creationOf σ).1 ≤ (MAX - 864000 : Nat) ∧ σ.tx.timestamp.1 < (creationOf σ).1 + 864000 :=
  and_iff (eq_iff (y := u 0) (stage_eval _ σ) rfl) fun _ =>
    and_iff (le_iff (y := u (MAX - 864000)) (creation_eval _ σ) rfl) fun h =>
      lt_iff rfl (sum_eval (y := u 864000) (creation_eval _ σ) rfl (by simp only [u]; omega))

theorem revealReq_iff (σ : St []) : holds σ revealReq ↔
    (creationOf σ).1 ≤ (MAX - 1036800 : Nat) ∧ σ.tx.timestamp.1 < (creationOf σ).1 + 1036800 ∧
      ((stageOf σ).1 = 1 ∨
        ((stageOf σ).1 = 0 ∧ (creationOf σ).1 + 864000 ≤ σ.tx.timestamp.1)) :=
  and_iff (le_iff (y := u (MAX - 1036800)) (creation_eval _ σ) rfl) fun h => and_iff
    (lt_iff rfl (sum_eval (y := u 1036800) (creation_eval _ σ) rfl (by simp only [u]; omega)))
    fun _ => or_iff (eq_iff (y := u 1) (stage_eval _ σ) rfl)
      (and_iff (eq_iff (y := u 0) (stage_eval _ σ) rfl) fun _ => le_iff
        (sum_eval (y := u 864000) (creation_eval _ σ) rfl (by simp only [u]; omega)) rfl)

theorem gReq_iff (σ : St []) : holds σ gReq ↔ (stageOf σ).1 = 2 ∨
    ((stageOf σ).1 ≤ 1 ∧ (creationOf σ).1 ≤ (MAX - 1036800 : Nat) ∧
      (creationOf σ).1 + 1036800 ≤ σ.tx.timestamp.1) :=
  or_iff (eq_iff (y := u 2) (stage_eval _ σ) rfl)
    (and_iff (le_iff (y := u 1) (stage_eval _ σ) rfl) fun _ =>
      and_iff (le_iff (y := u (MAX - 1036800)) (creation_eval _ σ) rfl) fun h => le_iff
        (sum_eval (y := u 1036800) (creation_eval _ σ) rfl (by simp only [u]; omega)) rfl)

theorem stageReq_iff (σ : St []) :
    (holds σ cdlIn![]{ stage == 3 } ↔ (stageOf σ).1 = 3) ∧
      (holds σ cdlIn![]{ stage == 4 } ↔ (stageOf σ).1 = 4) :=
  ⟨eq_iff (y := u 3) (stage_eval _ σ) rfl, eq_iff (y := u 4) (stage_eval _ σ) rfl⟩

/-- **A total specification** of a body `timedTransitions atStage(k) { P }` where `P` leaves the
stage `new`: from what `requires` says of `timed`, and `ensures` and the frame at `new`. -/
theorem total {Γ' Γf : Ctx} {h₀ h₁ h₂ h₃} {x y x' y' z : Var} {k : Int} {hk}
    {P : Prog StateMachine [.val .uint] Γf} {new : Word} {body : Prog StateMachine [] Γf}
    (hb : body = .cons (move 0 864000 h₀ h₁ x y) (.cons (move 1 1036800 h₂ h₃ x' y')
      (.cons (.declLocal .uint z (some (.simple (.lit k hk))))
        (.cons (.ite (.binop .neB rfl rfl (.read (.root "stage" rfl)) (.simple (.local .here)))
          (.cons .revert .nil) .nil) P))))
    (hP : ∀ σ : St [], (stageOf σ).1 = k → (Prog.runSt (σ.push (t := .val .uint) ⟨k, hk⟩) P).map
      (State.drop body.ext) = .ok (setStage σ new))
    {req : Fml StateMachine []} {ens frame : Fml StateMachine Olds}
    (hreq : ∀ σ, holds σ req ↔
      ∃ s, timed (stageOf σ) (creationOf σ) σ.tx.timestamp = some s ∧ s.1 = k)
    (hens : ∀ σ, holds σ req →
      holds ((setStage σ new).withOlds [] σ.net σ.storage) (.and ens frame)) :
    TotalSpec (CallRet.none (Γ := Γ')) body req ens frame := by
  have key (σ : St []) : (Prog.run σ body).map (fun o => o.st.drop body.ext) =
      ofStage σ ((timed (stageOf σ) (creationOf σ) σ.tx.timestamp).bind fun s =>
        if s.1 = k then some new else none) := by
    have e : (Prog.run σ body).map (fun o => o.st.drop body.ext) =
        (Prog.runSt σ body).map (State.drop body.ext) := by
      unfold Prog.runSt
      cases Prog.run σ body <;> rfl
    rw [e]
    conv => lhs; arg 2; rw [hb, runSt_moves]
    cases timed (stageOf σ) (creationOf σ) σ.tx.timestamp with
    | none => rfl
    | some s =>
      have hs := setStage_reads s (some new) σ
      show (Prog.runSt (setStage σ s) _).map _ = ofStage σ (if s.1 = k then some new else none)
      rw [atStage_run, hs.2.1]
      split
      · rename_i h
        exact (hP _ (hs.2.1.symm ▸ h)).trans hs.1
      · rfl
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · show Modality.diamond.afterRunTR _ ((Prog.run σ body).map fun o => o.st.drop body.ext)
    obtain ⟨s, h1, h2⟩ := (hreq σ).1 hq
    rw [key, h1, Option.bind_some, if_pos h2]
    exact ⟨hens σ hq, nofun⟩
  · show ∃ e, Prog.run σ body = _ ∧ _
    have hk := key σ
    rw [show Option.bind _ _ = none from ?_] at hk
    · cases hr : Prog.run σ body <;> rw [hr] at hk <;> cases hk
      exact ⟨_, rfl, .inl rfl⟩
    · cases ht : timed (stageOf σ) (creationOf σ) σ.tx.timestamp with
      | none => rfl
      | some s => exact if_neg fun h => hq ((hreq σ).2 ⟨s, ht, h⟩)

/-- A term's value: the word `s` or `c`, the new stage `n`, or what it computes to. -/
local macro "read_as " s:ident c:ident n:num : tactic => `(tactic| first
  | exact (rfl : _ = some $s) | exact (rfl : _ = some $c) | exact (rfl : _ = some (u $n))
  | exact rfl)

/-- `total` for a function that leaves the stage `n`, whose `P` runs by `rest`, `requires` read by `req`: against the
branches of `timed_eq`, then each conjunct of `ensures` and the frame. -/
local macro "total_spec " n:num rest:term:max req:term:max : tactic => `(tactic| (
  refine total (new := u $n) rfl $rest (fun σ => ($req σ).trans ?_) fun σ hq => ?_
  · have h0 := (inRange_iff.1 (stageOf σ).2).1
    rw [timed_eq]
    repeat' split
    all_goals simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
      exists_false, iff_false, iff_true, u] <;> omega
  · have h := ($req σ).1 hq
    clear hq
    revert σ
    refine state_cases fun s c H hp env net sb tx h => ?_
    simp only [stageOf, creationOf] at h
    repeat' first
      | refine (eq_iff (by read_as s c $n) (by read_as s c $n)).2 ?_
      | refine (le_iff (by read_as s c $n) (by read_as s c $n)).2 ?_
      | refine (lt_iff (x := tx.timestamp) rfl (sum_eval (by read_as s c $n) rfl ?_)).2 ?_
      | refine And.intro ?_ ?_
    all_goals (try simp only [PrimTy.ofLit, u]) <;> omega))

theorem bid_total : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 bidCall) bidReq
    cdlIn![old, oldNet]{ find(storage, stage) = 0 ∧ find(old, stage) <= find(storage, stage) ∧
      block.timestamp < find(storage, creationTime) + 864000 }
    cdlIn![old, oldNet]{ find(storage, creationTime) = find(old, creationTime) } := by
  total_spec 0 rest_nil bidReq_iff

theorem reveal_total : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 revealCall) revealReq
    cdlIn![old, oldNet]{ find(storage, stage) = 1 ∧ find(old, stage) <= find(storage, stage) ∧
      block.timestamp < find(storage, creationTime) + 1036800 }
    cdlIn![old, oldNet]{ find(storage, creationTime) = find(old, creationTime) } := by
  total_spec 1 rest_nil revealReq_iff

theorem g_total : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 gCall) gReq
    cdlIn![old, oldNet]{ find(storage, stage) = 3 ∧ find(old, stage) <= 2 }
    cdlIn![old, oldNet]{ find(storage, creationTime) = find(old, creationTime) } := by
  total_spec 3 (rest_next (by decide) (by decide)) gReq_iff

theorem h_total : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 hCall) cdlIn![]{ stage == 3 }
    cdlIn![old, oldNet]{ find(storage, stage) = 4 ∧ find(old, stage) = 3 }
    cdlIn![old, oldNet]{ find(storage, creationTime) = find(old, creationTime) } := by
  total_spec 4 (rest_next (by decide) (by decide)) (fun σ => (stageReq_iff σ).1)

theorem i_total : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 iCall) cdlIn![]{ stage == 4 }
    cdlIn![old, oldNet]{ find(storage, stage) = 4 ∧ find(old, stage) = 4 }
    cdlIn![old, oldNet]{ find(storage, creationTime) = find(old, creationTime) } := by
  total_spec 4 rest_nil (fun σ => (stageReq_iff σ).2)

/-! ## No successful call lowers the stage -/

/-- Every successful run of the five functions ends at the old stage or a later one. -/
theorem stage_never_lowered :
    (⊨ᶠ dl!{ { old := storage } [ bid(); ] find(old, stage) <= find(storage, stage) }) ∧
    (⊨ᶠ dl!{ { old := storage } [ reveal(); ] find(old, stage) <= find(storage, stage) }) ∧
    (⊨ᶠ dl!{ { old := storage } [ g(); ] find(old, stage) <= find(storage, stage) }) ∧
    (⊨ᶠ dl!{ { old := storage } [ h(); ] find(old, stage) <= find(storage, stage) }) ∧
    (⊨ᶠ dl!{ { old := storage } [ i(); ] find(old, stage) <= find(storage, stage) }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · total_contract .nonpayable bid_total <;> (sol_symex; sol_close)
  · total_contract .nonpayable reveal_total <;> (sol_symex; sol_close)
  · total_contract .nonpayable g_total <;> (sol_symex; sol_close)
  · total_contract .nonpayable h_total <;> (sol_symex; sol_close)
  · total_contract .nonpayable i_total <;> (sol_symex; sol_close)

/-! ## The port's unknown obligations -/

/-- `spec!{ f }` calls with an empty list of returns, which enters as no return does. -/
theorem noReturns {body : Prog StateMachine [] Γ} {req} {ens frame : Fml StateMachine Olds} {Γ'}
    (h : TotalSpec (CallRet.none (Γ := Γ')) body req ens frame) :
    TotalSpec (rs := []) (CallRet.rets (Γ := Γ') .nil) body req ens frame := ⟨h.1, h.2⟩

/-- `bid_obligation` holds in every typed state (validity, not a `⊢` derivation). -/
theorem bid_valid : ⊨ᶠ bid_obligation := by
  unfold bid_obligation
  total_contract .nonpayable (noReturns bid_total)
  all_goals (sol_symex; sol_close)

/-- `reveal_obligation` holds in every typed state (validity, not a `⊢` derivation). -/
theorem reveal_valid : ⊨ᶠ reveal_obligation := by
  unfold reveal_obligation
  total_contract .nonpayable (noReturns reveal_total)
  all_goals (sol_symex; sol_close)

/-! ## Control -/

/-- Stage 1, created at time 0, at the second deadline. -/
def late : St [] :=
  { storage := .cons (.prim (u 1)) (.cons (.prim (u 0)) .nil), H := [], heap := Heap.empty,
    env := (), tx := { timestamp := u 1036800 } }

/-- With `requires stage == 1` alone `reveal` has no total specification, whatever its `ensures`
and frame: at `late` the stage moves to 2 and `atStage` reverts. -/
theorem reveal_not_total (ens frame : Fml StateMachine Olds) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 revealCall) cdlIn![]{ stage == 1 }
      ens frame :=
  TotalSpec.not_of_reverts late ((eq_iff (y := u 1) (stage_eval _ late) rfl).2 rfl)
    ((reveal_total (Γ := Γ)).revert late fun h => absurd ((revealReq_iff late).1 h).2.1 (by decide))

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.StateMachine.reveal_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reveal_valid

open Lean Elab Command in run_elab do
  let decls := [``timed_run, ``timed_cases, ``bid_total, ``reveal_total, ``g_total, ``h_total,
    ``i_total, ``stage_never_lowered, ``bid_valid, ``reveal_not_total]
  let ((), s) := ((decls.forM CollectAxioms.collect).run (← getEnv)).run {}
  unless s.axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {s.axioms}"

end Solidity.Examples.TotalSpecs.StateMachine
