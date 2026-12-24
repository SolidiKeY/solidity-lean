import Solidity.Syntax.Elab.Lower

/-!
# Which jumps `lowerLoops` refuses

`errorSource` names the statements at which the production pass `lowerLoops` can fail,
and `acceptedList` says that it reads none: statements after a jump in a loop are
dropped unread, and a `for`'s initializer and update are never read.

* `lowerLoops_decided`: `lowerLoops` succeeds when `acceptedList` holds and reports an
  error when it does not, at every scope, state and memo. Which error is not stated.
  `lowerLoops_succeeds` is the first half.
* `lowerLoops_refuses_stray`: so a `break` or `continue` outside every loop (`strayList`:
  not in a `for`'s initializer or update, which are accepted) is refused.
* `lowerStmt_refuses_try`: a `try` reached inside a loop is refused when its
  `RawStmt.hasJump` is true. That runs the `partial def` `RawStmt.anyDeep`, of which
  the kernel knows no equation, so its value is a hypothesis.

Without `try`, `acceptedList` runs no `hasJump`. Nothing here concerns the meaning of
the output.
-/

namespace Solidity.Correctness.Lowering.Loops.Refusals

open Solidity Solidity.LowerKernel

mutual
/-- A `break` or `continue` outside every loop, at any depth of blocks, `unchecked` and
`checked` blocks, branches and the four blocks of a `try`. Nothing in a `for` counts. -/
def strayStmt : RawStmt → Bool
  | .brk | .cont => true
  | .block b | .unchecked b | .checked _ b => strayList b
  | .ite _ t e => strayList t || strayList e
  | .tryCall _ _ _ _ ok err _ pnc other =>
    strayList ok || strayList err || strayList pnc || strayList other
  | _ => false
/-- `strayStmt` of some statement of the list. -/
def strayList : List RawStmt → Bool
  | [] => false
  | s :: ss => strayStmt s || strayList ss
end

/-- Whether a `return` inside a loop can be lowered: the body has return variables,
and `lowerReturn` can assign the value, if there is one, to them. -/
def returnOk : Option (List String) → Option RawExpr → Bool
  | none, _ => false
  | some _, none => true
  | some rs, some e => (lowerReturn rs e).isOk

/-- Where the pass can fail, given whether it is inside a loop: a jump outside every
loop (or in a `try` in a loop, outside the loops of its blocks), a `return` in a loop
that cannot be lowered, a `try` in a loop with a jump. -/
def errorSource (rs : Option (List String)) (inLoop : Bool) : RawStmt → Bool
  | .brk | .cont => !inLoop
  | .ret e => inLoop && !returnOk rs e
  | .tryCall r g as rets ok err code pnc other =>
    inLoop && (RawStmt.tryCall r g as rets ok err code pnc other).hasJump
  | _ => false

mutual
/-- No statement the pass reads in `s` is an `errorSource`. The blocks of a `try` are
lowered outside every loop. -/
def acceptedStmt (rs : Option (List String)) (inLoop : Bool) (s : RawStmt) : Bool :=
  !errorSource rs inLoop s && match s with
    | .block b | .unchecked b | .checked _ b => acceptedList rs inLoop b
    | .ite _ t e => acceptedList rs inLoop t && acceptedList rs inLoop e
    | .tryCall _ _ _ _ ok err _ pnc other =>
      acceptedList rs false ok && (acceptedList rs false err &&
        (acceptedList rs false pnc && acceptedList rs false other))
    | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b | .forLoop _ _ _ _ b =>
      acceptedList rs true b
    | _ => true
/-- `acceptedStmt` of the list's statements, up to a jump in a loop. -/
def acceptedList (rs : Option (List String)) (inLoop : Bool) : List RawStmt → Bool
  | [] => true
  | s :: ss => acceptedStmt rs inLoop s && ((inLoop && s.isJump) || acceptedList rs inLoop ss)
end

/-- The computation succeeds at every scope, state and memo. -/
def Succeeds {α : Type} (x : ElabM α) : Prop := ∀ scope st memo, ∃ r, x scope st memo = .ok r

/-- The computation reports an error at every scope, state and memo. -/
def Refused {α : Type} (x : ElabM α) : Prop := ∀ scope st memo, ∃ e, x scope st memo = .error e

/-- From the flags `fl`, `x` succeeds exactly when `b` is true, and then its value
and flags satisfy `Q`. -/
def Decides {α : Type} (x : LowerM α) (fl : LoopFlags) (b : Bool)
    (Q : α → LoopFlags → Prop) : Prop :=
  ∀ scope st memo, match x fl scope st memo with
    | .ok (((v, fl'), _), _) => b = true ∧ Q v fl'
    | .error _ => b = false

section Rules

variable {α β : Type} {fl : LoopFlags} {b b' : Bool} {Q : α → LoopFlags → Prop}
  {R : β → LoopFlags → Prop}

theorem Decides.bind {x : LowerM α} {f : α → LowerM β} (hx : Decides x fl b Q)
    (hf : ∀ v fl', Q v fl' → Decides (f v) fl' b' R) : Decides (x >>= f) fl (b && b') R := by
  intro scope st memo
  have h := hx scope st memo
  change match (do let (((v, fl'), st'), memo') ← x fl scope st memo
                   f v fl' scope st' memo') with
    | .ok (((v, fl'), _), _) => (b && b') = true ∧ R v fl'
    | .error _ => (b && b') = false
  cases hr : x fl scope st memo with
  | error why => rw [hr] at h; simp_all [Bind.bind, Except.bind]
  | ok r =>
    obtain ⟨⟨⟨v, fl'⟩, st'⟩, memo'⟩ := r
    rw [hr] at h
    obtain ⟨rfl, hQ⟩ := h
    simpa [Bind.bind, Except.bind] using hf v fl' hQ scope st' memo'

theorem Decides.step {x : LowerM α} {f : α → LowerM β} (hx : Decides x fl true Q)
    (hf : ∀ v fl', Q v fl' → Decides (f v) fl' b R) : Decides (x >>= f) fl b R :=
  hx.bind hf

theorem Decides.last {x : LowerM α} {f : α → LowerM β} (hx : Decides x fl b Q)
    (hf : ∀ v fl', Q v fl' → Decides (f v) fl' true R) : Decides (x >>= f) fl b R := by
  simpa using hx.bind hf

theorem decides_pure {v : α} (h : Q v fl) : Decides (pure v) fl true Q :=
  fun _ _ _ => ⟨rfl, h⟩
theorem decides_throw (why : String) : Decides (throw why : LowerM α) fl false Q :=
  fun _ _ _ => rfl
theorem decides_get {f : LoopFlags → LowerM β} (h : Decides (f fl) fl b R) :
    Decides (get >>= f) fl b R := h
theorem decides_set {fl₁ : LoopFlags} {f : PUnit → LowerM β} (h : Decides (f ⟨⟩) fl₁ b R) :
    Decides (set fl₁ >>= f) fl b R := h
theorem decides_capture (base : String) :
    Decides (liftM (freshCapture base) : LowerM Var) fl true (fun _ fl' => fl' = fl) :=
  fun _ _ _ => ⟨rfl, rfl⟩
theorem decides_lift (x : Except String α) :
    Decides (liftM (ElabM.lift x) : LowerM α) fl x.isOk (fun _ fl' => fl = fl') := by
  cases x <;> intro _ _ _ <;> first | rfl | exact ⟨rfl, rfl⟩

end Rules

variable [FreshNames]

/-- The flags after a computation that stays in the same loop, or in none. -/
def Keeps {α : Type} (fl : LoopFlags) : α → LoopFlags → Prop := fun _ fl' => fl'.inLoop = fl.inLoop

theorem decides_flag (k : Abrupt) (fl : LoopFlags) :
    Decides (LoopFlags.flag k) fl true (Keeps fl) := by
  obtain ⟨brk, cnt, ret, inLoop⟩ := fl
  cases k <;> cases brk <;> cases cnt <;> cases ret <;> exact fun _ _ _ => ⟨rfl, rfl⟩

theorem decides_notAny (ks : List Abrupt) (c : Option RawExpr) (fl : LoopFlags) :
    Decides (notAny ks c) fl true (Keeps fl) := by
  have flags : ∀ (ks : List Abrupt) (fl : LoopFlags),
      Decides (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))))
        fl true (Keeps fl) := by
    intro ks
    induction ks with
    | nil => exact fun fl => decides_pure rfl
    | cons k ks ih =>
      intro fl
      rw [List.mapM_cons]
      refine Decides.step (Q := Keeps fl) ((decides_flag k fl).step fun _ _ h => decides_pure h) ?_
      exact fun _ fl₁ h₁ => (ih fl₁).step fun _ _ h₂ => decides_pure (h₂.trans h₁)
  unfold notAny
  refine (flags ks fl).step fun _ _ h => ?_
  split <;> exact decides_pure h

/-- What lowering leaves: the loop it is in, and no abrupt end outside every loop. -/
def Post {α : Type} (inLoop : Bool) (r : α × List Abrupt) (fl' : LoopFlags) : Prop :=
  fl'.inLoop = inLoop ∧ (inLoop = false → r.2 = [])

/-- Steps through the always succeeding tail of a computation, up to `next`. -/
local macro "decides_tail" next:ident : tactic => `(tactic| repeat' first
  | with_reducible apply $next
  | with_reducible refine Decides.step (Q := fun _ _ => True) (decides_pure trivial) ?_
  | with_reducible apply decides_get
  | with_reducible apply decides_set
  | with_reducible apply Decides.step (decides_capture _)
  | with_reducible apply Decides.step (decides_notAny _ _ _)
  | split
  | dsimp only
  | intro _)

/-- The end of a lowered statement's run, `h` being that it is in the same loop. -/
local macro "ends " h:term : term =>
  `(decides_pure ⟨⟨$h, by simp⟩, by simp [RawStmt.isJump]⟩)

set_option hygiene false in
/-- Proves that the continuation `j` always succeeds with `R`, then makes it opaque. -/
local macro "cut " h:ident " : " j:ident xs:ident* " => " t:tacticSeq : tactic => `(tactic|
  (have $h : ∀ $xs* g, Decides ($j $xs*) g true R := by
    intro $xs* g
    simp -zeta only [$j:ident]
    ($t)
   clear_value $j:ident))

/-- `loopFinish` succeeds exactly when the body's lowering does. -/
theorem decides_loopFinish (spec : RawLoopSpec) (c : RawExpr) (init upd : List RawStmt)
    (isDo : Bool) {body : LowerM (List RawStmt × List Abrupt)} {b : Bool} (fl : LoopFlags)
    (hb : ∀ fl₁ : LoopFlags, fl₁.inLoop = true → Decides body fl₁ b (Post true)) :
    Decides (loopFinish spec c init upd isDo body) fl b (Post fl.inLoop) := by
  unfold loopFinish
  refine decides_get ?_
  extract_lets outermost before iter cond heads
  refine decides_set ?_
  refine (hb _ rfl).last fun out fl₁ _ => ?_
  split
  extract_lets exits returns ab' afterUpdate afterContinue afterFirst
  -- Each shared continuation stays opaque while the branches before it are read.
  generalize hR : Post (α := RawStmt) fl.inLoop = R
  cut hUpdate : afterUpdate a b c d y =>
    extract_lets afterGuard
    cut hGuard : afterGuard a b c y =>
      refine decides_get ?_
      extract_lets retX afterReturn afterBreak
      cut hReturn : afterReturn a b y =>
        extract_lets spec' w afterState afterResult
        cut hState : afterState a y =>
          refine decides_set ?_
          subst hR
          have hab : (returns && outermost) = false → fl.inLoop = false → ab' = [] := by
            intro h h'
            simp_all [ab', outermost]
          clear_value ab' returns
          dsimp only
          repeat' split
          all_goals exact decides_pure ⟨rfl, by simp_all⟩
        cut hResult : afterResult a y => decides_tail hState
        decides_tail hResult
      cut hBreak : afterBreak a b y => decides_tail hReturn
      decides_tail hBreak
    decides_tail hGuard
  cut hContinue : afterContinue a b c d y => decides_tail hUpdate
  cut hFirst : afterFirst a b c d y => decides_tail hContinue
  simp only [before, iter]
  decides_tail hFirst

/-- **Success of the kernel, decided**: `lowerList`, `lowerStmt` and `lowerLoop`
succeed exactly when the Booleans hold, at every measure below `n`. -/
theorem decides_kernel (rs : Option (List String)) (n : Nat) :
    (∀ ss, listMeasure ss < n → ∀ fl, Decides (lowerList rs ss) fl
      (acceptedList rs fl.inLoop ss) (Post fl.inLoop)) ∧
    (∀ s, stmtMeasure s < n → ∀ fl, Decides (lowerStmt rs s) fl
      (acceptedStmt rs fl.inLoop s) (fun r fl' => Post fl.inLoop r fl' ∧
        (fl.inLoop = true → s.isJump = true → r.2.isEmpty = false))) ∧
    (∀ s, loopMeasure s < n → ∀ fl, Decides (lowerLoop rs s) fl
      (acceptedList rs true (loopBody s)) (Post fl.inLoop)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hL, hS, hP⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro ss hn fl
      rw [fixed.1]
      cases ss with
      | nil => exact decides_pure ⟨rfl, fun _ => rfl⟩
      | cons s ss =>
        have hs := list_head_lt s ss
        have ht := list_tail_lt s ss
        simp only [listStep, acceptedList]
        refine (hS s (by omega) fl).bind ?_
        rintro ⟨s', ab⟩ fl₁ ⟨⟨h₁, h₂⟩, h₃⟩
        rw [← h₁] at h₂ h₃ ⊢
        have rest := hL ss (by omega) fl₁
        dsimp only at h₂ h₃ ⊢
        split
        · rw [show (fl₁.inLoop && s.isJump) = false by
            cases hi : fl₁.inLoop <;> cases hj : s.isJump <;> simp_all, Bool.false_or]
          exact rest.last fun _ _ h => decides_pure h
        · have hi : fl₁.inLoop = true := by cases hi : fl₁.inLoop <;> simp_all
          split
          · simp only [hi, ‹s.isJump = true›, Bool.and_self, Bool.true_or]
            exact decides_pure ⟨hi, by simp⟩
          · simp only [‹¬s.isJump = true›, Bool.and_false, Bool.false_or]
            refine rest.last fun _ _ ⟨h, _⟩ => ?_
            split
            · exact decides_pure ⟨h, by simp [hi]⟩
            · exact (decides_notAny _ _ _).step fun _ _ h' =>
                decides_pure ⟨h'.trans h, by simp [hi]⟩
    · intro s hn fl
      have loop := hP s (by have := loop_phase_lt s; omega) fl
      have under : ∀ b, listWeight b < stmtWeight s → ∀ i fl, fl.inLoop = i →
          Decides (lowerList rs b) fl (acceptedList rs i b) (Post i) := by
        rintro b h _ fl rfl
        exact hL b (by simp only [listMeasure, stmtMeasure] at *; omega) fl
      rw [fixed.2.1]
      cases s
      case whileLoop | forLoop | doWhile | loop =>
        simp only [stmtStep, if_true]
        exact loop.last fun _ _ h => decides_pure ⟨⟨h.1, h.2⟩, by simp [RawStmt.isJump]⟩
      all_goals
        simp only [stmtStep, stmtOutside, stmtInside, bind_assoc, pure_bind]
        refine decides_get ?_
        simp only [acceptedStmt, errorSource]
        simp only [stmtWeight] at under
        cases hi : fl.inLoop <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
          if_true, if_false, Bool.false_and, Bool.true_and, Bool.and_true]
      all_goals try exact ends hi
      case brk.false | cont.false => exact decides_throw _
      case brk.true | cont.true =>
        exact (decides_flag _ _).step fun _ _ h => ends (h.trans hi)
      case ret.true e =>
        rcases rs with _ | rs
        · exact decides_throw _
        rcases e with _ | e
        · exact (decides_flag _ _).step fun _ _ h => ends (h.trans hi)
        · simp only [returnOk, Bool.not_not]
          exact (decides_lift _).last fun _ _ h =>
            (decides_flag _ _).step fun _ _ h' => ends (h'.trans (h ▸ hi))
      case tryCall.true =>
        split
        · simp only [*, Bool.not_true, Bool.false_and]
          exact decides_throw _
        · simp only [*, Bool.not_false, Bool.true_and, LowerM.outside, bind_assoc, pure_bind]
          exact decides_get <| decides_set <| (under _ (by omega) _ _ rfl).bind fun _ _ h =>
            (under _ (by omega) _ _ h.1).bind fun _ _ h => (under _ (by omega) _ _ h.1).bind
              fun _ _ h => (under _ (by omega) _ _ h.1).last fun _ _ _ => decides_set (ends hi)
      all_goals repeat' first
        | exact (under _ (by omega) _ _ hi).last fun _ _ h => ends h.1
        | refine (under _ (by omega) _ _ hi).bind fun _ _ ⟨hi, _⟩ => ?_
    · intro s hn fl
      rw [fixed.2.2, ← factoredStep_eq]
      have hb := loop_body_lt s
      unfold factoredStep
      rcases hparts : loopParts s with ⟨spec, c, init, upd, body, isDo⟩
      have hbody : loopBody s = body := by rw [loopBody, hparts]
      dsimp only
      split
      · rename_i hg
        have := hP (loopRewrite s) (by have := loop_rewrite_lt s hg; omega) fl
        rwa [bind_pure, ← show acceptedList rs true (loopBody (loopRewrite s)) =
            acceptedList rs true (loopBody s) by
          simp [loopRewrite, loopBody, loopParts, acceptedList, acceptedStmt, errorSource,
            RawStmt.isJump]]
      · rw [hbody] at hb ⊢
        exact decides_loopFinish _ _ _ _ _ fl fun fl₁ h => h ▸ hL body (by omega) fl₁

/-- **Success of `lowerLoops`, decided** by `acceptedList`: one answer for every
scope, state and memo. -/
theorem lowerLoops_decided (rs : Option (List String)) (ss : List RawStmt) :
    if acceptedList rs false ss then Succeeds (lowerLoops rs ss)
      else Refused (lowerLoops rs ss) := by
  have h := (decides_kernel rs (listMeasure ss + 1)).1 ss (by omega) {}
  have run : ∀ scope st memo, lowerLoops rs ss scope st memo =
      (lowerList rs ss {} scope st memo).map fun r => ((r.1.1.1.1, r.1.2), r.2) := by
    intro scope st memo
    unfold lowerLoops
    cases hr : lowerList rs ss {} scope st memo <;>
      simp [hr, StateT.run', Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
        Except.map, Functor.map, StateT.map, Pure.pure, ReaderT.pure, StateT.pure, Except.pure]
  split <;> rename_i ha <;> intro scope st memo <;> have := h scope st memo <;>
    rw [run] <;> cases hr : lowerList rs ss {} scope st memo <;> simp_all [Except.map]

/-- **No other source of errors**: with no `errorSource` read, the program is accepted. -/
theorem lowerLoops_succeeds (rs : Option (List String)) (ss : List RawStmt)
    (h : acceptedList rs false ss = true) : Succeeds (lowerLoops rs ss) := by
  simpa [h] using lowerLoops_decided rs ss

omit [FreshNames] in
mutual
theorem strayStmt_not_accepted (rs : Option (List String)) (s : RawStmt)
    (h : strayStmt s = true) : acceptedStmt rs false s = false := by
  cases s <;> simp only [strayStmt, Bool.or_eq_true, Bool.false_eq_true] at h <;>
    simp only [acceptedStmt, errorSource, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_eq_false_iff, Bool.not_true]
  case ite =>
    exact h.imp (strayList_not_accepted rs _) (strayList_not_accepted rs _)
  case tryCall =>
    rcases h with ((h | h) | h) | h <;> simp [strayList_not_accepted rs _ h]
  all_goals exact strayList_not_accepted rs _ h
theorem strayList_not_accepted (rs : Option (List String)) (ss : List RawStmt)
    (h : strayList ss = true) : acceptedList rs false ss = false := by
  cases ss with
  | nil => simp [strayList] at h
  | cons s ss =>
    simp only [strayList, Bool.or_eq_true] at h
    simp only [acceptedList, Bool.false_and, Bool.false_or, Bool.and_eq_false_iff]
    exact h.imp (strayStmt_not_accepted rs s) (strayList_not_accepted rs ss)
end

/-- **A `break` or `continue` outside every loop is refused**, at any depth `strayList`
looks into. Another error may come first, so the message is not stated. -/
theorem lowerLoops_refuses_stray (rs : Option (List String)) (ss : List RawStmt)
    (h : strayList ss = true) : Refused (lowerLoops rs ss) := by
  simpa [strayList_not_accepted rs ss h] using lowerLoops_decided rs ss

/-- **A `try` reached inside a loop is refused when `hasJump` detects a jump**, at
the entry of the statement: before any of its blocks is lowered. The value of
`hasJump` is a hypothesis (`RawStmt.anyDeep` is a `partial def`). -/
theorem lowerStmt_refuses_try (rs : Option (List String)) (s : RawStmt)
    (hs : (s matches .tryCall ..) = true) (h : s.hasJump = true) (fl : LoopFlags)
    (hfl : fl.inLoop = true) (scope : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    lowerStmt rs s fl scope st memo =
      .error "`break`, `continue` or `return` inside `try` inside a loop" := by
  obtain ⟨brk, cnt, ret, inLoop⟩ := fl
  cases hfl
  rw [fixed.2.1]
  cases s <;> simp only [Bool.false_eq_true] at hs
  simp only [stmtStep, stmtInside, h, if_true]
  rfl

end Solidity.Correctness.Lowering.Loops.Refusals
