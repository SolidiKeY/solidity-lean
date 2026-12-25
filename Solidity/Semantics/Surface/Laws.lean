import Solidity.Semantics.Surface.Run

/-!
# Laws of `break`, `continue` and `return` in the surface run

The equations a Solidity reader expects of `Surface/Run.lean`, for all
programs and from every state.  Each docstring names its side condition.

* Sequences: `XRun.seq_nil_left`, `XRun.seq_nil_right`, `XRun.seq_assoc`.
* Code after a jump is dead: `XProg.run_jump_cons`, `XStmt.block_dead`,
  `XProg.runTop_dead`, and in a loop body `XStmt.loop_dead`,
  `XStmt.doWhile_dead`.
* `for (; false; u) b`: `XStmt.loop_false`; `for (; c; u) break;`:
  `XStmt.loop_brk`.
* A last `continue`: `XStmt.loop_cont`, `XStmt.doWhile_cont`.
* `do b while (false)`: `XStmt.doWhile_false_iff` (exactly when it is the
  block of `b`), `XStmt.doWhile_false`, and `XStmt.doWhile_false_brk`, where
  it is not.
* A `return` in any turn of a loop: `XStmt.loop_ret_iff`,
  `XStmt.doWhile_ret_iff`, `XProg.runTop_loop_ret`,
  `XProg.runTop_doWhile_ret`.
-/

namespace Solidity

variable {C : Contract}

/-! ## Sequences -/

namespace XRun

variable {Γ Γ₁ Γ₂ Γ₃ : Ctx}

/-- The empty sequence before `s` does nothing. -/
theorem seq_nil_left (s : XStep C Γ Γ₁) : seq .refl (XProg.nil (C := C)).run s = s := by
  funext σ
  simp only [seq, XProg.run]
  rcases s σ with _ | _ | _ <;> rfl

/-- The empty sequence after `s` does nothing. -/
theorem seq_nil_right (h : Ext Γ Γ₁) (s : XStep C Γ Γ₁) :
    seq h s (XProg.nil (C := C)).run = s := by
  funext σ
  simp only [seq, XProg.run]
  rcases s σ with _ | _ | _ <;> rfl

/-- **Sequencing is associative**; the scope of the first two statements
together is `h₁.trans h₂`. -/
theorem seq_assoc (h₁ : Ext Γ Γ₁) (h₂ : Ext Γ₁ Γ₂) (s : XStep C Γ Γ₁) (P : XStep C Γ₁ Γ₂)
    (Q : XStep C Γ₂ Γ₃) : seq (h₁.trans h₂) (seq h₁ s P) Q = seq h₁ s (seq h₂ P Q) := by
  funext σ
  simp only [seq]
  rcases s σ with _ | o | _ <;> try rfl
  dsimp only
  rcases P o.st with _ | o₁ | _ <;> try rfl
  dsimp only [Out.cat]
  rcases Q o₁.st with _ | _ | _ <;> try rfl
  simp only [Out.drop, State.drop, TEnv.drop_trans]

end XRun

/-- One surface sequence after another. -/
def XProg.append : {Γ Γ₁ Γ₂ : Ctx} → XProg C Γ Γ₁ → XProg C Γ₁ Γ₂ → XProg C Γ Γ₂
  | _, _, _, .nil, Q => Q
  | _, _, _, .cons s P, Q => .cons s (P.append Q)

theorem XProg.append_ext : {Γ Γ₁ Γ₂ : Ctx} → (P : XProg C Γ Γ₁) → (Q : XProg C Γ₁ Γ₂) →
    (P.append Q).ext = P.ext.trans Q.ext
  | _, _, _, .nil, Q => (Ext.refl_trans Q.ext).symm
  | _, _, _, .cons s P, Q => by
    simp only [append, ext, append_ext P Q, Ext.trans_assoc]

/-- Appended sequences run one after the other. -/
theorem XProg.append_run : {Γ Γ₁ Γ₂ : Ctx} → (P : XProg C Γ Γ₁) → (Q : XProg C Γ₁ Γ₂) →
    (P.append Q).run = XRun.seq P.ext P.run Q.run
  | _, _, _, .nil, Q => (XRun.seq_nil_left Q.run).symm
  | _, _, _, .cons s P, Q => by
    simp only [append, ext, run, append_run P Q, XRun.seq_assoc]

/-! ## Code after a jump -/

/-- The statement of a jump. -/
def Jump.stmt {Γ : Ctx} : Jump → XStmt C Γ Γ
  | .brk => .brk
  | .cont => .cont
  | .ret => .ret

theorem Jump.stmt_run {Γ : Ctx} (j : Jump) : (j.stmt (C := C) (Γ := Γ)).run = XRun.jump j := by
  cases j <;> rfl

variable {Δ Γ Γ₁ Γ₂ Γc Γu : Ctx} (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
  (body : XProg C Γ Γ₁) (u : Prog C Γ Γu)

/-- **Code after a jump does not run**: a sequence that starts with
`break`, `continue` or `return` is that jump, whatever follows. -/
theorem XProg.run_jump_cons (j : Jump) (P : XProg C Γ Γ₁) :
    (XProg.cons j.stmt P).run = XRun.jump j := by
  funext σ
  simp only [run, Jump.stmt_run]
  rfl

/-- Code after a jump that follows `A` does not matter, up to the end of the
enclosing scope: the sequences may declare different locals there. -/
theorem XStmt.block_dead (A : XProg C Γ Γ₁) (j : Jump) (P : XProg C Γ₁ Γ₂) :
    (XStmt.block (A.append (.cons j.stmt P))).run =
      (XStmt.block (A.append (.cons j.stmt .nil))).run := by
  funext σ
  simp only [run, XRun.block, XProg.append_run, XProg.run_jump_cons, XRun.seq]
  rcases A.run σ with _ | _ | _ <;> rfl

/-- A body run as a whole is its block, a jump out of it ending it. -/
theorem XProg.runTop_eq_block (X : XProg C Γ Γ₁) (σ : State C Γ) :
    X.runTop σ = ((XStmt.block X).run σ).map fun
      | .normal o => o
      | .jump _ o => o := by
  simp only [runTop, XStmt.run, XRun.block, XRun.scope]
  rcases X.run σ with _ | _ | _ <;> rfl

/-- Code after a jump does not matter to a whole body. -/
theorem XProg.runTop_dead (A : XProg C Γ Γ₁) (j : Jump) (P : XProg C Γ₁ Γ₂) (σ : State C Γ) :
    (A.append (.cons j.stmt P)).runTop σ = (A.append (.cons j.stmt .nil)).runTop σ := by
  rw [runTop_eq_block, runTop_eq_block, XStmt.block_dead]

/-- A loop sees its body only as a block: bodies equal as blocks have equal turns. -/
theorem XRun.turn_congr {H : HTy} {B : XProg C Γ Γ₁} {B' : XProg C Γ Γ₂}
    (hB : (XStmt.block B).run = (XStmt.block B').run) (o : Out C H Γ) :
    turn B.ext B.run o = turn B'.ext B'.run o := by
  have key : ∀ {Γ' : Ctx} (B : XProg C Γ Γ'),
      turn B.ext B.run o = turn .refl (XStmt.block B).run o := fun B => by
    simp only [turn, XStmt.run, block, scope]
    rcases B.run o.st with _ | _ | ⟨_ | _ | _, _⟩ <;> rfl
  rw [key, key, hB]

/-- Code after a jump in the body of a `for` loop does not matter. -/
theorem XStmt.loop_dead (A : XProg C Γ Γ₁) (j : Jump) (P : XProg C Γ₁ Γ₂) :
    (XStmt.loop a pre c (A.append (.cons j.stmt P)) u).run =
      (XStmt.loop a pre c (A.append (.cons j.stmt .nil)) u).run := by
  funext σ
  simp only [run, XRun.loop, XRun.turn_congr (block_dead A j P)]

/-- Code after a jump in the body of a `do … while` loop does not matter. -/
theorem XStmt.doWhile_dead (A : XProg C Γ Γ₁) (j : Jump) (P : XProg C Γ₁ Γ₂) :
    (XStmt.doWhile a (A.append (.cons j.stmt P)) pre c).run =
      (XStmt.doWhile a (A.append (.cons j.stmt .nil)) pre c).run := by
  funext σ
  simp only [run, XRun.doWhile, XRun.turn_congr (block_dead A j P)]

/-! ## A last `continue` -/

/-- A turn whose body ends in `continue` goes on as after the body. -/
theorem XRun.turn_last_cont {H : HTy} (o : Out C H Γ) :
    turn (body.append (.cons .cont .nil)).ext (body.append (.cons .cont .nil)).run o =
      turn body.ext body.run o := by
  have hj : (XProg.cons .cont .nil : XProg C Γ₁ Γ₁).run = jump .cont :=
    XProg.run_jump_cons .cont .nil
  simp only [turn, XProg.append_run, hj, seq]
  rcases body.run o.st with _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

/-- **A `continue` at the end of a `for` body changes nothing** (no side
condition: the update runs either way). -/
theorem XStmt.loop_cont :
    (XStmt.loop a pre c (body.append (.cons .cont .nil)) u).run =
      (XStmt.loop a pre c body u).run := by
  funext σ
  simp only [run, XRun.loop, XRun.turn_last_cont]

/-- **A `continue` at the end of a `do … while` body changes nothing** (no
side condition: the condition runs either way). -/
theorem XStmt.doWhile_cont :
    (XStmt.doWhile a (body.append (.cons .cont .nil)) pre c).run =
      (XStmt.doWhile a body pre c).run := by
  funext σ
  simp only [run, XRun.doWhile, XRun.turn_last_cont]

/-! ## Loops that end in their first turn -/

/-- **`for (; false; u) body` does nothing**: with an empty prefix it ends
normally, the state unchanged, whatever the body and the update. -/
theorem XStmt.loop_false (σ : State C Γ) :
    (XStmt.loop a .nil (.simple (.bool false)) body u).run σ =
      .ok (.normal ⟨σ, List.prefix_refl _⟩) := by
  simp only [run, XRun.loop]
  rw [TLoop.run_of_iterN (n := 2) rfl]
  rfl

/-- **`for (; c; u) break;` evaluates its condition once**: it runs as the
prefix and the condition, halting as they halt, and ends normally; the
update, absent on the right, never runs.  No side condition; `P` is dead
code after the `break`. -/
theorem XStmt.loop_brk (P : XProg C Γ Γ₁) (σ : State C Γ) :
    (XStmt.loop a pre c (.cons .brk P) u).run σ =
      (XRun.cond pre.ext pre.runR c (⟨σ, List.prefix_refl _⟩ : Out C σ.H Γ)).map
        fun x => .normal x.1 := by
  have hj : (XProg.cons .brk P).run = XRun.jump .brk := XProg.run_jump_cons .brk P
  simp only [run, XRun.loop, hj]
  cases hc : XRun.cond pre.ext pre.runR c (⟨σ, List.prefix_refl _⟩ : Out C σ.H Γ) with
  | error e =>
    rw [TLoop.run_of_iterN (n := 1) (r := .error e)
      (by simp only [TLoop.iterN, TLoop.step, hc]; rfl)]
    rfl
  | ok x =>
    obtain ⟨o, b⟩ := x
    rw [TLoop.run_of_iterN (n := 2) (r := .ok (o, .done))
      (by cases b <;> simp only [TLoop.iterN, TLoop.step, hc] <;> rfl)]
    rfl

/-- `do body while (false)` with an empty prefix: the block of the body, a
`break` or `continue` of the body ending the loop normally. -/
theorem XStmt.doWhile_false_run (σ : State C Γ) :
    (XStmt.doWhile a body .nil (.simple (.bool false))).run σ =
      ((XStmt.block body).run σ).map fun
        | .jump .brk o | .jump .cont o => .normal o
        | x => x := by
  simp only [run, XRun.doWhile, XRun.block]
  cases hb : body.run σ with
  | error e =>
    rw [TLoop.run_of_iterN (n := 1) (r := .error e)
      (by simp only [TLoop.iterN, TLoop.step, XRun.turn, hb]; rfl)]
    rfl
  | ok x =>
    cases x with
    | normal o =>
      rw [TLoop.run_of_iterN (n := 2) (r := .ok (Out.drop body.ext o, .done))
        (by simp only [TLoop.iterN, TLoop.step, XRun.turn, hb]; rfl)]
      rfl
    | jump j o =>
      rw [TLoop.run_of_iterN (n := 2) (r := .ok (o, if j = .ret then .ret else .done))
        (by cases j <;> simp only [TLoop.iterN, TLoop.step, XRun.turn, hb] <;> rfl)]
      cases j <;> rfl

/-- **`do body while (false)` runs as `{ body }` exactly when the body does
not end by `break` or `continue`** (from this state); a `return` or a halt
is passed on by both. -/
theorem XStmt.doWhile_false_iff (σ : State C Γ) :
    (XStmt.doWhile a body .nil (.simple (.bool false))).run σ = (XStmt.block body).run σ ↔
      ∀ j o, body.run σ = .ok (.jump j o) → j = .ret := by
  rw [doWhile_false_run]
  simp only [run, XRun.block]
  rcases body.run σ with _ | _ | ⟨j, o⟩
  iterate 2 exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  · refine ⟨?_, fun h => by cases h j o rfl; rfl⟩
    rintro h _ _ ⟨⟩
    cases j <;> first | rfl | cases h

/-- **The side condition is needed**: `do { break; } while (false)` ends
normally, while `{ break; }` breaks out of the loop around it. -/
theorem XStmt.doWhile_false_brk (σ : State C Γ) :
    (XStmt.doWhile a (.cons .brk .nil) .nil (.simple (.bool false))).run σ =
        .ok (.normal ⟨σ, List.prefix_refl _⟩) ∧
      (XStmt.block (C := C) (.cons .brk .nil)).run σ =
        .ok (.jump .brk ⟨σ, List.prefix_refl _⟩) := by
  rw [doWhile_false_run]
  exact ⟨rfl, rfl⟩

/-! ### Bodies no `break` or `continue` leaves, read off the syntax -/

mutual

/-- No `break` or `continue` of the statement leaves it: each is inside a
loop of its own.  A `return` is allowed. -/
def XStmt.closed : {Γ Γ' : Ctx} → XStmt C Γ Γ' → Bool
  | _, _, .stmt _ | _, _, .loop .. | _, _, .doWhile .. | _, _, .ret => true
  | _, _, .brk | _, _, .cont => false
  | _, _, .ite _ thn els => thn.closed && els.closed
  | _, _, .block body => body.closed

/-- No `break` or `continue` of the sequence leaves it. -/
def XProg.closed : {Γ Γ' : Ctx} → XProg C Γ Γ' → Bool
  | _, _, .nil => true
  | _, _, .cons s P => s.closed && P.closed

end

/-- A loop passes on no `break` or `continue`. -/
theorem XRun.leave_jump {H : HTy} {r : TRes (Out C H Γ × Stop)} {j : Jump} {o : Out C H Γ}
    (h : leave r = .ok (.jump j o)) : j = .ret := by
  rcases r with _ | ⟨_, _ | _ | _⟩ <;> cases h
  rfl

/-- A scope jumps only as its contents do. -/
theorem XRun.scope_jump {H : HTy} {h : Ext Γ Γ₁} {r : TRes (XOut C H Γ Γ₁)} {j : Jump}
    {o : Out C H Γ} (hr : scope h r = .ok (.jump j o)) : r = .ok (.jump j o) := by
  rcases r with _ | _ | _ <;> cases hr
  rfl

mutual

/-- A statement no `break` or `continue` leaves jumps only by `return`. -/
theorem XStmt.run_closed : {Γ Γ' : Ctx} → (s : XStmt C Γ Γ') → s.closed = true →
    ∀ (σ : State C Γ) j o, s.run σ = .ok (.jump j o) → j = .ret
  | _, _, .stmt s, _, σ, j, o, h => by
    simp only [XStmt.run, XRun.stmt] at h
    cases hs : s.runR σ <;> rw [hs] at h <;> cases h
  | _, _, .ite c thn els, hc, σ, j, o, h => by
    simp only [XStmt.closed, Bool.and_eq_true] at hc
    simp only [XStmt.run, XRun.ite] at h
    cases hv : c.evalT σ with
    | error e => rw [hv] at h; cases h
    | ok v =>
      rw [hv, ok_bind] at h
      split at h
      · exact XProg.run_closed thn hc.1 σ j o (XRun.scope_jump h)
      · exact XProg.run_closed els hc.2 σ j o (XRun.scope_jump h)
  | _, _, .block body, hc, σ, j, o, h =>
    XProg.run_closed body (by simpa only [XStmt.closed] using hc) σ j o
      (XRun.scope_jump (by simpa only [XStmt.run, XRun.block] using h))
  | _, _, .loop .., _, σ, j, o, h => by
    simp only [XStmt.run, XRun.loop] at h
    exact XRun.leave_jump h
  | _, _, .doWhile .., _, σ, j, o, h => by
    simp only [XStmt.run, XRun.doWhile] at h
    exact XRun.leave_jump h
  | _, _, .ret, _, _, _, _, h => by
    simp only [XStmt.run, XRun.jump] at h
    cases h; rfl

/-- A sequence no `break` or `continue` leaves jumps only by `return`. -/
theorem XProg.run_closed : {Γ Γ' : Ctx} → (P : XProg C Γ Γ') → P.closed = true →
    ∀ (σ : State C Γ) j o, P.run σ = .ok (.jump j o) → j = .ret
  | _, _, .nil, _, _, _, _, h => by
    simp only [XProg.run] at h
    cases h
  | _, _, .cons s P, hc, σ, j, o, h => by
    simp only [XProg.closed, Bool.and_eq_true] at hc
    simp only [XProg.run, XRun.seq] at h
    rcases hs : s.run σ with _ | o₁ | ⟨j', o'⟩ <;> rw [hs] at h
    · cases h
    · dsimp only at h
      rcases hP : P.run o₁.st with _ | _ | _ <;> rw [hP] at h <;> cases h
      exact XProg.run_closed P hc.2 _ _ _ hP
    · cases h
      exact XStmt.run_closed s hc.1 σ _ _ hs

end

/-- **`do body while (false)` runs as `{ body }`** when no `break` or
`continue` leaves the body and the prefix is empty. -/
theorem XStmt.doWhile_false (hb : body.closed = true) :
    (XStmt.doWhile a body .nil (.simple (.bool false))).run = (XStmt.block body).run :=
  funext fun σ => (doWhile_false_iff a body σ).mpr (XProg.run_closed body hb σ)

/-! ## A `return` in a loop -/

/-- A loop with turns `f` returns: from the first outcome, some number of
turns that go on lead to one that returns with the second outcome. -/
inductive XRun.Returns {H : HTy} (f : Out C H Γ → TRes (Out C H Γ × Stop)) :
    Out C H Γ → Out C H Γ → Prop where
  | now {o r : Out C H Γ} (h : f o = .ok (r, .ret)) : Returns f o r
  | later {o o' r : Out C H Γ} (h : f o = .ok (o', .go)) (hr : Returns f o' r) : Returns f o r

/-- A loop on `f` returns exactly when one of its turns does. -/
theorem XRun.leave_ret_iff {H : HTy} (f : Out C H Γ → TRes (Out C H Γ × Stop))
    (o r : Out C H Γ) :
    leave (TLoop.run (fun x : Out C H Γ × Stop => f x.1) (fun x => .ok (x.2 == .go)) (o, .go)) =
      .ok (.jump .ret r) ↔ Returns f o r := by
  constructor
  · refine TLoop.run_induct
      (P := fun x => (x.2 = .go → ∀ r, Returns f x.1 r → Returns f o r) ∧
        (x.2 = .ret → Returns f o x.1))
      (Q := fun t => leave t = .ok (.jump .ret r) → Returns f o r)
      ⟨fun _ _ h => h, nofun⟩ (fun x hx => ?_) nofun
    obtain ⟨p, k⟩ := x
    cases k with
    | done => exact nofun
    | ret => intro h; cases h; exact hx.2 rfl
    | go =>
      simp only [TLoop.step, beq_self_eq_true]
      cases hf : f p with
      | error => exact nofun
      | ok y =>
        obtain ⟨q, k⟩ := y
        exact ⟨fun hk _ h => hx.1 rfl _ (.later (by rw [hf, ← hk]) h),
          fun hk => hx.1 rfl _ (.now (by rw [hf, ← hk]))⟩
  · intro h
    suffices h' : ∃ n, TLoop.iterN (fun x : Out C H Γ × Stop => f x.1)
        (fun x => .ok (x.2 == .go)) n (o, .go) = .inr (.ok (r, .ret)) from
      h'.elim fun _ hn => by rw [TLoop.run_of_iterN hn]; rfl
    induction h with
    | now h => exact ⟨2, by simp only [TLoop.iterN, TLoop.step, beq_self_eq_true, h]; rfl⟩
    | later h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [TLoop.iterN, TLoop.step, beq_self_eq_true, h]; exact hn⟩

/-- One turn of `for (; c; u) body`: the condition, the body, the update. -/
def XStmt.forTurn {H : HTy} (o : Out C H Γ) : TRes (Out C H Γ × Stop) := do
  let (o, b) ← XRun.cond pre.ext pre.runR c o
  if b then
    let (o', k) ← XRun.turn body.ext body.run o
    match k with
    | .go => do pure (← XRun.upd u.ext u.runR o', .go)
    | k => pure (o', k)
  else pure (o, .done)

/-- One turn of `do body while (c)`: the body, the condition. -/
def XStmt.doTurn {H : HTy} (o : Out C H Γ) : TRes (Out C H Γ × Stop) := do
  let (o', k) ← XRun.turn body.ext body.run o
  match k with
  | .go => do
    let (o'', b) ← XRun.cond pre.ext pre.runR c o'
    pure (o'', if b then .go else .done)
  | k => pure (o', k)

/-- A turn whose condition holds and whose body returns, returns: the
update does not run. -/
theorem XStmt.forTurn_ret {H : HTy} {o o₁ : Out C H Γ} {o₂ : Out C o₁.st.H Γ}
    (hc : XRun.cond pre.ext pre.runR c o = .ok (o₁, true))
    (hb : body.run o₁.st = .ok (.jump .ret o₂)) :
    forTurn pre c body u o = .ok (o₁.cat o₂, .ret) := by
  simp only [forTurn, hc, ok_bind, if_true, XRun.turn, hb]
  rfl

/-- A turn whose body returns, returns: the condition does not run. -/
theorem XStmt.doTurn_ret {H : HTy} {o : Out C H Γ} {o₁ : Out C o.st.H Γ}
    (hb : body.run o.st = .ok (.jump .ret o₁)) :
    doTurn pre c body o = .ok (o.cat o₁, .ret) := by
  simp only [doTurn, XRun.turn, hb]
  rfl

/-- **A `for` loop returns exactly when one of its turns does.** -/
theorem XStmt.loop_ret_iff (σ : State C Γ) (r : Out C σ.H Γ) :
    (XStmt.loop a pre c body u).run σ = .ok (.jump .ret r) ↔
      XRun.Returns (XStmt.forTurn pre c body u) ⟨σ, List.prefix_refl _⟩ r := by
  rw [← XRun.leave_ret_iff]
  simp only [run]
  rfl

/-- **A `do … while` loop returns exactly when one of its turns does.** -/
theorem XStmt.doWhile_ret_iff (σ : State C Γ) (r : Out C σ.H Γ) :
    (XStmt.doWhile a body pre c).run σ = .ok (.jump .ret r) ↔
      XRun.Returns (XStmt.doTurn pre c body) ⟨σ, List.prefix_refl _⟩ r := by
  rw [← XRun.leave_ret_iff]
  simp only [run]
  rfl

/-- A statement that jumps ends the body: after `A` ends normally in `o`,
nothing of `P` runs, and the locals of `A` are popped. -/
theorem XProg.runTop_jump {A : XProg C Δ Γ} {s : XStmt C Γ Γ₁} (P : XProg C Γ₁ Γ₂)
    {σ : State C Δ} {o : Out C σ.H Γ} {j : Jump} {r : Out C o.st.H Γ}
    (hA : A.run σ = .ok (.normal o)) (hs : s.run o.st = .ok (.jump j r)) :
    (A.append (.cons s P)).runTop σ = .ok (Out.drop A.ext (o.cat r)) := by
  simp only [runTop, append_run, run, XRun.seq, hA, hs]
  rfl

/-- **A `return` in a `for` loop ends the enclosing body**: `A` before the
loop ends normally and a turn returns; then `P` after the loop does not run. -/
theorem XProg.runTop_loop_ret {A : XProg C Δ Γ} (P : XProg C Γ Γ₂) {σ : State C Δ}
    {o : Out C σ.H Γ} {r : Out C o.st.H Γ} (hA : A.run σ = .ok (.normal o))
    (hr : XRun.Returns (XStmt.forTurn pre c body u) ⟨o.st, List.prefix_refl _⟩ r) :
    (A.append (.cons (.loop a pre c body u) P)).runTop σ = .ok (Out.drop A.ext (o.cat r)) :=
  runTop_jump P hA ((XStmt.loop_ret_iff a pre c body u o.st r).mpr hr)

/-- **A `return` in a `do … while` loop ends the enclosing body**, likewise. -/
theorem XProg.runTop_doWhile_ret {A : XProg C Δ Γ} (P : XProg C Γ Γ₂) {σ : State C Δ}
    {o : Out C σ.H Γ} {r : Out C o.st.H Γ} (hA : A.run σ = .ok (.normal o))
    (hr : XRun.Returns (XStmt.doTurn pre c body) ⟨o.st, List.prefix_refl _⟩ r) :
    (A.append (.cons (.doWhile a body pre c) P)).runTop σ = .ok (Out.drop A.ext (o.cat r)) :=
  runTop_jump P hA ((XStmt.doWhile_ret_iff a pre c body o.st r).mpr hr)

/-- An instance: `while (true) { return; P } Q` ends at the `return`. -/
theorem XProg.runTop_while_ret (P : XProg C Γ Γ₁) (Q : XProg C Γ Γ₂) (σ : State C Γ) :
    (XProg.cons (.loop a .nil (.simple (.bool true)) (.cons .ret P) u) Q).runTop σ =
      .ok ⟨σ, List.prefix_refl _⟩ :=
  runTop_loop_ret a .nil (.simple (.bool true)) (.cons .ret P) u (A := .nil) Q rfl
    (.now (XStmt.forTurn_ret _ _ _ u (o₁ := ⟨σ, List.prefix_refl _⟩) rfl
      (congrFun (run_jump_cons .ret P) σ)))

/-- info: 'Solidity.XRun.seq_nil_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XRun.seq_nil_left
/-- info: 'Solidity.XRun.seq_nil_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XRun.seq_nil_right
/-- info: 'Solidity.XRun.seq_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms XRun.seq_assoc
/-- info: 'Solidity.XProg.runTop_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.runTop_dead
/-- info: 'Solidity.XStmt.loop_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.loop_dead
/-- info: 'Solidity.XStmt.doWhile_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.doWhile_dead
/-- info: 'Solidity.XStmt.loop_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.loop_false
/-- info: 'Solidity.XStmt.loop_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.loop_brk
/-- info: 'Solidity.XStmt.loop_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.loop_cont
/-- info: 'Solidity.XStmt.doWhile_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.doWhile_cont
/-- info: 'Solidity.XStmt.doWhile_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.doWhile_false_iff
/-- info: 'Solidity.XStmt.doWhile_false_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.doWhile_false_brk
/-- info: 'Solidity.XStmt.doWhile_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XStmt.doWhile_false
/-- info: 'Solidity.XProg.runTop_loop_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.runTop_loop_ret
/-- info: 'Solidity.XProg.runTop_doWhile_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XProg.runTop_doWhile_ret

end Solidity
