import Solidity.Calculus.FunContract
import Solidity.Calculus.Lifetime

/-!
# From per-function transition obligations to an abstract state machine

`abs` reads a world as an abstract state, `allowed` says which moves each action
may make, and `fact x w` is what holds of a world `w` in the abstract state `x`.
A box per action, with a postcondition over the entry snapshots `old` and
`oldNet`, gives: every committed call moves `abs` along `allowed`
(`Step.moves`); the facts hold in every reachable world (`AG.facts`); a state
with no way out is never left (`Trace.absorbing`).

**What the results depend on.** They are about `M : System C D A` and nothing
else: `M` must list every external function with its actual call and `payable`
flag. `Contract` keeps no visibility, so an omitted function is not detected,
and its moves are not covered. A box is read by the deterministic run
(`holds`, `System.run`): a statement that hands over control is covered as that
run executes it, not under arbitrary callbacks (`Theory/Reachable/CallerModel`).
The box also accepts a revert, divergence and exhaustion; none of them commits.
-/

namespace Solidity.Lifetime

variable {C : Contract} {D A S : Type}

/-! ## What the entry snapshot is -/

/-- The ledger a call runs from: the incoming value booked to the sender, and
`s.net` itself where the value is zero. -/
def World.booked (s : World C) (tx : TTx) : Ledger :=
  if tx.msgValue.1 = 0 then s.net else
    Semantics.setBy tx.msgSender
      ((Semantics.lookupBy tx.msgSender s.net).getD 0 + tx.msgValue.1) s.net

/-- **The entered state is the world with the payment credited**: storage as in
`s` with its transient cells cleared, ledger `s.booked tx`, funds
`s.balance + msg.value`, no memory. -/
theorem World.enter_ok {s : World C} {tx : TTx} {σ : State C []} (h : s.enter tx = .ok σ) :
    ∃ b : PrimTy.uint.Denote, b.1 = s.balance.1 + tx.msgValue.1 ∧
      σ = { s.observe with tx := tx, net := s.booked tx, selfBalance := b } := by
  unfold World.enter at h
  cases hb : PrimTy.ofInt? .uint (s.balance.1 + tx.msgValue.1) with
  | none => simp only [hb, TRes.ofOpt, bind, Except.bind] at h; cases h
  | some b =>
    simp only [hb, TRes.ofOpt, bind, Except.bind] at h
    cases h
    simp only [PrimTy.ofInt?, Option.dite_none_right_eq_some, Option.some.injEq] at hb
    exact ⟨b, hb.2 ▸ rfl, rfl⟩

/-- A transaction admitted at `s` and entered at `σ`. A nonpayable action is
entered with no value: `System.run` refuses any other call. -/
structure System.Enters (M : System C D A) (s : World C) (a : A) (tx : TTx)
    (σ : State C []) : Prop where
  accepted : s.accepts tx
  allowed : M.allowCall s a tx
  unpaid : M.payable a = false → tx.msgValue.1 = 0
  entered : s.enter tx = .ok σ

/-- Every successful run of the action `a` from a world where `F` holds relates
the world before the transaction, without its payment, to the one after by `R`. -/
def System.Relates (M : System C D A) (a : A) (F : World C → Prop)
    (R : World C → World C → Prop) : Prop :=
  ∀ s tx t, s.accepts tx → M.allowCall s a tx → F s → M.run s a tx = .ok t → R s t

/-- A successful run is an entry and a run of the call. -/
theorem System.run_enters {M : System C D A} {s t : World C} {a : A} {tx : TTx}
    (accepted : s.accepts tx) (allowed : M.allowCall s a tx) (run : M.run s a tx = .ok t) :
    ∃ (σ : State C []) (o : Out C σ.H []),
      M.Enters s a tx σ ∧ (M.call a).run σ = .ok o ∧ World.ofState o.st = t := by
  obtain ⟨σ, o, enter, ran, eq⟩ := System.run_ok run
  refine ⟨σ, o, ⟨accepted, allowed, fun hp => Classical.byContradiction fun hv => ?_, enter⟩,
    ran, eq⟩
  simp only [System.run, hp, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, hv,
    not_false_eq_true, if_true] at run
  cases run

/-! ## The two-state bridge -/

private theorem put_closed {H : HTy} {Γ : Ctx} : (h : Thin [] Γ) → (e : TEnv C H []) →
    (d : TEnv C H Γ) → TEnv.put h e d = d
  | .refl, _, _ => rfl
  | .drop h, e, d => congrArg (Prod.mk d.1) (put_closed h e d.2)

/-- `P` runs under snapshots as the closed call `Q` does without them, and
leaves them alone. -/
def Reads {Γ : Ctx} (Q : Prog C [] []) (h : Thin [] Γ) (P : Prog C Γ Γ) : Prop :=
  ∀ (σ : State C []) (d : TEnv C σ.H Γ), P.run (σ.withEnv d) = liftedT h d (Q.run σ)

/-- The call weakened to the snapshots reads it, and so does a program with the
same runs: `spec!{ f }` writes `() = f(..);`. For written calls both premises are `rfl`. -/
theorem Reads.of_wk {Γ : Ctx} {Q : Prog C [] []} {h : Thin [] Γ} {P P' : Prog C Γ Γ}
    (wk : Q.wk h = ⟨Γ, h, P'⟩) (same : ∀ τ, P.run τ = P'.run τ) : Reads Q h P := by
  intro σ d
  have hw := Prog.run_wk Q h σ d
  rw [wk] at hw
  rw [same]
  conv => lhs; rw [← put_closed h σ.env d]
  exact TWkRel.eq_lifted hw

/-- **The two-state bridge.** The obligation of the action `a` is
`pre → U [ f(..); ] post`, read in `start s tx σ`, where `U` declares snapshots.
`lands` says what they are: `U` ends in the entered state `σ` (`World.enter_ok`:
the world `s` with the payment credited) with the snapshots `snaps s tx σ`.
Then `post`, read in the final state with those snapshots, is what `reflect` may
use to relate `s` to the committed world. The `spec!{ f }` of a function with no
parameter and no result has this shape if it reads `\old`. For a payable `f` its
`oldNet` is `s.net`, before the payment, and `lands` is false for a zero payment
by a sender the ledger does not list (it adds an entry `0`): exclude that by `F` or `allowCall`. -/
theorem System.relates_of_snapshot_box {M : System C D A} {a : A} {F : World C → Prop}
    {R : World C → World C → Prop} {Γ : Ctx} {h : Thin [] Γ} {P : Prog C Γ Γ}
    (reads : Reads (M.call a) h P) {U : Upd C [] Γ} {pre : Fml C []} {post : Fml C Γ}
    (proved : Fml.Valid (.imp pre (.upd .box U (.modal .box P .nil post))))
    (start : World C → TTx → State C [] → State C [])
    (snaps : World C → TTx → (σ : State C []) → TEnv C σ.H Γ)
    (lands : ∀ s tx σ, M.Enters s a tx σ → F s →
      ∃ g, U.Lands (start s tx σ) g (σ.withEnv (snaps s tx σ)))
    (entry : ∀ s tx σ, M.Enters s a tx σ → F s → holds (start s tx σ) pre)
    (reflect : ∀ s tx σ (o : Out C σ.H []), M.Enters s a tx σ → F s →
      (M.call a).run σ = .ok o → holds (o.st.withEnv (TEnv.wk o.ext Γ (snaps s tx σ))) post → R s (World.ofState o.st)) :
    M.Relates a F R := by
  intro s tx t accepted allowed hF run
  obtain ⟨σ, o, en, ran, rfl⟩ := System.run_enters accepted allowed run
  obtain ⟨g, hl⟩ := lands s tx σ en hF
  have hb : holds (σ.withEnv (snaps s tx σ)) (.modal .box P .nil post) :=
    Upd.afterT.of_lands (proved _ (entry s tx σ en hF)) hl
  have hr := reads σ (snaps s tx σ)
  rw [ran] at hr
  change Modality.afterRunTR .box (holds · post) (Prog.runFrames _ P .nil) at hb
  rw [show Prog.runFrames (σ.withEnv (snaps s tx σ)) P .nil = .ok (o.st.lift h _) by
    unfold Prog.runFrames; rw [show Prog.run _ P = _ from hr]; rfl] at hb
  refine reflect s tx σ o en hF ran ?_
  rw [← put_closed h o.st.env (TEnv.wk o.ext Γ (snaps s tx σ))]
  exact hb.1

/-- **Snapshots taken on entry, after the payment**:
`pre → {old := storage ‖ oldNet := net} [ f(..); ] post`, `pre` read in the
entered state. In `post`, `old` is the storage of the world `s` before the
transaction (transient cells cleared), and `oldNet` is `s.booked tx`: `s.net`
with `msg.value` already added to the sender's entry. It covers every payment,
zero included. -/
theorem System.relates_of_entry_box {M : System C D A} {a : A} {F : World C → Prop}
    {R : World C → World C → Prop} {h : Thin [] Olds} {P : Prog C Olds Olds}
    (reads : Reads (M.call a) h P) {pre : Fml C []} {post : Fml C Olds}
    (proved : Fml.Valid (.imp pre (.upd .box snapOld (.modal .box P .nil post))))
    (entry : ∀ s tx σ, M.Enters s a tx σ → F s → holds σ pre)
    (reflect : ∀ s tx σ (o : Out C σ.H []), M.Enters s a tx σ → F s → (M.call a).run σ = .ok o →
      holds (o.st.withEnv (TEnv.olds (s.booked tx) (Storage.resetTransient s.storage) o.st.env))
        post → R s (World.ofState o.st)) : M.Relates a F R := by
  refine relates_of_snapshot_box reads proved (fun _ _ σ => σ)
    (fun s tx _ => TEnv.olds (s.booked tx) (Storage.resetTransient s.storage) ())
    (fun s tx σ en _ => ?_) entry reflect
  obtain ⟨b, -, rfl⟩ := World.enter_ok en.entered
  exact ⟨_, Upd.lands_decl (Upd.lands_decl (Upd.lands_nil _) _ rfl) _ rfl⟩

/-! ## The abstract state machine -/

variable {abs : World C → S} {fact : S → World C → Prop} {allowed : A → S → S → Prop}

/-- Every action's committed runs, from a world where the current state's fact
holds, move `abs` along `allowed`. One `relates_of_…_box` per action proves it. -/
def System.Moves (M : System C D A) (abs : World C → S) (fact : S → World C → Prop)
    (allowed : A → S → S → Prop) : Prop :=
  ∀ a, M.Relates a (fun w => fact (abs w) w) fun s t => allowed a (abs s) (abs t)

/-- Every action's committed runs end where the reached state's fact holds. -/
def System.Keeps (M : System C D A) (abs : World C → S) (fact : S → World C → Prop) : Prop :=
  ∀ a, M.Relates a (fun w => fact (abs w) w) fun _ t => fact (abs t) t

/-- `abs` does not read the timestamp. -/
def TimeBlind (abs : World C → S) : Prop := ∀ s t, abs (s.atTime t) = abs s

/-- **One step of the machine.** A committed call moves `abs` along `allowed`
of its action; a step that commits nothing keeps `abs`. `blind` is needed for
waiting and for a rollback too: a rolled-back transaction undoes its writes and
its payment, but its timestamp stays. -/
theorem Step.moves {M : System C D A} (moves : M.Moves abs fact allowed) (blind : TimeBlind abs)
    {s t : World C} {e : Event A} (here : fact (abs s) s) (step : Step M s e t) :
    (∃ a tx, e = .call a tx ∧ M.run s a tx = .ok t ∧ allowed a (abs s) (abs t)) ∨
      ((∀ a tx, e = .call a tx → ∃ err, M.run s a tx = .error err) ∧ abs t = abs s) :=
  match step with
  | .commit accepted admitted run =>
    .inl ⟨_, _, rfl, run, moves _ _ _ _ accepted admitted here run⟩
  | .rollback _ _ run _ => .inr ⟨fun _ _ h => by cases h; exact ⟨_, run⟩, blind _ _⟩
  | .wait _ => .inr ⟨(fun _ _ h => nomatch h), blind _ _⟩

/-- The fact of the current abstract state is an invariant: deployment
establishes it, every action keeps it, and it is stable as time advances. -/
theorem Invariant.ofFacts {M : System C D A}
    (deploy : ∀ d tx σ, M.allowDeploy d tx → C.deployT (M.deploy d) tx = .ok σ →
      fact (abs (World.ofState σ)) (World.ofState σ))
    (keeps : M.Keeps abs fact) (blind : TimeBlind abs)
    (time : ∀ x s t, s.timestamp.1 ≤ t.1 → fact x s → fact x (s.atTime t)) :
    Invariant M fun w => fact (abs w) w :=
  .ofRuns deploy (fun s a tx t accepted admitted here => keeps a s tx t accepted admitted here)
    fun s t later here => (blind s t).symm ▸ time _ s t later here

/-- **The facts hold in every reachable world**, for deployments that land in
the declared initial state `init` with its fact. "Reachable" is by the calls
`M` lists and by waiting. -/
theorem AG.facts {M : System C D A} (init : S)
    (deploy : ∀ d tx σ, M.allowDeploy d tx → C.deployT (M.deploy d) tx = .ok σ →
      abs (World.ofState σ) = init ∧ fact init (World.ofState σ))
    (keeps : M.Keeps abs fact) (blind : TimeBlind abs)
    (time : ∀ x s t, s.timestamp.1 ≤ t.1 → fact x s → fact x (s.atTime t)) :
    AG M fun w => fact (abs w) w :=
  (Invariant.ofFacts (fun d tx σ admitted run =>
    let ⟨h, hf⟩ := deploy d tx σ admitted run; h.symm ▸ hf) keeps blind time).always

/-- **A state with no way out is never left**: if every allowed move from `x`
ends in `x`, each trace from a world in `x` ends in `x`, whatever is called and
however long one waits. Every prefix of a trace is a trace, so this covers each
world on the way. -/
theorem Trace.absorbing {M : System C D A} {x : S}
    (inv : Invariant M fun w => fact (abs w) w) (moves : M.Moves abs fact allowed)
    (blind : TimeBlind abs) (stuck : ∀ a y, allowed a x y → y = x) {s t : World C}
    {as : List (Event A)} (path : Trace M s as t) (here : fact (abs s) s) (at_x : abs s = x) :
    abs t = x :=
  match path with
  | .nil _ => at_x
  | .cons step rest =>
    rest.absorbing inv moves blind stuck (inv.preserved here step) <|
      match step.moves moves blind here with
      | .inl ⟨a, _, _, _, move⟩ => stuck a _ (at_x ▸ move)
      | .inr ⟨_, same⟩ => same.trans at_x

/-- info: 'Solidity.Lifetime.System.relates_of_entry_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms System.relates_of_entry_box
/-- info: 'Solidity.Lifetime.Step.moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Step.moves
/-- info: 'Solidity.Lifetime.AG.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AG.facts
/-- info: 'Solidity.Lifetime.Trace.absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Trace.absorbing

end Solidity.Lifetime
