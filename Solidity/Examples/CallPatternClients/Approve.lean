import Solidity.Calculus.ReadRealization
import Solidity.Examples.SumInvariants.Vault

/-!
# Approving a spender and recording the amount

A client of the goal `Solidity.Goals.externalCallPatterns`: a contract that makes the SafeERC20
`approve` pattern call (`SafeCall`) for a fixed token and spender and stores the amount in
`granted`.

**The model keeps no token allowance.** `granted` is this contract's own variable. No theorem
here says what the token recorded, only what this contract does with the token's answer.

`Prog.run` is the reading without callbacks: the token's answer is the outcome the transaction
records. `ExecP J` is the one with them: control leaves where `J` is owed and comes back in any
storage for which `J` holds, with any answer, whatever outcome is recorded.

* `grant` calls, then stores: `grant_result`, under `standardERC20` alone. `grant_no_data` shows
  that it fails without that premise; `grant_or_revert` is the part that needs none.
* A token that answers `false`: `grant_false`. One that returns no data: `grant_no_data`.
* `grantFirst` stores, then calls: the same run (`grantFirst_run`, `grantFirst_result`). What
  differs is the state control leaves in (`grant_exit`, `grantFirst_exit`) and whether the callee
  can change what is left in `granted` (`grant_callback`, `grantFirst_callback`, `grantFirst_any`).
* `regrant` approves `0`, then `v`: `regrant_result`, `regrant_reverts`.
* A transaction, without callbacks, commits with `granted == v` or stores nothing: `transaction`.
* Denying a premise that a proof lists refuses it: `grant_denied`, `regrant_denied`.
-/

namespace Solidity.Examples.CallPatternClients.Approve
open MappingSum CallPatterns Semantics
open ReadRealization (Ref)
open SumInvariants.Vault (AfterC.enter)

/-- `100` is the token, `7` the spender. -/
def Granter : Contract := contract!{
  uint256 public granted;
  function grant(uint256 v) public {
    try I(100).approve(7, v) returns (bool ok) { require(ok); } catch { revert(); }
    granted = v;
  }
  function grantFirst(uint256 v) public {
    granted = v;
    try I(100).approve(7, v) returns (bool ok) { require(ok); } catch { revert(); }
  }
  function regrant(uint256 v) public {
    try I(100).approve(7, 0) returns (bool ok) { require(ok); } catch { revert(); }
    try I(100).approve(7, v) returns (bool ok) { require(ok); } catch { revert(); }
    granted = v;
  }
}

/-- `grant(v);`, its one local the argument `v`. -/
abbrev grantCall := sumCall[Granter]{ grant }
/-- `grantFirst(v);`. -/
abbrev grantFirstCall := sumCall[Granter]{ grantFirst }
/-- `regrant(v);`. -/
abbrev regrantCall := sumCall[Granter]{ regrant }

/-- A state in which one of the three is called. -/
abbrev Entry := State Granter [.val .uint]
/-- The argument `v`. -/
abbrev amount (σ : Entry) : PrimTy.uint.Denote := σ.env.1
/-- `granted`. -/
def granted : Ref Granter := ⟨.uint, .ofRoot "granted" rfl, .nil⟩
/-- `token.approve(spender, a)`. -/
abbrev approve (a : Simple Granter [.val .uint] .uint) : SafeCall Granter [.val .uint] :=
  ⟨.lit 100 rfl, .approve (.lit 7 rfl) a⟩
/-- `token.approve(spender, v)`. -/
abbrev approveV := approve (.local .here)
/-- `token.approve(spender, 0)`. -/
abbrev approve0 := approve (.lit 0 rfl)
/-- `σ` with `v` stored in `granted`, nothing else changed. -/
def booked (σ : Entry) : Entry := σ.withStorage (granted.write (amount σ) σ.storage)
/-- Return in `booked σ` if the approval is accepted, revert otherwise. -/
def grantBy (accepted : Bool) (σ : Entry) : TRes (Out Granter σ.H [.val .uint]) :=
  if accepted then .ok ⟨booked σ, List.prefix_refl _⟩ else .error .revert

/-! ## The runs without callbacks -/
section Runs
variable {σ : Entry} {b : Bool}

/-- `f(v);` runs as `f`'s body, for a body that runs as `grantBy`. -/
private theorem run_call {f x} {body : Prog Granter ([] ++ [.val .uint]) [.val .uint]}
    (h : body.runR σ = grantBy b σ) :
    Prog.run σ (.cons (.call f (.snoc .nil .uint x (.simple (.local .here))) (.rets .nil) body)
      .nil) = grantBy b σ := by
  show TRun.seq (TRun.call _ _ body.ext body.runR) TRun.nil σ = _
  have e : TRun.call (Args.nil.snoc .uint x (.simple (.local .here))) (.rets .nil) body.ext
      body.runR σ = grantBy b σ := by
    show (body.runR σ >>= _) = _
    rw [h]; cases b <;> rfl
  simp only [TRun.seq, e]
  cases b <;> rfl

/-- `try token.approve(spender, a) … ; P` runs `P` if the answer is accepted, else reverts. -/
private theorem run_try (a) (x : Var) (P : Prog Granter [.val .uint] [.val .uint]) :
    (Prog.cons (safeTry (approve a).ext x) P).runR σ =
      if strictAccepts ((approve a).outcome σ) then P.runR σ else .error .revert := by
  show TRun.seq (approve a).stmt.runR P.runR σ = _
  simp only [TRun.seq, SafeCall.run, SafeCall.resultBy]
  cases strictAccepts ((approve a).outcome σ)
  · rfl
  · show (P.runR σ).map _ = P.runR σ
    cases P.runR σ <;> rfl

/-- `granted = v;` -/
private abbrev store : Stmt Granter [.val .uint] [.val .uint] :=
  .assign (.root "granted" rfl) (.val (.simple (.local .here)))

/-- `granted = v;` ends in `booked σ`. -/
private theorem run_assign : store.runR σ = .ok ⟨booked σ, List.prefix_refl _⟩ := by
  show (do
    let st ← TRes.ofOpt (σ.storage.save granted.ref (.prim (amount σ)))
    pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out Granter σ.H [.val .uint])) = _
  rw [granted.write_spec]; rfl

/-- `granted = v; P` runs `P` from `booked σ`. -/
private theorem run_store (P : Prog Granter [.val .uint] [.val .uint]) :
    (Prog.cons store P).runR σ = P.runR (booked σ) := by
  refine (Prog.run_cons_ok (P := P) run_assign).trans ?_
  show (P.runR (booked σ)).map _ = _
  cases P.runR (booked σ) <;> rfl
end Runs

/-- The body of `grant`: the call, then `granted = v;`. -/
private theorem run_body (σ : Entry) (x : Var) :
    (Prog.cons (safeTry approveV.ext x) (.cons store .nil)).runR σ =
      grantBy (strictAccepts (approveV.outcome σ)) σ :=
  (run_try _ _ _).trans (by rw [run_store]; rfl)

/-- `grant(v)` for every answer of the token, with no premise. -/
theorem grant_run (σ : Entry) :
    Prog.run σ grantCall = grantBy (strictAccepts (approveV.outcome σ)) σ :=
  run_call (run_body σ _)

/-- **`grant(v)`**: if SafeERC20 accepts the approval it returns with `granted == v` and nothing
else changed, otherwise it reverts. The one premise is `standardERC20` for the call. -/
theorem grant_result (σ : Entry) : ProtocolProof (approveV.safePremises σ)
    (Prog.run σ grantCall = grantBy (safeAccepts (approveV.outcome σ)) σ) := fun premises => by
  rw [grant_run, strictAccepts_eq_safeAccepts _ (premises _ (List.Mem.head _))]

/-- What `grantBy` says of `granted`. -/
theorem returns_or_reverts {P : Prog Granter [.val .uint] [.val .uint]} {σ : Entry} {b : Bool}
    (h : Prog.run σ P = grantBy b σ) :
    (∃ o, Prog.run σ P = .ok o ∧ granted.read o.st.storage = amount σ) ∨
      Prog.run σ P = .error .revert := by
  cases b
  · exact .inr h
  · exact .inl ⟨_, h, granted.read_write _ _⟩

/-- That `grant(v)` returns with `granted == v` or reverts needs no premise; `standardERC20` is
needed to say which, by SafeERC20's own reading (`grant_no_data`). -/
theorem grant_or_revert (σ : Entry) :
    (∃ o, Prog.run σ grantCall = .ok o ∧ granted.read o.st.storage = amount σ) ∨
      Prog.run σ grantCall = .error .revert := returns_or_reverts (grant_run σ)

/-- A token that answers `false` makes `grant` revert. -/
theorem grant_false {σ : Entry} {ws : List Semantics.Word}
    (h : approveV.outcome σ = some (.ok (⟨0, by decide⟩ :: ws))) :
    Prog.run σ grantCall = .error .revert := by
  rw [grant_run, h]; rfl

/-- **A token that returns no data**: the model reverts, while SafeERC20 accepts the call. This is
the goal's second clause, at this call; so `grant_result` fails without its premise. -/
theorem grant_no_data {σ : Entry} (h : approveV.outcome σ = some (.ok [])) :
    Prog.run σ grantCall = .error .revert ∧
      approveV.stmt.runR σ ≠ approveV.safeResult σ ∧ ¬ approveV.StandardReturn σ ∧
      Prog.run σ grantCall ≠ grantBy (safeAccepts (approveV.outcome σ)) σ := by
  have hr : Prog.run σ grantCall = .error .revert := by rw [grant_run, h]; rfl
  refine ⟨hr, externalCallPatterns_sound.2.1 _ _ approveV σ h, fun hs => hs h, ?_⟩
  rw [hr, h]; exact nofun

/-! ## Storing before the call -/

/-- Without callbacks the order does not matter. -/
theorem grantFirst_run (σ : Entry) : Prog.run σ grantFirstCall = Prog.run σ grantCall :=
  (run_call ((run_store _).trans ((run_try _ _ _).trans rfl))).trans (grant_run σ).symm

/-- `grant_result` for `grantFirst(v)`: a refused approval undoes the store. -/
theorem grantFirst_result (σ : Entry) : ProtocolProof (approveV.safePremises σ)
    (Prog.run σ grantFirstCall = grantBy (safeAccepts (approveV.outcome σ)) σ) :=
  fun premises => (grantFirst_run σ).trans (grant_result σ premises)

section Callbacks
variable {J : StateInv Granter} {σ : Entry}

/-- `grant` stores last: whatever the callee did, a run that commits leaves `granted == v`. -/
theorem grant_callback (exit : J.at σ) :
    AfterC J σ grantCall fun t => granted.read t.storage = amount σ := by
  refine AfterC.enter fun a ha => ?_
  cases ha
  refine AfterC.tokenCall exit fun st nt sb _ => AfterC.det rfl fun o hr => ?_
  rw [← Stmt.runR_eq, run_assign] at hr
  cases hr
  exact AfterC.nil fun v hv => AfterC.nil <|
    (congrArg (fun g => granted.read g.storage) hv).trans (granted.read_write _ _)

/-- `grantFirst` ends in the storage the callee left: only `J` is known of it. -/
theorem grantFirst_callback (exit : J.at (booked σ)) :
    AfterC J σ grantFirstCall fun t => ∃ nt sb, J.at (σ.havoc t.storage nt sb) := by
  refine AfterC.enter fun a ha => ?_
  cases ha
  refine AfterC.det rfl fun o hr => ?_
  rw [← Stmt.runR_eq, run_assign] at hr
  cases hr
  refine AfterC.tokenCall exit fun st nt sb back => AfterC.nil fun v hv => AfterC.nil ⟨nt, sb, ?_⟩
  have e : v.storage = st := congrArg (·.storage) hv
  rw [e]; exact back

/-- Every storage for which `J` holds, the ledger and the balance as they were, is one
`grantFirst` can end in. -/
theorem grantFirst_any (exit : J.at (booked σ)) (st : Storage Granter)
    (back : J.at (σ.havoc st σ.net)) : Reaches J σ grantFirstCall (·.storage = st) :=
  Reaches.inline rfl <| Reaches.det rfl run_assign <| Reaches.tokenCall st exit back <|
    Reaches.nil fun _ hv => Reaches.nil hv

/-- With nothing required of the callee, `grantFirst(v)` can commit with any `w` in `granted`. -/
theorem grantFirst_overwritten (σ : Entry) (w : PrimTy.uint.Denote) :
    Reaches ⟨fun _ => True, true⟩ σ grantFirstCall (granted.read ·.storage = w) :=
  let ⟨o, ho, hs⟩ := grantFirst_any (J := ⟨fun _ => True, true⟩) (σ := σ) trivial
    (granted.write w σ.storage) trivial
  ⟨o, ho, (congrArg granted.read hs).trans (granted.read_write _ _)⟩

/-- `grant` leaves the contract in the state it was called in: `J` is owed there … -/
theorem grant_exit : ExecP J σ grantCall .violated ↔ ¬ J.at σ :=
  ⟨fun he exit => grant_callback exit _ he,
   fun h => .violated (.callBody (o := .violated) rfl (.violated (.tryViolated h)))⟩

/-- … and `grantFirst` with `v` already in `granted`, before the token has answered. -/
theorem grantFirst_exit : ExecP J σ grantFirstCall .violated ↔ ¬ J.at (booked σ) := by
  refine ⟨fun he exit => grantFirst_callback exit _ he, fun h => ?_⟩
  refine .violated (.callBody (o := .violated) rfl ?_)
  have hs := ExecS.det (J := J) (σ := σ) (s := store) rfl
  rw [show store.run σ = _ from run_assign] at hs
  exact ExecP.cons hs (.violated (.tryViolated h))
end Callbacks

/-! ## Approving `0` first -/

/-- The body of `regrant`: both calls, then `granted = v;`. -/
private theorem run_twice (σ : Entry) (x y : Var) :
    (Prog.cons (safeTry approve0.ext x)
        (.cons (safeTry approveV.ext y) (.cons store .nil))).runR σ =
      grantBy (strictAccepts (approve0.outcome σ) && strictAccepts (approveV.outcome σ)) σ := by
  rw [run_try, run_body]
  cases strictAccepts (approve0.outcome σ) <;> rfl

/-- `regrant(v)` for every answer of the token, with no premise. The transaction records one
outcome for each call and its arguments, so for `v == 0` both calls have the same one. -/
theorem regrant_run (σ : Entry) : Prog.run σ regrantCall =
    grantBy (strictAccepts (approve0.outcome σ) && strictAccepts (approveV.outcome σ)) σ :=
  run_call (run_twice σ _ _)

/-- **`regrant(v)`**: it returns with `granted == v` if SafeERC20 accepts both approvals and
reverts otherwise, under `standardERC20` for each call. -/
theorem regrant_result (σ : Entry) :
    ProtocolProof (approve0.safePremises σ ++ approveV.safePremises σ) (Prog.run σ regrantCall =
      grantBy (safeAccepts (approve0.outcome σ) && safeAccepts (approveV.outcome σ)) σ) :=
  fun premises => by
    rw [regrant_run, strictAccepts_eq_safeAccepts _ (premises _ (List.Mem.head _)),
      strictAccepts_eq_safeAccepts _ (premises _ (List.Mem.tail _ (List.Mem.head _)))]

/-- `regrant(v)` reverts if either call fails, that is, answers anything but data whose first word
is `true`: address `0`, a failed call, `false`, or no data (which SafeERC20 would accept). -/
theorem regrant_reverts {σ : Entry} (h : strictAccepts (approve0.outcome σ) = false ∨
    strictAccepts (approveV.outcome σ) = false) : Prog.run σ regrantCall = .error .revert := by
  rw [regrant_run]
  rcases h with h | h <;> rw [h]
  · rfl
  · rw [Bool.and_false]; rfl

/-! ## Transactions -/

/-- The three functions. -/
inductive Fn where | grant | grantFirst | regrant
/-- Their calls. -/
def Fn.call : Fn → Prog Granter [.val .uint] [.val .uint]
  | .grant => grantCall
  | .grantFirst => grantFirstCall
  | .regrant => regrantCall

/-- Each of the three runs as `grantBy` for some answer. -/
private theorem Fn.run_eq (f : Fn) (σ : Entry) : ∃ b, Prog.run σ f.call = grantBy b σ := by
  cases f
  · exact ⟨_, grant_run σ⟩
  · exact ⟨_, (grantFirst_run σ).trans (grant_run σ)⟩
  · exact ⟨_, regrant_run σ⟩

/-- The contract's interface: `{ uint v = …; f(v); }`. -/
def interface : Lifetime.System Granter Unit (Fn × PrimTy.uint.Denote) where
  deploy := fun _ => .nil
  call := fun (f, v) => .cons (.block
    (.cons (.declLocal .uint (.user "v") (some (.simple (.lit v.1 v.2)))) f.call)) .nil

/-- **A transaction** calling one of the three with `v`, without callbacks: its run returns and the
world has `granted == v`, or its run halts and the world has the storage it had. -/
theorem transaction {s t : Lifetime.World Granter} {f : Fn} {v : PrimTy.uint.Denote} {tx : TTx}
    (h : Lifetime.Step interface s (.call (f, v) tx) t) :
    (interface.run s (f, v) tx = .ok t ∧ granted.read t.storage = v) ∨
      ∃ e, interface.run s (f, v) tx = .error e ∧ t.storage = s.storage := by
  cases h with
  | rollback _ _ run => exact .inr ⟨_, run, rfl⟩
  | commit _ _ run =>
    refine .inl ⟨run, ?_⟩
    obtain ⟨σ, o, _, hr, rfl⟩ := Lifetime.System.run_ok run
    obtain ⟨b, hb⟩ := f.run_eq (σ.push (t := .val .uint) v)
    change TRun.seq (TRun.block _ (TRun.seq (TRun.declLocal .uint _) f.call.runR)) TRun.nil σ = _
      at hr
    simp only [TRun.seq, TRun.block] at hr
    rw [show TRun.declLocal .uint _ σ = .ok ⟨σ.push (t := .val .uint) v, List.prefix_refl _⟩
      from rfl] at hr
    dsimp only at hr
    rw [show f.call.runR _ = _ from hb] at hr
    cases b <;> cases hr
    exact (congrArg granted.read (Storage.resetTransient_none _ rfl)).trans
      (granted.read_write _ _)

/-! ## Policy -/

/-- Denying a key that the proof of `grant_result` lists refuses it: the goal's tenth clause. -/
theorem grant_denied (σ : Entry) (key : ProtocolAssumption)
    (h : key ∈ (approveV.safePremises σ).map ProtocolPremise.assumption) :
    ProtocolAssumption.allows [] [key]
      ((approveV.safePremises σ).map ProtocolPremise.assumption) = false :=
  externalCallPatterns_sound.2.2.2.2.2.2.2.2.2.1 _ key h

/-- The one key listed, denied; denying another one admits the proof. -/
example (σ : Entry) :
    (approveV.safePremises σ).map ProtocolPremise.assumption = [.standardERC20] ∧
    ProtocolAssumption.allows [] [.standardERC20]
      ((approveV.safePremises σ).map ProtocolPremise.assumption) = false ∧
    ProtocolAssumption.allows [] [.noFeeOnTransfer]
      ((approveV.safePremises σ).map ProtocolPremise.assumption) = true :=
  ⟨rfl, grant_denied σ _ (List.Mem.head _), rfl⟩

/-- The same for `regrant_result`. -/
theorem regrant_denied (σ : Entry) (key : ProtocolAssumption)
    (h : key ∈ (approve0.safePremises σ ++ approveV.safePremises σ).map
      ProtocolPremise.assumption) :
    ProtocolAssumption.allows [] [key] ((approve0.safePremises σ ++ approveV.safePremises σ).map
      ProtocolPremise.assumption) = false :=
  externalCallPatterns_sound.2.2.2.2.2.2.2.2.2.1 _ key h

/-! ## Controls: each hypothesis on the token's answer is met by a state -/

/-- `v == 5`, and the token answers `r₀` to `approve(7, 0)` and `r` to `approve(7, 5)`. -/
private def answers (r₀ r : ExtResult) : Entry :=
  ({ State.init Granter with tx := { ext :=
      [(⟨⟨100, rfl⟩, "approve", [.uint ⟨7, rfl⟩, .uint ⟨0, rfl⟩]⟩, r₀),
       (⟨⟨100, rfl⟩, "approve", [.uint ⟨7, rfl⟩, .uint ⟨5, rfl⟩]⟩, r)] } }
    : State Granter []).push (t := .val .uint) ⟨5, rfl⟩
private abbrev yes : ExtResult := .ok [⟨1, rfl⟩]
private abbrev no : ExtResult := .ok [⟨0, rfl⟩]

example : Prog.run (answers yes yes) grantCall =
    .ok ⟨booked (answers yes yes), List.prefix_refl _⟩ :=
  grant_result _ (by intro p hp; cases hp with | head => exact nofun | tail _ h => cases h)
example : Prog.run (answers yes no) grantCall = .error .revert := grant_false (ws := []) rfl
example : Prog.run (answers yes (.ok [])) grantCall = .error .revert := (grant_no_data rfl).1
example : Prog.run (answers yes yes) regrantCall =
    .ok ⟨booked (answers yes yes), List.prefix_refl _⟩ := regrant_run _
example : Prog.run (answers no yes) regrantCall = .error .revert := regrant_reverts (.inl rfl)
example : Prog.run (answers yes no) regrantCall = .error .revert := regrant_reverts (.inr rfl)

/-- Each premise of `regrant_result` is needed: without either one its conclusion fails. -/
example : ∀ σ ∈ [answers (.ok []) yes, answers yes (.ok [])], Prog.run σ regrantCall ≠
    grantBy (safeAccepts (approve0.outcome σ) && safeAccepts (approveV.outcome σ)) σ := by
  intro σ h
  rcases h with _ | ⟨_, _ | ⟨_, h⟩⟩
  · rw [regrant_reverts (.inl rfl)]; exact nofun
  · rw [regrant_reverts (.inr rfl)]; exact nofun
  · cases h

/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_result
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_or_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_or_revert
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_false
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_no_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_no_data
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grantFirst_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantFirst_run
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grantFirst_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantFirst_result
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_callback
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grantFirst_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantFirst_callback
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grantFirst_overwritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantFirst_overwritten
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_exit
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grantFirst_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantFirst_exit
/-- info: 'Solidity.Examples.CallPatternClients.Approve.regrant_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms regrant_result
/-- info: 'Solidity.Examples.CallPatternClients.Approve.regrant_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms regrant_reverts
/-- info: 'Solidity.Examples.CallPatternClients.Approve.transaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transaction
/-- info: 'Solidity.Examples.CallPatternClients.Approve.grant_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_denied
/-- info: 'Solidity.Examples.CallPatternClients.Approve.regrant_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms regrant_denied

end Solidity.Examples.CallPatternClients.Approve
