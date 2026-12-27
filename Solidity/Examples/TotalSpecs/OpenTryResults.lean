import Solidity.Examples.SolkeyOpen.SolcPayments
import Solidity.Examples.TotalSpecs.Support

/-!
# Three open obligations of `SolcPayments`, decided

`Examples/SolkeyOpen/SolcPayments.lean` marks these unknown.  All three are refuted:

| Obligation | Verdict | A failing state |
|---|---|---|
| `tryCatchExactReturn_obligation` | `tryCatchExactReturn_refuted` | `gOne(true)` at `0xDeaDBeef` returns `14`, or fails |
| `tryNestedGetter_obligation` | `tryNestedGetter_refuted` | `getIx()` at `0xDeaDBeef` returns `1`, `ix` is `0` |
| `callRunsReceive_obligation` | `callRunsReceive_refuted` | the call succeeds, or is refused |

What this decides is the model, not the EVM.  `⊢` reads a call **without callbacks**, and
`SolcPayments` here has **no `receive`** (`contract!` has none).  A call to another address takes
its result from the transaction's table `State.tx.ext`, which nothing ties to the code of
`SolcPayments`, and keeps the caller's storage; a `try` with no entry reverts the caller.  A
low-level call succeeds when the contract has the funds and the table has no failure for it (no
entry is a success); it runs no code, at the contract's own address too.
On the EVM, a separate `SolcPayments` deployed at `0xDeaDBeef` answers `gOne(true)` with `13`, and one with
solkey's `receive` increments its own `fy`: these theorems say nothing of either.

Where the contract itself is at `0xDeaDBeef`, a `try` runs the callee: `gOne(true)` gives `13`
(`gOne_self`), both `getIx()` give `ix` (`getIx_self`), and both `try` obligations are derivable
(`tryCatchExactReturn_self`, `tryNestedGetter_self`).  `callRunsReceive` has no such case: from
every state its assertion is reached only with `fy == 0` (`callRunsReceive_fy`), and it never
returns (`callRunsReceive_never_returns`).
-/

namespace Solidity.Examples.TotalSpecs.OpenTryResults

open SolkeyOpen.SolcPayments Semantics

local instance : InContract := ⟨SolcPayments⟩
open scoped Scoped

/-- `0xDeaDBeef`, the address each function requires. -/
def dead : Word := ⟨0xDeaDBeef, by decide⟩

/-! ## The refutations -/

/-- The initial storage (`ix == 0`, `fy == 0`), the contract at address `2`, called by `1`, and
the answers `ext` of the other addresses. -/
def foreign (ext : List (ExtKey × ExtResult)) : State SolcPayments [] :=
  { State.init SolcPayments with
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨2, rfl⟩, ext := ext } }

/-- `φ` evaluates to false at `σ`, its parameters bound to `vals`. -/
abbrev FailsAt (vals : List (Var × CallValue)) (σ : State SolcPayments [])
    (φ : Fml SolcPayments []) : Prop :=
  Fml.eval3Peel (Tools.poolDom []) vals σ φ = .ff

/-- A failing state refutes derivability, by the soundness theorem `sol_refute` uses. -/
theorem FailsAt.refutes {vals : List (Var × CallValue)} {σ : State SolcPayments []}
    {φ : Fml SolcPayments []} (h : FailsAt vals σ φ) : ¬ (⊢ φ) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel vals σ h)

/-- `tryCatchExactReturn(0xDeaDBeef, 1)` fails its assertion when `gOne(true)` there returns `14`
(the success clause), and when it fails without data (the `catch`, which sets `r` to `9`). -/
theorem tryCatchExactReturn_witnesses :
    FailsAt [(.user "p", .uint dead), (.user "q", .uint ⟨1, rfl⟩)]
      (foreign [(⟨dead, "gOne", [.bool true]⟩, .ok [⟨14, rfl⟩])])
      tryCatchExactReturn_obligation ∧
    FailsAt [(.user "p", .uint dead), (.user "q", .uint ⟨1, rfl⟩)]
      (foreign [(⟨dead, "gOne", [.bool true]⟩, .other [])])
      tryCatchExactReturn_obligation := by
  constructor <;> decide +kernel

/-- **Refuted**: a foreign `gOne(true)` need not return `13`. -/
theorem tryCatchExactReturn_refuted : ¬ (⊢ tryCatchExactReturn_obligation) :=
  tryCatchExactReturn_witnesses.1.refutes

/-- `tryNestedGetter(0xDeaDBeef)` fails its assertion when `getIx()` there returns `1`, both times
(the two calls have one table entry), and the caller's `ix` is `0`. -/
theorem tryNestedGetter_witness :
    FailsAt [(.user "p", .uint dead)] (foreign [(⟨dead, "getIx", []⟩, .ok [⟨1, rfl⟩])])
      tryNestedGetter_obligation := by
  decide +kernel

/-- **Refuted**: a foreign `getIx()` need not return the caller's `ix`. -/
theorem tryNestedGetter_refuted : ¬ (⊢ tryNestedGetter_obligation) :=
  tryNestedGetter_witness.refutes

/-- `callRunsReceive(0xDeaDBeef)` fails its assertion when the call succeeds (no table entry: the
payment of `0` is accepted) and when it is refused. -/
theorem callRunsReceive_witnesses :
    FailsAt [(.user "p", .uint dead)] (foreign []) callRunsReceive_obligation ∧
    FailsAt [(.user "p", .uint dead)] (foreign [(sendKey dead ⟨0, rfl⟩, .other [])])
      callRunsReceive_obligation := by
  constructor <;> decide +kernel

/-- **Refuted**: no `receive` runs, so `fy` is not `1`. -/
theorem callRunsReceive_refuted : ¬ (⊢ callRunsReceive_obligation) :=
  callRunsReceive_witnesses.1.refutes

/-! ## The contract at `0xDeaDBeef`: the callee runs -/

/-- Where the contract itself is at `0xDeaDBeef`, the obligation is derivable. -/
theorem tryCatchExactReturn_self :
    ⊢ .imp dl!{ this == 3735928559 } tryCatchExactReturn_obligation := by
  unfold tryCatchExactReturn_obligation; sol_prove

/-- Where the contract itself is at `0xDeaDBeef`, the obligation is derivable. -/
theorem tryNestedGetter_self :
    ⊢ .imp dl!{ this == 3735928559 } tryNestedGetter_obligation := by
  unfold tryNestedGetter_obligation; sol_prove

/-- The body of `tryCatchExactReturn(p, q)`, run in a frame of `q` and `p`. -/
abbrev gOneBody := call_part% 2 (dl!{ [ tryCatchExactReturn(p, q); ] true } : Fml SolcPayments [])
/-- The body of `tryNestedGetter(p)`, run in a frame of `p`. -/
abbrev getIxBody := call_part% 2 (dl!{ [ tryNestedGetter(p); ] true } : Fml SolcPayments [])
/-- The body of `callRunsReceive(p)`, run in a frame of `p`. -/
abbrev receiveBody := call_part% 2 (dl!{ [ callRunsReceive(p); ] true } : Fml SolcPayments [])

/-- `φ` is `R → [ f(args); ] true`, the call running `body` in a frame whose locals are the
parameters `Γ` bound around `φ`, in their order. -/
def BoxOfCall {Γ Γf : Ctx} (φ : Fml SolcPayments Γ) (body : Prog SolcPayments Γ Γf) : Prop :=
  ∃ (R : Fml SolcPayments Γ) (f : Name) (args : Args SolcPayments Γ Γ) (ret : CallRet Γ [] Γ),
    (∀ σ : State SolcPayments Γ, args.evalT σ = .ok σ.env) ∧ φ = .imp R (.modal .box (.cons (.call f args ret body) .nil) .nil .tt)

/-- Each obligation is, for all arguments, the box of a call of that body. -/
theorem obligations_run_bodies :
    (∃ m x n y φ, tryCatchExactReturn_obligation =
      .bind m x (.val .uint) (.bind n y (.val .uint) φ) ∧ BoxOfCall φ gOneBody) ∧
    (∃ m x φ, tryNestedGetter_obligation = .bind m x (.val .uint) φ ∧ BoxOfCall φ getIxBody) ∧
    (∃ m x φ, callRunsReceive_obligation = .bind m x (.val .uint) φ ∧ BoxOfCall φ receiveBody) :=
  ⟨⟨_, _, _, _, _, rfl, _, _, _, _, fun _ => rfl, rfl⟩,
    ⟨_, _, _, rfl, _, _, _, _, fun _ => rfl, rfl⟩, ⟨_, _, _, rfl, _, _, _, _, fun _ => rfl, rfl⟩⟩

/-- A program without its last statement. -/
def beforeLast {C : Contract} : {Γ Δ : Ctx} → Prog C Γ Δ → (Δ' : Ctx) × Prog C Γ Δ'
  | _, _, .nil => ⟨_, .nil⟩
  | _, _, .cons _ .nil => ⟨_, .nil⟩
  | _, _, .cons s (.cons t P) => ⟨_, .cons s (beforeLast (.cons t P)).2⟩

/-- `tryCatchExactReturn` before its `assert`; the locals it ends with are `r`, `flag`, `q`, `p`. -/
def gOneFront : Prog SolcPayments [.val .uint, .val .uint]
    [.val .uint, .val .bool, .val .uint, .val .uint] := (beforeLast gOneBody).2
/-- `tryNestedGetter` before its `assert`; the locals: `cur`, `success`, `y2`, `p`. -/
def getIxFront : Prog SolcPayments [.val .uint]
    [.val .int, .val .bool, .val .int, .val .uint] := (beforeLast getIxBody).2
/-- `callRunsReceive` before its `assert`; the locals: `r`, `ok`, `p`. -/
def receiveFront : Prog SolcPayments [.val .uint]
    [.val .uint, .val .bool, .val .uint] := (beforeLast receiveBody).2

/-- What each body runs last, after its front, is an `assert`. -/
theorem last_assert : (∃ c, gOneBody = gOneFront.snocS (.assert c)) ∧
    (∃ c, getIxBody = getIxFront.snocS (.assert c)) ∧
    (∃ c, receiveBody = receiveFront.snocS (.assert c)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

open Lean Elab Tactic Meta in
/-- `a = b` by `rfl`, left to the kernel: a run from an open state, which `rfl` unfolds too far
(`kernel_eq` of `Taclets/Remaining/ComposedCallReceiver/Cut.lean` takes closed goals only). -/
local elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, _, b) := (← whnfR (← g.getType)).eq? | throwError "kernel_rfl: no `=`"
  g.assign (← mkEqRefl b)

/-- **`gOne(true)` gives `13`**: from every state of the contract at `0xDeaDBeef`, with
`p == 0xDeaDBeef` and `q == 1`, the run reaches the assertion with `r == 13` (and `flag`), the
rest of the state unchanged. -/
theorem gOne_self (σ : State SolcPayments [.val .uint, .val .uint])
    (self : σ.tx.selfAddress = dead) (args : σ.env = (⟨1, rfl⟩, dead, ())) :
    Prog.runSt σ gOneFront =
      .ok { σ with env := (⟨13, rfl⟩, true, ⟨1, rfl⟩, dead, ()) } := by
  obtain ⟨st, H, heap, ⟨q, p, ⟨⟩⟩, net, bal, ⟨snd, me, v, ts, ext⟩⟩ := σ
  cases self
  have hq : q = ⟨1, rfl⟩ := congrArg (·.1) args
  have hp : p = dead := congrArg (·.2.1) args
  subst hq hp
  kernel_rfl

/-- **Both `getIx()` give `ix`**: from every state of the contract at `0xDeaDBeef`, with
`p == 0xDeaDBeef`, the run reaches the assertion with `success`, `y2 == ix` and `cur == ix`, the
rest of the state unchanged. -/
theorem getIx_self (σ : State SolcPayments [.val .uint])
    (self : σ.tx.selfAddress = dead) (args : σ.env = (dead, ())) :
    ∃ ix : PrimTy.int.Denote, σ.storage.find ⟨"ix", rfl, .nil⟩ = some (.prim ix) ∧
      Prog.runSt σ getIxFront =
        .ok { σ with env := (ix, true, ix, dead, ()) } := by
  obtain ⟨st, H, heap, env, net, bal, ⟨snd, me, v, ts, ext⟩⟩ := σ
  cases self; cases (show env = _ from args)
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨fy, _ | ⟨ix, rest⟩⟩⟩⟩ := st
  cases ix with
  | prim i => exact ⟨i, by kernel_rfl, by kernel_rfl⟩

/-! ## `callRunsReceive`: the exact `fy` -/

/-- A run of `P; s` is a run of `P`, then of `s`. -/
theorem runSt_snocS {C : Contract} : {Γ Δ : Ctx} → (P : Prog C Γ Δ) → (s : Stmt C Δ Δ) →
    (σ : State C Γ) → Prog.runSt σ (P.snocS s) = (Prog.runSt σ P).bind (Stmt.runSt · s)
  | _, _, .nil, s, σ => by
    rw [Prog.snocS, Prog.runSt_cons, Prog.runSt_nil]
    show Except.bind _ Except.ok = Stmt.runSt σ s
    cases Stmt.runSt σ s <;> rfl
  | _, _, .cons t P, s, σ => by
    rw [Prog.snocS, Prog.runSt_cons, Prog.runSt_cons]
    cases Stmt.runSt σ t with
    | error => rfl
    | ok τ => exact runSt_snocS P s τ

/-- With `p == 0xDeaDBeef` the run always reaches the assertion, with `fy == 0`, `r == 0`, and
`ok` whether the payment of `0` is accepted.  The contract's own address is not assumed to differ
from `0xDeaDBeef`: a call to itself runs no code either. -/
theorem receiveFront_run (σ : State SolcPayments [.val .uint]) (args : σ.env = (dead, ())) :
    (Prog.runSt σ receiveFront).map
      (fun τ => (τ.storage.find ⟨"fy", rfl, .nil⟩, τ.env.1, τ.env.2.1)) =
      .ok (some (.prim ⟨0, rfl⟩), (⟨0, rfl⟩ : Word), σ.canPay dead ⟨0, rfl⟩) := by
  obtain ⟨st, H, heap, env, net, bal, tx⟩ := σ
  cases (show env = _ from args)
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨fy, rest⟩⟩⟩ := st
  kernel_rfl

/-- With any other `p` the `require` reverts. -/
theorem receiveFront_reverts (σ : State SolcPayments [.val .uint]) (other : σ.env.1 ≠ dead) :
    Prog.runSt σ receiveFront = .error .revert := by
  refine Prog.runSt_require_false (c := _) ?_ _
  show Except.ok (decide _) = _
  exact congrArg _ (decide_eq_false fun h => other (Subtype.ext h))

/-- **The exact `fy`**: every run of `callRunsReceive` that returns before the assertion, from any
state, ends with `fy == 0`, and has read `r == 0`. -/
theorem callRunsReceive_fy {σ : State SolcPayments [.val .uint]}
    {τ : State SolcPayments [.val .uint, .val .bool, .val .uint]}
    (run : Prog.runSt σ receiveFront = .ok τ) :
    τ.storage.find ⟨"fy", rfl, .nil⟩ = some (.prim ⟨0, rfl⟩) ∧ τ.env.1 = ⟨0, rfl⟩ := by
  by_cases h : σ.env.1 = dead
  · have e := receiveFront_run σ (Prod.ext h rfl)
    rw [run] at e
    have e := Except.ok.inj e
    exact ⟨congrArg (·.1) e, congrArg (·.2.1) e⟩
  · rw [receiveFront_reverts σ h] at run; cases run

/-- **`callRunsReceive` never returns**: its assertion fails with `p == 0xDeaDBeef`, whether or not
the call succeeds, and its `require` reverts with any other `p`. -/
theorem callRunsReceive_never_returns (σ : State SolcPayments [.val .uint]) :
    Prog.runSt σ receiveBody = .error (if σ.env.1 = dead then .panic else .revert) := by
  refine (runSt_snocS receiveFront _ σ).trans ?_
  split
  next h =>
    have e := receiveFront_run σ (Prod.ext h rfl)
    cases hr : Prog.runSt σ receiveFront with
    | error => rw [hr] at e; cases e
    | ok τ =>
      have hr0 := (callRunsReceive_fy hr).2
      obtain ⟨st, H, heap, ⟨r, ok, p, ⟨⟩⟩, net, bal, tx⟩ := τ
      cases (show r = ⟨0, rfl⟩ from hr0)
      cases ok <;> kernel_rfl
  next h => rw [receiveFront_reverts σ h]; rfl

/-- Uses every theorem above, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := tryCatchExactReturn_refuted; have := tryCatchExactReturn_witnesses
  have := tryNestedGetter_refuted; have := callRunsReceive_refuted
  have := callRunsReceive_witnesses; have := tryCatchExactReturn_self
  have := tryNestedGetter_self; have := obligations_run_bodies; have := last_assert
  have := gOne_self; have := getIx_self; have := @callRunsReceive_fy
  have := callRunsReceive_never_returns; trivial

/-- info: 'Solidity.Examples.TotalSpecs.OpenTryResults.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.Examples.TotalSpecs.OpenTryResults
