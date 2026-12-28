import Solidity.Examples.MachineSpec.Enum
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the enum benchmark

The four functions of `Enum` (`Examples/Benchmark/SolkeyData/Enum.lean`) by total
specifications (`TotalSpec`), then the values `status` takes over sequences of calls.

* The model always returns: `get_total`, `set_total`, `cancel_total` and `reset_total` have
  `requires true`, the only condition possible (`get_requires`, `set_requires`,
  `cancel_requires`, `reset_requires`), and the runs exist (`get_returns`, …), which the
  diamond alone does not say, since it accepts exhaustion.
* After `set(v)`, `get()` returns `v` (`set_get`). On the storage, `cancel` and
  `reset` are idempotent (`cancel_idempotent`, `reset_idempotent`) and overwrite any earlier
  calls (`cancel_overwrites`, `reset_overwrites`).
* `status` after calls from the initial storage: exactly `0 … 4` when every argument is at most
  `4` (`bounded_range`), every word otherwise (`unbounded_range`, `five_reached`).
* From the word `5`, `get()` returns `5` (`get_five`, `get_five_diamond`).

**How enum parameters are read.** The model reads an enum as a `uint` and bounds neither
`_status` nor `status`; `Examples/MachineSpec/Enum.lean` shows it (`set_refuted`,
`cancel_refuted`). In `solc`, `set` called with an argument above `4` reverts, without data,
when the argument is decoded, so there `set` has the condition `_status <= 4` and
`bounded_range` is the range. This records the reading; it changes nothing.
-/

namespace Solidity.Examples.TotalSpecs.EnumStatus

open Solidity.Examples.Benchmark.SolkeyData.Enum
open scoped Scoped

local instance : InContract := ⟨Enum⟩

def getCall : Fml Enum [] := dl!{ [ s = get(); ] true }
def setCall : Fml Enum [] := dl!{ [ set(v); ] true }
def cancelCall : Fml Enum [] := dl!{ [ cancel(); ] true }
def resetCall : Fml Enum [] := dl!{ [ reset(); ] true }

/-- The bodies, as a call runs them: `get` on its return variable, `set` on its parameter. -/
abbrev getBody : Prog Enum [.val .uint] [.val .uint] := call_part% 2 getCall
abbrev setBody : Prog Enum [.val .uint] [.val .uint] := call_part% 2 setCall
abbrev cancelBody : Prog Enum [] [] := call_part% 2 cancelCall
abbrev resetBody : Prog Enum [] [] := call_part% 2 resetCall

/-- `get`'s return, into the local `i` of the caller; `x` is the name a trace prints for it. -/
abbrev getRet {Γ : Ctx} (i : Idx Γ (.val .uint)) (x : Var := .fresh "se" 1) :
    CallRet Γ [.val .uint] Γ := .val .uint x (some i)

example : (call_part% 1 getCall) = getRet .here := rfl

/-! ## The total specifications -/

section General

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
  {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}

/-- A total specification with `requires true` owes the diamond only. -/
theorem ofAlways {args : Args C Γ ps} (h : Fml.Valid (Fml.allArgs args
      (FunContract.obligation ret body .tt (.and ens frame) .diamond))) :
    TotalSpec ret body .tt ens frame :=
  ⟨FunContract.ofValid' h, fun _ hn => absurd trivial hn⟩

/-- Where the body returns, every total specification of it has its `requires`. -/
theorem requires_of_returns (h : TotalSpec ret body req ens frame) {σ : State C ps}
    (hr : ∃ o, Prog.run (ret.enterT σ).st body = .ok o) : holds σ req :=
  Classical.byContradiction fun hn =>
    let ⟨_, ho⟩ := hr
    let ⟨_, he, _⟩ := h.revert σ hn
    nomatch ho.symm.trans he

/-- A run that returns ends in `ensures` and the frame. -/
theorem ens_of_run {σ : State C ps} {o} (h : TotalSpec ret body .tt ens frame)
    (hr : Prog.run (ret.enterT σ).st body = .ok o) :
    holds ((o.st.drop body.ext).withOlds rs σ.net σ.storage) (.and ens frame) := by
  have h' := h.normal σ trivial
  rw [hr] at h'
  exact h'.1

end General

/-- `ensures \result == status; assignable \nothing;`. -/
theorem get_total {Γ : Ctx} (i : Idx Γ (.val .uint)) {x : Var} :
    TotalSpec (getRet i x) getBody cdlIn![]{ true }
      cdlIn![old, oldNet, uint s]{ s = find(storage, status) }
      cdlIn![old, oldNet, uint s]{ find(storage, status) = find(old, status) } := by
  have h := ofAlways (args := .nil) (ret := getRet i) (body := getBody)
    (ens := cdlIn![old, oldNet, uint s]{ s = find(storage, status) })
    (frame := cdlIn![old, oldNet, uint s]{ find(storage, status) = find(old, status) })
    (by sol_symex; sol_close)
  exact ⟨h.normal, h.revert⟩

/-- `ensures status == _status;`, for every word `_status`. The contract has no other state
variable, so the frame of the three setters is `true`. -/
theorem set_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) setBody cdlIn![uint se1]{ true }
    cdlIn![uint se1, old, oldNet]{ find(storage, status) = se1 }
    cdlIn![uint se1, old, oldNet]{ true } := by
  refine ofAlways (args := .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 (by decide)))) ?_
  sol_symex; sol_close

/-- The total specification of a setter without parameters: `requires true; ensures ens;`. -/
abbrev Leaves (Γ : Ctx) (body : Prog Enum [] []) (ens : Fml Enum (Olds ++ [])) : Prop :=
  TotalSpec (CallRet.none (Γ := Γ)) body cdlIn![]{ true } ens cdlIn![old, oldNet]{ true }

/-- `ensures status == Status.Canceled;`. -/
theorem cancel_total {Γ : Ctx} :
    Leaves Γ cancelBody cdlIn![old, oldNet]{ find(storage, status) = 4 } :=
  ofAlways (args := .nil) (by sol_symex; sol_close)

/-- `ensures status == Status.Pending;`. -/
theorem reset_total {Γ : Ctx} :
    Leaves Γ resetBody cdlIn![old, oldNet]{ find(storage, status) = 0 } :=
  ofAlways (args := .nil) (by sol_symex; sol_close)

/-! ### `true` is the exact condition: every run returns -/

theorem get_returns {Γ : Ctx} (i : Idx Γ (.val .uint)) (σ : State Enum []) :
    ∃ o, Prog.run ((getRet i).enterT σ).st getBody = .ok o := ⟨_, rfl⟩
theorem set_returns {Γ : Ctx} (σ : State Enum [.val .uint]) :
    ∃ o, Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st setBody = .ok o := ⟨_, rfl⟩
theorem cancel_returns {Γ : Ctx} (σ : State Enum []) :
    ∃ o, Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st cancelBody = .ok o := ⟨_, rfl⟩
theorem reset_returns {Γ : Ctx} (σ : State Enum []) :
    ∃ o, Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st resetBody = .ok o := ⟨_, rfl⟩

theorem get_requires {Γ : Ctx} {i : Idx Γ (.val .uint)} {req ens frame}
    (h : TotalSpec (getRet i) getBody req ens frame) (σ : State Enum []) : holds σ req :=
  requires_of_returns h (get_returns i σ)
theorem set_requires {Γ : Ctx} {req ens frame}
    (h : TotalSpec (CallRet.none (Γ := Γ)) setBody req ens frame) (σ : State Enum [.val .uint]) :
    holds σ req := requires_of_returns h (set_returns (Γ := Γ) σ)
theorem cancel_requires {Γ : Ctx} {req ens frame}
    (h : TotalSpec (CallRet.none (Γ := Γ)) cancelBody req ens frame) (σ : State Enum []) :
    holds σ req := requires_of_returns h (cancel_returns (Γ := Γ) σ)
theorem reset_requires {Γ : Ctx} {req ens frame}
    (h : TotalSpec (CallRet.none (Γ := Γ)) resetBody req ens frame) (σ : State Enum []) :
    holds σ req := requires_of_returns h (reset_returns (Γ := Γ) σ)

/-! ## Two calls, at the diamond -/

/-- **After `set(v)`, `get()` returns `v`**, for every word `v`: each call by its total
specification. -/
theorem set_get : ⊨ᶠ dl!{ ⟨ set(v); s = get(); ⟩ s == v } := by
  total_contract .nonpayable set_total
  case pre => sol_symex; sol_close
  iterate 3 sol_step
  total_contract .nonpayable (get_total _) <;> (sol_symex; sol_close)

/-- After `set(v)`, `cancel()` ends in `Canceled`. -/
theorem set_cancel : ⊨ᶠ dl!{ ⟨ set(v); cancel(); ⟩ status == Status.Canceled } := by
  total_contract .nonpayable set_total
  case pre => sol_symex; sol_close
  iterate 3 sol_step
  total_contract .nonpayable cancel_total <;> (sol_symex; sol_close)

/-- After `set(v)`, `reset()` ends in `Pending`. -/
theorem set_reset : ⊨ᶠ dl!{ ⟨ set(v); reset(); ⟩ status == Status.Pending } := by
  total_contract .nonpayable set_total
  case pre => sol_symex; sol_close
  iterate 3 sol_step
  total_contract .nonpayable reset_total <;> (sol_symex; sol_close)

/-! ## Storages and calls -/

abbrev Word := PrimTy.uint.Denote

/-- The storage whose `status` is `w`; every storage of `Enum` is one (`stored_statusOf`). -/
def stored (w : Word) : Storage Enum := .cons (.prim w) .nil

def statusOf : Storage Enum → Word
  | .cons (.prim w) .nil => w

theorem stored_statusOf : ∀ s, stored (statusOf s) = s
  | .cons (.prim _) .nil => rfl

theorem eq_stored {s : Storage Enum} {w : Word} (h : statusOf s = w) : s = stored w :=
  h ▸ (stored_statusOf s).symm

/-- `statusOf` is what the logic reads as `find(storage, status)`. -/
theorem read_status {Γ : Ctx} (τ : State Enum Γ) (h : Enum.rootType "status" = some (.prim .uint)) :
    Tm.denote τ (.app2 .find (.app0 .storage) (.app0 (.root "status" h))) =
      some (statusOf τ.storage) := by
  obtain ⟨s, H, hp, e, n, b, t⟩ := τ
  obtain ⟨w, rfl⟩ : ∃ w, s = stored w := ⟨_, eq_stored rfl⟩
  rfl

inductive Call where
  | get
  | set (v : Word)
  | cancel
  | reset

/-- One call from the storage `s` to `t`: a run of the body that returns, from any
sender, balance and memory, chosen anew for each call. The bodies only: the check that a call
sends no ether and the decoding of its argument are not part of the step. No body reverts
(`get_returns`, `set_returns`, `cancel_returns`, `reset_returns`), so no step rolls back. -/
inductive Step : Call → Storage Enum → Storage Enum → Prop where
  | get {σ : State Enum []} {o}
      (h : Prog.run ((getRet (Γ := [.val .uint]) .here).enterT σ).st getBody = .ok o) :
      Step .get σ.storage o.st.storage
  | set {σ : State Enum [.val .uint]} {o}
      (h : Prog.run ((CallRet.none (Γ := [])).enterT σ).st setBody = .ok o) :
      Step (.set σ.env.1) σ.storage o.st.storage
  | cancel {σ : State Enum []} {o}
      (h : Prog.run ((CallRet.none (Γ := [])).enterT σ).st cancelBody = .ok o) :
      Step .cancel σ.storage o.st.storage
  | reset {σ : State Enum []} {o}
      (h : Prog.run ((CallRet.none (Γ := [])).enterT σ).st resetBody = .ok o) :
      Step .reset σ.storage o.st.storage

/-- What a call leaves in `status`, from `w`. -/
def Call.next (w : Word) : Call → Word
  | .get => w
  | .set v => v
  | .cancel => uintOfNat 4
  | .reset => uintOfNat 0

/-- The effect of a call, read off its total specification. -/
theorem Step.status {c : Call} {s t : Storage Enum} (h : Step c s t) :
    statusOf t = c.next (statusOf s) := by
  cases h with
  | @get σ _ h =>
    have h' := (ens_of_run (get_total _) h).2
    cases h
    obtain ⟨s, H, hp, e, n, b, t⟩ := σ
    obtain ⟨w, rfl⟩ : ∃ w, s = stored w := ⟨_, eq_stored rfl⟩
    have h' := (read_status _ _).symm.trans h'
    exact Option.some.inj h'
  | set h =>
    have h' := (ens_of_run set_total h).1
    cases h
    have h' := (read_status _ _).symm.trans h'
    exact Option.some.inj h'
  | cancel h =>
    have h' := (ens_of_run cancel_total h).1
    cases h
    have h' := (read_status _ _).symm.trans h'
    exact Option.some.inj h'
  | reset h =>
    have h' := (ens_of_run reset_total h).1
    cases h
    have h' := (read_status _ _).symm.trans h'
    exact Option.some.inj h'

/-- Every call returns from every storage. -/
theorem Step.total (c : Call) (s : Storage Enum) : ∃ t, Step c s t := by
  let σ : State Enum [] := { State.init Enum with storage := s }
  cases c with
  | get => exact ⟨_, .get (σ := σ) (get_returns _ σ).choose_spec⟩
  | set v => exact ⟨_, .set (σ := σ.push (t := .val .uint) v) (set_returns _).choose_spec⟩
  | cancel => exact ⟨_, .cancel (σ := σ) (cancel_returns σ).choose_spec⟩
  | reset => exact ⟨_, .reset (σ := σ) (reset_returns σ).choose_spec⟩

/-- A call is the function `Call.next` on the storage. -/
theorem step_iff {c : Call} {s t : Storage Enum} :
    Step c s t ↔ t = stored (c.next (statusOf s)) := by
  refine ⟨fun h => eq_stored h.status, fun h => ?_⟩
  obtain ⟨u, hu⟩ := Step.total c s
  rwa [h, ← eq_stored hu.status]

/-- A finite sequence of calls. -/
inductive Steps : List Call → Storage Enum → Storage Enum → Prop where
  | nil {s} : Steps [] s s
  | cons {c cs s t u} (h : Step c s t) (rest : Steps cs t u) : Steps (c :: cs) s u

theorem steps_iff {cs : List Call} {s t : Storage Enum} :
    Steps cs s t ↔ t = stored (cs.foldl Call.next (statusOf s)) := by
  induction cs generalizing s with
  | nil => exact ⟨fun h => by cases h; exact eq_stored rfl, fun h => by
      rw [h, List.foldl_nil, stored_statusOf]; exact .nil⟩
  | cons c cs ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | cons h rest => rw [ih.1 rest, h.status]; rfl
    · exact .cons (step_iff.2 rfl) (ih.2 h)

/-! ## `cancel` and `reset` overwrite -/

/-- After any calls, `cancel()` leaves the storage it leaves without them. -/
theorem cancel_overwrites (cs : List Call) {s t : Storage Enum} :
    Steps (cs ++ [.cancel]) s t ↔ Step .cancel s t := by
  rw [steps_iff, step_iff, List.foldl_append]; rfl

/-- After any calls, `reset()` leaves the storage it leaves without them. -/
theorem reset_overwrites (cs : List Call) {s t : Storage Enum} :
    Steps (cs ++ [.reset]) s t ↔ Step .reset s t := by
  rw [steps_iff, step_iff, List.foldl_append]; rfl

/-- `cancel(); cancel();` leaves the same storage as `cancel();`. -/
theorem cancel_idempotent {s t : Storage Enum} :
    Steps [.cancel, .cancel] s t ↔ Step .cancel s t := cancel_overwrites [.cancel]

/-- `reset(); reset();` leaves the same storage as `reset();`. -/
theorem reset_idempotent {s t : Storage Enum} :
    Steps [.reset, .reset] s t ↔ Step .reset s t := reset_overwrites [.reset]

/-! ## The values of `status` -/

/-- Every argument of `set` is a member of `Status`. -/
def Bounded (cs : List Call) : Prop := ∀ v, Call.set v ∈ cs → v.1 ≤ 4

theorem foldl_le {cs : List Call} {w : Word} (hw : w.1 ≤ 4) (h : Bounded cs) :
    (cs.foldl Call.next w).1 ≤ 4 := by
  induction cs generalizing w with
  | nil => exact hw
  | cons c cs ih =>
    refine ih ?_ fun v hv => h v (.tail _ hv)
    cases c with
    | get => exact hw
    | set v => exact h v (.head _)
    | cancel => exact show (uintOfNat 4).1 ≤ 4 by decide
    | reset => exact show (uintOfNat 0).1 ≤ 4 by decide

/-- **With arguments at most `4`, `status` takes exactly the values `0 … 4`.** -/
theorem bounded_range (w : Word) :
    (∃ cs t, Bounded cs ∧ Steps cs (Storage.init Enum) t ∧ statusOf t = w) ↔ w.1 ≤ 4 := by
  refine ⟨fun ⟨cs, t, hb, hs, hw⟩ => ?_, fun h => ⟨[.set w], stored w, ?_, steps_iff.2 rfl, rfl⟩⟩
  · rw [← hw, steps_iff.1 hs]
    exact foldl_le (by decide) hb
  · intro v hv
    cases List.mem_singleton.1 hv
    exact h

/-- **Without the condition `status` takes every value a word has.** -/
theorem unbounded_range (w : Word) :
    ∃ cs t, Steps cs (Storage.init Enum) t ∧ statusOf t = w :=
  ⟨[.set w], stored w, steps_iff.2 rfl, rfl⟩

/-! ## Control: a `status` above `4` -/

/-- `set(5)` from the initial storage reaches the word `5`, no member of `Status`. -/
theorem five_reached : Steps [.set (uintOfNat 5)] (Storage.init Enum) (stored (uintOfNat 5)) ∧
    ¬ (statusOf (stored (uintOfNat 5))).1 ≤ 4 := ⟨steps_iff.2 rfl, by decide⟩

/-- `get()` returns `status` as it is stored, a member of `Status` or not. -/
theorem get_result {Γ : Ctx} {i : Idx Γ (.val .uint)} {σ : State Enum []} {o}
    (h : Prog.run ((getRet i).enterT σ).st getBody = .ok o) : o.st.env.1 = statusOf σ.storage := by
  have h' := (ens_of_run (get_total i) h).1
  cases h
  have h' := h'.trans (read_status _ _)
  exact Option.some.inj h'

/-- There `get()` returns `5`. -/
theorem get_five {σ : State Enum []} (hσ : σ.storage = stored (uintOfNat 5)) :
    ∃ o, Prog.run ((getRet (Γ := [.val .uint]) .here).enterT σ).st getBody = .ok o ∧
      o.st.env.1 = uintOfNat 5 :=
  let ⟨o, h⟩ := get_returns _ σ
  ⟨o, h, (get_result h).trans (congrArg statusOf hσ)⟩

/-- The same at the diamond, by `get`'s total specification. -/
theorem get_five_diamond : ⊨ᶠ dl!{ status == 5 → ⟨ s = get(); ⟩ s == 5 } := by
  total_contract .nonpayable (get_total _) <;> (sol_symex; sol_close)

/-! ## Axioms

The four total specifications are used by `bounded_range`. -/

/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.get_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_requires
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.set_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_get
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.set_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_cancel
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.set_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_reset
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.set_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_requires
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.five_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms five_reached
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.cancel_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_idempotent
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.reset_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reset_idempotent
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.bounded_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_range
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.unbounded_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unbounded_range
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.get_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_five
/-- info: 'Solidity.Examples.TotalSpecs.EnumStatus.get_five_diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_five_diamond

end Solidity.Examples.TotalSpecs.EnumStatus
