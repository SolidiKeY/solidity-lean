import Solidity.Examples.Benchmark.Governance.Ownable2Step
import Solidity.Examples.TotalSpecs.Benchmarks
import Solidity.Taclets.Loops.LoopRun

/-! Total specifications of the public functions of OpenZeppelin's `Ownable2Step`
(`Examples/Benchmark/Governance/Ownable2Step.lean`): the guarded ones return exactly for
their caller (the owner, or the nominee) and revert for every other one, the two views
always return (at the diamond, exhaustion aside).  Each `ensures` with its frame gives
both state variables. -/

namespace Solidity.Examples.TotalSpecs.Ownable2Step

open Solidity.Examples.Benchmark.Governance.Ownable2Step
open scoped Scoped
local instance : InContract := ⟨Ownable2Step⟩

/-! ## The revert half from the guard

`TotalSpec.ofValid'` asks that every statement of the body halts only by a
revert (`Prog.revOnly`), which leaves out storage assignments,
declarations, `delete` and calls.  Here only the statements up to the `require` are asked. -/

section Guard

variable {C : Contract} {Γ rs Γ' ps Γf Γg Γ₁ : Ctx}

/-- The empty program does not halt, so a halt of it is one of any `P`. -/
theorem halt_nil {P : Prog C Γ Γf} (σ : State C Γ) (e : THalt)
    (he : Prog.run σ (.nil : Prog C Γ Γ) = .error e) : Prog.run σ P = .error e := by
  rw [Prog.run_nil] at he
  cases he

/-- A declaration `T x = e;` halts only by a revert. -/
theorem declLocal_revertOnly {p : PrimTy} (x : Var) (v : Val C Γ p) (σ : State C Γ) :
    (Stmt.run σ (.declLocal p x (some v))).RevertOnly :=
  (Val.evalT_revertOnly σ v).bind fun _ => TRes.RevertOnly.ok _

/-- A sequence halts only by a revert if its first statement and its rest do. -/
theorem run_cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γf}
    (hs : ∀ σ, (s.run σ).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  cases h : s.run σ with
  | ok o => rw [Prog.run_cons_ok h]; exact (hP o.st).map' _
  | error e =>
    rw [Taclets.LoopRun.run_cons_error h]
    cases hs σ e h
    exact fun _ he => by cases he; rfl

/-- A halt of `s; G` is one of `s; P`, if a halt of `G` is one of `P`. -/
theorem halt_cons {s : Stmt C Γ Γ₁} {G : Prog C Γ₁ Γg} {P : Prog C Γ₁ Γf}
    (h : ∀ σ e, Prog.run σ G = .error e → Prog.run σ P = .error e) (σ : State C Γ) (e : THalt)
    (he : Prog.run σ (.cons s G) = .error e) : Prog.run σ (.cons s P) = .error e := by
  cases hs : s.run σ with
  | error e' => rw [Taclets.LoopRun.run_cons_error hs] at he ⊢; cases he; rfl
  | ok o =>
    rw [Prog.run_cons_ok hs] at he ⊢
    cases hg : G.run o.st with
    | ok _ => rw [hg] at he; cases he
    | error e' => rw [hg] at he; rw [h _ _ hg]; cases he; rfl

/-- **The revert half from a guard** `G` the body starts with (`hP`), which
halts only by a revert: `¬requires → [ T r; { G } ] false`. -/
theorem revertSpec_ofGuard {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} (G : Prog C (rs ++ ps) Γg)
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret G (.not req) .ff .box)))
    (hG : ∀ σ, (Prog.run σ G).RevertOnly)
    (hP : ∀ σ e, Prog.run σ G = .error e → Prog.run σ body = .error e) :
    RevertSpec ret body req := by
  intro σ hn
  have h' := FunContract.ofValid' hr σ hn
  have hr := hG (ret.enterT σ).st
  have hP := hP (ret.enterT σ).st
  revert h' hr hP
  cases Prog.run (ret.enterT σ).st G with
  | ok o => exact fun h' _ _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr hP => ⟨e, hP e rfl, .inl (hr e rfl)⟩

end Guard

/-! ## The specifications -/

def transferCall : Fml Ownable2Step [] := dl!{ [ transferOwnership(n); ] true }
def renounceCall : Fml Ownable2Step [] := dl!{ [ renounceOwnership(); ] true }
def acceptCall : Fml Ownable2Step [] := dl!{ [ acceptOwnership(); ] true }
def ownerCall : Fml Ownable2Step [] := dl!{ [ r = owner(); ] true }
def pendingCall : Fml Ownable2Step [] := dl!{ [ r = pendingOwner(); ] true }

/-- `requires msg.sender == currentOwner; ensures pending == newOwner;
assignable pending;`, a revert otherwise, of `function transferOwnership(address
newOwner) public onlyOwner { pending = newOwner; }`, for a call in any context `Γ`. -/
theorem transferOwnership_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 transferCall)
      cdlIn![uint se1]{ msg.sender == currentOwner }
      cdlIn![uint se1, old, oldNet]{ find(storage, pending) = se1 }
      cdlIn![uint se1, old, oldNet]{ find(storage, currentOwner) = find(old, currentOwner) } := by
  let args : Args Ownable2Step Γ [.val .uint] :=
    .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
  refine ⟨FunContract.ofValid' (args := args) ?_,
    revertSpec_ofGuard (args := args) (.cons _ .nil) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons halt_nil)⟩ <;>
    (sol_symex; sol_close)

/-- `requires msg.sender == currentOwner; ensures currentOwner == 0 && pending == 0;`,
a revert otherwise, of `function renounceOwnership() public onlyOwner {
_transferOwnership(0); }`. -/
theorem renounceOwnership_total :
    TotalSpec (call_part% 1 renounceCall) (call_part% 2 renounceCall)
      cdlIn![]{ msg.sender == currentOwner }
      cdlIn![old, oldNet]{ find(storage, currentOwner) = 0 ∧ find(storage, pending) = 0 }
      cdlIn![old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 renounceCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 renounceCall) (.cons _ .nil) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons halt_nil)⟩ <;>
    (sol_symex; sol_close)

/-- `requires msg.sender == pending; ensures currentOwner == msg.sender && pending == 0;`,
a revert otherwise, of `function acceptOwnership() public { address sender = msg.sender;
require(pending == sender); _transferOwnership(sender); }`. -/
theorem acceptOwnership_total :
    TotalSpec (call_part% 1 acceptCall) (call_part% 2 acceptCall)
      cdlIn![]{ msg.sender == pending }
      cdlIn![old, oldNet]{ find(storage, currentOwner) = msg.sender ∧ find(storage, pending) = 0 }
      cdlIn![old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 acceptCall) ?_,
    revertSpec_ofGuard (args := call_part% 0 acceptCall) (.cons _ (.cons _ .nil)) ?_
      (run_cons_revertOnly (declLocal_revertOnly _ _) fun σ => Prog.run_revertOnly _ rfl σ)
      (halt_cons (halt_cons halt_nil))⟩ <;>
    (sol_symex; sol_close)

/-- `requires true; ensures \result == currentOwner; assignable \nothing;` of
`function owner() public view returns (address) { return currentOwner; }`. -/
theorem owner_total :
    TotalSpec (call_part% 1 ownerCall) (call_part% 2 ownerCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = find(storage, currentOwner) }
      cdlIn![old, oldNet, uint res]{
        find(storage, currentOwner) = find(old, currentOwner) ∧
          find(storage, pending) = find(old, pending) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 ownerCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires true; ensures \result == pending; assignable \nothing;` of
`function pendingOwner() public view returns (address) { return pending; }`. -/
theorem pendingOwner_total :
    TotalSpec (call_part% 1 pendingCall) (call_part% 2 pendingCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = find(storage, pending) }
      cdlIn![old, oldNet, uint res]{
        find(storage, currentOwner) = find(old, currentOwner) ∧
          find(storage, pending) = find(old, pending) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 pendingCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## Nominating -/

/-- `msg.sender == currentOwner → ⟨ transferOwnership(n); ⟩ (pending == n &&
currentOwner == msg.sender)`: a nomination by the owner returns, by
`transferOwnership_total` at the diamond. -/
theorem nominateReturns : ⊨ᶠ dl!{ msg.sender == currentOwner →
    ⟨ transferOwnership(n); ⟩ (pending == n && currentOwner == msg.sender) } := by
  total_contract .nonpayable transferOwnership_total
  all_goals (sol_symex; sol_close)

/-- `o == currentOwner → [ transferOwnership(n); ] (pending == n && currentOwner == o)`,
by `transferOwnership_total` at the box: nothing is asked of `msg.sender`, since
`transferOwnership` reverts for any caller but the owner. -/
theorem nominateBox : ⊨ᶠ dl!{ o == currentOwner →
    [ transferOwnership(n); ] (pending == n && currentOwner == o) } := by
  total_contract .nonpayable transferOwnership_total
  all_goals (sol_symex; sol_close)

/-! ## Accepting -/

/-- `msg.sender == pending → ⟨ acceptOwnership(); ⟩ (currentOwner == msg.sender &&
pending == 0)`: the nominee's call returns, by `acceptOwnership_total`. -/
theorem acceptReturns : ⊨ᶠ dl!{ msg.sender == pending →
    ⟨ acceptOwnership(); ⟩ (currentOwner == msg.sender && pending == 0) } := by
  total_contract .nonpayable acceptOwnership_total
  all_goals (sol_symex; sol_close)

/-- `acceptOwnership();` reverts from every state where the caller is not
the nominee. -/
theorem acceptReverts (σ : State Ownable2Step [])
    (h : ¬ holds σ cdlIn![]{ msg.sender == pending }) :
    ∃ e, Stmt.run σ (.call "acceptOwnership" (call_part% 0 acceptCall) (call_part% 1 acceptCall)
      (call_part% 2 acceptCall)) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) :=
  acceptOwnership_total.revert.call_reverts _ rfl h

/-- `msg.sender == 1 → ⟨ currentOwner -= currentOwner; pending -= pending;
pending += msg.sender; ⟩ …`: a state is reached whose nominee, not its
owner, is the caller. -/
theorem toNominee : ⊨ᶠ dl!{ msg.sender == 1 →
    ⟨ currentOwner -= currentOwner; pending -= pending; pending += msg.sender; ⟩
      (msg.sender == pending && msg.sender != currentOwner) } := by
  sol_symex; sol_close

/-- Some state's caller is the nominee and not the owner. -/
theorem exists_nominee : ∃ τ : State Ownable2Step [],
    holds τ cdlIn![]{ msg.sender == pending } ∧ ¬ holds τ cdlIn![]{ msg.sender == currentOwner } :=
  Benchmarks.AlwaysReverts.exists_of_diamond rfl
    { State.init Ownable2Step with tx := { msgSender := ⟨1, by decide⟩ } } (toNominee _ rfl)

/-- Control: `requires msg.sender == currentOwner`, the owner in place of the
nominee, is not a total specification of `acceptOwnership`, whatever it
ensures: a nominee who is not the owner is not reverted. -/
theorem acceptOwnership_not_owner {ens frame : Fml Ownable2Step (Olds ++ [])} :
    ¬ TotalSpec (call_part% 1 acceptCall) (call_part% 2 acceptCall)
      cdlIn![]{ msg.sender == currentOwner } ens frame := by
  intro h
  obtain ⟨τ, hp, ho⟩ := exists_nominee
  exact TotalSpec.not_of_reverts τ hp (h.revert τ ho) acceptOwnership_total

-- Every specification, use and control rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``transferOwnership_total, ``renounceOwnership_total, ``acceptOwnership_total,
      ``owner_total, ``pendingOwner_total, ``nominateReturns, ``nominateBox, ``acceptReturns,
      ``acceptReverts, ``exists_nominee, ``acceptOwnership_not_owner] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.Ownable2Step
