import Solidity.Examples.Stress.ERC1967Proxy
import Solidity.Evm.Layout
import Solidity.ERC7201
import Solidity.Frontend.SolcJson.Havoc

/-!
# Who changes the implementation, and where it is stored

`only_admin_changes_implementation` is about runs (`Prog.runSt`, the state a run ends in) of the imported body of each
external function of the model, from any state and for any arguments, any `data` included.

`layout_avoids_slots` is about the original's own state variables: no word they occupy, however deep in
the mapping, is one of the two ERC-1967 slots. A mapping entry is a hash in `Evm.Slot`, so it is
distinct from a fixed word by construction; that Keccak has no such collision is not proved.

What this does **not** say: in the original, `fallback`, `receive` and the setup call run foreign
code on the proxy's storage, and that code can write the slot for any caller. `delegatecall_may_write`
records it for the importer's planned over-approximation of such a call. The proxy's `_pendingAdmin`,
`_frozen`, `_upgradeCount` and `_approved` are in slots 0 to 2, where an implementation keeps its own first
variables: `layout_avoids_slots` does not rule out **that** collision, a real defect of this contract. An
implementation that lets a caller write its slot 0 lets the caller become the pending admin.
-/

namespace Solidity.Examples.Stress.ERC1967Proxy.ContractWide

open Solidity Solidity.Frontend
open scoped Scoped
set_option Elab.async false

abbrev C : Contract := Model.ERC1967Proxy
local instance : InContract := ⟨C⟩
abbrev Word : Type := PrimTy.uint.Denote

/-- `_implementation`, the model's stand-in for the word at `IMPLEMENTATION_SLOT`. -/
def implementationOf (s : Storage C) : Word := s.obs.word (.ref (.ofRoot "_implementation" rfl))
/-- `_admin`, the model's stand-in for the word at `ADMIN_SLOT`. -/
def adminOf (s : Storage C) : Word := s.obs.word (.ref (.ofRoot "_admin" rfl))

/-! ## Runs of a sequence and of a call -/

section
variable {Γ Γ' Γ₁ Γ₂ Γ₃ : Ctx}

/-- `msg.sender != _admin → [ P ] false`. -/
abbrev adminOnly (P : Prog C Γ Γ') : Fml C Γ :=
  .imp (.not (.eq (.app0 (.env .msgSender))
      (.app2 .find (.app0 .storage) (.app0 (.root (T := .prim .uint) "_admin" rfl)))))
    (.modal .box P .nil (.not .tt))

theorem admin_of_run {P : Prog C Γ Γ'} {σ : State C Γ} (h : holds σ (adminOnly P)) {τ : State C Γ'}
    (hr : Prog.runSt σ P = .ok τ) : σ.tx.msgSender = adminOf σ.storage := by
  refine Classical.byContradiction fun hn => ?_
  have hf := (holds_modal_iff ..).1 (h fun e => hn (Option.some.inj e))
  rw [hr] at hf
  exact hf.1 trivial

/-- A run that returns also returns when cut after its third statement. -/
theorem run_first_three {σ : State C Γ} {s : Stmt C Γ Γ₁} {t : Stmt C Γ₁ Γ₂} {u : Stmt C Γ₂ Γ₃}
    {P : Prog C Γ₃ Γ'} {τ : State C Γ'} (h : Prog.runSt σ (.cons s (.cons t (.cons u P))) = .ok τ) :
    ∃ τ', Prog.runSt σ (.cons s (.cons t (.cons u .nil))) = .ok τ' := by
  simp only [Prog.runSt_cons] at h ⊢
  obtain ⟨_, h₁, h⟩ := tbind_ok_inv h
  obtain ⟨_, h₂, h⟩ := tbind_ok_inv h
  obtain ⟨τ₃, h₃, _⟩ := tbind_ok_inv h
  exact ⟨τ₃, by simp only [h₁, h₂, h₃, Except.bind, Prog.runSt_nil]⟩

theorem run_call {ps rs Γf : Ctx} {σ : State C Γ} {n : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {τ : State C Γ'} (h : Stmt.runSt σ (.call n args ret body) = .ok τ) :
    ∃ a τ', Prog.runSt (ret.enterT (σ.withEnv a)).st body = .ok τ' := by
  obtain ⟨_, h, _⟩ := tbind_ok_inv (x := Stmt.run σ _) (f := fun o => .ok o.st) h
  obtain ⟨a, _, h⟩ := tbind_ok_inv (x := args.evalT σ) h
  obtain ⟨o, h, _⟩ := tbind_ok_inv h
  exact ⟨a, o.st, congrArg (Except.map _) h⟩

theorem view_run {P : Prog C Γ Γ'} (hw : Prog.within .view P = true) {σ : State C Γ} {τ : State C Γ'}
    (h : Prog.runSt σ P = .ok τ) : τ.storage = σ.storage := by
  obtain ⟨o, hr, e⟩ := tbind_ok_inv (x := Prog.run σ P) (f := fun o => .ok o.st) h
  cases e
  exact ((Prog.run_frame P hw 0 hr).1.keeps (by decide)).1
end

/-! ## The admin's functions return for no one else -/

theorem proposeAdmin_adminOnly : ⊢ (.all (.user "newAdmin") .uint (adminOnly Model.ERC1967Proxy.proposeAdmin) : Fml C []) := by
  delta Model.ERC1967Proxy.proposeAdmin; sol_auto
theorem setApproval_adminOnly :
    ⊢ (.all (.user "implementation_") .uint (.all (.user "approved") .bool
      (adminOnly Model.ERC1967Proxy.setApproval)) : Fml C []) := by
  delta Model.ERC1967Proxy.setApproval; sol_auto
theorem freezeUpgrades_adminOnly : ⊢ (adminOnly Model.ERC1967Proxy.freezeUpgrades : Fml C []) := by
  delta Model.ERC1967Proxy.freezeUpgrades; sol_auto
theorem upgradeTo_adminOnly :
    ⊢ (.all (.user "newImplementation") .uint (adminOnly Model.ERC1967Proxy.upgradeTo) : Fml C []) := by
  delta Model.ERC1967Proxy.upgradeTo; sol_auto

/-- The first three statements of `upgradeToAndCall`'s body: `onlyAdmin`. -/
abbrev guard : Prog C [.mem (.array (.prim .uint)), .val .uint]
    [.val .uint, .mem (.array (.prim .uint)), .val .uint] :=
  .cons (.declLocal .uint (.fresh "se" 5) none)
  (.cons (.call "_getAdmin" .nil (.val .uint (.fresh "se" 6) (some .here))
      (.cons (.assignLocal .here (.read (.root "_admin" rfl))) .nil))
  (.cons (.ite (.binop .neB rfl rfl (.simple (.env .msgSender rfl)) (.simple (.local .here)))
      (.cons (.declLocal .uint (.fresh "se" 7) (some (.simple (.env .msgSender rfl)))) (.cons .revert .nil))
      .nil) .nil))

theorem guard_adminOnly : ⊢ (.all (.user "newImplementation") .uint
    (.bind .box (.user "data") (.mem (.array (.prim .uint))) (adminOnly guard)) : Fml C []) := by sol_auto

/-- The closer does not reach the end of this body when `data` is arbitrary (`Limits.lean`), so
the run is followed by hand to the end of `onlyAdmin`. -/
theorem upgradeToAndCall_admin (σ : State C [.mem (.array (.prim .uint)), .val .uint]) (τ)
    (h : Prog.runSt σ Model.ERC1967Proxy.upgradeToAndCall = .ok τ) :
    σ.tx.msgSender = adminOf σ.storage := by
  obtain ⟨_, _, h⟩ := tbind_ok_inv ((Prog.runSt_declLocal_cons ..).symm.trans h)
  obtain ⟨_, _, h⟩ := tbind_ok_inv ((Prog.runSt_declMem_cons ..).symm.trans h)
  obtain ⟨_, h, _⟩ := tbind_ok_inv ((Prog.runSt_cons ..).symm.trans h)
  obtain ⟨a, _, h⟩ := run_call h
  obtain ⟨_, h⟩ := run_first_three h
  have g := admin_of_run (guard_adminOnly.fmlValid { σ with env := () } a.2.1 a.1) h
  exact g

theorem acceptAdmin_keeps_formula :
    ⊢ dl!{ i0 == _implementation → [ acceptAdmin(); ] _implementation == i0 } := by sol_auto

theorem acceptAdmin_keeps (σ : State C []) (τ) (h : Prog.runSt σ Model.ERC1967Proxy.acceptAdmin = .ok τ) :
    implementationOf τ.storage = implementationOf σ.storage := by
  let σ' : State C [.val .uint] := σ.push (t := .val .uint) (implementationOf σ.storage)
  have k := (holds_modal_iff ..).1 (acceptAdmin_keeps_formula.fmlValid σ (implementationOf σ.storage) rfl)
  obtain ⟨o, hr, e⟩ := tbind_ok_inv (x := Prog.run σ _) (f := fun o => .ok o.st) h
  cases e
  have hc : Stmt.runSt σ' (.call "acceptAdmin" .nil .none Model.ERC1967Proxy.acceptAdmin) =
      .ok (o.st.withEnv σ'.env) := by
    show (do let o ← Model.ERC1967Proxy.acceptAdmin.runR σ; _ : TRes _).map _ = _
    rw [show Model.ERC1967Proxy.acceptAdmin.runR σ = .ok o from hr]
    rfl
  erw [Prog.runSt_cons, hc] at k
  exact Option.some.inj k.1

/-! ## The contract-wide property -/

/-- An external function: its name, parameters, final locals and imported body. -/
abbrev Entry : Type := String × (Γ : Ctx) × (Δ : Ctx) × Prog C Γ Δ

open Model in
noncomputable def externals : List Entry :=
  [("implementation", ⟨_, _, ERC1967Proxy.implementation⟩), ("admin", ⟨_, _, ERC1967Proxy.admin⟩),
   ("pendingAdmin", ⟨_, _, ERC1967Proxy.pendingAdmin⟩), ("upgradeCount", ⟨_, _, ERC1967Proxy.upgradeCount⟩),
   ("frozen", ⟨_, _, ERC1967Proxy.frozen⟩), ("isApproved", ⟨_, _, ERC1967Proxy.isApproved⟩),
   ("proposeAdmin", ⟨_, _, ERC1967Proxy.proposeAdmin⟩), ("acceptAdmin", ⟨_, _, ERC1967Proxy.acceptAdmin⟩),
   ("setApproval", ⟨_, _, ERC1967Proxy.setApproval⟩), ("freezeUpgrades", ⟨_, _, ERC1967Proxy.freezeUpgrades⟩),
   ("upgradeTo", ⟨_, _, ERC1967Proxy.upgradeTo⟩), ("upgradeToAndCall", ⟨_, _, ERC1967Proxy.upgradeToAndCall⟩)]

/-- The names are every non-internal function the importer reports, but the constructor. That each name
is beside its own body is by inspection. -/
theorem externals_complete : externals.map (·.1) =
    ((Model.ERC1967Proxy.report.filter (·.tag != .internal)).map (·.name)).erase "constructor" := by
  decide +kernel

/-- **Only the admin changes the implementation.** If a call of an external function returns
and `_implementation` differs, the caller was the admin before the call. -/
theorem only_admin_changes_implementation :
    ∀ e ∈ externals, ∀ (σ : State C e.2.1) (τ : State C e.2.2.1), Prog.runSt σ e.2.2.2 = .ok τ →
      implementationOf τ.storage ≠ implementationOf σ.storage →
      σ.tx.msgSender = adminOf σ.storage := by
  unfold externals
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro σ τ h hne
  case refine_7 => exact admin_of_run (proposeAdmin_adminOnly.fmlValid { σ with env := () } σ.env.1) h
  case refine_8 => exact absurd (acceptAdmin_keeps σ τ h) hne
  case refine_9 =>
    exact admin_of_run (setApproval_adminOnly.fmlValid { σ with env := () } σ.env.2.1 σ.env.1) h
  case refine_10 => exact admin_of_run (freezeUpgrades_adminOnly.fmlValid σ) h
  case refine_11 => exact admin_of_run (upgradeTo_adminOnly.fmlValid { σ with env := () } σ.env.1) h
  case refine_12 => exact upgradeToAndCall_admin σ τ h
  all_goals exact absurd (congrArg implementationOf (view_run (by rfl) h)) hne

/-! ### Closed runs of an upgrade

Admin `5` deploys with implementation `8`, approves `7` and calls `upgradeTo(7)`, in a transaction where
address `7` answers `proxiableUUID()` as `answer` says. -/

def w (n : Nat) : Word := uintOfNat n
def IMPLEMENTATION_SLOT : Nat := 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc
def ADMIN_SLOT : Nat := 0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103

noncomputable def ready (answer : Semantics.ExtResult) : TRes (State C [.val .uint]) := do
  let start : State C [] :=
    { State.init C with tx := { msgSender := w 5, ext := [(⟨w 7, "proxiableUUID", []⟩, answer)] } }
  let σ ← Prog.runSt (start.withEnv (Δ := [.val .uint, .val .uint]) (w 5, (w 8, ()))) Model.ERC1967Proxy.constructor
  let τ ← Prog.runSt (σ.withEnv (Δ := [.val .bool, .val .uint]) (true, (w 7, ()))) Model.ERC1967Proxy.setApproval
  pure (τ.withEnv (w 7, ()))

/-- The property is not vacuous: with the ERC-1967 slot as the answer the implementation goes from `8` to `7`. -/
theorem admin_upgrades :
    (ready (.ok [w IMPLEMENTATION_SLOT])).toOption.map (implementationOf ·.storage) = some (w 8) ∧
    ((ready (.ok [w IMPLEMENTATION_SLOT])).bind (Prog.runSt · Model.ERC1967Proxy.upgradeTo)).toOption.map
      (implementationOf ·.storage) = some (w 7) := by decide +kernel

/-- `upgradeTo` cannot be promised to return to the admin of an unfrozen proxy, even for an approved
address: it does not return when the address answers another UUID, or its call fails. -/
theorem upgradeTo_checks_uuid : ∀ answer ∈ [.ok [w 1], .error []],
    (ready answer).toOption.isSome = true ∧
    ((ready answer).bind (Prog.runSt · Model.ERC1967Proxy.upgradeTo)).toOption.isNone = true := by
  decide +kernel

/-! ## The layout of the original -/

/-- The constants are one less than the hashes of `eip1967.proxy.implementation` and `….admin`. -/
theorem implementation_slot_eq : Keccak.keccak256Nat [101, 105, 112, 49, 57, 54, 55, 46, 112, 114, 111, 120, 121, 46,
    105, 109, 112, 108, 101, 109, 101, 110, 116, 97, 116, 105, 111, 110] =
    IMPLEMENTATION_SLOT + 1 := by decide +kernel
theorem admin_slot_eq : Keccak.keccak256Nat [101, 105, 112, 49, 57, 54, 55, 46, 112,
    114, 111, 120, 121, 46, 97, 100, 109, 105, 110] =
    ADMIN_SLOT + 1 := by decide +kernel

open Evm in
theorem desc_root {n : Nat} {y : Slot} (h : Desc (.root n) y) : y = .root n := by cases h; rfl

open Evm in
/-- **No collision.** No storage word of a state variable of the original is an ERC-1967 slot. The
model of the layout gives each variable its own word; solc packs the first two into one, which
only lowers the numbers. -/
theorem layout_avoids_slots {r : Name} {T : Ty} (h : (r, T) ∈ Original.ERC1967Proxy.vars) {x : Slot}
    (hx : Occ T (rootSlot Original.ERC1967Proxy r) x) :
    x ≠ .root IMPLEMENTATION_SLOT ∧ x ≠ .root ADMIN_SLOT := by
  have hd : ∀ v ∈ Original.ERC1967Proxy.vars,
      offsetIn Original.ERC1967Proxy.vars v.1 + size v.2 ≤ 4 := by decide
  have hb := hd _ h
  obtain ⟨o, ho, hdesc⟩ := occ_desc hx
  simp only [rootSlot, Slot.add] at hdesc
  constructor <;> (rintro rfl; have e := Slot.root.inj (desc_root hdesc))
  all_goals simp only [IMPLEMENTATION_SLOT, ADMIN_SLOT] at *; omega

/-! ## What a delegatecall could do -/

open Frontend.Havoc in
/-- Read as a hole that may write storage, a delegatecall made by any caller can leave any word as the
implementation. This is a fact about the over-approximation, not about a given implementation: the
property above has no version for the original's `fallback` without assumptions on the foreign code. -/
theorem delegatecall_may_write (σ : State C []) (v : Word) :
    ∃ o, HProg.Runs havoc (.hole .external (.call false [])) σ (.ok o) ∧ o.st.tx = σ.tx ∧
      implementationOf o.st.storage = v := by
  have h : Semantics.lookupBy "_implementation" C.vars = some (.prim .uint) := rfl
  refine ⟨⟨σ.havoc (SFields.set σ.storage h (.prim v)) σ.net σ.selfBalance, List.prefix_refl _⟩,
    HProg.Runs.hole (Footprint.leaves_havoc (.call false []) rfl rfl σ _ _ _), rfl, ?_⟩
  show ((SFields.get (SFields.set σ.storage h (.prim v)) h).obs.word .nil : Word) = v
  rw [SFields.get_set_same]; rfl

/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.ContractWide.only_admin_changes_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms only_admin_changes_implementation
/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.ContractWide.layout_avoids_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms layout_avoids_slots
/-- info: 'Solidity.Examples.Stress.ERC1967Proxy.ContractWide.admin_upgrades' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms admin_upgrades
end Solidity.Examples.Stress.ERC1967Proxy.ContractWide
