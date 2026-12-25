import Solidity.Calculus.LoopFrames.Keeps
import Solidity.Calculus.LoopFrames.Programs

/-!
# Mutation kills: frames of loops

Each theorem states a property of a definition of `Calculus/LoopFrames/` that fails under
a one-change mutant of it.  Either every module naming the definition still checked under
the mutant, or only proof scripts broke, whose statements do not refute it: they allow a
comparison that answers `false` too often, a local not known, a footprint of `none`, and a
weaker `FObj.Is`, `KeptSt` or `Keeps`.  The docstrings name the change.
-/

namespace Solidity.Examples.MutationKills.LoopFrames

open Solidity Solidity.LoopFrames

variable {C : Contract} {Γ₀ Γ Δ : Ctx}

/-! ## A location covers itself, and what is below it -/

/-- A value reads as itself.  Mutants: two locals, or two environment values, are never
`same`. -/
theorem same_refl {p : PrimTy} (v : Simple C Γ p) : Simple.same v v = true := by
  cases v <;> simp [Simple.same]

/-- Mutant: `[i]` of an array does not cover `[i]`. -/
theorem step_covers_refl (a : FStep C Γ) : a.covers a = true := by
  cases a <;> simp [FStep.covers, same_refl]

/-- What a location covers, it covers with more steps below.  Mutant: `coversSteps [] q`
only for `q = []`. -/
theorem coversSteps_append (p q : List (FStep C Γ)) : coversSteps p (p ++ q) = true := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [coversSteps, step_covers_refl, ih]

/-- `[i]` of a memory array covers `[i]`.  Mutant: it covers no index read. -/
theorem key_covers_refl {p : PrimTy} (i : FKey C Γ p) : i.covers i = true := by
  cases i <;> simp [FKey.covers, same_refl]

/-- `p.balance` covers `p.balance`.  Mutant: a member covers no member. -/
theorem slot_covers_refl {R : RefTy} (s : FSlot C Γ R) : s.covers s = true := by
  cases s <;> simp [FSlot.covers, key_covers_refl]

/-! ## Locations that are apart -/

/-- `m[true]` and `m[false]` are two entries.  Mutant: Boolean keys never differ. -/
theorem differ_bool (a : Bool) : Simple.differ (C := C) (Γ := Γ) (.bool a) (.bool !a) = true := by
  cases a <;> rfl

/-- `xs[n]` of a storage array `uint[] storage xs`. -/
abbrev elem (n : Int) (h : PrimTy.uint.inRange n = true) :
    FLoc Ledgers [.alias (.array (.prim .uint))] (.prim .uint) :=
  .index (.arr .dyn) (.alias .here) (.at (.lit n h))

/-- `xs[0]` and `xs[1]` are apart.  Mutant: array indexes in storage never part. -/
theorem elem_apart : (elem 0 rfl).apart (elem 1 rfl) = true := by decide

/-- The same in memory.  Mutant: array indexes in memory never part. -/
theorem mem_elem_apart : FMem.apart (C := Ledgers) (Γ := MemΓ)
    ⟨_, .at xsI, .index .dyn (.at (.lit 0 rfl))⟩ ⟨_, .at xsI, .index .dyn (.at (.lit 1 rfl))⟩ =
      true := by decide

/-- `accounts[key]` -/
abbrev entry (key : FKey Ledgers Γ .uint) : FLoc Ledgers Γ (.ref accTy) :=
  .index .map (.root "accounts" rfl) key

/-- A write to `accounts[0]` keeps the shape of `accounts[1]`.  Mutant: `belowSteps`
forgets that two steps part. -/
theorem entry_strictlyBelow : (entry (Γ := Γ) (.at (.lit 0 rfl))).strictlyBelow
    (entry (Γ := Γ) (.at (.lit 1 rfl))) = true := rfl

/-- No alias points to a state variable of a value type.  Mutant: `FBase.apart` answers
`false` for a variable and an alias. -/
theorem prim_apart_alias {r : Name} {p : PrimTy} (h : C.rootType r = some (.prim p)) {R : RefTy}
    (i : Idx Γ (.alias R)) : (FLoc.root r h).apart (.alias i) = true := by
  simp [FLoc.apart, FLoc.base, FBase.apart, primRoot, h]

/-! ## What is known of the locals -/

/-- An assignment to `i` leaves what is known of `j`.  Mutant: `AEnv.set` forgets the
other locals of the type. -/
theorem set_other {t : LTy} (ρ : AEnv C Γ₀ Γ) (i j : Idx Γ t) (x : AVal C Γ₀ t)
    (h : i.toNat ≠ j.toNat) : ρ.set i x t j = ρ t j := by
  simp [AEnv.set, h]

/-! ## Bodies whose writes have a name -/

/-- `accounts[msg.value].balance = 0;` writes that entry's `balance`.  Mutant: `absSimple` does not
know `msg.value`. -/
theorem admits_env : Prog.admits (C := Ledgers) (Γ := AliasΓ)
    (.cons (.assign (.field (.loc (.index .map (.loc (.root "accounts" rfl))
      (.simple (.env .msgValue rfl)))) "balance" rfl) (.val (num 0))) .nil)
    { store := [⟨_, .field (entry (.at (.env .msgValue rfl))) "balance" rfl⟩] } = true := by
  decide

/-- `uint[] memory zs = xs; zs[0] = 0;` writes `xs[0]`.  Mutant: `absMPath` loses the
object of a memory alias. -/
theorem admits_memAlias : Prog.admits (C := Ledgers) (Γ := MemΓ)
    (.cons (.declMem (.array (.prim .uint)) (.user "zs") (some (.alias (.var xsI rfl))) rfl rfl)
    (.cons (.assignMem (.index .dyn (.var .here rfl) (num 0)) (.val (num 0))) .nil))
    { mem := [⟨_, .at xsI, .index .dyn (.at (.lit 0 rfl))⟩] } = true := by decide

/-- `i = 1; bank.balances[i] = 0;` writes `bank.balances[1]`.  Mutant: `next` forgets the
value assigned. -/
theorem admits_assigned : Prog.admits (C := Ledgers) (Γ := ClearΓ)
    (.cons (.assignLocal (.there .here) (num 1))
    (.cons (.assign (.index .map (.loc (.field bankP "balances" rfl)) (loc (.there .here)))
      (.val (num 0))) .nil))
    { store := [⟨_, .index .map (.field (.root "bank" rfl) "balances" rfl) (.at (.lit 1 rfl))⟩] } =
      true := by decide

/-- A `callRec` of `f`, whose body is `bank.total = 0;`, writes `bank.total`.
Mutant: no footprint for a `callRec`. -/
theorem admits_callRec : Prog.admits (C := Ledgers) (Γ := AliasΓ)
    (.cons (.callRec "f" 1 .nil .none fun _ =>
      .cons (.assign (.field bankP "total" rfl) (.val (num 0))) .nil) .nil)
    { store := [⟨_, .field (.root "bank" rfl) "total" rfl⟩] } = true := by decide

/-- `accounts[0] = p;` with `Acc memory p` writes `accounts[0]`.  Mutant: no footprint for
a copy from memory. -/
theorem admits_assignFromMem : Prog.admits (C := Ledgers) (Γ := [.mem accTy])
    (.cons (.assignFromMem (.index .map (.loc (.root "accounts" rfl)) (num 0)) (.var .here rfl)) .nil)
    { store := [⟨_, entry (.at (.lit 0 rfl))⟩] } = true := by decide

/-- `require(go);` before `P` adds nothing to what `P` writes.  Mutant: no footprint for a
`require`. -/
theorem foot_require (c : Val C Γ .bool) (P : Prog C Γ Δ) (ρ : AEnv C Γ₀ Γ) (F : LoopFrame C Γ₀)
    (h : P.foot (next ρ (.require c)) = some F) :
    (Prog.cons (.require c) P).foot ρ = some F :=
  show joinO (some {}) (P.foot (next ρ (.require c))) = some F by rw [h]; rfl

/-! ## What a frame keeps -/

/-- A memory local names one object.  Mutant: `FObj.Is` holds of every
identity once the local is bound. -/
theorem obj_is_unique {σ₀ : State C Γ₀} {R : RefTy} {i : Idx Γ₀ (.mem R)} {n m : Nat}
    (hn : (FObj.at i).Is σ₀ n) (hm : (FObj.at i).Is σ₀ m) : n = m := by
  obtain ⟨r, hr, rfl⟩ := hn
  obtain ⟨s, hs, rfl⟩ := hm
  rw [hr] at hs
  cases hs
  rfl

/-- A frame without storage keeps the length of every storage array.  Mutant:
`KeptSt.len` says nothing. -/
theorem keptSt_len {σ₀ : State C Γ₀} {F : LoopFrame C Γ₀} {st st' : Storage C}
    (h : KeptSt σ₀ F st st') (hF : F.store = []) {E : Ty} (q : SRef C (.ref (.array E))) :
    st'.len q = st.len q :=
  h.len q fun l hl => by rw [hF] at hl; cases hl

/-- A frame without memory keeps every object.  Mutant: `Keeps` says nothing of memory. -/
theorem keeps_heap {σ₀ : State C Γ₀} {F : LoopFrame C Γ₀} {σ : State C Γ} {τ : State C Δ}
    (h : Keeps σ₀ F σ τ) (hF : F.mem = []) : ∃ st e, τ = σ.reframe st σ.heap e := by
  obtain ⟨st, hp, e, rfl, -, hm⟩ := h
  exact ⟨st, e, by rw [hm.same hF]⟩

/-! ## The bodies of `Programs.lean` -/

/-- `addU` adds: `2 + 3` is `5`.  Mutant: it subtracts, and `i = i + 1;` counts down. -/
theorem addU_adds (σ : State C Γ) :
    (addU (num 2) (num 3) : Val C Γ .uint).evalT σ = (num 5 : Val C Γ .uint).evalT σ := rfl

end Solidity.Examples.MutationKills.LoopFrames
