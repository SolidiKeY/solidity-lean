import Solidity.Calculus.LoopFrames.Writes
import Solidity.Examples.LoopFrames.Locations

/-!
# What a frame keeps, on the ledgers

`Keeps σ₀ F σ τ` (`Calculus/LoopFrames/Keeps.lean`) for one write at a place of
the frame, for two frames joined, and for a frame made larger.
-/

namespace Solidity.Examples.LoopFrames.Keeps

open Solidity Solidity.LoopFrames
open Solidity.Examples.LoopFrames.Locations (entry)

variable {σ₀ : State Ledgers AliasΓ} {σ τ : State Ledgers AliasΓ}

/-- `accounts[*].balance` -/
def everyBalance : LoopFrame Ledgers AliasΓ where
  store := [⟨_, entry .any "balance" rfl⟩]

/-- A write at a place of `accounts[*].balance` stays in that frame. -/
theorem balance_write {r : SRef Ledgers (.prim .uint)} {v : SVal (.prim .uint)}
    {st : Storage Ledgers} (hr : (entry .any "balance" rfl).At σ₀ r.labels)
    (h : σ.storage.save r v = some st) : Keeps σ₀ everyBalance σ (σ.withStorage st) :=
  .withStorage σ (.save (List.mem_singleton.2 rfl) hr h)

/-- **It leaves every `accounts[0].nonce` as it was.** -/
example (h : Keeps σ₀ everyBalance σ τ) {q : SRef Ledgers (.prim .uint)}
    (hq : (entry (.at (.lit 0 rfl)) "nonce" rfl).At σ₀ q.labels) :
    τ.storage.find q = σ.storage.find q := by
  obtain ⟨st, hp, e, rfl, hs, -⟩ := h
  refine hs.find q fun l hl p hp => ?_
  cases List.mem_singleton.1 hl
  exact FLoc.apart_sound (by decide) hp hq

/-- The objects, the transaction and the funds are the ones before. -/
example (h : Keeps σ₀ everyBalance σ τ) :
    τ.H = σ.H ∧ τ.tx = σ.tx ∧ τ.selfBalance = σ.selfBalance := ⟨h.heq_H, Keeps.tx h, Keeps.bal h⟩

/-- A change to `accounts[0].balance` alone is one within `accounts[*].balance`. -/
example (h : Keeps σ₀ entryF σ τ) : Keeps σ₀ everyBalance σ τ := .of_covers (by decide) h

/-- One write in each of two frames is within the two joined. -/
example {υ : State Ledgers AliasΓ} (h₁ : Keeps σ₀ aliasF σ τ) (h₂ : Keeps σ₀ everyBalance τ υ) :
    Keeps σ₀ (aliasF.join everyBalance) σ υ := (Keeps.joinL h₁).trans (Keeps.joinR h₂)

/-! ## Memory -/

/-- **A write to `xs[*]` leaves `p.balance`**: an array and a struct are two
objects, whatever the locals point to. -/
example {ρ₀ ρ : State Ledgers MemΓ} {a : MAddr ρ.H (.prim .uint)} {b : MAddr ρ.H (.prim .uint)}
    {v : MVal ρ.H (.prim .uint)} {hp : Heap ρ.H}
    (ha : FMem.Is ρ₀ ⟨_, .at xsI, .index .dyn .any⟩ a)
    (hb : FMem.Is ρ₀ ⟨_, .at .here, .field "balance"⟩ b) (h : ρ.heap.writeAddr a v = some hp) :
    Keeps ρ₀ xsF ρ (ρ.withHeap hp) ∧ hp.readAddr b = ρ.heap.readAddr b := by
  have hk : KeptMem ρ₀ xsF ρ.heap hp := .write (List.mem_singleton.2 rfl) ha h
  refine ⟨.withHeap ρ hk, hk.read b fun m hm hi => ?_⟩
  cases List.mem_singleton.1 hm
  exact FMem.apart_sound (by decide) hi hb

/-! ## Writes at their footprint

`a.balance += v`, `a.balance++` and a `push` at the head of a loop: each keeps
all but the location its footprint names.  A call's parameters and returns are
known as its arguments are. -/

example {v : PrimTy.uint.Denote} {o : Out Ledgers σ.H AliasΓ}
    (h : (OpLoc.field (.alias (.there .here)) "balance" rfl).storeT σ .add v = .ok o) :
    Keeps σ aliasF σ o.st := (storeT_foot (Rep.start σ) (.refl σ) rfl h).1

example {w : PrimTy.uint.Denote} {o : Out Ledgers σ.H AliasΓ}
    (h : (OpLoc.field (.alias (.there .here)) "balance" rfl).bumpT σ .postInc = .ok (o, w)) :
    Keeps σ aliasF σ o.st := (bumpT_foot (Rep.start σ) (.refl σ) rfl h).1

example {C : Contract} {σ : State C [.alias (.array (.prim .uint))]} {o : Out C σ.H _}
    (h : TRun.push (.alias .here) none σ = .ok o) :
    Keeps σ ⟨[⟨_, .alias .here⟩], []⟩ σ o.st := (push_foot rfl (Rep.start σ) (.refl σ) h).1

example (as : Args Ledgers AliasΓ [.val .uint]) {e : TEnv Ledgers σ.H [.val .uint]}
    (ret : CallRet AliasΓ [.val .uint] AliasΓ) (h : as.evalT σ = .ok e) (hm : ret.noMem = true) :
    Rep σ ((absArgs AEnv.start as).under (Ext.append [.val .uint] [.val .uint]))
      (ret.enterT (σ.withEnv e)).st.env :=
  enterT_env ret hm _ (absArgs_sound (Rep.start σ) (.refl σ) as h)

example (h : Keeps σ₀ aliasF σ₀ σ) : Fixed σ₀ σ := Fixed.keeps (.refl σ₀) h

/-- After a turn, what is known of the locals it does not write still is. -/
example {ρ : AEnv Ledgers AliasΓ AliasΓ} {W : List (LTy × Nat)} {e : TEnv Ledgers σ.H AliasΓ}
    (h : Rep σ ρ σ.env) (ha : TLocAgree 0 W σ.env e) : Rep σ (ρ.forget W) e := Rep.forget rfl h ha

end Solidity.Examples.LoopFrames.Keeps
