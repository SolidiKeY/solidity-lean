import Solidity.Calculus.CallFrames.Locals
import Solidity.Calculus.WalkSyntax

/-!
# What the check knows, used

Where a function is entered, and past its assignments, branches and calls, the
locals hold what the check says, so a write it accepts lands in the set.
-/

namespace Solidity.Examples.CallFrames.Known

open Solidity.CallFrames

/-- Balances and a total. -/
def Bank : Contract := contract!{
  uint total;
  mapping(address => uint) balances;
}

/-- `address to, uint v`, the innermost first; an address is a number. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `to`, as a key. -/
def to : Simple Bank Params .uint := .local (.there .here)

/-- `balances[to]`, as a pattern of a set. -/
def balancesTo : (T : Ty) × LocPat Bank Params T := ⟨_, .index .map (.root "balances" rfl) to⟩

/-- `balances[a]`, as an expression over the local at `a`. -/
def entryAt {Γ : Ctx} (a : Idx Γ (.val .uint)) : Loc Bank Γ (.prim .uint) :=
  .index .map (.loc (.root "balances" rfl)) (.simple (.local a))

/-- **An accepted write lands in the set**: a location of the body the check
finds in `A`, resolved where the locals hold what is known, is covered by `A`. -/
theorem accepted_covered {ps Γ : Ctx} {σ₀ : State Bank ps} {σ : State Bank Γ}
    {α : AbsEnv Bank ps Γ} {A : LocSet Bank ps} (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env)
    {T : Ty} {l : Loc Bank Γ T} (hA : inSet A.syms (symL α l) = true) {r : SRef Bank T}
    (hr : l.resolveT σ = .ok r) : ∃ s ∈ shapesOf σ₀ A.syms, s.Covers r :=
  inSet_sound hA (symL_sound hs ha l hr)

/-- `balances[to] = v;` where the function is entered. -/
theorem entry_covered (σ : State Bank Params) {r : SRef Bank (.prim .uint)}
    (hr : (entryAt (.there .here)).resolveT σ = .ok r) :
    ∃ s ∈ LocSet.shapes σ [balancesTo], s.Covers r :=
  accepted_covered (A := [balancesTo]) ⟨rfl, rfl⟩ (Agree.self σ) rfl hr

/-- `uint a = to; balances[a] = v;`: `a` is known to be `to`. -/
theorem local_covered (σ : State Bank Params) {r : SRef Bank (.prim .uint)}
    (hr : (entryAt .here).resolveT (σ.push (t := .val .uint) (to.evalT σ)) = .ok r) :
    ∃ s ∈ LocSet.shapes σ [balancesTo], s.Covers r := by
  have ha : Agree σ (.val .uint :: Params) (some to, AbsEnv.self Bank Params)
      (σ.push (t := .val .uint) (to.evalT σ)).env :=
    ⟨fun _ h => by cases h; rfl, Agree.self σ⟩
  exact accepted_covered (σ := σ.push (t := .val .uint) (to.evalT σ)) (A := [balancesTo])
    ⟨rfl, rfl⟩ ha rfl hr

/-- A callee's parameters hold what its arguments do: `credit(to, 4);`. -/
theorem args_known (σ : State Bank Params) {a : TEnv Bank σ.H Params}
    (h : (Args.snoc (Args.snoc .nil .uint (.user "a") (.simple to)) .uint (.user "w")
      (.simple (.lit 4 rfl)) : Args Bank Params Params).evalT σ = .ok a) :
    Agree σ Params (some (.lit 4 rfl), some to, ()) a :=
  absArgs_sound ⟨rfl, rfl⟩ (Agree.self σ) _ h

/-- Past `if`, whichever branch ran, what both know holds. -/
theorem branch_known {ps Γ : Ctx} {σ₀ : State Bank ps} {H : HTy} {α β : AbsEnv Bank ps Γ}
    {e : TEnv Bank H Γ} (h : Agree σ₀ Γ α e ∨ Agree σ₀ Γ β e) :
    Agree σ₀ Γ (AbsEnv.meet Γ α β) e :=
  h.elim (Agree.meetL Γ) (Agree.meetR Γ)

/-- A loop may start from less than is known, and a local assigned is as known
as its value. -/
theorem loop_known {ps Γ : Ctx} {σ₀ : State Bank ps} {H : HTy} {α α' : AbsEnv Bank ps Γ}
    {e : TEnv Bank H Γ} (h : Agree σ₀ Γ α e) (hle : AbsEnv.le Γ α' α = true)
    (i : Idx Γ (.val .uint)) (v : PrimTy.uint.Denote) :
    Agree σ₀ Γ (AbsEnv.set i none α') (TEnv.set i v e) :=
  Agree.set i (Abs.holds_unk (.val .uint) v) (Agree.le Γ hle h)

/-- Two steps in one frame are a step in it: the storage changed twice in
`balances[to]`, the locals between them any. -/
theorem kept_twice {Γ Δ : Ctx} {S : List CallFrames.Shape} {σ : State Bank Γ}
    {st st' : Storage Bank} (e : TEnv Bank σ.H Δ) (h : FramedBy S σ.storage st)
    (h' : FramedBy S st st') : Kept S σ ((σ.withEnv e).withStorage st') :=
  (Kept.withStorage h).trans (.envL e (.withStorage (σ := (σ.withStorage st).withEnv e) h'))

end Solidity.Examples.CallFrames.Known
