import Solidity.Theory.Mutability.View
import Solidity.SpecSyntax


namespace Solidity.Theory.Mutability

open Solidity

variable {C : Contract}

def locRoot : SpecLoc → Name
  | .root r => r
  | .field l _ | .index l _ | .all l => locRoot l

def assignableRoots (locs : List SpecLoc) : List Name := locs.map locRoot

structure Frames {Γ Δ : Ctx} (L : List Name) (σ : State C Γ) (τ : State C Δ) : Prop where
  find : ∀ {U : Ty} (r : SRef C U), r.root ∉ L → τ.storage.find r = σ.storage.find r
  net : τ.net = σ.net
  selfBalance : τ.selfBalance = σ.selfBalance

theorem Frames.nothing {Γ Δ : Ctx} {σ : State C Γ} {τ : State C Δ} (h : Frames [] σ τ)
    {U : Ty} (r : SRef C U) : τ.storage.find r = σ.storage.find r :=
  h.find r List.not_mem_nil


theorem Frames.of_globals {Γ Δ : Ctx} (L : List Name) {σ : State C Γ} {τ : State C Δ}
    (h : globals τ = globals σ) : Frames L σ τ := by
  have hs : τ.storage = σ.storage := congrArg Globals.storage h
  have hn : τ.net = σ.net := congrArg Globals.net h
  have hb : τ.selfBalance = σ.selfBalance := congrArg Globals.selfBalance h
  exact ⟨fun r _ => by rw [hs], hn, hb⟩

theorem Prog.frames_readOnly {μ : Mutability} {Γ Γ' : Ctx} {P : Prog C Γ Γ'}
    (hw : Prog.within μ P = true) (hμ : μ ≠ .nonpayable) (L : List Name) {σ : State C Γ}
    {o : Out C σ.H Γ'} (h : Prog.run σ P = .ok o) : Frames L σ o.st :=
  Frames.of_globals L (frame_globals (Prog.run_frame P hw 0 h).1 hμ)

theorem Prog.storage_readOnly {μ : Mutability} {Γ Γ' : Ctx} {P : Prog C Γ Γ'}
    (hw : Prog.within μ P = true) (hμ : μ ≠ .nonpayable) {σ : State C Γ}
    {o : Out C σ.H Γ'} (h : Prog.run σ P = .ok o) {U : Ty} (r : SRef C U) :
    o.st.storage.find r = σ.storage.find r :=
  (Prog.frames_readOnly hw hμ [] h).nothing r


def assignableCheck {Γ Γ' : Ctx} (P : Prog C Γ Γ') (locs : List SpecLoc) : Bool :=
  Prog.within .view P ||
    match Prog.storeAt P with
    | some M => M.all fun r => (assignableRoots locs).contains r
    | none => false




end Solidity.Theory.Mutability
