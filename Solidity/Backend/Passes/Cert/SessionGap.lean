import Solidity.Backend.Passes.Cert.Adapter
import Solidity.Correctness.IntrinsicSession.Spec

/-!
# Frame-level code compiles no session

`machineV2` observes one call frame: its events are the calls the frame makes
and their answers. A session shows its deployment as an event. A certificate
keeps every event of an admissible source run, so a `Compilation` into
`machineV2` exists only for an `IntrinsicSpec` whose runs show no deployment
(`Compilation.no_deploy`). The concrete one, `IntrinsicSession.spec F`, shows
it on every fresh start, so it has no such compilation and no `FrameStep`,
whatever the passes. A `Compilation` of sessions needs an assembly language
that runs sessions.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm
open Solidity.Roadmap
open Solidity.Backend.InternalFlow.RuntimeFrame
open Solidity.Semantics (IntrinsicSession.spec)

variable {C : Contract} {Γ Δ : Ctx}

/-- An event is a deployment. -/
def IsDeploy : Event → Prop
  | .deploy .. => True
  | _ => False

theorem eventsAfter_no_deploy (self : Fin W) (k : Nat) (calls : List CallRec) :
    ∀ ev ∈ P1LangV2.eventsAfter self k calls, ¬ IsDeploy ev := by
  intro ev mem
  simp only [P1LangV2.eventsAfter, List.mem_flatten, List.mem_map] at mem
  obtain ⟨_, ⟨r, _, rfl⟩, mem⟩ := mem
  simp only [P1LangV2.callEvents, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact id

/-- A frame shows no deployment. -/
theorem targetPrefix_no_deploy (self : Fin W) (k : Nat) (o : OutV2) :
    ∀ ev ∈ (P1LangV2.targetPrefix self k o).events, ¬ IsDeploy ev := by
  cases o with
  | ok m s => cases s <;> exact eventsAfter_no_deploy _ _ _
  | ret m d => exact eventsAfter_no_deploy _ _ _
  | revert cs d => exact eventsAfter_no_deploy _ _ _
  | fault => exact fun _ mem => (List.not_mem_nil mem).elim

/-- What a compilation into frame code forces on the source: no admissible run
in the forward bounds under the premise shows a deployment. -/
theorem Compilation.no_deploy {I : IntrinsicSpec} (c : Roadmap.Compilation I (machineV2 C Γ))
    (w : I.World) (e : I.lang.Env) (r : I.lang.Res) (allowed : I.lang.Allowed e)
    (admissible : I.lang.Admissible r) (forward : I.lang.Forward (I.ofWorld w) e r)
    (guard : I.lang.Guard (I.ofWorld w) e r) :
    ∀ ev ∈ (I.lang.sem (I.ofWorld w) e r).events, ¬ IsDeploy ev := by
  obtain ⟨e', allowed', rfl⟩ := c.cert.envOnto e allowed
  have below := (c.cert.need_ok _ (c.dom w) e' r allowed' admissible forward guard).2.2.2
  exact fun ev mem => targetPrefix_no_deploy _ _ _ ev (below.1.subset mem)

/-- A compilation input with no contract: its deployment reverts and hashes
nothing. -/
def emptyStart : Semantics.IntrinsicSession.Start where
  code :=
    { contracts := [], main := 0, roles := fun k => k.elim0, ctor := fun k => k.elim0,
      entry := fun k => k.elim0 }
  world := .fresh

/-- A session environment without requests, code or answers. -/
def idleEnv : SessionEnv where
  deployer := Address.zero
  deployNonce := 0
  deployValue := 0
  deployArgs := []
  balance _ := 0
  hasCode _ _ := false
  requests _ _ := none
  callee _ := .answer (.success [])

/-- **No certified compilation of the concrete sessions into frame code.** -/
theorem spec_no_compilation (F : Fixed)
    (c : Roadmap.Compilation (IntrinsicSession.spec F) (machineV2 C Γ)) : False := by
  have silent := Compilation.no_deploy c emptyStart idleEnv { horizon := 0 }
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ trivial
    ⟨⟨rfl, fun _ => rfl⟩, show 0 < hashBound by decide⟩ (HashPremise.nil F)
  exact silent _ (List.mem_singleton_self _) trivial

/-- In particular no `FrameStep` starts from them. -/
theorem spec_no_frameStep (F : Fixed)
    (s : FrameStep (IntrinsicSession.spec F) C Γ Δ) : False :=
  spec_no_compilation F s.compilation

end Solidity.Backend.Passes.Cert
