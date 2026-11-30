import Solidity.Correctness.IntrinsicSession.Storage.Fuel
import Solidity.Correctness.IntrinsicSession.Storage.Frames
import Solidity.Correctness.IntrinsicSession.Storage.Session

/-! Storage and frame accounting checks, including finite nested control. -/
namespace Solidity.Examples.IntrinsicStorage.Accounting

open Solidity.Roadmap Solidity.Semantics.IntrinsicSession
open Solidity.Goals.IntrinsicSession (Code Good TypedWorld)
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)
open StorageFuel

/-- A branch followed by a loop needs only state-dependent fuel thresholds. -/
example {C : Contract} {Γ Δ : Ctx} (c : Val C Γ .bool) (ext : Ext Γ Δ)
    {f : Nat → TStep C Γ Δ} {g : TStep C Γ Δ} (h : StepConverges f g) :
    StepConverges
      (fun n => TRun.seq (TRun.ite c ext (f n) ext (f n)) (TRun.loopF n c ext (f n)))
      (TRun.seq (TRun.ite c ext g ext g) (TRun.loop c ext g)) :=
  StepConverges.seq (StepConverges.ite c ext ext h h) (StepConverges.loop c ext h)

/-- Resuming a concrete world accounts for every stored slot preimage. -/
example (F : Fixed) (t : TypedWorld) (e : SessionEnv) (r : Bound) (b : Bytes)
    (stored : b ∈ Solidity.Semantics.IntrinsicStorage.stored t.world) :
    b ∈ (spec F).hashed ((view F).resume t) e r := by
  have mem : b ∈ (view F).stored t := (view_stored F t).symm ▸ stored
  exact (storage_session_laws F).slotHashed_sub _ _ _ _
    ((storage_session_laws F).stored_hashed t e r b mem)

/-- Constructor inputs remain accounted for even if the deployment reverts. -/
example (F : Fixed) (code : Code) (e : SessionEnv) (r : Bound)
    (k : Fin code.contracts.length) (body : Prog (code.catalog k) [] [])
    (main : k.val = code.main) (resolved : code.ctor k e.deployArgs = some body)
    (b : Bytes) (mem : b ∈ (⟨(initial code.roles e).resetTransient,
      .create k (liftAddress (F.createAddress e.deployer e.deployNonce)) body,
      deployContext wire e⟩ : Frame (catalog code.contracts)).inputs.hashed) :
    b ∈ (spec F).hashed (Start.initial code) e r :=
  frame_hashed (create_frame_mem code e r k body main resolved) mem

/-- The inputs of a completed transaction's canonical frame are session inputs. -/
example {F : Fixed} {x : Start} {e : SessionEnv} {r : Bound}
    {h : List Event} {n : Nat} {w : ContractWorld.World x.code.catalog}
    (boundary : (view F).Boundary x e h n ⟨x.code, w⟩)
    {q : Request} {k : Fin x.code.contracts.length} {st : Storage (x.code.catalog k)}
    {entry : ContractWorld.Entry (x.code.catalog k) Bytes}
    (next : e.requests h n = some (.request q))
    (funded : Solidity.Goals.IntrinsicSession.Funded F e h q)
    (installed : w.accounts (liftAddress q.target) = some ⟨k, st⟩)
    (resolved : x.code.entry k q.input = some entry) (good : Good (spec F) r)
    {out : Outcome} (pre : h ++ [Event.tx q.sender q.target q.value q.timestamp q.input out]
      <+: ((spec F).lang.sem x e r).events)
    (b : Bytes) (mem : b ∈ (⟨(w.atTime (liftWord q.timestamp)).resetTransient,
      .call ⟨liftAddress q.target⟩ entry, requestContext q []⟩ :
        Frame (catalog x.code.contracts)).inputs.slots) :
    b ∈ (spec F).slotHashed x e r :=
  frame_slotHashed (call_frame_mem boundary next funded installed resolved good pre) mem

end Solidity.Examples.IntrinsicStorage.Accounting
