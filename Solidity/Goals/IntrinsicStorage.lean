import Solidity.Goals.IntrinsicSession
import Solidity.Semantics.IntrinsicStorage.Preimages.Frames
import Solidity.Semantics.IntrinsicStorage.Preimages.Ops
import Solidity.Semantics.IntrinsicStorage.Preimages.Run
import Solidity.Semantics.IntrinsicStorage.Preimages.Calls

/-! `intrinsicStorageAccounting` keeps `IntrinsicSession.Laws` unchanged and adds
open storage and preimage accounting for the intrinsic-session goal (`is0-intrinsic-session`).
A conjunct pins read-only `View.stored` to `IntrinsicStorage.stored` of the typed
contract world: every account, shadow and mapping default, a finite mathematical
list never enumerated, without finite-support or zero-default assumptions.

For a completed transaction of a determined body (`Laws.transacts`) or selected
constructor (`Laws.deploys`), `IntrinsicStorage.Frame.call` or `Frame.create` at some
fuel gives the actual frame result and the slot preimages and inputs it hashes, including
those before caught or uncaught revert and before rollback discards writes. Witnessed
fuel and equality to that result exclude insufficient prefixes. Ideal slot terms
(`Storage.Loc`, `Pre`) and concrete preimages (`encoded`, byte lists) remain separate:
the laws speak only of encoded inputs, without assuming keccak injectivity, correspondence of
terms and hashes, a toy store or a chosen trace. Whole-session/frame preimage equality
and calling-out frame reachability from session strategy and history remain session
obligations; the opaque caller-side `Entry.result` decoder is not instrumented.

*What this pins about `Forward`.* `IntrinsicStorage.stored` follows the
`fallback` edge of `IntrinsicStorage.Child` for every key not explicitly held in
a mapping, so for a typed world whose account storage holds a mapping it contains one
encoded `Pre.entry` per key value, distinct by `encoded_inj`: `2 ^ 160` for `address`,
`2 ^ 256` for `uint256` or `bytes32`, more than `2 ^ 128` for any key type wider than
128 bits. Call such a world wide-keyed. Through
`Laws.stored_hashed`, `slotHashed_sub` and `listed_resumes`, all are in `I.hashed`
for runs resumed at a wide-keyed world and listed worlds whose typed world is
wide-keyed, at every bound.
`IntrinsicSpec.forward_iff` reads `Forward` as `distinctCount (hashed p e r) < hashBound = 2 ^ 128`:
it is false at every bound for those programs, so `Forward`-premised refinements (`Cert.need_ok`,
`RefinesUnder`) hold vacuously. `stored_hashed` does not constrain runs started at
`View.initial`. The parent left `View.stored` unpinned, pinning `Forward` only by
definition; this goal deliberately pins full default-covering storage. To keep
`Forward` meaningful for resumed runs, a strengthening would instead pin
`View.stored` to explicitly stored or reached inputs. -/

namespace Solidity.Goals

open Solidity.Goal

namespace IntrinsicSession

open Solidity.Roadmap
open Solidity.Lowering.V08.EnvironmentProjection
  (liftWord liftAddress requestContext)

/-- The canonical typed-frame observer's reached slot preimages and hashed inputs
are respectively slot preimages and hashed inputs of the run, even on frame failure.
This pins actual reached body operands, not whole-session hash equality, and does
not instrument the opaque caller-side `Entry.result` decoder. -/
def FrameInputs (I : IntrinsicSpec) (p : I.lang.Prog) (en : I.lang.Env) (r : I.lang.Res)
    (a : Solidity.Semantics.IntrinsicStorage.Inputs) : Prop :=
  (∀ b ∈ a.slots, b ∈ I.slotHashed p en r) ∧
  (∀ b ∈ a.hashed, b ∈ I.hashed p en r)

/-- The storage and preimage laws added to `Laws` by `intrinsicStorageAccounting`. -/
structure StorageLaws (F : Fixed) (I : IntrinsicSpec) (V : View I) : Prop where
  /-- Concrete account-function storage, including shadows and mapping defaults;
  see the module documentation for its `Forward` consequence. -/
  stored : ∀ t : TypedWorld, V.stored t = Solidity.Semantics.IntrinsicStorage.stored t.world
  /-- A completed determined transaction accounts for its actual typed callee's
  completed observation, as described in the module documentation. -/
  call_inputs : ∀ x en h n (code : Code) (cw : ContractWorld.World code.catalog)
      (q : Request) (k : Fin code.contracts.length) (st : Storage (code.catalog k))
      (entry : ContractWorld.Entry (code.catalog k) Bytes),
    I.lang.Allowed en → V.Boundary x en h n ⟨code, cw⟩ →
    (I.session en).requests h n = some (.request q) → Funded F (I.session en) h q →
    cw.accounts (liftAddress q.target) = some ⟨k, st⟩ → code.entry k q.input = some entry →
    Prog.callsBack true entry.body = false →
    (liftWord q.value).1 ≤ (cw.funds (liftAddress q.sender)).1 →
    let p := I.ofWorld x
    let w := (cw.atTime (liftWord q.timestamp)).resetTransient
    let ref : ContractWorld.Handle k := ⟨liftAddress q.target⟩
    let run := w.call ref entry (requestContext q [])
    (∀ ext, (cw.atTime (liftWord q.timestamp)).transact
        (fun w => w.call ref entry (requestContext q ext)) =
      (cw.atTime (liftWord q.timestamp)).transact
        (fun w => w.call ref entry (requestContext q []))) →
    Ends run → ∀ r out, Good I r →
      h ++ [Event.tx q.sender q.target q.value q.timestamp q.input out] <+:
        (I.lang.sem p en r).events →
      ∃ fuel,
        let a :=
          Solidity.Semantics.IntrinsicStorage.Frame.call fuel w ref entry (requestContext q [])
        a.result = run ∧ FrameInputs I p en r a.inputs
  /-- The same concrete obligation for the selected constructor, before
  transaction rollback discards its attempted writes and payments. -/
  create_inputs : ∀ (code : Code) (en : I.lang.Env) (k : Fin code.contracts.length)
      (body : Prog (code.catalog k) [] []),
    I.lang.Allowed en → k.val = code.main →
    code.ctor k (I.session en).deployArgs = some body → Prog.callsBack true body = false →
    let e := I.session en
    let p := I.ofWorld (V.initial code)
    let this := F.createAddress e.deployer e.deployNonce
    e.deployValue.val ≤ (e.balance e.deployer).val → this ≠ e.deployer →
    let w := (ContractWorld.World.empty code.catalog (funds e.balance) code.roles).resetTransient
    let ctx : ContractWorld.Context :=
      { sender := liftAddress e.deployer, mode := .ordinary (liftWord e.deployValue), ext := [] }
    let run := w.create k (liftAddress this) body ctx
    (∀ ext, (ContractWorld.World.empty code.catalog (funds e.balance) code.roles).transact
        (fun w => w.create k (liftAddress this) body { ctx with ext := ext }) =
      (ContractWorld.World.empty code.catalog (funds e.balance) code.roles).transact
        (fun w => w.create k (liftAddress this) body ctx)) →
    Ends run → ∀ r out address, Good I r →
      [Event.deploy e.deployer e.deployValue e.deployArgs out address] <+:
        (I.lang.sem p en r).events →
      ∃ fuel,
        let a :=
          Solidity.Semantics.IntrinsicStorage.Frame.create fuel w k (liftAddress this) body ctx
        a.result = run ∧ FrameInputs I p en r a.inputs

end IntrinsicSession

/-- For every fixed parameters, a concrete intrinsic session semantics satisfies
`IntrinsicSession.Laws` and `IntrinsicSession.StorageLaws`; see the module
documentation for the accounting obligations and their `Forward` consequence. -/
@[goal Solidity.Semantics.IntrinsicSession.storage_accounting_correct "is0-intrinsic-session"]
def intrinsicStorageAccounting : Prop :=
  ∀ F : Solidity.Roadmap.Fixed, ∃ (I : Solidity.Roadmap.IntrinsicSpec)
    (V : IntrinsicSession.View I),
    IntrinsicSession.Laws F I V ∧ IntrinsicSession.StorageLaws F I V

end Solidity.Goals
