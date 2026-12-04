import Solidity.Frontend.AdditionalConstructorInitializationV1

/-! Snapshot controls only, not a port or admission of the frozen ERC20 input. -/
namespace Solidity.Examples.Frontend.AdditionalConstructorInitializationV1

open Solidity.Frontend.AdditionalConstructorInitializationV1

private def C : Contract := { vars := [
  ("name", .ref BytesRef), ("symbol", .ref BytesRef),
  ("decimals", .prim .uint), ("totalSupply", .prim .uint),
  ("balanceOf", .ref (.mapping .uint (.prim .uint))),
  ("allowance", .ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))] }

private def layout : Layout C := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def inputs : State C Inputs := {
  storage := Storage.init C
  H := [BytesRef, BytesRef]
  heap := (⟨[⟨65, rfl⟩, ⟨66, rfl⟩], by decide⟩,
           ⟨[⟨90, rfl⟩], by decide⟩, ())
  env := (⟨255, rfl⟩, some ⟨1, rfl⟩, some ⟨0, rfl⟩, ()) }

private def inspectState (σ : State C []) : Option (List Int) := do
  let name : Tm C [] (.path (.ref BytesRef)) := .app0 (.root "name" layout.name)
  let symbol : Tm C [] (.path (.ref BytesRef)) := .app0 (.root "symbol" layout.symbol)
  let index : Tm C [] (.val .uint) := .app0 (.lit ⟨0, rfl⟩)
  let n ← (Tm.app2 .len (.app0 .storage) name).eval σ
  let s ← (Tm.app2 .len (.app0 .storage) symbol).eval σ
  let a ← (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) name index)).eval σ
  let b ← (Tm.app2 .find (.app0 .storage) (.app2 (.at (.arr .dyn)) symbol index)).eval σ
  return [n.val, s.val, a.val, b.val]

private def inspect (st : Storage C) : Option (List Int) :=
  inspectState { State.init C with storage := st }

-- Distinct inputs expose exchanged indices and overwritten roots.
#guard ((snapshot layout).eval inputs >>= inspect) == some [2, 1, 65, 90]

-- Aliasing is included: both parameters may refer to the first array.
private def aliased : State C Inputs :=
  inputs.setLocal (.there .here) (some ⟨0, rfl⟩)
#guard ((snapshot layout).eval aliased >>= inspect) == some [2, 2, 65, 65]

-- The unchanged initialized-reference domain must reject either unset input.
#guard ((snapshot layout).eval (inputs.setLocal (.there .here) none)).isNone
#guard ((snapshot layout).eval (inputs.setLocal (.there (.there .here)) none)).isNone

-- A saved snapshot is independent of later mutations of its source heap.
private def changed : State C Inputs :=
  { inputs with heap := (⟨[⟨88, rfl⟩], by decide⟩, ⟨[⟨89, rfl⟩], by decide⟩, ()) }
#guard ((snapshot layout).eval changed >>= inspect) == some [1, 1, 88, 89]
#guard ((snapshot layout).eval inputs >>= fun saved =>
  inspectState { changed with storage := saved, env := () }) == some [2, 1, 65, 90]

private def emptyName : State C Inputs :=
  { inputs with heap := (⟨[], by decide⟩, ⟨[⟨90, rfl⟩], by decide⟩, ()) }
#guard ((snapshot layout).eval emptyName >>= fun saved =>
  let σ : State C [] := { State.init C with storage := saved }
  ((Tm.app2 .len (.app0 .storage) (.app0 (.root "name" layout.name))).eval σ).map
    (fun n => n.val)) == some 0

end Solidity.Examples.Frontend.AdditionalConstructorInitializationV1
