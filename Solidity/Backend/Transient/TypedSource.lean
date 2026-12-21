import Solidity.Backend.Transient.Instructions
import Solidity.Source.Hoare

/-! G39 typed bool-cell Source relation. BoolSlot is a selected compiler port,
not a second layout or universal allocation theorem. Source execution is the
published writeAt/readAt and journal. Target words stay distinct from persistent
WordStore; arbitrary dirty TSTORE words are not claimed to represent a bool. -/
namespace Solidity.Backend.Transient

structure BoolSlot (E : Source.Env) where
  path : Source.SPath
  typed : E.cellTy path=.bool
  transient : E.transientRoot path=true
  key : Word














end Solidity.Backend.Transient
