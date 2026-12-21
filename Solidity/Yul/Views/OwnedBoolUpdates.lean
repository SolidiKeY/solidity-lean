import Solidity.Yul.Views.OwnedBoolRegistry
import Solidity.Yul.Views.PackedResidualCodec

namespace Solidity.Yul.Views

def chosenPathCode {D L} (c : ScalarPath D L) (old : BoolTrueByte) (raw : SlotView) : BoolTrueByte :=
  if typed : L c.path=.bool then chooseTrueByte old (fieldBooleanByte c.field (c.bool_width typed) (c.field.findWord (raw c.slot))) else old

def pathEncodingWrite {D L} (c : ScalarPath D L) (bank : Bool) (account : Roadmap.Address)
    (raw : SlotView) (before : BoolEncodingJournal) : Option (OwnedByteKey × BoolTrueByte) :=
  let key := ownedByteKey bank account c
  let next := chosenPathCode c (before.cells key) raw
  if next=before.cells key then none else some (key,next)

def encodingWrites {D L} (cs : List (ScalarPath D L)) (bank : Bool) (account : Roadmap.Address)
    (raw : SlotView) (before : BoolEncodingJournal) : List (OwnedByteKey × BoolTrueByte) :=
  cs.filterMap fun c => pathEncodingWrite c bank account raw before





end Solidity.Yul.Views
