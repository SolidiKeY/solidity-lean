import Solidity.Yul.Views.OwnedInventory

namespace Solidity.Yul.Views




def reencodeInventory {E : Source.Env} {origin h : Source.Heap E.layout} {allocated : Placement origin} {p : Placement h} :
    List (OwnedInventoryUpdate allocated p) → ByteView → ByteView
  | [], m => m
  | u::rest, m => u.object.image.encode (reencodeInventory rest m) (p.address u.entry.id)


end Solidity.Yul.Views
