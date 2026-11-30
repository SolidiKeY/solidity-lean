import Solidity.AST



namespace Solidity
namespace TacletAnnotations


inductive SortVarcond where
  | hasSort
  | hasFieldSort
  | hasElementSort
  | hasMemoryFieldSort
  | hasMemoryElementSort
  deriving DecidableEq, Repr


inductive ReadSort where
  | fixed (s : KeySort)
  | generic (vc : SortVarcond)
  deriving DecidableEq, Repr


inductive ReadDomain where
  | storage
  | memory
  | net
  deriving DecidableEq, Repr


inductive ReadSite where
  | value
  | length
  | net
  | dflt
  deriving DecidableEq, Repr

structure TacletRead where
  domain : ReadDomain
  site : ReadSite
  sort : ReadSort
  deriving DecidableEq, Repr


structure TacletReadAnn where
  keyName : String
  reads : List TacletRead
  deriving Repr, DecidableEq



private def sread (site : ReadSite) (sort : ReadSort) : TacletRead :=
  ⟨.storage, site, sort⟩

private def mread (site : ReadSite) (sort : ReadSort) : TacletRead :=
  ⟨.memory, site, sort⟩

private def slen : TacletRead := sread .length (.fixed .int)
private def mlen : TacletRead := mread .length (.fixed .int)


private def sint : TacletRead := sread .value (.fixed .int)
private def mint : TacletRead := mread .value (.fixed .int)




def compoundOpName : BinOp -> String
  | .add => "Add"
  | .sub => "Sub"
  | .mul => "Mul"
  | .div => "Div"
  | .mod => "Mod"
  | _ => "?"


def compoundOps : List BinOp := [.add, .sub, .mul, .div, .mod]

#guard compoundOpName .add = "Add"
#guard compoundOps.length = 5


private def targetRows (suffix : String) (k : Nat) : List TacletReadAnn :=
  [ ⟨s!"storageRoot{suffix}", .replicate k sint⟩,
    ⟨s!"storageField{suffix}", .replicate k sint⟩,
    ⟨s!"storageIndexMapping{suffix}", .replicate k sint⟩,
    ⟨s!"storageIndexArray{suffix}", slen :: .replicate k sint ++ [slen]⟩,
    ⟨s!"memoryField{suffix}", .replicate k mint⟩,
    ⟨s!"memoryIndexArray{suffix}", .replicate k mint ++ [mlen, mlen]⟩ ]

example (suffix : String) (k : Nat) : (targetRows suffix k).length = 6 := rfl

private def compoundRows : List TacletReadAnn :=
  compoundOps.flatMap fun op => targetRows s!"{compoundOpName op}Assign" 1




def incDecOpName : IncDec -> String
  | .preInc => "Preincrement"
  | .preDec => "Predecrement"
  | .postInc => "Postincrement"
  | .postDec => "Postdecrement"

def incDecOps : List IncDec := [.preInc, .preDec, .postInc, .postDec]

#guard incDecOpName .postDec = "Postdecrement"

private def incDecRows : List TacletReadAnn :=
  incDecOps.flatMap fun op =>
    targetRows (incDecOpName op) 1 ++ targetRows s!"{incDecOpName op}Assignment" 2





def tacletReadAnns : List TacletReadAnn :=
  [
    { keyName := "storageRootWriteCopySource"
      reads := [sread .value (.fixed .stValue)] },
    { keyName := "storageRootReadSelect"
      reads := [sread .value (.generic .hasSort)] },
    { keyName := "storageFieldWriteCopySource"
      reads := [sread .value (.fixed .stValue)] },
    { keyName := "storageFieldReadFind"
      reads := [sread .value (.generic .hasFieldSort)] },
    { keyName := "storageFieldReadStoreRoot"
      reads := [sread .value (.fixed .stValue)] },
    { keyName := "storageIndexReadMappingFind"
      reads := [sread .value (.generic .hasElementSort)] },
    { keyName := "storageIndexReadMappingStoreRoot"
      reads := [sread .value (.fixed .stValue)] },
    { keyName := "storageIndexWriteMappingCopySource"
      reads := [sread .value (.fixed .stValue)] },
    { keyName := "storageIndexWriteArraySave"
      reads := [slen, slen] },
    { keyName := "storageIndexReadArrayFind"
      reads := [slen, sread .value (.generic .hasElementSort), slen] },
    { keyName := "storageIndexReadArrayBindLocalRoot"
      reads := [slen, slen] },
    { keyName := "storageIndexReadArrayBindLocalRootMappingElement"
      reads := [slen, slen] },
    { keyName := "storageIndexReadArrayStoreRoot"
      reads := [slen, sread .value (.fixed .stValue), slen] },
    { keyName := "storageIndexWriteArrayCopySource"
      reads := [slen, sread .value (.fixed .stValue), slen] },
    { keyName := "memoryToStorageIndexArrayCopyRoot"
      reads := [slen, slen] },
    { keyName := "storagePushAddAssign"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushSubAssign"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushMulAssign"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushDivAssign"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushModAssign"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushPreincrement"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushPostincrement"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushPredecrement"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushPostdecrement"
      reads := [slen, slen, sread .value (.fixed .int), slen] },
    { keyName := "storagePushValueSave"
      reads := [slen, slen] },
    { keyName := "storagePushValueCopySource"
      reads := [slen, sread .value (.fixed .stValue), slen] },
    { keyName := "storagePushMemoryCopySource"
      reads := [slen, slen] },
    { keyName := "storagePushLengthSave"
      reads := [slen] },
    { keyName := "storagePushLengthSaveReferenceElement"
      reads := [slen] },
    { keyName := "storagePushLengthSaveMappingElement"
      reads := [slen] },
    { keyName := "storageLocalRootPushBind"
      reads := [slen, slen] },
    { keyName := "storageLocalPrimitivePushBind"
      reads := [slen, sread .value (.generic .hasElementSort), slen] },
    { keyName := "storageLocalRootPushBindMappingElement"
      reads := [slen, slen] },
    { keyName := "storagePopSave"
      reads := [slen, slen, slen, slen] },
    { keyName := "storagePopSaveMappingElement"
      reads := [slen, slen, slen] },
    { keyName := "storageIndexArrayDelete"
      reads := [slen, slen] },
    { keyName := "memoryStorageCopy"
      reads := [sread .value (.fixed .struct)] },
    { keyName := "memoryToStorageFieldCopyField"
      reads := [mread .value (.fixed .identity)] },
    { keyName := "memoryFieldRead"
      reads := [mread .value (.generic .hasMemoryFieldSort)] },
    { keyName := "memoryIndexWriteArray"
      reads := [mlen, mlen] },
    { keyName := "memoryIndexReadArrayValue"
      reads := [mread .value (.generic .hasMemoryElementSort), mlen,
        mlen] },
    { keyName := "memoryIndexReadArrayMemory"
      reads := [mread .value (.fixed .identity), mlen, mlen] },
    { keyName := "memoryFieldDeletePrimitive"
      reads := [mread .dflt (.generic .hasMemoryFieldSort)] },
    { keyName := "memoryIndexDeletePrimitive"
      reads := [mlen, mlen] },
    { keyName := "memoryIndexDeleteReference"
      reads := [mlen, mlen] },
    { keyName := "transferNoCallbackBox"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "transferNoCallbackDiamond"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "transferWithCallbackBox"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "transferWithCallbackDiamond"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "sendNoCallbackBox"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "sendNoCallbackDiamond"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "sendWithCallbackBox"
      reads := [⟨.net, .net, .fixed .int⟩] },
    { keyName := "sendWithCallbackDiamond"
      reads := [⟨.net, .net, .fixed .int⟩] } ]
  ++ compoundRows ++ incDecRows




#guard (tacletReadAnns.filter (·.keyName == "storagePushMemoryCopySource")).map (·.reads) = [[slen, slen]]
#guard (tacletReadAnns.filter (·.keyName == "storageIndexArrayDelete")).map (·.reads) = [[slen, slen]]
#guard (tacletReadAnns.filter (·.keyName == "memoryFieldRead")).map (·.reads) =
  [[mread .value (.generic .hasMemoryFieldSort)]]

def preFixStorageRootWriteCopySource : TacletReadAnn :=
  { keyName := "storageRootWriteCopySource"
    reads := [sread .value (.fixed .int)] }

def preFixStorageRootWriteCopySourceStruct : TacletReadAnn :=
  { keyName := "storageRootWriteCopySource_struct"
    reads := [sread .value (.fixed .struct)] }


def preFixStorageRootReadSelect : TacletReadAnn :=
  { keyName := "storageRootReadSelect"
    reads := [sread .value (.fixed .int)] }

def preFixTacletReadAnns : List TacletReadAnn :=
  [ preFixStorageRootWriteCopySource,
    preFixStorageRootWriteCopySourceStruct,
    preFixStorageRootReadSelect,
    { keyName := "storageFieldReadFind"
      reads := [sread .value (.fixed .int)] },
    { keyName := "storageFieldReadStoreRoot"
      reads := [sread .value (.fixed .int)] },
    { keyName := "storageIndexReadMappingFind_root"
      reads := [sread .value (.fixed .int)] },
    { keyName := "storageIndexReadMappingFind_decompose"
      reads := [sread .value (.fixed .int)] },
    { keyName := "storageIndexReadMappingStoreRoot"
      reads := [sread .value (.fixed .int)] },
    { keyName := "storageIndexReadArrayFind_root"
      reads := [slen, sread .value (.fixed .int)] },
    { keyName := "storageIndexReadArrayFind_decompose"
      reads := [slen, sread .value (.fixed .int)] },
    { keyName := "storageIndexReadArrayStoreRoot"
      reads := [slen, sread .value (.fixed .int)] } ]
#guard (tacletReadAnns.map (·.keyName)).Nodup
#guard tacletReadAnns.length = 131

end TacletAnnotations
end Solidity
