import Solidity.Calculus.CallbackRules

/-!
# Where each taclet comes from

`Calculus/Rules.lean` names each `Taclet` constructor after the
solkey taclet it transcribes, but a name is a promise, not a check: an operator family is one
constructor for five or fourteen taclets, a constructor can cover two KeY
shapes the Lean syntax does not tell apart, and a KeY taclet can have no
constructor at all.  This module writes the correspondence down and checks
it.

`Taclet` is a `Prop`, so there is no function on its derivations to hang an
origin on; the table is keyed by constructor *name* instead, and two checks
keep it honest.  Each key is a double-backtick name, which fails elaboration
if the constructor does not exist; `#check_constructor_table` then reads the
constructor list from the environment and fails unless every constructor has
exactly one row.  A constructor added to `Calculus/Rules.lean` without
an origin does not build here.

The other direction is `taclets_partitioned`: every taclet of
`solidityProgramRules.key` is claimed by some row or listed in
`unclaimedTaclets` with a reason, or tracked in `migrationPendingTaclets`
as an unfinished migration gap. The three categories are disjoint.  The reasons are the places the
typed syntax is narrower than solkey's (what the elaborator lowers) and the
places the calculus has no strategy to express (the literal-condition `if`
rules).  The callback semantics of
`transfer` is a table of its own (`callbackOrigins`), its taclet being sound
for another reading of the modalities, and so are the seven storage taclets
the elaborator answers (`storageOrigins`, `Calculus/PortedStorage.lean`'s
`StorageTaclet`), a judgement over statement forms `Stmt` does not have,
and the five memory capture taclets the strategy never fires (`memoryOrigins`,
`Calculus/PortedMemory.lean`'s `PortedMemoryTaclet`).

What this module does *not* say is whether a constructor's premise is
*right*; that is the soundness development.
-/

namespace Solidity

/-! ## Checking a table against the environment -/

section Check
open Lean Elab Command Meta

private unsafe def evalNamesImpl (e : Expr) : MetaM (List Lean.Name) :=
  evalExpr (List Lean.Name) (mkApp (mkConst ``List [levelZero]) (mkConst ``Lean.Name)) e

@[implemented_by evalNamesImpl]
private opaque evalNames (e : Expr) : MetaM (List Lean.Name)

/-- `#check_constructor_table I, names` fails unless the list `names` (a
`List Lean.Name`, evaluated) is the constructors of the inductive `I`, each once.
The error names every constructor missing from the list, every entry that is
not a constructor, and every entry listed twice. -/
elab "#check_constructor_table " ind:ident ", " tbl:term : command => do
  let indName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ind
  let .inductInfo info ← getConstInfo indName
    | throwErrorAt ind "{indName} is not an inductive type"
  let names ← liftTermElabM do
    let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``Lean.Name)
    let e ← Term.elabTermEnsuringType tbl ty
    Term.synthesizeSyntheticMVarsNoPostponing
    evalNames (← instantiateMVars e)
  let missing := info.ctors.filter (!names.contains ·)
  let extra := names.filter (!info.ctors.contains ·)
  let dups := (names.filter fun n => names.count n > 1).eraseDups
  unless missing.isEmpty && extra.isEmpty && dups.isEmpty do
    throwError "the table does not list the constructors of {indName}:\
      \n  missing: {missing}\n  not a constructor: {extra}\n  listed twice: {dups}"

/-- `#enum_ctors I` defines, for an inductive `I` whose constructors take no
arguments, `I.all`, every constructor in declaration order, and `I.name`, a
constructor's own name (`I.c` is `"c"`): the two tables an enumeration of
names needs, written from the constructor list so that they cannot drift
from it.  Both are ordinary definitions, which the kernel reduces. -/
elab "#enum_ctors " ind:ident : command => do
  let indName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ind
  let .inductInfo info ← getConstInfo indName
    | throwErrorAt ind "{indName} is not an inductive type"
  let T := mkIdent indName
  let ctors := info.ctors.toArray.map mkIdent
  let alts ← info.ctors.toArray.mapM fun c =>
    `(Parser.Term.matchAltExpr| | $(mkIdent c):ident => $(quote c.getString!))
  elabCommand (← `(/-- Every constructor, in declaration order. -/
    def $(mkIdent (`_root_ ++ indName ++ `all)):ident : List $T := [$ctors,*]))
  elabCommand (← `(/-- The constructor's own name. -/
    def $(mkIdent (`_root_ ++ indName ++ `name)):ident : $T → String :=
      fun r => match r with $alts:matchAlt*))

end Check

namespace RuleShapes

/-! ## The origin of each constructor

In `Calculus/Rules.lean`'s order.  A `merged` row is a constructor whose `\find`
covers several taclets: an operator family, a KeY split by the source's
kind (a value against a reference, `…MemRef…`) or by the receiver's (a
mapping against an array). -/


/-- Every `Taclet` constructor, and the solkey taclets it transcribes. -/
def tacletOrigins : List (Lean.Name × KeyOrigin) := [
  -- Step 1: unfold a storage read
  (``Taclet.storageFieldRead_unfold_rightFst, .taclet .storageFieldRead_unfold_rightFst),
  (``Taclet.storageIndexRead_unfold_rightFst, .taclet .storageIndexRead_unfold_rightFst),
  (``Taclet.storageIndexRead_unfold_rightSndIndex, .taclet .storageIndexRead_unfold_rightSndIndex),
  (``Taclet.storageFieldRead_unfold_rightSndResult,
    .merged [.storageFieldRead_unfold_rightSndResult, .storageFieldWriteCaptureSrc]),
  (``Taclet.storageIndexRead_unfold_rightSndResult,
    .merged [.storageIndexRead_unfold_rightSndResult, .storageIndexWriteStorageRefRhsCapture]),
  -- Step 2: decompose a storage write
  (``Taclet.storageFieldWrite_unfold_leftFst, .taclet .storageFieldWrite_unfold_leftFst),
  (``Taclet.storageFieldWriteStorageRef_unfold_leftFst,
    .taclet .storageFieldWriteStorageRef_unfold_leftFst),
  (``Taclet.storageIndexWriteCaptureAllComplexRecv,
    .taclet .storageIndexWriteCaptureAllComplexRecv),
  (``Taclet.storageIndexWriteStorageRefCaptureAllComplexRecv,
    .taclet .storageIndexWriteStorageRefCaptureAllComplexRecv),
  (``Taclet.storageIndexWriteCaptureAllNonSimpleIndex,
    .taclet .storageIndexWriteCaptureAllNonSimpleIndex),
  (``Taclet.storageIndexWriteStorageRefCaptureAllNonSimpleIndex,
    .taclet .storageIndexWriteStorageRefCaptureAllNonSimpleIndex),
  (``Taclet.storageRootWriteValueRhsCapture, .taclet .storageRootWriteValueRhsCapture),
  (``Taclet.fieldWriteValueRhsCapture, .taclet .fieldWriteValueRhsCapture),
  (``Taclet.indexWriteValueRhsCapture, .taclet .indexWriteValueRhsCapture),
  (``Taclet.storageFieldDelete_unfold_leftFst, .taclet .storageFieldDelete_unfold_leftFst),
  (``Taclet.storageIndexDelete_unfold_leftFst, .taclet .storageIndexDelete_unfold_leftFst),
  (``Taclet.storageIndexDeleteNonSimpleIndexCapture,
    .taclet .storageIndexDeleteNonSimpleIndexCapture),
  -- Declarations
  (``Taclet.localValueDeclInitDrop, .taclet .localValueDeclInitDrop),
  (``Taclet.valueDeclSkip, .taclet .valueDeclSkip),
  (``Taclet.storageLocalDeclInitDrop, .taclet .storageLocalDeclInitDrop),
  (``Taclet.storageLocalDeclSkip, .taclet .storageLocalDeclSkip),
  (``Taclet.memoryLocalDeclInitDrop, .taclet .memoryLocalDeclInitDrop),
  (``Taclet.memoryReferenceDeclFreshAlloc, .taclet .memoryReferenceDeclFreshAlloc),
  -- Step 3: storage reads and writes as updates
  (``Taclet.localValueAssign, .taclet .localValueAssign),
  (``Taclet.storageRootReadSelect, .taclet .storageRootReadSelect),
  (``Taclet.storageFieldReadFind, .taclet .storageFieldReadFind),
  (``Taclet.storageIndexReadMappingFind, .taclet .storageIndexReadMappingFind),
  (``Taclet.storageIndexReadArrayFind, .taclet .storageIndexReadArrayFind),
  (``Taclet.storageRootWriteStore, .taclet .storageRootWriteStore),
  (``Taclet.storageRootWriteCopySource, .taclet .storageRootWriteCopySource),
  (``Taclet.storageFieldReadStoreRoot, .taclet .storageFieldReadStoreRoot),
  (``Taclet.storageIndexReadMappingStoreRoot, .taclet .storageIndexReadMappingStoreRoot),
  (``Taclet.storageIndexReadArrayStoreRoot, .taclet .storageIndexReadArrayStoreRoot),
  (``Taclet.storageFieldWriteSave, .taclet .storageFieldWriteSave),
  (``Taclet.storageFieldWriteCopySource, .taclet .storageFieldWriteCopySource),
  (``Taclet.storageIndexWriteMappingSave, .taclet .storageIndexWriteMappingSave),
  (``Taclet.storageIndexWriteArraySave, .taclet .storageIndexWriteArraySave),
  (``Taclet.storageIndexWriteMappingCopySource, .taclet .storageIndexWriteMappingCopySource),
  (``Taclet.storageIndexWriteArrayCopySource, .taclet .storageIndexWriteArrayCopySource),
  (``Taclet.storageLocalRootRebind, .taclet .storageLocalRootRebind),
  (``Taclet.storageFieldReadBindLocalRoot, .taclet .storageFieldReadBindLocalRoot),
  (``Taclet.storageIndexReadMappingBindLocalRoot, .taclet .storageIndexReadMappingBindLocalRoot),
  (``Taclet.storageIndexReadArrayBindLocalRoot, .taclet .storageIndexReadArrayBindLocalRoot),
  (``Taclet.storageIndexReadArrayBindLocalRootMappingElement,
    .taclet .storageIndexReadArrayBindLocalRootMappingElement),
  (``Taclet.storageRootDelete, .taclet .storageRootDelete),
  (``Taclet.storageFieldDelete, .taclet .storageFieldDelete),
  (``Taclet.storageIndexDelete, .taclet .storageIndexDelete),
  (``Taclet.storageIndexArrayDelete, .taclet .storageIndexArrayDelete),
  -- Lengths: KeY reads `sp.length` as the member `length`, so the member-read taclets
  (``Taclet.storageLengthRead, .taclet .storageFieldReadFind),
  (``Taclet.storageLengthRead_unfold_rightFst, .taclet .storageFieldRead_unfold_rightFst),
  (``Taclet.memoryLengthRead, .taclet .memoryFieldRead),
  (``Taclet.memoryLengthRead_unfold_rightFst, .taclet .memoryFieldRead_unfold_rightFst),
  -- Operators: `+ - * ** / %`, then the comparisons, then `&& ||`
  (``Taclet.binopAssignment, .merged [.additionAssignment, .subtractionAssignment,
    .multiplicationAssignment, .powerAssignment, .divisionAssignment, .moduloAssignment,
    .lessThanAssignment, .greaterThanAssignment, .lessEqualAssignment, .greaterEqualAssignment,
    .boolEqualityAssignment, .boolInequalityAssignment,
    .logicalAndAssignment, .logicalOrAssignment,
    .bitAndAssignment, .shiftLeftAssignment, .shiftRightAssignment]),
  (``Taclet.binopUnfoldLeft, .merged [.addition_unfold_left, .subtraction_unfold_left,
    .multiplication_unfold_left, .power_unfold_left, .division_unfold_left, .modulo_unfold_left,
    .lessThanCaptureLhs, .greaterThanCaptureLhs, .lessEqualCaptureLhs, .greaterEqualCaptureLhs,
    .boolEqualityCaptureLhs, .boolInequalityCaptureLhs,
    .logicalAndCaptureLhs, .logicalOrCaptureLhs,
    .bitAnd_unfold_left, .shiftLeft_unfold_left, .shiftRight_unfold_left]),
  -- no `&&`/`||` instance: those are the short-circuit rows below
  (``Taclet.binopUnfoldRight, .merged [.addition_unfold_right, .subtraction_unfold_right,
    .multiplication_unfold_right, .power_unfold_right, .division_unfold_right,
    .modulo_unfold_right,
    .lessThanCaptureRhs, .greaterThanCaptureRhs, .lessEqualCaptureRhs, .greaterEqualCaptureRhs,
    .boolEqualityCaptureRhs, .boolInequalityCaptureRhs,
    .bitAnd_unfold_right, .shiftLeft_unfold_right, .shiftRight_unfold_right]),
  (``Taclet.logicalAndShortCircuitRhs, .taclet .logicalAndShortCircuitRhs),
  (``Taclet.logicalOrShortCircuitRhs, .taclet .logicalOrShortCircuitRhs),
  (``Taclet.unopAssignment, .merged [.unaryMinusAssignment, .logicalNotAssignment]),
  (``Taclet.unopCapture, .merged [.unaryMinusCapture, .logicalNotCapture]),
  -- The conditional: `lhs` is a local, a storage or a memory location
  (``Taclet.ternaryToIf, .merged [.ternaryToIf, .ternaryToIfStorage]),
  (``Taclet.ternaryCaptureCond, .taclet .ternaryCaptureCond),
  -- Compound assignment (`+= -= *= /= %=`) and `++`/`--` (pre, post)
  (``Taclet.localOpAssign, .merged [.localAddAssign, .localSubAssign, .localMulAssign,
    .localDivAssign, .localModAssign,
    .localShiftLeftAssign, .localShiftRightAssign]),
  (``Taclet.storageRootOpAssign, .merged [.storageRootAddAssign, .storageRootSubAssign,
    .storageRootMulAssign, .storageRootDivAssign, .storageRootModAssign]),
  (``Taclet.storageFieldOpAssign, .merged [.storageFieldAddAssign, .storageFieldSubAssign,
    .storageFieldMulAssign, .storageFieldDivAssign, .storageFieldModAssign]),
  (``Taclet.storageIndexMappingOpAssign, .merged [.storageIndexMappingAddAssign,
    .storageIndexMappingSubAssign, .storageIndexMappingMulAssign, .storageIndexMappingDivAssign,
    .storageIndexMappingModAssign]),
  (``Taclet.storageIndexArrayOpAssign, .merged [.storageIndexArrayAddAssign,
    .storageIndexArraySubAssign, .storageIndexArrayMulAssign, .storageIndexArrayDivAssign,
    .storageIndexArrayModAssign]),
  (``Taclet.memoryFieldOpAssign, .merged [.memoryFieldAddAssign, .memoryFieldSubAssign,
    .memoryFieldMulAssign, .memoryFieldDivAssign, .memoryFieldModAssign]),
  (``Taclet.memoryIndexArrayOpAssign, .merged [.memoryIndexArrayAddAssign,
    .memoryIndexArraySubAssign, .memoryIndexArrayMulAssign, .memoryIndexArrayDivAssign,
    .memoryIndexArrayModAssign]),
  (``Taclet.storageFieldOpAssignUnfoldLeftFst, .merged [.storageFieldAddAssign_unfold_leftFst,
    .storageFieldSubAssign_unfold_leftFst, .storageFieldMulAssign_unfold_leftFst,
    .storageFieldDivAssign_unfold_leftFst, .storageFieldModAssign_unfold_leftFst]),
  (``Taclet.storageIndexOpAssignUnfoldLeftFst, .merged [.storageIndexAddAssign_unfold_leftFst,
    .storageIndexSubAssign_unfold_leftFst, .storageIndexMulAssign_unfold_leftFst,
    .storageIndexDivAssign_unfold_leftFst, .storageIndexModAssign_unfold_leftFst]),
  (``Taclet.memoryFieldOpAssignUnfoldLeftFst, .merged [.memoryFieldAddAssign_unfold_leftFst,
    .memoryFieldSubAssign_unfold_leftFst, .memoryFieldMulAssign_unfold_leftFst,
    .memoryFieldDivAssign_unfold_leftFst, .memoryFieldModAssign_unfold_leftFst]),
  (``Taclet.memoryIndexOpAssignUnfoldLeftFst, .merged [.memoryIndexAddAssign_unfold_leftFst,
    .memoryIndexSubAssign_unfold_leftFst, .memoryIndexMulAssign_unfold_leftFst,
    .memoryIndexDivAssign_unfold_leftFst, .memoryIndexModAssign_unfold_leftFst]),
  (``Taclet.compoundAssignValueRhsCapture, .merged [.addAssignValueRhsCapture,
    .subAssignValueRhsCapture, .mulAssignValueRhsCapture, .divAssignValueRhsCapture,
    .modAssignValueRhsCapture]),
  (``Taclet.localIncrement, .merged [.localPreincrement, .localPredecrement,
    .localPostincrement, .localPostdecrement]),
  (``Taclet.storageRootIncrement, .merged [.storageRootPreincrement, .storageRootPredecrement,
    .storageRootPostincrement, .storageRootPostdecrement]),
  (``Taclet.storageFieldIncrement, .merged [.storageFieldPreincrement,
    .storageFieldPredecrement, .storageFieldPostincrement, .storageFieldPostdecrement]),
  (``Taclet.storageIndexIncrement, .merged [
    .storageIndexMappingPreincrement, .storageIndexMappingPredecrement,
    .storageIndexMappingPostincrement, .storageIndexMappingPostdecrement,
    .storageIndexArrayPreincrement, .storageIndexArrayPredecrement,
    .storageIndexArrayPostincrement, .storageIndexArrayPostdecrement]),
  (``Taclet.memoryFieldIncrement, .merged [.memoryFieldPreincrement, .memoryFieldPredecrement,
    .memoryFieldPostincrement, .memoryFieldPostdecrement]),
  (``Taclet.memoryIndexArrayIncrement, .merged [.memoryIndexArrayPreincrement,
    .memoryIndexArrayPredecrement, .memoryIndexArrayPostincrement,
    .memoryIndexArrayPostdecrement]),
  (``Taclet.storageFieldIncrementUnfoldLeftFst, .merged [
    .storageFieldPreincrement_unfold_leftFst, .storageFieldPredecrement_unfold_leftFst,
    .storageFieldPostincrement_unfold_leftFst, .storageFieldPostdecrement_unfold_leftFst]),
  (``Taclet.storageIndexIncrementUnfoldLeftFst, .merged [
    .storageIndexPreincrement_unfold_leftFst, .storageIndexPredecrement_unfold_leftFst,
    .storageIndexPostincrement_unfold_leftFst, .storageIndexPostdecrement_unfold_leftFst]),
  (``Taclet.memoryFieldIncrementUnfoldLeftFst, .merged [
    .memoryFieldPreincrement_unfold_leftFst, .memoryFieldPredecrement_unfold_leftFst,
    .memoryFieldPostincrement_unfold_leftFst, .memoryFieldPostdecrement_unfold_leftFst]),
  (``Taclet.memoryIndexIncrementUnfoldLeftFst, .merged [
    .memoryIndexPreincrement_unfold_leftFst, .memoryIndexPredecrement_unfold_leftFst,
    .memoryIndexPostincrement_unfold_leftFst, .memoryIndexPostdecrement_unfold_leftFst]),
  -- `vp = v++`: KeY has one taclet for the assignment and one for the declaration
  (``Taclet.localAssignIncrement, .merged [
    .localAssignPreincrement, .localAssignPredecrement,
    .localAssignPostincrement, .localAssignPostdecrement,
    .localDeclPreincrement, .localDeclPredecrement,
    .localDeclPostincrement, .localDeclPostdecrement]),
  (``Taclet.storageRootIncrementAssignment, .merged [
    .storageRootPreincrementAssignment, .storageRootPredecrementAssignment,
    .storageRootPostincrementAssignment, .storageRootPostdecrementAssignment]),
  (``Taclet.storageFieldIncrementAssignment, .merged [
    .storageFieldPreincrementAssignment, .storageFieldPredecrementAssignment,
    .storageFieldPostincrementAssignment, .storageFieldPostdecrementAssignment]),
  (``Taclet.storageIndexIncrementAssignment, .merged [
    .storageIndexMappingPreincrementAssignment, .storageIndexMappingPredecrementAssignment,
    .storageIndexMappingPostincrementAssignment, .storageIndexMappingPostdecrementAssignment,
    .storageIndexArrayPreincrementAssignment, .storageIndexArrayPredecrementAssignment,
    .storageIndexArrayPostincrementAssignment, .storageIndexArrayPostdecrementAssignment]),
  (``Taclet.memoryFieldIncrementAssignment, .merged [
    .memoryFieldPreincrementAssignment, .memoryFieldPredecrementAssignment,
    .memoryFieldPostincrementAssignment, .memoryFieldPostdecrementAssignment]),
  (``Taclet.memoryIndexArrayIncrementAssignment, .merged [
    .memoryIndexArrayPreincrementAssignment, .memoryIndexArrayPredecrementAssignment,
    .memoryIndexArrayPostincrementAssignment, .memoryIndexArrayPostdecrementAssignment]),
  -- Arrays
  (``Taclet.storagePushAddAssign, .taclet .storagePushAddAssign),
  (``Taclet.storagePushSubAssign, .taclet .storagePushSubAssign),
  (``Taclet.storagePushMulAssign, .taclet .storagePushMulAssign),
  (``Taclet.storagePushDivAssign, .taclet .storagePushDivAssign),
  (``Taclet.storagePushModAssign, .taclet .storagePushModAssign),
  (``Taclet.storagePushPreincrement, .taclet .storagePushPreincrement),
  (``Taclet.storagePushPostincrement, .taclet .storagePushPostincrement),
  (``Taclet.storagePushPredecrement, .taclet .storagePushPredecrement),
  (``Taclet.storagePushPostdecrement, .taclet .storagePushPostdecrement),
  (``Taclet.pushCompoundAssignValueRhsCapture, .merged [.addAssignValueRhsCapture,
    .subAssignValueRhsCapture, .mulAssignValueRhsCapture, .divAssignValueRhsCapture,
    .modAssignValueRhsCapture]),
  (``Taclet.storagePushValueSave, .taclet .storagePushValueSave),
  (``Taclet.storagePushValueCopySource, .taclet .storagePushValueCopySource),
  (``Taclet.storagePushMemoryCopySource, .taclet .storagePushMemoryCopySource),
  (``Taclet.storagePushValue_unfold_rightFstReferenceArgument,
    .taclet .storagePushValue_unfold_rightFstReferenceArgument),
  (``Taclet.storagePushValue_unfold_rightFstPrimitiveArgument,
    .taclet .storagePushValue_unfold_rightFstPrimitiveArgument),
  (``Taclet.storagePushLengthSave, .taclet .storagePushLengthSave),
  (``Taclet.storagePushLengthSaveReferenceElement,
    .taclet .storagePushLengthSaveReferenceElement),
  (``Taclet.storagePushLengthSaveMappingElement,
    .taclet .storagePushLengthSaveMappingElement),
  (``Taclet.storagePushValue_unfold_rightSndArgument,
    .taclet .storagePushValue_unfold_rightSndArgument),
  (``Taclet.storagePushValue_unfold_leftFstReceiver,
    .taclet .storagePushValue_unfold_leftFstReceiver),
  (``Taclet.storagePush_unfold_leftFstReceiver, .taclet .storagePush_unfold_leftFstReceiver),
  (``Taclet.storagePop_unfold_leftFstReceiver, .taclet .storagePop_unfold_leftFstReceiver),
  (``Taclet.storagePushValue_unfold_leftCallReceiver, .taclet .storagePushValue_unfold_leftCallReceiver),
  (``Taclet.storagePush_unfold_leftCallReceiver, .taclet .storagePush_unfold_leftCallReceiver),
  (``Taclet.storagePop_unfold_leftCallReceiver, .taclet .storagePop_unfold_leftCallReceiver),
  (``Taclet.storagePopSave, .taclet .storagePopSave),
  (``Taclet.storagePopSaveMappingElement, .taclet .storagePopSaveMappingElement),
  (``Taclet.storageLocalRootPush_unfold_leftFstReceiver,
    .taclet .storageLocalRootPush_unfold_leftFstReceiver),
  (``Taclet.storageLocalRootPushBind, .taclet .storageLocalRootPushBind),
  (``Taclet.storageLocalPrimitivePushBind, .taclet .storageLocalPrimitivePushBind),
  (``Taclet.localValuePush_unfold_leftFstReceiver, .taclet .localValuePush_unfold_leftFstReceiver),
  (``Taclet.storageLocalRootPushBindMappingElement,
    .taclet .storageLocalRootPushBindMappingElement),
  -- Transfer
  (``Taclet.transfer_unfold_leftFstReceiver, .taclet .transfer_unfold_leftFstReceiver),
  (``Taclet.transfer_unfold_rightSndArgument, .taclet .transfer_unfold_rightSndArgument),
  (``Taclet.transferNoCallbackBox, .taclet .transferNoCallbackBox),
  (``Taclet.send_unfold_leftFstReceiver, .taclet .send_unfold_leftFstReceiver),
  (``Taclet.send_unfold_rightSndArgument, .taclet .send_unfold_rightSndArgument),
  (``Taclet.sendNoCallbackBox, .taclet .sendNoCallbackBox),
  (``Taclet.sendNoCallbackDiamond, .taclet .sendNoCallbackDiamond),
  -- Memory: `msrc` is a value or a memory reference, so a row covers `…MemRef…` except
  -- for the index captures, which KeY and the table split by the source
  (``Taclet.memoryFieldRead_unfold_rightFst, .taclet .memoryFieldRead_unfold_rightFst),
  (``Taclet.memoryIndexRead_unfold_rightFst, .taclet .memoryIndexRead_unfold_rightFst),
  (``Taclet.memoryIndexRead_unfold_rightSndIndex, .taclet .memoryIndexRead_unfold_rightSndIndex),
  (``Taclet.memoryFieldRead, .taclet .memoryFieldRead),
  (``Taclet.memoryIndexReadArrayValue, .taclet .memoryIndexReadArrayValue),
  (``Taclet.memoryRootRebind, .taclet .memoryRootRebind),
  (``Taclet.memoryFieldReadAliasRoot, .taclet .memoryFieldRead),
  (``Taclet.memoryIndexReadArrayMemory, .taclet .memoryIndexReadArrayMemory),
  (``Taclet.memoryFieldWrite, .taclet .memoryFieldWrite),
  (``Taclet.memoryIndexWriteArray, .taclet .memoryIndexWriteArray),
  (``Taclet.memoryFieldWriteCopy, .taclet .memoryFieldWrite),
  (``Taclet.memoryIndexWriteCopy, .taclet .memoryIndexWriteArray),
  (``Taclet.memoryFieldWrite_unfold_leftFst,
    .merged [.memoryFieldWrite_unfold_leftFst, .memoryFieldWriteMemRef_unfold_leftFst]),
  (``Taclet.memoryIndexWriteCaptureAllComplexRecv,
    .taclet .memoryIndexWriteCaptureAllComplexRecv),
  (``Taclet.memoryIndexWriteMemRefCaptureAllComplexRecv,
    .taclet .memoryIndexWriteMemRefCaptureAllComplexRecv),
  (``Taclet.memoryIndexWriteCaptureAllNonSimpleIndex,
    .taclet .memoryIndexWriteCaptureAllNonSimpleIndex),
  (``Taclet.memoryIndexWriteMemRefCaptureAllNonSimpleIndex,
    .taclet .memoryIndexWriteMemRefCaptureAllNonSimpleIndex),
  (``Taclet.memoryFieldWriteUnfoldSource, .taclet .fieldWriteValueRhsCapture),
  (``Taclet.memoryIndexWriteUnfoldSource, .taclet .indexWriteValueRhsCapture),
  (``Taclet.memoryRootDeleteFreshRebind, .taclet .memoryRootDeleteFreshRebind),
  (``Taclet.memoryFieldDeletePrimitive, .taclet .memoryFieldDeletePrimitive),
  (``Taclet.memoryFieldDeleteReference, .taclet .memoryFieldDeleteReference),
  (``Taclet.memoryIndexDeletePrimitive, .taclet .memoryIndexDeletePrimitive),
  (``Taclet.memoryIndexDeleteReference, .taclet .memoryIndexDeleteReference),
  (``Taclet.memoryFieldDelete_unfold_leftFst, .taclet .memoryFieldDelete_unfold_leftFst),
  (``Taclet.memoryIndexDelete_unfold_leftFst, .taclet .memoryIndexDelete_unfold_leftFst),
  (``Taclet.memoryIndexDeleteNonSimpleIndexCapture,
    .taclet .memoryIndexDeleteNonSimpleIndexCapture),
  (``Taclet.memoryArrayFreshAlloc, .taclet .memoryArrayFreshAlloc),
  (``Taclet.newArrayCapture, .merged [.newArrayCapture, .newArrayCaptureStorageRoot]),
  -- Storage and memory: `mpath` is any memory path, a member one included
  (``Taclet.memoryStorageCopy, .taclet .memoryStorageCopy),
  (``Taclet.memoryStorageCopyUnfold, .taclet .memoryStorageCopyUnfold),
  (``Taclet.memoryToStorageStoreRoot, .taclet .memoryToStorageStoreRoot),
  (``Taclet.memoryToStorageFieldCopyRoot,
    .merged [.memoryToStorageFieldCopyRoot, .memoryToStorageFieldCopyField]),
  (``Taclet.memoryToStorageIndexMappingCopyRoot, .taclet .memoryToStorageIndexMappingCopyRoot),
  (``Taclet.memoryToStorageIndexArrayCopyRoot, .taclet .memoryToStorageIndexArrayCopyRoot),
  (``Taclet.memoryToStorageField_unfold_leftFst, .taclet .memoryToStorageField_unfold_leftFst),
  (``Taclet.memoryToStorageIndexCaptureAllComplexRecv,
    .taclet .memoryToStorageIndexCaptureAllComplexRecv),
  (``Taclet.memoryToStorageIndexCaptureAllNonSimpleIndex,
    .taclet .memoryToStorageIndexCaptureAllNonSimpleIndex),
  -- Control flow: an `if` without `else` is one with an empty `else`
  (``Taclet.ifElseUnfold, .merged [.ifUnfold, .ifElseUnfold]),
  (``Taclet.ifElseSplit, .merged [.ifSplit, .ifElseSplit]),
  (``Taclet.requireConditionCapture, .taclet .requireConditionCapture),
  (``Taclet.requireSimple, .taclet .requireSimple),
  (``Taclet.assertConditionCapture, .taclet .assertConditionCapture),
  (``Taclet.assertSimple, .taclet .assertSimple),
  (``Taclet.revertBox, .taclet .revertBox),
  (``Taclet.revertDiamond, .taclet .revertDiamond),
  (``Taclet.whileUnwind, .taclet .whileUnwind),
  (``Taclet.whileInvariantBox, .taclet .whileInvariantBox),
  (``Taclet.whileInvariantDiamond, .taclet .whileInvariantDiamond),
  -- Calls
  -- a call's body runs as a block of its own frame, popped (or dropped from
  -- under its return variables) after it: the expansion claims `functionFrameEmpty`
  (``Taclet.functionBodyExpand, .merged [.functionBodyExpand, .functionFrameEmpty]),
  -- solkey `671f6762a9` splits it off `functionBodyExpand`: a call without targets
  (``Taclet.internalCallExpand, .merged [.internalCallExpand, .functionFrameEmpty]),
  (``Taclet.tryCallNoCallbackBox, .taclet .tryCallNoCallbackBox),
  -- Blocks: a block is a statement (`Stmt.block`), its end a frame (`Frames.pop .block`)
  (``Taclet.blockEmpty, .taclet .blockEmpty) ]

#check_constructor_table Taclet, tacletOrigins.map Prod.fst

/-- The callback taclets (`Calculus/CallbackRules.lean`'s `CallbackTaclet`, the other
`transferSemantics`), and the solkey taclets they transcribe. -/
def callbackOrigins : List (Lean.Name × KeyOrigin) := [
  (``CallbackTaclet.transferWithCallbackBox, .taclet .transferWithCallbackBox),
  (``CallbackTaclet.sendWithCallbackBox, .taclet .sendWithCallbackBox),
  (``CallbackTaclet.sendWithCallbackDiamond, .taclet .sendWithCallbackDiamond),
  (``CallbackTaclet.tryCallWithCallbackBox, .taclet .tryCallWithCallbackBox) ]

#check_constructor_table CallbackTaclet, callbackOrigins.map Prod.fst

/-- The ported storage taclets (`Calculus/PortedStorage.lean`'s `StorageTaclet`,
sound by `StorageTaclet.sound`), and the solkey taclets they transcribe.

The keys are plain name literals, not double-backtick names: importing
`PortedStorage` here would put the soundness development and the rule
notation under every importer of this table (heartbeat budget), so the
constructor check of this list belongs in a module importing both. -/
def storageOrigins : List (Lean.Name × KeyOrigin) := [
  (`Solidity.PortedStorage.StorageTaclet.storageCopyAssignmentValue,
    .taclet .storageCopyAssignmentValue),
  (`Solidity.PortedStorage.StorageTaclet.storagePopReferenceDiscard,
    .taclet .storagePopReferenceDiscard),
  (`Solidity.PortedStorage.StorageTaclet.storagePopReference_unfold_leftFstReceiver,
    .taclet .storagePopReference_unfold_leftFstReceiver),
  (`Solidity.PortedStorage.StorageTaclet.storagePopReference_unfold_leftCallReceiver,
    .taclet .storagePopReference_unfold_leftCallReceiver),
  (`Solidity.PortedStorage.StorageTaclet.storageFieldRead_unfold_rightCallReceiver,
    .taclet .storageFieldRead_unfold_rightCallReceiver),
  (`Solidity.PortedStorage.StorageTaclet.storageIndexRead_unfold_rightCallReceiver,
    .taclet .storageIndexRead_unfold_rightCallReceiver),
  (`Solidity.PortedStorage.StorageTaclet.storageLocalRootPush_unfold_leftCallReceiver,
    .taclet .storageLocalRootPush_unfold_leftCallReceiver) ]

/-- The ported memory capture taclets (`Calculus/PortedMemory.lean`'s
`PortedMemoryTaclet`, sound by `PortedMemoryTaclet.sound`), and the solkey
taclets they transcribe.  A read taclet is two constructors, the target in
storage and in memory; `memoryIndexWriteStorageRefRhsCapture` is the rule
derived from `Taclet.blockEmpty` on the hoisted form.

The keys are plain name literals, as `storageOrigins`'s are, for the same
reason; the constructor check is Calculus/PortedMemory/Origins.lean (deleted; no longer checked). -/
def memoryOrigins : List (Lean.Name × KeyOrigin) := [
  (`Solidity.PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResult,
    .taclet .memoryFieldRead_unfold_rightSndResult),
  (`Solidity.PortedMemoryTaclet.memoryFieldRead_unfold_rightSndResultMemory,
    .taclet .memoryFieldRead_unfold_rightSndResult),
  (`Solidity.PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResult,
    .taclet .memoryIndexRead_unfold_rightSndResult),
  (`Solidity.PortedMemoryTaclet.memoryIndexRead_unfold_rightSndResultMemory,
    .taclet .memoryIndexRead_unfold_rightSndResult),
  (`Solidity.PortedMemoryTaclet.memoryFieldWriteCaptureSrc,
    .taclet .memoryFieldWriteCaptureSrc),
  (`Solidity.PortedMemoryTaclet.memoryIndexWriteMemRefRhsCapture,
    .taclet .memoryIndexWriteMemRefRhsCapture),
  (`Solidity.PortedMemoryTaclet.memoryIndexWriteStorageRefRhsCapture,
    .taclet .memoryIndexWriteStorageRefRhsCapture) ]

/-! ## KeY's taclet at an operator

A `merged` row of an operator family lists KeY's taclets in the order of
its operators (`operatorOrder`): the proof tree prints a node as KeY's
taclet at the operator its statement has (`keyTacletAt`), `additionAssignment`
where the row is `binopAssignment`.  A row split by something other than the
operator (a mapping against an array) is not listed, and prints under its
own name.  `localAssignIncrement`'s row also lists KeY's declaration
taclets, after the four of the assignment; the rule fires only on the
assignment (a declaration reaches it through `localValueDeclInitDrop`), so
its operator picks one of the first four. -/

/-- The operators of a merged row, in the order of its taclets. -/
def operatorOrder : List (Lean.Name × List Lean.Name) :=
  let arith := [``BinOp.add, ``BinOp.sub, ``BinOp.mul, ``BinOp.pow, ``BinOp.div, ``BinOp.mod]
  let cmp := [``BinOp.lt, ``BinOp.gt, ``BinOp.le, ``BinOp.ge, ``BinOp.eqB, ``BinOp.neB]
  let compound := [``BinOp.add, ``BinOp.sub, ``BinOp.mul, ``BinOp.div, ``BinOp.mod]
  let incDec := [``IncDec.preInc, ``IncDec.preDec, ``IncDec.postInc, ``IncDec.postDec]
  let bits := [``BinOp.band, ``BinOp.shl, ``BinOp.shr]
  [(``Taclet.binopAssignment, arith ++ cmp ++ [``BinOp.and, ``BinOp.or] ++ bits),
   (``Taclet.binopUnfoldLeft, arith ++ cmp ++ [``BinOp.and, ``BinOp.or] ++ bits),
   (``Taclet.binopUnfoldRight, arith ++ cmp ++ bits),
   (``Taclet.unopAssignment, [``UnOp.neg, ``UnOp.not]),
   (``Taclet.unopCapture, [``UnOp.neg, ``UnOp.not])] ++
  [(``Taclet.localOpAssign, compound ++ [``BinOp.shl, ``BinOp.shr])] ++
  ([``Taclet.storageRootOpAssign, ``Taclet.storageFieldOpAssign,
    ``Taclet.storageIndexMappingOpAssign, ``Taclet.storageIndexArrayOpAssign,
    ``Taclet.memoryFieldOpAssign, ``Taclet.memoryIndexArrayOpAssign,
    ``Taclet.storageFieldOpAssignUnfoldLeftFst, ``Taclet.storageIndexOpAssignUnfoldLeftFst,
    ``Taclet.memoryFieldOpAssignUnfoldLeftFst, ``Taclet.memoryIndexOpAssignUnfoldLeftFst,
    ``Taclet.compoundAssignValueRhsCapture, ``Taclet.pushCompoundAssignValueRhsCapture].map (·, compound)) ++
  ([``Taclet.localIncrement, ``Taclet.storageRootIncrement, ``Taclet.storageFieldIncrement,
    ``Taclet.memoryFieldIncrement, ``Taclet.memoryIndexArrayIncrement,
    ``Taclet.storageFieldIncrementUnfoldLeftFst, ``Taclet.storageIndexIncrementUnfoldLeftFst,
    ``Taclet.memoryFieldIncrementUnfoldLeftFst, ``Taclet.memoryIndexIncrementUnfoldLeftFst,
    ``Taclet.storageRootIncrementAssignment, ``Taclet.storageFieldIncrementAssignment,
    ``Taclet.memoryFieldIncrementAssignment, ``Taclet.memoryIndexArrayIncrementAssignment,
    ``Taclet.localAssignIncrement].map
    (·, incDec))

/-- KeY's taclet for the row of the constructor `c` at the operator `op` (a
constructor of `BinOp`, `UnOp` or `IncDec`). -/
def keyTacletAt (c op : Lean.Name) : Option KeyTaclet := do
  let ops ← operatorOrder.lookup c
  let .merged ts ← tacletOrigins.lookup c | none
  (ops.zip ts).lookup op

-- Every listed row is merged, one taclet per operator (`localAssignIncrement`'s
-- then the declaration's four).
#guard operatorOrder.all fun (c, ops) =>
  match tacletOrigins.lookup c with
  | some (.merged ts) =>
    ts.length == ops.length || (c == ``Taclet.localAssignIncrement && ts.length == 2 * ops.length)
  | _ => false

#guard keyTacletAt ``Taclet.binopAssignment ``BinOp.eqB == some .boolEqualityAssignment
#guard keyTacletAt ``Taclet.storageFieldIncrement ``IncDec.postDec ==
  some .storageFieldPostdecrement
#guard keyTacletAt ``Taclet.localAssignIncrement ``IncDec.postInc ==
  some .localAssignPostincrement

/-! ## Which KeY taclets the table claims -/

/-- Whether some row names the taclet. -/
def claims (t : KeyTaclet) : Bool :=
  (tacletOrigins ++ callbackOrigins ++ storageOrigins ++ memoryOrigins).any fun r => r.2.taclets.contains t

/-- Every taclet some row names, in `KeyTaclet.all`'s order. -/
def claimedTaclets : List KeyTaclet := KeyTaclet.all.filter claims

/-- The taclets of `solidityProgramRules.key` that **no** row claims, and why.

* `emptyModality` — a rule of `⊢`, not of a statement: `Proves.empty`
  (`emptyModality`), which the proof tree prints under this name.  The
  table lists `Taclet` constructors only, so it does not claim it.
* `blockReturn`, `functionFrameReturn` — architectural.  Returns are
  lowered at elaboration (`lowerReturns`: a `return` in a block splices the
  block into the statements after it, which is `blockReturn`'s effect), so
  there is no `return` in `Stmt` to rewrite.
* `ifTrue`, `ifFalse`, `ifElseTrue`, `ifElseFalse`, `ifElseNegated` — the
  `concrete_solidity` shortcuts on a literal or negated condition.  A literal is
  simple, so `ifElseSplit` applies and one of its goals assumes `true = false`;
  `!se` is not simple, so `ifElseUnfold` captures it.  They are strategy, and
  the table has no strategy.
* `localCopyAssignmentValue`,
  `local{Add,Sub,Mul,Div,Mod}AssignmentValue` — architectural.  An
  assignment inside an expression is lowered at elaboration (`hoist`: the
  right-hand side held in a fresh local, the write made before the
  statement, the value the local or the target read again), as an `++`
  inside an expression is, so no `Stmt` assigns inside a value.
* `loopNormalize` — architectural.  solkey's `normalize_loop` turns a loop's
  `break`, `continue` and `return` into flags; here `lowerLoops` does it at
  elaboration, so every loop `Stmt` is already normal.
* `discard{Add,Sub,Mul,Div,Mod,Pow}Expression` — architectural.  A discarded
  operator's value, `a + b;`, is imported as the declaration of a fresh local
  holding it (`discardedK`, `Frontend/SolcJson.lean`), which is these rules'
  `\replacewith`; its effects and its revert are the declaration's.
* `transferNoCallbackDiamond`, `transferWithCallbackDiamond` — a payment
  under the diamond.  solkey's diamond rules owe a "non-negative amount" goal
  and book the payment; here a payment has a rule under the box only, and the
  diamond closes to `false` (`LeanTaclet.transferDiamond`): whether the world
  pays is the compiler theorem's, not the calculus's.
A send has its diamond with callbacks and without (`sendNoCallbackDiamond`,
`sendWithCallbackDiamond`): a refused send is an outcome of the run
(`TRun.send`), not the world's.

The other semantics of `transfer` and `send`, `transferWithCallbackBox`,
`sendWithCallbackBox` and `sendWithCallbackDiamond`, are claimed by
`callbackOrigins`; the seven storage taclets the elaborator answers by
`storageOrigins`; the five memory capture taclets by `memoryOrigins`. -/
def unclaimedTaclets : List KeyTaclet :=
  [ .emptyModality, .blockReturn, .functionFrameReturn,
    .ifTrue, .ifFalse, .ifElseTrue, .ifElseFalse, .ifElseNegated,
    .localCopyAssignmentValue, .localAddAssignmentValue,
    .localSubAssignmentValue, .localMulAssignmentValue, .localDivAssignmentValue,
    .localModAssignmentValue,
    .discardAddExpression, .discardSubExpression, .discardMulExpression, .discardDivExpression,
    .discardModExpression, .discardPowExpression,
    .loopNormalize,
    .transferNoCallbackDiamond, .transferWithCallbackDiamond ]

/-- Added upstream rules still awaiting correspondence and soundness review.
These are migration gaps, not implemented or architecturally excused rules. -/
def migrationPendingTaclets : List KeyTaclet :=
  []

/-- **The coverage fact**: the corpus splits into what the table claims and
what this file excuses or records as pending migration work. Exactly one
category holds; pending work is not implementation coverage.  A taclet
that appears upstream and is never ported fails this, and so does a row that
claims a taclet the list above excuses. -/
theorem taclets_partitioned :
    KeyTaclet.all.all (fun t =>
      (if claims t then (1 : Nat) else 0) +
      (if unclaimedTaclets.contains t then 1 else 0) +
      (if migrationPendingTaclets.contains t then 1 else 0) == 1) = true := by
  decide +kernel

theorem claimedTaclets_count : claimedTaclets.length = 354 := by decide +kernel

theorem unclaimedTaclets_count : unclaimedTaclets.length = 23 := by decide +kernel

/-! ## The rules with no taclet

A rule upstream has no counterpart for is a `LeanTaclet`, not a `Taclet`, so
every row above claims a taclet. The Lean-only rules include:
`functionCallArgCapture`, printed as `unfoldArgument`, which solkey's
`docs/net.md` lists as missing (its `ExpandFunctionBody` binds the parameters
to the arguments as they are; here a parameter is bound to a ready argument
only, so that inlining is exact); `tryCallDiamond`, a `try` under the
diamond closed to `false`, where solkey has no rule (a call may revert in the
caller, which no formula rules out); and `transferDiamond`, a payment under
the diamond closed to `false`, where solkey's diamond rules are not ported;
`assumeFalse`, the statement `ignoringOverflow { … }` writes, closed to
`true` (solkey has no such statement); `loopExit`, the loop at its bound; and
`whileClose` and `whileNoVariantDiamond`, a loop with an invariant closed to
`false` where its body has no frame or, under the diamond, it has no
variant (solkey unwinds those). `loopLexErase` erases typed tuples under the
box and in unsupported diamond fragments. `whileInvariantLexDiamond` checks
every declared component and strict lexicographic decrease in the supported
ordinary diamond fragment, retaining its exhaustion policy. `pushCompoundUnfoldReceiver` and
`pushIncrementUnfoldReceiver`, which capture a complex receiver when push is
used as an arithmetic lvalue (upstream only captures the receiver of a bare
push statement). `pushMemorySourceCapture` handles a complex memory push
source; `storageMemorySourceSave` handles an embedded memory snapshot source
of an internal storage assignment. `tryCallSelfBox` and `tryCallSelfDiamond`
are a `try` whose callee is the contract's own function, run in its frame
(`docs/options.md` O8): solkey's `try` never runs a callee. `recursiveCallUnfold`
is a recursive call read as the call of its body's next frame
(`Stmt.callRec`), where solkey inlines without end. `hashAssignment` reads
the hashing builtins, which solkey does not have. `revertDataBox`, `revertDataDiamond`,
`catchDataBox` and `catchDataDiamond` read revert data, which solkey does not
keep (`docs/semantic-gaps.md`, "Revert data"). `ifElseJoin` is KeY's join
after a conditional, which solkey does not run: it splits. `internalCallSummary` is KeY's
contract-based method call with a derived contract, which solkey does not
run: it inlines. The list is checked against the
constructors, so one added later has to say so here. -/

/-- Every `LeanTaclet` constructor. -/
def leanTaclets : List Lean.Name :=
  [``LeanTaclet.addmodAssignment, ``LeanTaclet.mulmodAssignment, ``LeanTaclet.hashAssignment,
    ``LeanTaclet.functionCallArgCapture, ``LeanTaclet.tryCallDiamond, ``LeanTaclet.transferDiamond,
    ``LeanTaclet.assumeFalse, ``LeanTaclet.loopExit, ``LeanTaclet.loopLexErase, ``LeanTaclet.whileInvariantLexDiamond,
    ``LeanTaclet.whileClose, ``LeanTaclet.whileNoVariantDiamond,
    ``LeanTaclet.pushCompoundUnfoldReceiver, ``LeanTaclet.pushIncrementUnfoldReceiver,
    ``LeanTaclet.storageMemorySourceSave, ``LeanTaclet.pushMemorySourceCapture,
    ``LeanTaclet.storageFixedCopySave, ``LeanTaclet.pushFixedCopySave,
    ``LeanTaclet.tryCallSelfBox, ``LeanTaclet.tryCallSelfDiamond, ``LeanTaclet.recursiveCallUnfold,
    ``LeanTaclet.revertDataBox, ``LeanTaclet.revertDataDiamond, ``LeanTaclet.catchDataBox,
    ``LeanTaclet.catchDataDiamond, ``LeanTaclet.ifElseJoin, ``LeanTaclet.ifElseJoinSequence, ``LeanTaclet.internalCallSummary]

#check_constructor_table LeanTaclet, leanTaclets

/-! ## `\heuristics` agree within a row

`\heuristics` is KeY's strategy annotation (`KeyTaclets.lean`) and the table
has no strategy, but it is still information about the calculus: a row whose
taclets sat in two rule sets would be merging taclets KeY treats differently.
None does, and no row claims a `concrete_solidity` taclet — those are exactly
the five literal-condition `if` rules excused above. -/

/-- The rule sets a row's taclets are filed under. -/
def heuristics (o : KeyOrigin) : List Heuristic :=
  (o.taclets.map KeyTaclet.heuristic).eraseDups

theorem heuristics_agree :
    tacletOrigins.all (fun r => (heuristics r.2).length == 1) = true := by
  decide +kernel

theorem concrete_unclaimed :
    claimedTaclets.all (fun t => t.heuristic != .concreteSolidity) = true := by
  decide +kernel

end RuleShapes
end Solidity
