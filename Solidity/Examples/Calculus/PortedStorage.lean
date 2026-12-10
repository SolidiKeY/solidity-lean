import Solidity.Calculus.PortedStorage.Print
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close
import Solidity.Calculus.ProvesDerive
import Solidity.Syntax.Splice

/-!
# The ported storage rules, used

`Calculus/PortedStorage.lean`'s seven rules: the lines they print, four of
the forms against what `sol{ … }` elaborates their source to, and one
derivation per rule: the rule's step, then the calculus on its premise
(`sol_derive`).  The forms are written by their constructors: no source
reader gives a statement the elaborator lowers away.
-/

namespace Solidity.Examples.Calculus.PortedStorage

open Solidity.PortedStorage
open scoped Solidity.Scoped

/-- A state variable, two arrays, a nested array, and three getters that
return storage pointers. -/
def Ported : Contract := contract!{
  uint total; uint[] values; uint[][] matrix; Person alice; Person[] people;
  function valuesRef() returns (uint[] storage r) { r = values; }
  function who() returns (Person storage r) { r = alice; }
  function peopleRef() returns (Person[] storage r) { r = people; }
}

local instance : InContract := ⟨Ported⟩

/--
info: dl{ ⟨[ v = (sp = e); ]⟩ ⇝ ⟨[ pvType pv = e; sp = pv; v = pv; ]⟩ }
dl{ ⟨[ sp.pop; ]⟩ ⇝ ⟨[ ]⟩ }
dl{ ⟨[ nsp.pop; ]⟩ ⇝ ⟨[ aliasType storage sp = nsp; sp.pop; ]⟩ }
dl{ ⟨[ fc.pop; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; sp.pop; ]⟩ }
dl{ ⟨[ lhs = fc.fld; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lhs = sp.fld; ]⟩ }
dl{ ⟨[ lhs = fc[ie]; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lhs = sp[ie]; ]⟩ }
dl{ ⟨[ lsv = fc.push(); ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lsv = sp.push(); ]⟩ }
-/
#guard_msgs in
run_meta do
  let .inductInfo ind ← Lean.getConstInfo ``StorageTaclet | return
  let lines ← ind.ctors.mapM fun c => do
    Lean.Meta.forallTelescopeReducing (← Lean.getConstInfo c).type fun _ t => Lean.Meta.ppExpr t
  Lean.logInfo (Lean.Format.joinSep lines "\n")

/-! ## The forms -/

/-- `valuesRef()`'s body. -/
def valuesBody : Prog Ported [.alias (.array (.prim .uint))] [.alias (.array (.prim .uint))] :=
  .cons (.rebind .here (.path (.loc (.root "values" rfl)))) .nil

/-- `who()`'s body. -/
def whoBody : Prog Ported [.alias (.struct "Person")] [.alias (.struct "Person")] :=
  .cons (.rebind .here (.path (.loc (.root "alice" rfl)))) .nil

/-- `peopleRef()`'s body. -/
def peopleBody : Prog Ported [.alias (.array (.ref (.struct "Person")))]
    [.alias (.array (.ref (.struct "Person")))] :=
  .cons (.rebind .here (.path (.loc (.root "people" rfl)))) .nil

/-- `v + 1` -/
def succV : Val Ported [.val .uint] .uint :=
  .binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))

/-- `v = (total = v + 1);` -/
def copyValue : Find Ported [.val .uint] := .assignValue .here (.root "total" rfl) succV

/-- `values.pop;` -/
def discard : Find Ported [] := .popRef (.loc (.root "values" rfl))

/-- `matrix[0].pop;` -/
def discardAt : Find Ported [] :=
  .popRef (.loc (.index (.arr .dyn) (.loc (.root "matrix" rfl)) (.simple (.lit 0 rfl))))

/-- `valuesRef().pop;` -/
def discardCall : Find Ported [] := .callPopRef "valuesRef" .nil (fsp 2) valuesBody

/-- `v = who().age;` -/
def fieldRead : Find Ported [.val .uint] :=
  .callFieldRead (.local .here) "who" .nil (fsp 2) whoBody "age" rfl

/-- `v = valuesRef()[0];` -/
def indexRead : Find Ported [.val .uint] :=
  .callIndexRead (.local .here) (.arr .dyn) "valuesRef" .nil (fsp 2) valuesBody (.simple (.lit 0 rfl))

/-- `p = peopleRef().push();` -/
def pushBind : Find Ported [.alias (.struct "Person")] :=
  .callPush .here "peopleRef" .nil (fsp 2) peopleBody rfl

/-! ### What the elaborator emits -/

/-- `uint v; v = (total = v + 1);` (a literal right-hand side is written
twice instead, `total = 1; v = 1;`, with no local). -/
example : (sol[Ported]{ uint v; v = (total = v + 1); } : Prog Ported [] _) =
    .cons (.declLocal .uint (.user "v") none)
      (assignValueProg 1 .here (.root "total" rfl) succV) := rfl

/-- `uint v; v = who().age;` -/
example : (sol[Ported]{ uint v; v = who().age; } : Prog Ported [] _) =
    .cons (.declLocal .uint (.user "v") none)
      (callFieldReadProg 1 (.local .here) "who" .nil (fsp 2) whoBody "age" rfl) := rfl

/-- `uint v; v = valuesRef()[0];` -/
example : (sol[Ported]{ uint v; v = valuesRef()[0]; } : Prog Ported [] _) =
    .cons (.declLocal .uint (.user "v") none)
      (callIndexReadProg 1 (.local .here) (.arr .dyn) "valuesRef" .nil (fsp 2) valuesBody
        (.simple (.lit 0 rfl))) := rfl

/-- `Person storage p = alice; p = peopleRef().push();` -/
example : (sol[Ported]{ Person storage p = alice; p = peopleRef().push(); } : Prog Ported [] _) =
    .cons (.declStorage (.struct "Person") (.user "p") (some (.path (.loc (.root "alice" rfl)))))
      (callPushProg 1 .here "peopleRef" .nil (fsp 2) peopleBody rfl) := rfl

/-! ## One derivation per rule, under the box unless said -/

/-- `v = (total = v + 1);` for every `v` (the sum may leave `uint`). -/
theorem copyValue_valid :
    Fml.Valid (.all (.user "v") .uint (.modal .box (.cons (copyValue.stmt 1) .nil) .nil .tt)) := by
  refine StorageTaclet.storageCopyAssignmentValue.valid_all _ ?_
  apply Proves.fmlValid; sol_derive

/-- `values.pop;` ends: nothing runs. -/
theorem discard_valid : Fml.Valid (.modal .diamond (.cons (discard.stmt 1) .nil) .nil .tt) := by
  refine (StorageTaclet.storagePopReferenceDiscard rfl fun _ => ⟨_, rfl⟩).valid ?_
  apply Proves.fmlValid; sol_derive

/-- `matrix[0].pop;`: the receiver captured (its index checked), then
`sp.pop;`, a form again, which the calculus runs as its block. -/
theorem discardAt_valid : Fml.Valid (.modal .box (.cons (discardAt.stmt 1) .nil) .nil .tt) := by
  refine (StorageTaclet.storagePopReference_unfold_leftFstReceiver rfl).valid ?_
  apply Proves.fmlValid; sol_derive

/-- `valuesRef().pop;`: the call inlined, its pointer captured, then `sp.pop;`. -/
theorem discardCall_valid : Fml.Valid (.modal .box (.cons (discardCall.stmt 1) .nil) .nil .tt) := by
  refine StorageTaclet.storagePopReference_unfold_leftCallReceiver.valid ?_
  apply Proves.fmlValid; sol_derive

/-- `v = who().age;` for every `v`. -/
theorem fieldRead_valid :
    Fml.Valid (.all (.user "v") .uint (.modal .box (.cons (fieldRead.stmt 1) .nil) .nil .tt)) := by
  refine StorageTaclet.storageFieldRead_unfold_rightCallReceiver.valid_all _ ?_
  apply Proves.fmlValid; sol_derive

/-- `v = valuesRef()[0];` for every `v`. -/
theorem indexRead_valid :
    Fml.Valid (.all (.user "v") .uint (.modal .box (.cons (indexRead.stmt 1) .nil) .nil .tt)) := by
  refine StorageTaclet.storageIndexRead_unfold_rightCallReceiver.valid_all _ ?_
  apply Proves.fmlValid; sol_derive

/-- `p = peopleRef().push();` for every pointer `p`. -/
theorem pushBind_valid : Fml.Valid (.bind .box (.user "p") (.alias (.struct "Person"))
    (.modal .box (.cons (pushBind.stmt 1) .nil) .nil .tt)) := by
  refine StorageTaclet.storageLocalRootPush_unfold_leftCallReceiver.valid_bind _ ?_
  apply Proves.fmlValid; sol_derive

/-! ## The discard at an unset pointer

`uint[] storage p; p.pop;`: the lowered declaration reads `p`, which reverts
where `p` is unset, so the form does not end there, while `⟨ ⟩ true` holds.
`storagePopReferenceDiscard` is therefore the box's at a pointer. -/

/-- `p.pop;` -/
def discardPointer : Find Ported [.alias (.array (.prim .uint))] := .popRef (.alias .here)

/-- `p.pop;` does not end for every `p`: not for the unset one. -/
theorem discard_unset_refuted :
    ¬ Fml.Valid (.bind .diamond (.user "p") (.alias (.array (.prim .uint)))
      (.modal .diamond (.cons (discardPointer.stmt 1) .nil) .nil .tt)) := by
  intro h
  have h' : holds ((State.init Ported).push (t := .alias (.array (.prim .uint))) none)
      (.modal .diamond (.cons (discardPointer.stmt 1) .nil) .nil .tt) := h (State.init Ported) none
  rw [holds_modal_iff, runSt_cons_frames] at h'
  exact nomatch h'.1

/-- Under the box it does, by the rule. -/
theorem discardPointer_valid : Fml.Valid (.bind .box (.user "p") (.alias (.array (.prim .uint)))
    (.modal .box (.cons (discardPointer.stmt 1) .nil) .nil .tt)) := by
  refine (show StorageTaclet Ported 1 .box discardPointer _ from
    .storagePopReferenceDiscard rfl nofun).valid_bind _ ?_
  apply Proves.fmlValid; sol_derive

end Solidity.Examples.Calculus.PortedStorage
