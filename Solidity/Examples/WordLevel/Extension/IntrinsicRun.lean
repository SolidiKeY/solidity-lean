import Solidity.WordLevel.Extension.IntrinsicRun
import Solidity.Yul.Layout.View

/-!
# Word-level pilot programs run by the intrinsic semantics

`uint n; Toggle t;` (`Toggle` is `{ bool on; uint n; }`, as in
`Examples/WordLevel/Toggle.lean`) and the pilot program
`n = 5; t.on = true; t.n = n;`: its embedding is the typed syntax's
assignments to `n`, `t.on` and `t.n`; the intrinsic run (by the kernel, and
compiled) reaches the storage the pilot's run computes; and the EVM code the
certified pipeline emits observes the same trees.
-/

namespace Solidity.Examples.WordLevel.Extension.IntrinsicRun

open Solidity.WordLevel
open Solidity.Goals.Shrink

/-- `uint n; Toggle t;` -/
def toggle : Contract := { vars := [("n", .prim .uint), ("t", .ref (.struct "Toggle"))] }

/-- `uint n; Toggle t;` is in the pilot fragment. -/
theorem toggle_frag : Frag toggle := ⟨by decide, by decide⟩

/-- The `uint` literal `5`. -/
def five : PrimTy.uint.Denote := (⟨5, by decide⟩ : {n : Int // PrimTy.uint.inRange n = true})

/-- `n` -/
def pn : TPath toggle .uint := .root .here
/-- `t.on` -/
def pon : TPath toggle .bool := .member (.there .here) .here
/-- `t.n` -/
def ptn : TPath toggle .uint := .member (.there .here) (.there .here)

/-- `n = 5; t.on = true; t.n = n;` -/
def prog : TStmt toggle :=
  .seq (.write pn (.lit five)) (.seq (.write pon (.lit (true : Bool))) (.write ptn (.read pn)))

/-- The embedding: three assignments of the typed syntax, by name. -/
example : (prog.toProg : Prog toggle [] []) =
    .cons (.assign (.root "n" rfl) (.val (.simple (.lit 5 (by decide)))))
      (.cons (.assign (.field (.loc (.root "t" rfl)) "on" rfl) (.val (.simple (.bool true))))
        (.cons (.assign (.field (.loc (.root "t" rfl)) "n" rfl) (.val (.read (.root "n" rfl))))
          .nil)) := rfl

/-- The pilot's run, observed. -/
example : SFields.trees (prog.run (Storage.init toggle)) =
    [some (.leaf 5), some (.node [.leaf 1, .leaf 5])] := rfl

/-- The same, from the correspondence theorem. -/
example : (Prog.run (State.init toggle) (prog.toProg : Prog toggle [] [])) =
    .ok ⟨(State.init toggle).withStorage (prog.run (Storage.init toggle)), List.prefix_refl _⟩ :=
  prog.toProg_run _

/-- The intrinsic run, compiled (`Prog.runR` is `implemented_by Prog.runC`): `n`, `t.on` and `t.n` read back. -/
def finalReads : Option (Int × Bool × Int) :=
  match Prog.run (State.init toggle) (prog.toProg : Prog toggle [] []) with
  | .ok o => some ((pn.get o.st.storage).1, (pon.get o.st.storage : Bool), (ptn.get o.st.storage).1)
  | .error _ => none

#guard finalReads == some (5, true, 5)

/-- The same reads, by the kernel (`Stmt.runR`). -/
example : finalReads = some (5, true, 5) := by decide +kernel

/-- From any state with a local, the frame is kept. -/
example (σ : State toggle [.val .uint]) :
    ∃ o, Prog.run σ (prog.toProg : Prog toggle _ _) = .ok o ∧
      o.st.storage = prog.run σ.storage ∧ o.st.net = σ.net ∧ HEq o.st.env σ.env := by
  obtain ⟨o, h, hs, _, _, he, hn, _⟩ := prog.toProg_run_frame σ
  exact ⟨o, h, hs, hn, he⟩

/-- The certified EVM code at the repository's view observes the intrinsic
run's final storage. -/
example (P : Params) (r : Nat) :
    ∃ o, Prog.run (State.init toggle) (prog.toProg : Prog toggle [] []) = .ok o ∧
      (evmLang Yul.Layout.view.geometry P toggle).sem
          (WStmt.toEvm (prog.compile Yul.Layout.view.geometry P)) (encode (State.init toggle).storage) r =
        constant (some (SFields.trees o.st.storage)) r :=
  by
  obtain ⟨o, h, _, he⟩ :=
    prog.toProg_sem Yul.Layout.view_geometric P toggle_frag (State.init toggle) r
  exact ⟨o, h, he⟩

/-- From the initial state and its `encode`d machine, the intrinsic run and the
certified EVM code end related. -/
example (P : Params) :
    ∃ o e', Prog.run (State.init toggle) (prog.toProg : Prog toggle [] []) = .ok o ∧
      Rel Yul.Layout.view.geometry P toggle o.st.storage (physOf e') := by
  obtain ⟨o, e', h, _, _, _, hr⟩ := prog.toProg_evm Yul.Layout.view_geometric P toggle_frag
    (State.init toggle) (encode (State.init toggle).storage)
    (encode_rel Yul.Layout.view_geometric P toggle_frag _) (fun _ => rfl)
  exact ⟨o, e', h, hr⟩

end Solidity.Examples.WordLevel.Extension.IntrinsicRun
