import Solidity.WordLevel.Extension.IntrinsicRun

/-! Concrete intrinsic runs of the word-level pilot. -/

namespace Solidity.Examples.WordLevel.Extension.IntrinsicRun

open Solidity.WordLevel

/-- `uint n; Toggle t; int signed;` with the table's `Toggle` struct. -/
def contract : Contract := { vars := [("n", .prim .uint), ("t", .ref (.struct "Toggle")),
  ("signed", .prim .int)] }

example : Frag contract := ⟨by decide, by decide⟩

def root : TPath contract .uint := .root .here

def member : TPath contract .uint := .member (.there .here) (.there .here)

def flag : TPath contract .bool := .member (.there .here) .here

def signedRoot : TPath contract .int := .root (.there (.there .here))

/-- Set a root, copy it into a member, set a boolean member and a signed root,
then copy the member back into the root after clearing it. -/
def program : TStmt contract :=
  .seq (.write root (.lit ⟨7, by decide⟩))
    (.seq (.write member (.read root))
      (.seq (.write flag (.lit true))
        (.seq (.write signedRoot (.lit ⟨-3, by decide⟩))
          (.seq (.write root (.lit ⟨0, by decide⟩))
            (.seq .skip (.write root (.read member)))))))

/-- The intrinsic execution has the expected values at all four paths. -/
example : (do
    let o ← Prog.run (State.init contract) program.intrinsic
    pure ((root.get o.st.storage).1, (member.get o.st.storage).1,
      flag.get o.st.storage, (signedRoot.get o.st.storage).1)) = .ok (7, 7, true, -3) := by
  rw [program.run_intrinsic]
  rfl

-- Exercise the compiled intrinsic interpreter on the same concrete program.
#guard match Prog.run (State.init contract) program.intrinsic with
  | .ok o => (root.get o.st.storage).1 == 7 && (member.get o.st.storage).1 == 7 &&
      flag.get o.st.storage && (signedRoot.get o.st.storage).1 == -3
  | .error _ => false

/-- The empty pilot leaves even a nonempty intrinsic local context intact. -/
example (σ : State contract [.val .uint]) :
    Prog.run σ (TStmt.skip : TStmt contract).intrinsic = .ok ⟨σ, List.prefix_refl _⟩ :=
  Prog.run_nil σ

/-- The sequence corresponds to the pilot run for every state, including all
locals and other state components. -/
example (σ : State contract [.val .bool]) :
    Prog.run σ program.intrinsic =
      .ok ⟨σ.withStorage (program.run σ.storage), List.prefix_refl _⟩ :=
  program.run_intrinsic σ

end Solidity.Examples.WordLevel.Extension.IntrinsicRun
