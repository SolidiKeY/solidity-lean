import Solidity.Yul.RawCheckedAdapter

/-! Concrete checked Source item/block composition. Contracts index existing
same-context Source syntax. Normal flow executes the tail; control/error keeps
the exact head frame. All proof fields retain checked/coherent premises. -/
namespace Solidity.Yul.RawCheckedAdapterSequence

structure Items (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy)
    (modifier u : Bool)
    (items : Solidity.Source.RItems ctx.env returns modifier ⟨true,u⟩ ctx.tys ctx.tys) where
  run : Solidity.Roadmap.Pipeline → Nat → RawFrame.State ctx →
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx
  correct : ∀ (glob : Solidity.Source.Glob ctx.env) (frame : Solidity.Source.Fr),
    frame.checked = true →
    ∀ (fuel nps : Nat) (ph : Option (Solidity.Source.Ph ctx.env))
    (state : RawFrame.State ctx), RawCoherent.coherent state = true →
      RawCoherent.coherent (run glob.pipeline fuel state).2 = true ∧
        (Solidity.Source.execItems glob frame fuel nps ph items state.clean).run
          (Solidity.Source.L0 ctx.env,state.world) =
            RawLoopBody.represented (run glob.pipeline fuel state)





def runBlock {ctx returns modifier u items}
    (inside : Items ctx returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => inside.run pipeline n state

end Solidity.Yul.RawCheckedAdapterSequence

namespace Solidity.Yul.RawCheckedAdapterSequence

theorem block_correct : ∀ (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy) (modifier u : Bool)
 (items : Solidity.Source.RItems ctx.env returns modifier ⟨true,u⟩ ctx.tys ctx.tys)
 (inside : Solidity.Yul.RawCheckedAdapterSequence.Items ctx returns modifier u items)
 (glob : Solidity.Source.Glob ctx.env) (frame : Solidity.Source.Fr), frame.checked = true →
 ∀ (fuel nps : Nat) (ph : Option (Solidity.Source.Ph ctx.env))
 (state : Solidity.Yul.RawFrame.State ctx), Solidity.Yul.RawCoherent.coherent state = true →
 Solidity.Yul.RawCoherent.coherent
   (Solidity.Yul.RawCheckedAdapterSequence.runBlock inside glob.pipeline fuel state).2 = true ∧
 (Solidity.Source.execS glob frame fuel nps ph (.block items) state.clean).run
   (Solidity.Source.L0 ctx.env,state.world) =
 Solidity.Yul.RawLoopBody.represented (Solidity.Yul.RawCheckedAdapterSequence.runBlock inside glob.pipeline fuel state) := by
  intro ctx returns modifier u items inside glob frame checked fuel nps ph state same
  unfold runBlock
  cases fuel with
  | zero => exact ⟨same,rfl⟩
  | succ fuel =>
    have actual := inside.correct glob frame checked fuel nps ph state same
    constructor
    · exact actual.1
    · rw [Solidity.Source.execS,Solidity.Source.Hoare.run_bind,actual.2]
      cases tag : (inside.run glob.pipeline fuel state).1 with
      | error halt => simp only [RawLoopBody.represented,tag,Except.map]
      | ok flow =>
        simp only [RawLoopBody.represented,tag,Except.map,RawControlSequence.close_self]
        rfl



def block {ctx returns modifier u items}
    (inside : Items ctx returns modifier u items) :
    RawCheckedAdapter.Adapter ctx returns modifier u (.block items) where
  run := runBlock inside
  correct := block_correct ctx returns modifier u items inside

end Solidity.Yul.RawCheckedAdapterSequence
