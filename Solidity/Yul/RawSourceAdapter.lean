import Solidity.Yul.RawSequenceWhile

/-! Typed executable adapters indexed by actual Source syntax.
The law is a real producer obligation, not an axiom or admission certificate.
Concrete constructors below discharge it using existing implementations. -/
namespace Solidity.Yul.RawSourceAdapter

structure Adapter (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy)
    (modifier u : Bool)
    (stmt : Solidity.Source.RStmt ctx.env returns modifier ⟨true,u⟩ ctx.tys ctx.tys) where
  run : Nat → RawFrame.State ctx → Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx
  correct : ∀ (glob : Solidity.Source.Glob ctx.env) (frame : Solidity.Source.Fr)
    (fuel nps : Nat) (ph : Option (Solidity.Source.Ph ctx.env))
    (state : RawFrame.State ctx), RawCoherent.coherent state = true →
      RawCoherent.coherent (run fuel state).2 = true ∧
        (Solidity.Source.execS glob frame fuel nps ph stmt state.clean).run
          (Solidity.Source.L0 ctx.env,state.world) = RawLoopBody.represented (run fuel state)

structure ItemAdapter (ctx : Solidity.Source.Ctx) (returns : List Solidity.Source.STy)
    (modifier u : Bool)
    (items : Solidity.Source.RItems ctx.env returns modifier ⟨true,u⟩ ctx.tys ctx.tys) where
  run : Nat → RawFrame.State ctx → Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx
  correct : ∀ (glob : Solidity.Source.Glob ctx.env) (frame : Solidity.Source.Fr)
    (fuel nps : Nat) (ph : Option (Solidity.Source.Ph ctx.env))
    (state : RawFrame.State ctx), RawCoherent.coherent state = true →
      RawCoherent.coherent (run fuel state).2 = true ∧
        (Solidity.Source.execItems glob frame fuel nps ph items state.clean).run
          (Solidity.Source.L0 ctx.env,state.world) = RawLoopBody.represented (run fuel state)

def body {ctx returns modifier u stmt}
    (proof : RawLoopBody.Supported ctx returns modifier u stmt) :
    Adapter ctx returns modifier u stmt :=
  ⟨RawLoopBody.run proof,RawLoopBody.correct proof⟩

def sequence {ctx returns modifier u items}
    (proof : RawControlSequence.Supported ctx returns modifier u items) :
    ItemAdapter ctx returns modifier u items :=
  ⟨RawControlSequence.run proof,RawControlSequence.correct proof⟩


def nil {ctx returns modifier u} : ItemAdapter ctx returns modifier u .nil :=
  sequence .nil

def cons {ctx returns modifier u stmt rest}
    (head : Adapter ctx returns modifier u stmt)
    (tail : ItemAdapter ctx returns modifier u rest) :
    ItemAdapter ctx returns modifier u (.stmt stmt rest) where
  run fuel state := match fuel with
    | 0 => (.error .timeout,state)
    | n+1 =>
      let first := head.run n state
      match first.1 with
      | .error halt => (.error halt,first.2)
      | .ok flow => match flow with
        | .normal => tail.run n first.2
        | .break_ _ | .continue_ _ => first
        | .leave_ impossible => nomatch impossible
  correct glob frame fuel nps ph state same := by
    cases fuel with
    | zero => exact ⟨same,rfl⟩
    | succ fuel =>
      have first := head.correct glob frame fuel nps ph state same
      have second := tail.correct glob frame fuel nps ph (head.run fuel state).2 first.1
      have actual := RawControlSequence.source_cons glob frame fuel nps ph state
        (head.run fuel state) (tail.run fuel (head.run fuel state).2) first.2 second.2
      cases headTag : (head.run fuel state).1 with
      | error halt =>
        simp only [headTag] at actual ⊢
        exact ⟨first.1,actual⟩
      | ok flow =>
        cases flow with
        | normal =>
          simp only [headTag] at actual ⊢
          exact ⟨second.1,actual⟩
        | break_ h =>
          simp only [headTag] at actual ⊢
          exact ⟨first.1,actual⟩
        | continue_ h =>
          simp only [headTag] at actual ⊢
          exact ⟨first.1,actual⟩
        | leave_ h => cases h

def block {ctx returns modifier u items} (inside : ItemAdapter ctx returns modifier u items) :
    Adapter ctx returns modifier u (.block items) where
  run fuel state := match fuel with
    | 0 => (.error .timeout,state)
    | n+1 => inside.run n state
  correct glob frame fuel nps ph state same := by
    cases fuel with
    | zero => exact ⟨same,rfl⟩
    | succ fuel =>
      have actual := inside.correct glob frame fuel nps ph state same
      constructor
      · exact actual.1
      · rw [Solidity.Source.execS,Solidity.Source.Hoare.run_bind,actual.2]
        cases tag : (inside.run fuel state).1 with
        | error halt => simp only [RawLoopBody.represented,tag,Except.map]
        | ok flow =>
          simp only [RawLoopBody.represented,tag,Except.map,RawControlSequence.close_self]
          rfl


end Solidity.Yul.RawSourceAdapter
