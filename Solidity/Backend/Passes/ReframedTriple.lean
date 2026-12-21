import Solidity.Backend.Passes.ReframedSequence
import Solidity.Backend.Passes.SourceTerminalFailure

/-! Three actual typed stages with independently retained physical frames.
This is internal terminal composition, not public Source/world/session adequacy.
No equality of reached machines is inferred merely from representation. -/
namespace Solidity.Backend.Passes
open Evm Evm.Compiler
variable {C : Contract} {b L frameA frameB frameC : Nat} {Γ Δ Ξ Ω : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ} {R : Prog C Ξ Ω}

/-- The third Input consumes the second stage's actual map and state, after
the first actual successful source/target prefix has selected its own map. -/
def ReachedReframedLink (a : Compilation b F P) (d : Compilation b a.frag Q)
    (e : Compilation b d.frag R) (L frameA frameB frameC : Nat)
    (base : Nat → Fin W) (σ : State C Γ) (m : Machine) : Prop :=
  ∀ (o : Solidity.Out C σ.H Δ) (mid : Machine) (mb : Nat → Fin W),
    P.run σ = .ok o → run a.code m = .ok mid 0 →
    MappedOutput a (L + Evm.Prog.pushes P) frameA base σ m o.st mid mb →
    ReframedLink d e (L + Evm.Prog.pushes P) frameB frameC mb o.st mid

/-- All actual maps/machine skeletons precede tails. Every original Input and
full branch output retains its OWN frame, at the correlated reached state. -/
theorem compilation_reframed_triple_shared
    (a : Compilation b F P) (d : Compilation b a.frag Q) (e : Compilation b d.frag R)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (input : a.Input L frameA base σ m) (empty : m.stack = [])
    (first : ReframedLink a d L frameA frameB base σ m)
    (second : ReachedReframedLink a d e L frameA frameB frameC base σ m)
    (hp : Evm.Prog.pays P = false) (hq : Evm.Prog.pays Q = false)
    (hr : Evm.Prog.pays R = false)
    {o : Solidity.Out C σ.H Δ} (hs : P.run σ = .ok o)
    {u : Solidity.Out C o.st.H Ξ} (hu : Q.run o.st = .ok u)
    {v : Solidity.Out C u.st.H Ω} (hv : R.run u.st = .ok v) :
    ∃ (mb nb ob : Nat → Fin W) (mid next final : Machine),
      ((P.join Q).join R).run σ = .ok ⟨v.st,(o.ext.trans u.ext).trans v.ext⟩ ∧
      (P.join (Q.join R)).run σ = .ok ⟨v.st,o.ext.trans (u.ext.trans v.ext)⟩ ∧
      mid.stack = [] ∧ next.stack = [] ∧ final.stack = [] ∧ ∀ tail,
      a.Input L frameA base σ {m with stack := tail} ∧
      run a.code {m with stack := tail} = .ok {mid with stack := tail} 0 ∧
      MappedOutput a (L + Evm.Prog.pushes P) frameA base σ
        {m with stack := tail} o.st {mid with stack := tail} mb ∧
      d.Input (L + Evm.Prog.pushes P) frameB mb o.st {mid with stack := tail} ∧
      run d.code {mid with stack := tail} = .ok {next with stack := tail} 0 ∧
      MappedOutput d ((L + Evm.Prog.pushes P) + Evm.Prog.pushes Q) frameB mb o.st
        {mid with stack := tail} u.st {next with stack := tail} nb ∧
      e.Input ((L + Evm.Prog.pushes P) + Evm.Prog.pushes Q) frameC nb u.st
        {next with stack := tail} ∧
      run e.code {next with stack := tail} = .ok {final with stack := tail} 0 ∧
      MappedOutput e (((L + Evm.Prog.pushes P) + Evm.Prog.pushes Q) + Evm.Prog.pushes R)
        frameC nb u.st {next with stack := tail} v.st {final with stack := tail} ob ∧
      run ((a.code ++ d.code) ++ e.code) {m with stack := tail} =
        .ok {final with stack := tail} 0 ∧
      run (a.code ++ (d.code ++ e.code)) {m with stack := tail} =
        .ok {final with stack := tail} 0 := by
  obtain ⟨mid,ha,stack,rep⟩ := compilation_success a input hp hs
  obtain ⟨mb,ma⟩ := (mapped_output_iff a _ _ _ _ _ _ _).mp rep
  have middleInput := first o mid mb hs ha ma
  have middleEmpty : mid.stack = [] := stack.trans empty
  obtain ⟨nb,ob,next,final,_,nextEmpty,finalEmpty,rest⟩ :=
    compilation_reframed_shared d e middleInput middleEmpty
      (second o mid mb hs ha ma) hq hr hu hv
  refine ⟨mb,nb,ob,mid,next,final,(triple_source_success σ hs hu hv).1,
    (triple_source_success σ hs hu hv).2,middleEmpty,nextEmpty,finalEmpty,?_⟩
  intro tail
  have transported := run_tail a.code m tail (by rw [ha]; intro bad; cases bad)
  have firstRun : run a.code {m with stack := tail} = .ok {mid with stack := tail} 0 := by
    simpa only [ha,appendOut,appendTail,empty,middleEmpty,List.nil_append] using transported
  obtain ⟨id,hd,md,ie,he,me,hde⟩ := rest tail
  have whole : run (a.code ++ (d.code ++ e.code)) {m with stack := tail} =
      .ok {final with stack := tail} 0 := by
    rw [run_append_ok firstRun]
    exact hde
  exact ⟨compilation_input_stack a input tail,firstRun,mapped_output_stack a ma tail tail,
    id,hd,md,ie,he,me,by simpa only [List.append_assoc] using whole,whole⟩




end Solidity.Backend.Passes
