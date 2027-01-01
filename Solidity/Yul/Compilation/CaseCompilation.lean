import Solidity.Yul.Compilation.Artifact
import Solidity.Yul.Compilation.FramedBranch
import Solidity.Yul.Compilation.ScopedControlCompilation
/-! Finite original Cases dispatch from generic arm artifacts. One full-word
selector is retained between misses and retired exactly once before the
selected arm or default. Static label admission remains the existing checker
obligation, not an execution theorem. -/
namespace Solidity.Yul.Compilation.CaseCompilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions
variable {c : Control} {n : Nat}

def comparison (label : Solidity.Yul.Word) :
 LoweredExpr 1 (fun words => WordExpressions.selectEq.value words[0] (BitVec.ofFin label)) :=
 lowerBinary WordExpressions.selectEq (lowerLocal 0) (lowerLiteral (BitVec.ofFin label))

theorem comparison_value (label : Solidity.Yul.Word) (word : Scalar.Word) :
 WordExpressions.selectEq.value word (BitVec.ofFin label) = if word.toFin = label then 1 else 0 := by
 by_cases same : word.toFin = label
 · have equal : word = BitVec.ofFin label := by
     simpa only [BitVec.ofFin_toFin] using congrArg BitVec.ofFin same
   subst word
   simp only [WordExpressions.selectEq,Scalar.binary,Option.getD_some,beq_self_eq_true,
     Scalar.flag,ite_true]
 · have ne : word ≠ BitVec.ofFin label := fun h => same (congrArg BitVec.toFin h)
   simp only [WordExpressions.selectEq,Scalar.binary,Option.getD_some,beq_eq_false_iff_ne.mpr ne,
     Scalar.flag,Bool.false_eq_true,ite_false,same]

/-- Original matching case evaluation; the tail does not execute. -/
theorem source_hit {body : Stmt [] [] c n} {rest : Cases [] [] c n}
 (label selector : Solidity.Yul.Word) (hb : StmtWordP body) (hr : CasesWordP rest)
 (horizon : Nat) (locals out : Vector Scalar.Word n) (equal : selector = label)
 (ran : evalStmt horizon .nil True.intro body hb (sourceLocals locals) = some ⟨sourceLocals out,.normal⟩) :
 evalCases (horizon+1) .nil True.intro (.cons label body rest) ⟨hb,hr⟩ selector (sourceLocals locals) =
 some (some ⟨sourceLocals out,.normal⟩) := by
 change (if selector = label then (evalStmt horizon .nil True.intro body hb (sourceLocals locals)).map some
   else evalCases horizon .nil True.intro rest hr selector (sourceLocals locals)) = _
 rw [if_pos equal,ran]
 rfl

/-- A missed original case advances exactly one case horizon. -/
theorem source_miss {body : Stmt [] [] c n} {rest : Cases [] [] c n}
 (label selector : Solidity.Yul.Word) (hb : StmtWordP body) (hr : CasesWordP rest)
 (horizon : Nat) (locals : Vector Scalar.Word n) (chosen : Option (Outcome c n))
 (different : selector ≠ label)
 (ran : evalCases horizon .nil True.intro rest hr selector (sourceLocals locals) = some chosen) :
 evalCases (horizon+1) .nil True.intro (.cons label body rest) ⟨hb,hr⟩ selector (sourceLocals locals) = some chosen := by
 change (if selector = label then (evalStmt horizon .nil True.intro body hb (sourceLocals locals)).map some
   else evalCases horizon .nil True.intro rest hr selector (sourceLocals locals)) = _
 rw [if_neg different]
 exact ran

/-- The original case search, then the default when no case was chosen. The
two horizons are separate because a miss uses up only the case horizon. -/
def Chosen (arms : Cases [] [] c n) (hc : CasesWordP arms) (fallback : Stmt [] [] c n) (hf : StmtWordP fallback)
 (caseHorizon fallbackHorizon : Nat) (selector : Solidity.Yul.Word) (vars : Values n) (result : Outcome c n) : Prop :=
 ∃ chosen, evalCases caseHorizon .nil True.intro arms hc selector vars = some chosen ∧
 (match chosen with
  | some result => some result
  | none => evalStmt fallbackHorizon .nil True.intro fallback hf vars) = some result

/-- Dispatch code for the original cases and default, entered with the selector
on top of the locals, with completion in both directions. -/
structure Dispatch (arms : Cases [] [] c n) (fallback : Stmt [] [] c n) (hf : StmtWordP fallback) where
 profile : CasesWordP arms
 code : List Evm.Instr
 forward : ∀ (caseHorizon fallbackHorizon : Nat) (selector : Scalar.Word) (locals : Vector Scalar.Word n) (result : Outcome c n),
  Chosen arms profile fallback hf caseHorizon fallbackHorizon selector.toFin (sourceLocals locals) result →
  ∀ (m : Evm.Machine) (caller : List Evm.Word),
  ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out,.normal⟩ ∧
  Evm.run code {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} =
  .ok {m with stack := out.toList.map coreWord++caller} 0
 backward : ∀ (selector : Scalar.Word) (locals : Vector Scalar.Word n) (m final : Evm.Machine) (caller : List Evm.Word) (skip : Nat),
  Evm.run code {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} = .ok final skip →
  ∃ (caseHorizon fallbackHorizon : Nat) (out : Vector Scalar.Word n),
  Chosen arms profile fallback hf caseHorizon fallbackHorizon selector.toFin (sourceLocals locals) ⟨sourceLocals out,.normal⟩ ∧
  skip = 0 ∧ final = {m with stack := out.toList.map coreWord++caller}

/-- Retiring the selector and running `code` is running `code` on the locals. -/
theorem retire (code : List Evm.Instr) (selector : Scalar.Word) (stack : List Evm.Word) (m : Evm.Machine) :
 Evm.run (.pop::code) {m with stack := coreWord selector::stack} = Evm.run code {m with stack := stack} :=
 Evm.run_append_ok (c₁ := [.pop]) (by rfl)

/-- No case left: retire the selector and run the default. -/
def Dispatch.nil {fallback : Stmt [] [] c n} (default : Artifact 0 fallback) : Dispatch .nil fallback default.profile where
 profile := True.intro
 code := .pop::default.code
 forward := by
  rintro (_|horizon) fallbackHorizon selector locals result ⟨chosen,searched,continued⟩ m caller
  · cases searched
  · cases Option.some.inj searched
    rw [retire]
    exact default.forward m caller _ _ _ continued
 backward := by
  intro selector locals m final caller skip ran
  rw [retire] at ran
  obtain ⟨horizon,out,source,done,frame⟩ := default.reflected locals m final caller skip ran
  exact ⟨1,horizon,out,⟨none,rfl,source⟩,done,frame⟩

/-- One more case in front: compare, then retire into the arm or search on. -/
def Dispatch.cons {body fallback : Stmt [] [] c n} {rest : Cases [] [] c n} {hf : StmtWordP fallback}
 (label : Solidity.Yul.Word) (compare : Artifact.Operand (comparison label) 0) (arm : Artifact 0 body)
 (tail : Dispatch rest fallback hf) : Dispatch (.cons label body rest) fallback hf :=
 have dispatched (selector : Scalar.Word) (locals : Vector Scalar.Word n) (m : Evm.Machine) (caller : List Evm.Word) :
   Evm.run (MachineControl.branchCode compare.code (.pop::arm.code) tail.code)
     {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} =
   if selector.toFin = label then Evm.run arm.code {m with stack := locals.toList.map coreWord++caller}
   else (Evm.run tail.code {m with stack := coreWord selector::(locals.toList.map coreWord++caller)}).bind
     (fun middle pending => Evm.exec (.jump ((.pop::arm.code).length)::(.pop::arm.code)) pending middle) := by
  have compared : Evm.run compare.code {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} =
    .ok {m with stack := (coreWord (WordExpressions.selectEq.value selector (BitVec.ofFin label))::
      coreWord selector::(locals.toList.map coreWord++caller))} 0 := by
    simpa only [Vector.toList_empty,Vector.toList_singleton,List.nil_append,List.map_cons,List.map_nil,List.singleton_append] using
      compare.run #v[selector] #v[] m (locals.toList.map coreWord++caller)
  rw [MachineControl.branchCode,Evm.run_append_ok compared,comparison_value]
  by_cases equal : selector.toFin = label
  · rw [if_pos equal,if_pos equal,FramedBranch.nonzero_tail 1 (.pop::arm.code) tail.code
      {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} (by decide)]
    exact retire _ _ _ _
  · rw [if_neg equal,if_neg equal]
    change Evm.run (tail.code++(.jump ((.pop::arm.code).length)::(.pop::arm.code))) _ = _
    simp only [Evm.run,Evm.exec_append]
 { profile := ⟨arm.profile,tail.profile⟩
   code := MachineControl.branchCode compare.code (.pop::arm.code) tail.code
   forward := by
    rintro (_|horizon) fallbackHorizon selector locals result ⟨chosen,searched,continued⟩ m caller
    · cases searched
    · change (if selector.toFin = label then
        (evalStmt horizon .nil True.intro body arm.profile (sourceLocals locals)).map some
        else evalCases horizon .nil True.intro rest tail.profile selector.toFin (sourceLocals locals)) = some chosen at searched
      rw [dispatched]
      by_cases equal : selector.toFin = label
      · rw [if_pos equal] at searched ⊢
        obtain ⟨actual,source,same⟩ := Option.map_eq_some_iff.mp searched
        subst chosen
        cases Option.some.inj continued
        exact arm.forward m caller _ _ _ source
      · rw [if_neg equal] at searched ⊢
        obtain ⟨out,same,target⟩ := tail.forward horizon fallbackHorizon selector locals result ⟨chosen,searched,continued⟩ m caller
        refine ⟨out,same,?_⟩
        rw [target]
        exact Evm.exec_length (.pop::arm.code) _
   backward := by
    intro selector locals m final caller skip ran
    rw [dispatched] at ran
    by_cases equal : selector.toFin = label
    · rw [if_pos equal] at ran
      obtain ⟨horizon,out,source,done,frame⟩ := arm.reflected locals m final caller skip ran
      exact ⟨horizon+1,0,out,⟨_,source_hit label _ arm.profile tail.profile horizon locals out equal source,rfl⟩,done,frame⟩
    · rw [if_neg equal] at ran
      cases actual : Evm.run tail.code {m with stack := coreWord selector::(locals.toList.map coreWord++caller)} with
      | revert => rw [actual] at ran; cases ran
      | fault => rw [actual] at ran; cases ran
      | ok middle pending =>
        obtain ⟨hc,hd,out,⟨chosen,searched,continued⟩,done,frame⟩ := tail.backward selector locals m middle caller pending actual
        subst done
        rw [actual] at ran
        have parts := Evm.Out.ok.inj ((Evm.exec_length (.pop::arm.code) middle).symm.trans ran)
        exact ⟨hc+1,hd,out,⟨chosen,source_miss label _ arm.profile tail.profile hc locals chosen equal searched,continued⟩,
          parts.2.symm,parts.1.symm.trans frame⟩ }

/-- Compiled cases: the dispatch they give in front of any lowered default. -/
def Compiled (arms : Cases [] [] c n) :=
 ∀ (fallback : Stmt [] [] c n) (default : Artifact 0 fallback), Dispatch arms fallback default.profile

/-- No case left, whatever fuel remains: the default runs. -/
def Compiled.nil (_fuel : Nat) : Compiled (.nil : Cases [] [] c n) := fun _ default => .nil default

/-- One more case in front, with its comparison selected and its arm lowered. -/
def Compiled.push {body : Stmt [] [] c n} {rest : Cases [] [] c n} (label : Solidity.Yul.Word)
 (arm : Option (Artifact 0 body)) (tail : Option (Compiled rest)) : Option (Compiled (.cons label body rest)) := do
 let compare ← Artifact.Operand.select (comparison label) 0
 let arm ← arm
 let tail ← tail
 return fun fallback default => .cons label compare arm (tail fallback default)

/-- The one inspection of the original case list. -/
def Compiled.visit (arms : Cases [] [] c n) (nil : Option (Compiled (.nil : Cases [] [] c n)))
 (cons : ∀ label body rest, Option (Compiled (.cons label body rest : Cases [] [] c n))) : Option (Compiled arms) := by
 apply Cases.casesOn (motive_2 := fun F X c n arms =>
   match F,X with
   | [],[] => Option (Compiled (.nil : Cases [] [] c n)) →
     (∀ label body rest, Option (Compiled (.cons label body rest : Cases [] [] c n))) → Option (Compiled arms)
   | _,_ => Unit) arms
 case nil => intro F X c n; cases F <;> cases X; exact fun nil _ => nil; all_goals exact ()
 case cons => intro F X c n label body rest; cases F <;> cases X; exact fun _ cons => cons label body rest; all_goals exact ()
 exact nil
 exact cons

/-- Every case arm costs one unit of compiler fuel. -/
def compile (fuel : Nat) (arms : Cases [] [] c n) : Option (Compiled arms) :=
 match fuel with
 | 0 => Compiled.visit arms (some (.nil 0)) (fun _ _ _ => none)
 | fuel+1 => Compiled.visit arms (some (.nil (fuel+1))) fun label body rest =>
   Compiled.push label (ScopedControlCompilation.lower fuel body) (compile fuel rest)
termination_by structural fuel

end Solidity.Yul.Compilation.CaseCompilation

/-- info: 'Solidity.Yul.Compilation.CaseCompilation.source_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.CaseCompilation.source_hit

/-- info: 'Solidity.Yul.Compilation.CaseCompilation.source_miss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.CaseCompilation.source_miss

/-- info: 'Solidity.Yul.Compilation.CaseCompilation.comparison_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.CaseCompilation.comparison_value

/-- info: 'Solidity.Yul.Compilation.CaseCompilation.Dispatch.cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.CaseCompilation.Dispatch.cons
