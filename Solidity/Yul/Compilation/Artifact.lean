import Solidity.Yul.Compilation.SourceLoop
import Solidity.Yul.Compilation.WordControl
import Solidity.Yul.Compilation.WordExecution
/-! Intrinsic normal-completion artifact for the existing Yul/Compilation
source and model. Both directions retain the complete frame and newer prefix.
Each statement form exports a constructor of this one type, and the
visitors of those forms inspect the statement through `Forms.visit`; leaves may
be other compilers, and a refusal stays `none`.
This type is not an assertion that every statement compiles.
Image retains original producer data for explicitly lossless transport. -/
namespace Solidity.Yul.Compilation
open Backend Scalar MachineAdapter Solidity.Yul.Closed ProducerExpressions

structure Artifact {c : Control} {n : Nat} (depth : Nat) (stmt : Stmt [] [] c n) where
  profile : StmtWordP stmt
  code : List Evm.Instr
  source_to_model : ∀ (horizon : Nat) (locals : Vector Scalar.Word n) (result : Outcome c n),
    evalStmt horizon .nil True.intro stmt profile (sourceLocals locals) = some result →
    ∀ (newer : Vector Scalar.Word depth) (m : Evm.Machine) (caller : List Evm.Word),
    ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out,.normal⟩ ∧
      Evm.run code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
        .ok {m with stack := (newer.toList ++ out.toList).map coreWord ++ caller} 0
  model_to_source : ∀ (locals : Vector Scalar.Word n) (newer : Vector Scalar.Word depth)
    (m final : Evm.Machine) (caller : List Evm.Word) (skip : Nat),
    Evm.run code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} = .ok final skip →
    ∃ (horizon : Nat) (out : Vector Scalar.Word n),
      evalStmt horizon .nil True.intro stmt profile (sourceLocals locals) =
        some ⟨sourceLocals out,.normal⟩ ∧ skip = 0 ∧
        final = {m with stack := (newer.toList ++ out.toList).map coreWord ++ caller}

namespace Artifact
variable {c : Control} {n depth : Nat} {stmt : Stmt [] [] c n}

/-- Reuse an existing empty-newer-prefix certificate without inventing a
stronger calling convention. The two laws retain every source horizon, local
word and arbitrary machine/caller frame. Other depths need their own proof. -/
def ofZero (profile : StmtWordP stmt) (code : List Evm.Instr)
    (forward : ∀ (horizon : Nat) (locals : Vector Scalar.Word n) (result : Outcome c n),
      evalStmt horizon .nil True.intro stmt profile (sourceLocals locals) = some result →
      ∀ (m : Evm.Machine) (caller : List Evm.Word),
      ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out, .normal⟩ ∧
        Evm.run code {m with stack := locals.toList.map coreWord ++ caller} =
          .ok {m with stack := out.toList.map coreWord ++ caller} 0)
    (backward : ∀ (locals : Vector Scalar.Word n) (m final : Evm.Machine)
      (caller : List Evm.Word) (skip : Nat),
      Evm.run code {m with stack := locals.toList.map coreWord ++ caller} = .ok final skip →
      ∃ (horizon : Nat) (out : Vector Scalar.Word n),
        evalStmt horizon .nil True.intro stmt profile (sourceLocals locals) =
          some ⟨sourceLocals out, .normal⟩ ∧ skip = 0 ∧
          final = {m with stack := out.toList.map coreWord ++ caller}) : Artifact 0 stmt where
  profile := profile
  code := code
  source_to_model := by
    intro horizon locals result ran newer m caller
    have empty : newer.toList = [] := List.length_eq_zero_iff.mp (by simp only [Vector.length_toList])
    simpa only [empty, List.nil_append] using forward horizon locals result ran m caller
  model_to_source := by
    intro locals newer m final caller skip ran
    have empty : newer.toList = [] := List.length_eq_zero_iff.mp (by simp only [Vector.length_toList])
    simp only [empty, List.nil_append] at ran
    simpa only [empty, List.nil_append] using backward locals m final caller skip ran

/-- A proved total source update and its actual complete machine run give
both certificate directions. This is a proof combinator, not compiler totality. -/
def ofTotalRun (profile : StmtWordP stmt) (code : List Evm.Instr) (horizon : Nat)
    (update : Vector Scalar.Word n → Vector Scalar.Word n)
    (source : ∀ locals, evalStmt horizon .nil True.intro stmt profile (sourceLocals locals) =
      some ⟨sourceLocals (update locals), .normal⟩)
    (model : ∀ (locals : Vector Scalar.Word n) (newer : Vector Scalar.Word depth)
      (m : Evm.Machine) (caller : List Evm.Word),
      Evm.run code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
        .ok {m with stack := (newer.toList ++ (update locals).toList).map coreWord ++ caller} 0) :
    Artifact depth stmt where
  profile := profile
  code := code
  source_to_model := by
    intro actualHorizon locals result ran newer m caller
    exact ⟨update locals,
      evalStmt_completed_unique .nil True.intro stmt profile (sourceLocals locals) ran (source locals),
      model locals newer m caller⟩
  model_to_source := by
    intro locals newer m final caller skip ran
    have same := Evm.Out.ok.inj ((model locals newer m caller).symm.trans ran)
    exact ⟨horizon, update locals, source locals, same.2.symm, same.1.symm⟩

theorem normal_to_model (artifact : Artifact depth stmt) (horizon : Nat)
    (locals out : Vector Scalar.Word n)
    (ran : evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) =
      some ⟨sourceLocals out,.normal⟩) (newer : Vector Scalar.Word depth)
    (m : Evm.Machine) (caller : List Evm.Word) :
    Evm.run artifact.code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
      .ok {m with stack := (newer.toList ++ out.toList).map coreWord ++ caller} 0 := by
  exact CompletionControls.normal_output out _
    (artifact.source_to_model horizon locals ⟨sourceLocals out,.normal⟩ ran newer m caller)

theorem completion_iff (artifact : Artifact depth stmt) (locals out : Vector Scalar.Word n)
    (newer : Vector Scalar.Word depth) (m : Evm.Machine) (caller : List Evm.Word) :
    (∃ horizon, evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) =
      some ⟨sourceLocals out,.normal⟩) ↔
    Evm.run artifact.code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
      .ok {m with stack := (newer.toList ++ out.toList).map coreWord ++ caller} 0 :=
  CompletionControls.completion_iff stmt artifact.profile artifact.code
    artifact.normal_to_model artifact.model_to_source locals out newer m caller

/-- Normal source completions compose at the same child horizon. -/
theorem sequence_source (a b : Stmt [] [] c n) (ha : StmtWordP a) (hb : StmtWordP b)
    (horizon : Nat) (input middle output : Values n)
    (first : evalStmt horizon .nil True.intro a ha input = some (⟨middle,.normal⟩ : Outcome c n))
    (last : evalStmt horizon .nil True.intro b hb middle = some (⟨output,.normal⟩ : Outcome c n)) :
    evalStmt (horizon+1) .nil True.intro (.seq a b) ⟨ha,hb⟩ input = some ⟨output,.normal⟩ := by
  change Option.bind (evalStmt horizon .nil True.intro a ha input) _ = _
  rw [first]
  exact last

/-- A successful run of concatenated code passes through its first part. -/
theorem run_split {first last : List Evm.Instr} {initial final : Evm.Machine} {skip : Nat}
    (ran : Evm.run (first ++ last) initial = .ok final skip) :
    ∃ middle pending, Evm.run first initial = .ok middle pending ∧
      Evm.exec last pending middle = .ok final skip := by
  have whole : (Evm.run first initial).bind (fun middle pending => Evm.exec last pending middle) =
      .ok final skip := by simpa only [Evm.run,Evm.exec_append] using ran
  cases actual : Evm.run first initial with
  | revert => rw [actual] at whole; cases whole
  | fault => rw [actual] at whole; cases whole
  | ok middle pending => rw [actual] at whole; exact ⟨middle,pending,rfl,whole⟩

/-- A run of the concatenated codes is a run of each: both source phases, the
machine frame between them and the final frame are recovered. -/
theorem seq_phases {a b : Stmt [] [] c n} (left : Artifact depth a) (right : Artifact depth b)
    (locals : Vector Scalar.Word n) (newer : Vector Scalar.Word depth) (m final : Evm.Machine)
    (caller : List Evm.Word) (skip : Nat)
    (ran : Evm.run (left.code ++ right.code)
      {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} = .ok final skip) :
    ∃ (lo hi : Nat) (mid out : Vector Scalar.Word n),
      evalStmt lo .nil True.intro a left.profile (sourceLocals locals) = some ⟨sourceLocals mid,.normal⟩ ∧
      evalStmt hi .nil True.intro b right.profile (sourceLocals mid) = some ⟨sourceLocals out,.normal⟩ ∧
      Evm.run left.code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
        .ok {m with stack := (newer.toList ++ mid.toList).map coreWord ++ caller} 0 ∧
      skip = 0 ∧ final = {m with stack := (newer.toList ++ out.toList).map coreWord ++ caller} := by
  obtain ⟨middle,pending,first,last⟩ := run_split ran
  obtain ⟨lo,mid,firstSource,done,frame⟩ := left.model_to_source locals newer m middle caller pending first
  subst done frame
  obtain ⟨hi,out,lastSource,done,frame⟩ := right.model_to_source mid newer m final caller skip last
  exact ⟨lo,hi,mid,out,firstSource,lastSource,first,done,frame⟩

/-- Sequence constructor: the two codes are concatenated. -/
def seq {a b : Stmt [] [] c n} (left : Artifact depth a) (right : Artifact depth b) :
    Artifact depth (.seq a b) where
  profile := ⟨left.profile,right.profile⟩
  code := left.code ++ right.code
  source_to_model := by
    intro horizon locals result ran newer m caller
    cases horizon with
    | zero => cases ran
    | succ horizon =>
      change Option.bind (evalStmt horizon .nil True.intro a left.profile (sourceLocals locals)) _ = some result at ran
      obtain ⟨middle,first,remaining⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨mid,same,firstRun⟩ := left.source_to_model horizon locals middle first newer m caller
      subst middle
      obtain ⟨out,same,lastRun⟩ := right.source_to_model horizon mid result remaining newer m caller
      exact ⟨out,same,(Evm.run_append_ok firstRun).trans lastRun⟩
  model_to_source := by
    intro locals newer m final caller skip ran
    obtain ⟨lo,hi,mid,out,firstSource,lastSource,_,done,frame⟩ := seq_phases left right locals newer m final caller skip ran
    exact ⟨max lo hi+1,out,sequence_source a b left.profile right.profile _ _ _ _
      (evalStmt_stable (Nat.le_max_left lo hi) .nil True.intro a left.profile _ firstSource)
      (evalStmt_stable (Nat.le_max_right lo hi) .nil True.intro b right.profile _ lastSource),done,frame⟩

/-- Selected code of an emitted block: each certificate must carry exactly the
code selected from the emitted block. -/
def ofBlock (emission : Option Backend.Block)
    (certify : ∀ block code, emission = some block → WordControl.blockCode block = some code →
      {artifact : Artifact depth stmt // artifact.code = code}) : Option (Artifact depth stmt) :=
  match (generalizing := false) emitted : emission with
  | none => none
  | some block =>
    match selected : WordControl.blockCode block with
    | none => none
    | some code => some (certify block code emitted selected).1

/-! ### Empty newer prefix -/

theorem forward (artifact : Artifact 0 stmt) (m : Evm.Machine) (caller : List Evm.Word) :
    ∀ (horizon : Nat) (locals : Vector Scalar.Word n) (result : Outcome c n),
      evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) = some result →
      ∃ out : Vector Scalar.Word n, result = ⟨sourceLocals out,.normal⟩ ∧
      Evm.run artifact.code {m with stack := locals.toList.map coreWord++caller} =
        .ok {m with stack := out.toList.map coreWord++caller} 0 :=
  fun horizon locals result ran => artifact.source_to_model horizon locals result ran #v[] m caller

theorem reflected (artifact : Artifact 0 stmt) (locals : Vector Scalar.Word n)
    (m final : Evm.Machine) (caller : List Evm.Word) (skip : Nat)
    (ran : Evm.run artifact.code {m with stack := locals.toList.map coreWord ++ caller} = .ok final skip) :
    ∃ (horizon : Nat) (out : Vector Scalar.Word n),
      evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) =
        some ⟨sourceLocals out,.normal⟩ ∧ skip = 0 ∧
        final = {m with stack := out.toList.map coreWord ++ caller} :=
  artifact.model_to_source locals #v[] m final caller skip ran

theorem normal (artifact : Artifact 0 stmt) (horizon : Nat) (locals out : Vector Scalar.Word n)
    (ran : evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) =
      some ⟨sourceLocals out,.normal⟩) (m : Evm.Machine) (caller : List Evm.Word) :
    Evm.run artifact.code {m with stack := locals.toList.map coreWord ++ caller} =
      .ok {m with stack := out.toList.map coreWord ++ caller} 0 :=
  artifact.normal_to_model horizon locals out ran #v[] m caller

theorem normal_iff (artifact : Artifact 0 stmt) (locals out : Vector Scalar.Word n)
    (m : Evm.Machine) (caller : List Evm.Word) :
    (∃ horizon, evalStmt horizon .nil True.intro stmt artifact.profile (sourceLocals locals) =
      some ⟨sourceLocals out,.normal⟩) ↔
    Evm.run artifact.code {m with stack := locals.toList.map coreWord ++ caller} =
      .ok {m with stack := out.toList.map coreWord ++ caller} 0 :=
  artifact.completion_iff locals out #v[] m caller

/-- Selected code of one pure operand, with its emission and selection. -/
structure Operand {value : Vector Scalar.Word n → Scalar.Word} (expr : LoweredExpr n value)
    (depth : Nat) where
  program : Backend.Program
  code : List Evm.Instr
  emitted : expr.code depth = some program
  selected : WordMachine.selectCode program = some code

namespace Operand
variable {value : Vector Scalar.Word n → Scalar.Word} {expr : LoweredExpr n value}

def select (expr : LoweredExpr n value) (depth : Nat) : Option (Operand expr depth) :=
  match emitted : expr.code depth with
  | none => none
  | some program =>
    match selected : WordMachine.selectCode program with
    | none => none
    | some code => some ⟨program,code,emitted,selected⟩

theorem run (operand : Operand expr depth) (locals : Vector Scalar.Word n)
    (newer : Vector Scalar.Word depth) (m : Evm.Machine) (caller : List Evm.Word) :
    Evm.run operand.code {m with stack := (newer.toList ++ locals.toList).map coreWord ++ caller} =
      .ok {m with stack := coreWord (value locals) ::
        ((newer.toList ++ locals.toList).map coreWord ++ caller)} 0 :=
  WordExecution.loweredExpr_machine expr depth _ _ operand.emitted operand.selected locals newer m caller
end Operand

/-- One function per inspected statement form. A form that is not given goes
to `leaf`, and `leaf` refuses by default, so each family states exactly the
forms it accepts. A `let` that does not bind one word is always refused. -/
structure Forms (depth : Nat) where
  leaf : ∀ {c n} (stmt : Stmt [] [] c n), Option (Artifact depth stmt) := fun _ => none
  seq : ∀ {c n} (a b : Stmt [] [] c n), Option (Artifact depth (.seq a b)) := fun _ _ => leaf _
  if_ : ∀ {c n} (test : Expr [] [] n 1) (body : Stmt [] [] c n),
    Option (Artifact depth (.if_ test body)) := fun _ _ => leaf _
  zero : ∀ {c n} (fresh : Nat) (body : Stmt [] [] c (fresh+n)),
    Option (Artifact depth (.zero fresh body)) := fun _ _ => leaf _
  letOne : ∀ {c n} (rhs : Expr [] [] n 1) (body : Stmt [] [] c (1+n)),
    Option (Artifact depth (.let_ 1 rhs body)) := fun _ _ => leaf _
  switch : ∀ {c n} (test : Expr [] [] n 1) (arms : Cases [] [] c n) (fallback : Stmt [] [] c n),
    Option (Artifact depth (.switch test arms fallback)) := fun _ _ _ => leaf _
  for_ : ∀ {c n} (pre : Stmt [] [] ⟨c.function,false⟩ n) (test : Expr [] [] n 1)
    (post : Stmt [] [] ⟨c.function,false⟩ n) (body : Stmt [] [] ⟨c.function,true⟩ n),
    Option (Artifact depth (.for_ (c := c) pre test post body)) := fun _ _ _ _ => leaf _

/-- The statement inspection shared by the artifact visitors. -/
def Forms.visit (forms : Forms depth) (stmt : Stmt [] [] c n) : Option (Artifact depth stmt) := by
  apply Stmt.casesOn (motive_1 := fun F X c n stmt =>
    match F,X with
    | [],[] => Option (Artifact depth stmt)
    | _,_ => Unit) stmt
  case seq => intro F X c n a b; cases F <;> cases X; exact forms.seq a b; all_goals exact ()
  case if_ => intro F X c n test body; cases F <;> cases X; exact forms.if_ test body; all_goals exact ()
  case zero => intro F X c n fresh body; cases F <;> cases X; exact forms.zero fresh body; all_goals exact ()
  case let_ =>
    intro F X c n arity rhs body
    cases F <;> cases X
    · exact match arity with
        | 1 => forms.letOne rhs body
        | _ => none
    all_goals exact ()
  case switch =>
    intro F X c n test arms fallback
    cases F <;> cases X; exact forms.switch test arms fallback; all_goals exact ()
  case for_ =>
    intro F X c n pre test post body
    cases F <;> cases X; exact forms.for_ pre test post body; all_goals exact ()
  all_goals intro F X; cases F <;> cases X <;> intros <;> first | exact forms.leaf _ | exact ()

/-- The exact image keeps the original constructor evidence, not just code. -/
structure Image {E : Type} (encode : E → Artifact depth stmt) where
  original : E
  artifact : Artifact depth stmt
  agrees : artifact = encode original

def toImage {E : Type} (encode : E → Artifact depth stmt) (original : E) : Image encode :=
  ⟨original,encode original,rfl⟩

def fromImage {E : Type} {encode : E → Artifact depth stmt} (image : Image encode) : E := image.original

theorem source_roundtrip {E : Type} (encode : E → Artifact depth stmt) (original : E) :
    fromImage (toImage encode original) = original := rfl

theorem image_roundtrip {E : Type} {encode : E → Artifact depth stmt} (image : Image encode) :
    toImage encode (fromImage image) = image := by
  rcases image with ⟨original,artifact,agrees⟩
  cases agrees
  rfl
/-- Typed result certificates extend the common interface to computations whose
stack effect differs from normal statement completion. Source, input and output
observations are the actual existing typed evaluators and machine frames; this
interface introduces no source syntax, state or compiler. -/
structure Realization {Input Output Frame : Type}
    (source : Input → Option Output) (before : Input → Frame → Evm.Machine)
    (after : Input → Output → Frame → Evm.Machine) where
  code : List Evm.Instr
  source_to_model : ∀ input output, source input = some output → ∀ frame,
    Evm.run code (before input frame) = .ok (after input output frame) 0
  model_to_source : ∀ input frame final skip,
    Evm.run code (before input frame) = .ok final skip →
    ∃ output, source input = some output ∧ skip = 0 ∧ final = after input output frame

namespace Realization
variable {Input Output Frame : Type} {source : Input → Option Output}
    {before : Input → Frame → Evm.Machine} {after : Input → Output → Frame → Evm.Machine}

/-- The result is constrained by the actual source evaluator. Full target
result injectivity reflects the complete machine and pending-skip observation. -/
def ofTotalRun (code : List Evm.Instr) (value : Input → Output)
    (sourceRun : ∀ input, source input = some (value input))
    (modelRun : ∀ input frame, Evm.run code (before input frame) =
      .ok (after input (value input) frame) 0) : Realization source before after where
  code := code
  source_to_model := by
    intro input output ran frame
    have same : value input = output := Option.some.inj ((sourceRun input).symm.trans ran)
    cases same
    exact modelRun input frame
  model_to_source := by
    intro input frame final skip ran
    have same := Evm.Out.ok.inj ((modelRun input frame).symm.trans ran)
    exact ⟨value input, sourceRun input, same.2.symm, same.1.symm⟩

end Realization
end Artifact
end Solidity.Yul.Compilation

/-- info: 'Solidity.Yul.Compilation.Artifact.sequence_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.sequence_source

/-- info: 'Solidity.Yul.Compilation.Artifact.run_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.run_split

/-- info: 'Solidity.Yul.Compilation.Artifact.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.seq

/-- info: 'Solidity.Yul.Compilation.Artifact.ofBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.ofBlock

/-- info: 'Solidity.Yul.Compilation.Artifact.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.forward

/-- info: 'Solidity.Yul.Compilation.Artifact.reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.reflected

/-- info: 'Solidity.Yul.Compilation.Artifact.normal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.normal_iff

/-- info: 'Solidity.Yul.Compilation.Artifact.Operand.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.Operand.run

/-- info: 'Solidity.Yul.Compilation.Artifact.Forms.visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.Forms.visit

/-- info: 'Solidity.Yul.Compilation.Artifact.seq_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Yul.Compilation.Artifact.seq_phases
