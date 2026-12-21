import Solidity.Evm.MemoryRecursiveCert
namespace Solidity.Evm.Memory.Recursive
variable {C : Contract}

structure CompiledStmt (b : Nat) {Γ Δ : Ctx} (F : Frag Γ) (s : Stmt C Γ Δ) where
  frag : Frag Δ
  code : List Instr
  cert : StmtCert b F frag s code
structure CompiledProg (b : Nat) {Γ Δ : Ctx} (F : Frag Γ) (P : Prog C Γ Δ) where
  frag : Frag Δ
  code : List Instr
  cert : ProgCert b F frag P code

private def compileBase (b : Nat) {Γ Δ : Ctx} (F : Frag Γ) (s : Stmt C Γ Δ) :
    Option (CompiledStmt b F s) := do
  let result ← LoopScopes.compileStmt b s F
  pure ⟨result.frag, result.code, .base result.cert⟩

mutual
private def compileStmtM (b : Nat) {Γ Δ : Ctx} (s : Stmt C Γ Δ) (F : Frag Γ) :
    Option (CompiledStmt b F s) :=
  match s with
  | .block body => do
    let result ← compileProgM b body F
    pure ⟨result.frag.restrict Γ, result.code, .block result.cert⟩
  | .ite c thn els => do
    let condition ← Memory.compileVal b F c
    let left ← compileProgM b thn F
    let right ← compileProgM b els F
    pure ⟨(left.frag.restrict Γ).meet (right.frag.restrict Γ), _,
      .ite condition.cert left.cert right.cert⟩
  | .loop a c body => do
    let condition ← Memory.compileVal b F c
    let out ← compileProgM b body F
    if stable : out.frag.restrict Γ=F then
      pure ⟨F,[.loop condition.code out.code],.loop a condition.cert out.cert stable⟩
    else none
  | s => compileBase b F s
termination_by structural s
private def compileProgM (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) (F : Frag Γ) :
    Option (CompiledProg b F P) :=
  match P with
  | .nil => some ⟨F, [], .nil F⟩
  | .cons s P => do
    let head ← compileStmtM b s F
    let tail ← compileProgM b P head.frag
    pure ⟨tail.frag, head.code ++ tail.code, .cons head.cert tail.cert⟩
termination_by structural P
end

/-- Enclosing scopes and loop bodies recurse through the actual source AST. -/
@[implemented_by compileStmtM]
def compileStmt (b : Nat) {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    (F : Frag Γ) → Option (CompiledStmt b F s) := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => (F : Frag Γ) → Option (CompiledProg b F P))
  case block body ih =>
    first | intro F | rename_i F
    exact do
      let result ← ih F
      pure ⟨result.frag.restrict _, result.code, .block result.cert⟩
  case ite c thn els iht ihe =>
    first | intro F | rename_i F
    exact do
      let condition ← Memory.compileVal b F c
      let left ← iht F
      let right ← ihe F
      pure ⟨(left.frag.restrict _).meet (right.frag.restrict _), _,
        .ite condition.cert left.cert right.cert⟩
  case loop a c body ih =>
    first | intro F | rename_i F
    exact do
      let condition ← Memory.compileVal b F c
      let out ← ih F
      if stable : out.frag.restrict _=F then
        pure ⟨F,[.loop condition.code out.code],.loop a condition.cert out.cert stable⟩
      else none
  case nil F =>
    exact some ⟨F, [], .nil F⟩
  case cons s P ihs ihp F =>
    exact do
      let head ← ihs F
      let tail ← ihp head.frag
      pure ⟨tail.frag, head.code ++ tail.code, .cons head.cert tail.cert⟩
  all_goals
    first | intro F | rename_i F
    exact compileBase b F _

@[implemented_by compileProgM]
def compileProg (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    (F : Frag Γ) → Option (CompiledProg b F P) := by
  induction P using Solidity.Prog.rec
    (motive_1 := fun Γ Δ P => (F : Frag Γ) → Option (CompiledStmt b F P))
  case block body ih F =>
    exact do
      let result ← ih F
      pure ⟨result.frag.restrict _, result.code, .block result.cert⟩
  case ite c thn els iht ihe F =>
    exact do
      let condition ← Memory.compileVal b F c
      let left ← iht F
      let right ← ihe F
      pure ⟨(left.frag.restrict _).meet (right.frag.restrict _), _,
        .ite condition.cert left.cert right.cert⟩
  case loop a c body ih F =>
    exact do
      let condition ← Memory.compileVal b F c
      let out ← ih F
      if stable : out.frag.restrict _=F then
        pure ⟨F,[.loop condition.code out.code],.loop a condition.cert out.cert stable⟩
      else none
  case nil =>
    first | intro F | rename_i F
    exact some ⟨F, [], .nil F⟩
  case cons s P ihs ihp =>
    first | intro F | rename_i F
    exact do
      let head ← ihs F
      let tail ← ihp head.frag
      pure ⟨tail.frag, head.code ++ tail.code, .cons head.cert tail.cert⟩
  all_goals
    first | intro F | rename_i F
    exact compileBase b F _




end Solidity.Evm.Memory.Recursive
