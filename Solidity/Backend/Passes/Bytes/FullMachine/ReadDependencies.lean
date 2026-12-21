import Solidity.Semantics.Run
import Solidity.Syntax.Scoped

/-!
# Source local-read dependency soundness

For the `Solidity.Goals.compilerTotal` full-machine prerequisite, reuse the
existing read predicates and evaluators. Agreement includes primitive locals,
storage aliases and memory aliases. This supplies source dependency soundness,
not compiled access correspondence, a common byte entry or a physical-fit bound.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.ReadDependencies

variable {C : Contract} {Γ : Ctx}

/-- Simple evaluation only inspects the local selected by its existing predicate. -/
theorem simple (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {p : PrimTy} (e : Simple C Γ p)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.evalT { source with env := env } = e.evalT source := by
  cases e with
  | lit => rfl
  | bool => rfl
  | env => rfl
  | «local» i => exact agree i (by simp only [Simple.readsLocal, beq_self_eq_true])

mutual

/-- Storage aliases retain both successful resolution and unset-alias failure. -/
theorem storagePath (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {T : Ty} (e : SPath C Γ T)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.resolveT { source with env := env } = e.resolveT source := by
  match e with
  | .alias i =>
    simp only [SPath.resolveT]
    rw [agree i (by simp only [SPath.readsLocal, beq_self_eq_true])]
    split <;> rfl
  | .loc l => exact storageLocation source env l agree
termination_by sizeOf e

/-- Storage index checks use unchanged storage and equal recursively read values. -/
theorem storageLocation (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {T : Ty} (e : Loc C Γ T)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.resolveT { source with env := env } = e.resolveT source := by
  match e with
  | .root _ _ => rfl
  | .field b f h =>
    simp only [Loc.resolveT]
    rw [storagePath source env b agree]
  | .index it b i =>
    simp only [Loc.resolveT]
    rw [storagePath source env b (fun j hj => agree j (by simp only [Loc.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env i (fun j hj => agree j (by simp only [Loc.readsLocal, hj, Bool.true_or, Bool.or_true]))]
termination_by sizeOf e

/-- Memory aliases use the same heap schema, including the unset case. -/
theorem memoryPath (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {T : Ty} (e : MPath C Γ T)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.mvalT { source with env := env } = e.mvalT source := by
  match e with
  | .var i h =>
    simp only [MPath.mvalT]
    rw [agree i (by simp only [MPath.readsLocal, beq_self_eq_true])]
    split <;> rfl
  | .loc l =>
    simp only [MPath.mvalT]
    rw [memoryLocation source env l agree]
termination_by sizeOf e

/-- Memory address calculation retains all typed local dependencies. -/
theorem memoryLocation (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {T : Ty} (e : MLoc C Γ T)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.addrT { source with env := env } = e.addrT source := by
  match e with
  | .field b f h =>
    simp only [MLoc.addrT]
    rw [memoryPath source env b agree]
  | .index a b i =>
    simp only [MLoc.addrT]
    rw [memoryPath source env b (fun j hj => agree j (by simp only [MLoc.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env i (fun j hj => agree j (by simp only [MLoc.readsLocal, hj, Bool.true_or, Bool.or_true]))]
termination_by sizeOf e

/-- All source value constructors preserve the complete result, including errors,
short-circuit branches, memory/storage reads and hashes of the unchanged heap. -/
theorem value (source : Solidity.State C Γ) (env : TEnv C source.H Γ)
    {p : PrimTy} (e : Val C Γ p)
    (agree : ∀ {t} (i : Idx Γ t), e.readsLocal i.toNat = true →
      env.get i = source.env.get i) :
    e.evalT { source with env := env } = e.evalT source := by
  match e with
  | .simple s =>
    simp only [Val.evalT]
    rw [simple source env s agree]
  | .read l =>
    simp only [Val.evalT]
    rw [storageLocation source env l agree]
  | .binop op h hq a b =>
    simp only [Val.evalT]
    rw [value source env a (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env b (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true]))]
  | .unop op h hq a =>
    simp only [Val.evalT]
    rw [value source env a agree]
  | .ternary c a b =>
    simp only [Val.evalT]
    rw [value source env c (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env a (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env b (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true]))]
  | .readMem l =>
    simp only [Val.evalT]
    rw [memoryLocation source env l agree]
  | .len b hp =>
    simp only [Val.evalT]
    rw [storagePath source env b agree]
  | .mlen b hp =>
    simp only [Val.evalT]
    rw [memoryPath source env b agree]
  | .modular op a b k =>
    simp only [Val.evalT]
    rw [value source env a (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env b (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true])),
      value source env k (fun j hj => agree j (by simp only [Val.readsLocal, hj, Bool.true_or, Bool.or_true]))]
  | .hash k b hp =>
    simp only [Val.evalT]
    rw [memoryPath source env b agree]
termination_by sizeOf e

end

#print axioms simple
#print axioms storagePath
#print axioms storageLocation
#print axioms memoryPath
#print axioms memoryLocation
#print axioms value

end Solidity.Backend.Passes.Bytes.FullMachine.V2.ReadDependencies
