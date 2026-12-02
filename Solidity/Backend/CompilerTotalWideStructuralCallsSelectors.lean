import Solidity.Backend.CompilerTotalWideStructuralCallsSyntax
import Solidity.Goals.StructuralTotalWide

/-! Typed access to the actual internal-call selectors. These are implementation
bridges, not syntax domains or certificates supplied in place of recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory

-- Resolve private names by their original qualified name, not a generated index.
-- Every bridge and equation below is checked by the kernel.
elab "callsImplementation%" key:ident : term => do
  let wanted := `Solidity.Evm.Memory.Calls ++ key.getId
  let found := (← Lean.getEnv).constants.toList.filter fun (n, _) =>
    Lean.privateToUserName? n == some wanted
  match found with
  | [(name, _)] => Lean.Meta.mkConstWithFreshMVarLevels name
  | _ => throwError "expected one actual calls implementation for {wanted}"

noncomputable abbrev callsStatementUsing := callsImplementation% statementUsing
noncomputable abbrev callsProgramUsing := callsImplementation% programUsing
noncomputable abbrev callsExpandCall := callsImplementation% expandCall
noncomputable abbrev callsAtHeight := callsImplementation% atHeight
noncomputable abbrev callsStatementHeight := callsImplementation% statementHeight
noncomputable abbrev callsHeight := callsImplementation% height

variable {C : Contract} {b : Nat} {Γ Δ Θ : Ctx}

theorem callsHeight_eq (P : Prog C Γ Δ) : callsHeight P = sourceCallHeight P := by
  induction P using Solidity.Prog.rec
    (motive_1 := fun _ _ s => callsStatementHeight s = sourceStatementCallHeight s) <;> try rfl
  case call f args ret body ih => exact congrArg (· + 1) ih
  case block body ih => exact ih
  case ite c t e iht ihe =>
    change max (callsHeight t) (callsHeight e) = max (sourceCallHeight t) (sourceCallHeight e)
    rw [iht, ihe]
  case cons s P ihs ihp =>
    change max (callsStatementHeight s) (callsHeight P) = max (sourceStatementCallHeight s) (sourceCallHeight P)
    rw [ihs, ihp]

theorem calls_compile_eq (F : Frag Γ) (P : Prog C Γ Δ) :
    Calls.compile b F P = callsAtHeight b (sourceCallHeight P) F P := by
  change callsAtHeight b (callsHeight P) F P = _
  rw [callsHeight_eq]

theorem callsAtHeight_zero (F : Frag Γ) (P : Prog C Γ Δ) :
    callsAtHeight b 0 F P = (Memory.compileProg b F P).map Calls.plain := rfl

theorem callsAtHeight_succ (n : Nat) (F : Frag Γ) (P : Prog C Γ Δ) :
    callsAtHeight b (n + 1) F P =
      callsProgramUsing b (callsExpandCall b (callsAtHeight b n)) F P := rfl

theorem callsProgramUsing_nil (expand : Calls.Expander C b) (F : Frag Γ) :
    callsProgramUsing b expand F (.nil : Prog C Γ Γ) = some (Calls.nil b F) := rfl

theorem callsProgramUsing_cons (expand : Calls.Expander C b) (F : Frag Γ)
    (s : Stmt C Γ Δ) (P : Prog C Δ Θ) :
    callsProgramUsing b expand F (.cons s P) = (do
      let head ← callsStatementUsing b expand F s
      let tail ← callsProgramUsing b expand head.frag P
      pure (Calls.cons head tail)) := rfl

theorem callsStatementUsing_block (expand : Calls.Expander C b) (F : Frag Γ)
    (P : Prog C Γ Δ) :
    callsStatementUsing b expand F (.block P) = (do
      let out ← callsProgramUsing b expand F P
      pure (Calls.block out)) := rfl

theorem callsStatementUsing_ite {Θ : Ctx} (expand : Calls.Expander C b) (F : Frag Γ)
    (c : Val C Γ .bool) (t : Prog C Γ Δ) (e : Prog C Γ Θ) :
    callsStatementUsing b expand F (.ite c t e) = (do
      let cond ← Memory.compileVal b F c
      let left ← callsProgramUsing b expand F t
      let right ← callsProgramUsing b expand F e
      pure (Calls.branch c cond left right)) := rfl

theorem callsStatementUsing_call {ps rs Γf : Ctx} (expand : Calls.Expander C b) (F : Frag Γ)
    (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Δ) (body : Prog C (rs ++ ps) Γf) :
    callsStatementUsing b expand F (.call f args ret body) = expand F (.call f args ret body) := rfl

section Expansion
variable (previous : {Γ Δ : Ctx} → (F : Frag Γ) → (P : Prog C Γ Δ) → Option (Calls.Program b F P))

theorem callsExpandCall_none {ps Γf : Ctx} (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (body : Prog C ps Γf) :
    callsExpandCall b previous F (.call f args .none body) = (do
      let out ← previous F (Calls.expandNone args body)
      pure (Calls.equivalent out (Calls.expandNone_run f args body))) := rfl

theorem callsExpandCall_val {ps Γf : Ctx} (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (p : PrimTy) (r : Var) (res : Option (Idx Γ (.val p)))
    (body : Prog C (.val p :: ps) Γf) :
    callsExpandCall b previous F (.call f args (.val p r res) body) = (do
      let out ← previous F (Calls.expandVal args p r res body)
      pure (Calls.equivalent out (Calls.expandVal_run f args p r res body))) := rfl

theorem callsExpandCall_mem {ps Γf : Ctx} (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (R : RefTy) (r : Var)
    (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true)
    (body : Prog C (.mem R :: ps) Γf) :
    callsExpandCall b previous F (.call f args (.mem R r hd hm) body) = (do
      let out ← previous F (Calls.expandMem args R r hd hm body)
      pure (Calls.memoryReturn f args R r hd hm body out)) := rfl

theorem callsExpandCall_rets {ps rs Γf : Ctx} (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (bs : RetBinders rs) (body : Prog C (rs ++ ps) Γf) :
    callsExpandCall b previous F (.call f args (.rets bs) body) = none := rfl

theorem callsExpandCall_storage {ps Γf : Ctx} (F : Frag Γ) (f : Name)
    (args : Args C Γ ps) (R : RefTy) (r : Var) (body : Prog C (.alias R :: ps) Γf) :
    callsExpandCall b previous F (.call f args (.storage R r) body) = none := rfl
end Expansion

end Solidity.Backend.CompilerTotalWide.Structural
