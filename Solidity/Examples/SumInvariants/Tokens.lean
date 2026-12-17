import Solidity.Goals.SumInvariants
import Solidity.Examples.SumInvariants.Accounting

namespace Solidity.Examples.SumInvariants
open MappingSum
open Solidity.Examples.Benchmark.Tokens.SolmateERC20
open Solidity.Examples.Benchmark.Tokens.ERC20

/-! All arguments are arbitrary. A transfer proof first debits the sender,
then applies the credit rule to the intermediate store, including on aliasing. -/

private abbrev solInv := conserved (C := SolmateERC20) rfl rfl
private abbrev ercInv := conserved (C := ERC20) rfl rfl

local macro "returnBool " h:ident : tactic => `(tactic|
  (apply seq
   apply localWrite
   intro _
   apply MappingSum.done
   exact $h))

local macro "transferBody " h:ident : tactic => `(tactic|
  (apply seq
   apply mapOp
   intro v t hc hs
   have hg := debit $h hc hs
   apply seq
   first | apply mapOp | refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
   intro w u hw hu
   have he := credit hg (by first | exact Or.inl rfl | exact Or.inr rfl) hw hu
   returnBool he))

local macro "enterBool " inv:ident : tactic => `(tactic|
  (apply keeps
   intro σ hi
   simp only [Prog.runC, Stmt.runC]
   apply seq
   apply resultDecl
   apply seq
   refine invoke (I := $inv) ?_ ?_ ?_
   · exact hi
   case refine_3 => intro s h; returnBool h))

/-- Checked debit and unchecked credit. -/
theorem solmateTransfer : Keeps solInv sumCall[SolmateERC20]{ transfer } := by
  enterBool solInv
  intro s h
  transferBody h

/-- Finite allowances are written and infinite allowances are skipped. -/
theorem solmateTransferFrom : Keeps solInv sumCall[SolmateERC20]{ transferFrom } := by
  enterBool solInv
  intro s h
  apply seq
  apply decl
  intro allowed
  apply seq
  apply branch
  · apply seq
    apply allowanceAssign
    intro p x t e hs
    have ht := allowance h e hs
    apply MappingSum.done
    transferBody ht
  · apply MappingSum.done
    transferBody h

/-- ERC20 checks the credit as well as the debit. -/
theorem ercTransfer : Keeps ercInv sumCall[ERC20]{ transfer } := by
  enterBool ercInv
  intro s h
  transferBody h

/-- ERC20 always subtracts the allowance on a successful delegated transfer. -/
theorem ercTransferFrom : Keeps ercInv sumCall[ERC20]{ transferFrom } := by
  enterBool ercInv
  intro s h
  apply seq
  apply allowanceOp
  intro p x t e hs
  have ht := allowance h e hs
  transferBody ht

local macro "enterVoid " h:ident : tactic => `(tactic|
  (apply seq
   refine invoke $h ?_ ?_
   case refine_2 => intro s hi; apply MappingSum.done; exact hi))

/-- Solmate increases supply first, then performs an unchecked credit. -/
theorem solmateMint : Keeps solInv sumCall[SolmateERC20]{ _mint } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  enterVoid hi
  intro s h
  apply seq
  apply rootOp
  intro v t hc hs
  have hg := mintSupply h hc hs
  apply seq
  refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
  intro w u hw hu
  apply MappingSum.done
  exact credit hg (Or.inr rfl) hw hu

/-- The checked debit bounds the unchecked supply subtraction. -/
theorem solmateBurn : Keeps solInv sumCall[SolmateERC20]{ _burn } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  enterVoid hi
  intro s h
  apply seq
  apply mapOp
  intro v t hc hs
  have hg := debit h hc hs
  apply seq
  refine wrapping (op := .subW) (p := .ofRoot "totalSupply" rfl) rfl (Or.inr rfl) ?_
  intro w u hw hu
  apply MappingSum.done
  exact burn hg hw hu

local macro "ercMintBody " h:ident : tactic => `(tactic|
  (enterVoid $h
   intro s hi
   apply seq
   apply mapOp
   intro v t hc hs
   have hg := mintBalance hi hc hs
   apply seq
   apply rootOp
   intro w u hw hu
   apply MappingSum.done
   exact finishSupply hg (checked hw) hu))

local macro "ercBurnBody " h:ident : tactic => `(tactic|
  (enterVoid $h
   intro s hi
   apply seq
   apply mapOp
   intro v t hc hs
   have hg := debit hi hc hs
   apply seq
   apply rootOp
   intro w u hw hu
   apply MappingSum.done
   apply finishSupply hg _ hu
   rw [← Int.sub_eq_add_neg]
   exact checked hw))

/-- The checked core mint writes the balance before supply. -/
theorem ercMintCore : Keeps ercInv sumCall[ERC20]{ _mint } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  ercMintBody hi

/-- The checked core burn writes the balance before supply. -/
theorem ercBurnCore : Keeps ercInv sumCall[ERC20]{ _burn } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  ercBurnBody hi

/-- Public mint calls the same core. -/
theorem ercMint : Keeps ercInv sumCall[ERC20]{ mint } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  enterVoid hi
  intro s h
  ercMintBody h

/-- Public burn calls the same core. -/
theorem ercBurn : Keeps ercInv sumCall[ERC20]{ burn } := by
  apply keeps
  intro σ hi
  simp only [Prog.runC, Stmt.runC]
  enterVoid hi
  intro s h
  ercBurnBody h

end Solidity.Examples.SumInvariants
