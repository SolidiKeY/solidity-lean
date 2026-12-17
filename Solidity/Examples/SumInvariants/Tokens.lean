import Solidity.Goals.SumInvariants
import Solidity.Examples.SumInvariants.Accounting

namespace Solidity.Examples.SumInvariants.Tokens
open Operations Accounting MappingSum Solidity.Examples.Benchmark.Tokens.SolmateERC20 Solidity.Examples.Benchmark.Tokens.ERC20
private abbrev solInv := conserved (C := SolmateERC20) rfl rfl
private abbrev ercInv := conserved (C := ERC20) rfl rfl
local macro "returnBool " h:ident : tactic => `(tactic|
  (apply seq; apply localWrite; intro _; apply MappingSum.done; exact $h))
local macro "transferBody " h:ident : tactic => `(tactic|
  (apply seq; apply mapOp; intro v t hc hs; have hg := debit $h hc hs
   apply seq; first | apply mapOp | refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
   intro w u hw hu; have he := credit hg (by first | exact Or.inl rfl | exact Or.inr rfl) hw hu
   returnBool he))
local macro "enterBool " inv:ident : tactic => `(tactic|
  (apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
   apply seq; apply decl; intro _; apply seq; refine invoke (I := $inv) ?_ ?_ ?_
   · exact hi
   case refine_3 => intro s h; returnBool h))
/-- Transfer with unchecked credit. -/ theorem solmateTransfer : Keeps solInv sumCall[SolmateERC20]{ transfer } := by
  enterBool solInv; intro s h; transferBody h
/-- Both finite and infinite allowances lead to the same accounting steps. -/
theorem solmateTransferFrom : Keeps solInv sumCall[SolmateERC20]{ transferFrom } := by
  enterBool solInv; intro s h; apply seq; apply decl; intro allowed; apply seq; apply branch
  · apply seq; apply allowanceAssign; intro p x t e hs; have ht := allowance h e hs
    apply MappingSum.done; transferBody ht
  · apply MappingSum.done; transferBody h
/-- Checked transfer. -/ theorem ercTransfer : Keeps ercInv sumCall[ERC20]{ transfer } := by
  enterBool ercInv; intro s h; transferBody h
/-- Delegated transfer. -/ theorem ercTransferFrom : Keeps ercInv sumCall[ERC20]{ transferFrom } := by
  enterBool ercInv; intro s h; apply seq; apply allowanceOp; intro p x t e hs
  have ht := allowance h e hs; transferBody ht
local macro "enterVoid " h:ident : tactic => `(tactic|
  (apply seq; refine invoke $h ?_ ?_
   case refine_2 => intro s hi; apply MappingSum.done; exact hi))
local macro "entry " h:ident : tactic => `(tactic|
  (apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]; enterVoid hi; intro s $h))
/-- Mint supply first. -/ theorem solmateMint : Keeps solInv sumCall[SolmateERC20]{ _mint } := by
  entry h; apply seq; apply rootOp; intro v t hc hs; have hg := mintSupply h hc hs
  apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) ?_
  intro w u hw hu; apply MappingSum.done; exact credit hg (Or.inr rfl) hw hu
/-- Burn balance first. -/ theorem solmateBurn : Keeps solInv sumCall[SolmateERC20]{ _burn } := by
  entry h; apply seq; apply mapOp; intro v t hc hs; have hg := debit h hc hs
  apply seq; refine wrapping (op := .subW) (p := .ofRoot "totalSupply" rfl) rfl (Or.inr rfl) ?_
  intro w u hw hu; apply MappingSum.done; exact burn hg hw hu
/-- ERC20 writes the balance first in both operations. Replay through the public wrappers. -/
local macro "ercCore " h:ident : tactic => `(tactic|
  (apply seq; apply mapOp; intro v t hc hs
   first | have hg := debit $h hc hs | have hg := balanceFirst $h (checked hc) hs
   apply seq; apply rootOp; intro w u hw hu; apply MappingSum.done
   apply finishSupply hg _ hu; try rw [← Int.sub_eq_add_neg]
   exact checked hw))
/-- Core mint. -/ theorem ercMintCore : Keeps ercInv sumCall[ERC20]{ _mint } := by entry h; ercCore h
/-- Core burn. -/ theorem ercBurnCore : Keeps ercInv sumCall[ERC20]{ _burn } := by entry h; ercCore h
/-- Public mint. -/ theorem ercMint : Keeps ercInv sumCall[ERC20]{ mint } := by entry h; enterVoid h; intro s hi; ercCore hi
/-- Public burn. -/ theorem ercBurn : Keeps ercInv sumCall[ERC20]{ burn } := by entry h; enterVoid h; intro s hi; ercCore hi
end Solidity.Examples.SumInvariants.Tokens
