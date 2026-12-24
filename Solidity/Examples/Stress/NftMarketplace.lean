import Solidity.Examples.Stress.NftMarketplace.Blockers
import Solidity.Examples.Stress.NftMarketplace.Sales
import Solidity.Examples.Stress.NftMarketplace.Solvency
import Solidity.Examples.Stress.NftMarketplace.Specs

/-!
# Stress test: an NFT marketplace

A marketplace with listings, offers held in escrow, a fee and pull payments, 249 lines of
Solidity 0.8 written for this test (`NftMarketplace/NftMarketplace.sol`).

* `Contract.lean`: the import through solc. 13 of 14 functions are taken as written; `list`
  asks for the value of an interface call in a condition, and is proved on a copy in `try` form.
* `Specs.lean`: the constructor, `feeOf` and nine of the eleven other external functions
  against their whole specification.
* `Sales.lean`: `buy` in part, `acceptOffer` in one clause.
* `Blockers.lean`: each refusal and open clause on a small program.
* `Books.lean`: that the balance covers what is owed, and what each write does to that; on
  `Rules.lean`, steps of a run with callbacks.
* `Functions.lean`, `Solvency.lean`: every function keeps that, when re-entering code does too, and so
  does every world reached from a deployment.
* `Clauses.lean`: `clauses_theorem`, which proves a specification a few clauses at a time.

**What a specification cannot say.** That the token moved: the call leaves no trace in a formula.
That a call commits: a specification is a box. Anything over a sum: the clause grammar has none.
What re-entering code does: a call changes nothing under `⊢`.
-/
