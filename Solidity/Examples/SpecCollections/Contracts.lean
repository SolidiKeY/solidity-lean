import Solidity.Calculus.SpecCollections.Views
import Solidity.Calculus.Sum.Syntax

/-!
# Two contracts for the specification-only collections

An exchange sort of a memory array, and a list with a mapping of its members and a
counter.  The programs are the calls the spec compiler builds (`sumCall`); the
formulas are what `Sort.lean` and `Members.lean` prove of them.
-/

namespace Solidity.Examples.SpecCollections.Contracts

open Solidity.SpecCollections

def ExchangeSort : Contract := contract!{
  function sort(uint[] memory a) public pure {
    uint i = 0;
    while (i < a.length) {
      uint j = i + 1;
      while (j < a.length) {
        if (a[j] < a[i]) { uint t = a[i]; a[i] = a[j]; a[j] = t; }
        j++;
      }
      i++;
    }
  }
}

/-- The call `sort(a)` the spec compiler builds. -/
abbrev sortCall := sumCall[ExchangeSort]{ sort }

/-- `a[..]` after the call, `a` the caller's array. -/
abbrev sortedSeq {Γ : Ctx} {Δ : List CSrt} (a : Idx Γ (.mem (.array (.prim .uint)))) :
    CTm ExchangeSort Γ Δ (.seq .uint) := dl{cterm memory2seq[.dyn](.app0 .memory, .pvI a)}

/-- `sort(a)` on an allocated array: `multiset(a[..])` is what it was, and `a` is
in order. -/
def sortSpec (m : Modality) : CFml ExchangeSort [.mem (.array (.prim .uint))] [] :=
  dl{cfml wd(‹sortedSeq .here›) -> (let % := multiset(‹sortedSeq .here›); (⟨[sortCall]⟩[m]
    multiset(‹sortedSeq (.there .here)›) == %0 &
    (∀ i : .uint; (∀ j : .uint;
      (toInt(i) < toInt(j) ∧ toInt(j) < |‹sortedSeq (.there (.there (.there .here)))›|) ->
        toInt(‹sortedSeq (.there (.there (.there .here)))›[toInt(i)]) <=
          toInt(‹sortedSeq (.there (.there (.there .here)))›[toInt(j)])))))}

def Members : Contract := contract!{
  uint[] list;
  mapping(uint => bool) isIn;
  uint count;
  function add(uint x) public {
    if (!isIn[x]) { isIn[x] = true; list.push(x); count++; }
  }
}

/-- The call `add(x)` the spec compiler builds. -/
abbrev addCall := sumCall[Members]{ add }

section Invariant

variable {Γ : Ctx} {Δ : List CSrt}

/-- `list[..]`. -/
abbrev listSeq : CTm Members Γ Δ (.seq .uint) :=
  dl{cterm array2seq[.dyn](.app0 .storage, .app0 (.root "list" rfl))}
/-- `count`. -/
abbrev countTm : Tm Members Γ (.val .uint) := .app2 .find (.app0 .storage) (.app0 (.root "count" rfl))
/-- `isIn[x]`, `x` the innermost local. -/
abbrev isInTm : Tm Members (.val .uint :: Γ) (.val .bool) :=
  .app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "isIn" rfl)) (.pvV .here))

/-- `|set(list[..])| == count`, and `isIn[x]` where `x` is in the set. -/
def membersInv : CFml Members Γ Δ :=
  dl{cfml |set(listSeq)| == toInt(tm(countTm)) &
    (∀ x : .uint; tm(isInTm) == (x ∈ set(listSeq)))}

end Invariant

/-- `add(x)` keeps the invariant. -/
def addSpec (m : Modality) : CFml Members [.val .uint] [] :=
  dl{cfml fml(membersInv) -> (⟨[addCall]⟩[m] fml(membersInv))}

end Solidity.Examples.SpecCollections.Contracts
