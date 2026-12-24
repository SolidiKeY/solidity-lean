import Solidity.Examples.Benchmark.SimpleStorage
import Solidity.Examples.Benchmark.Mapping
import Solidity.Examples.TotalSpecs.Support

/-! Total specifications (`requires true`) of the functions of the storage ports `SimpleStorage`
and `Mapping`, and the laws of `Mapping`'s setters on runs. -/

namespace Solidity.Examples.TotalSpecs.StorageMapping

open scoped Scoped

/-- A total specification with `requires true` is its diamond contract: no
frame fails `true`, so nothing is owed of a revert. -/
theorem ofValidTrue {C : Contract} {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : Fml.Valid (Fml.allArgs args
      (FunContract.obligation ret body .tt (.and ens frame) .diamond))) :
    TotalSpec ret body .tt ens frame :=
  ⟨FunContract.ofValid' h, fun _ hn => absurd trivial hn⟩

/-- How the program of `[ P ] φ` ends from `σ`: the state it leaves, its
locals dropped, or the halt. -/
def leaves {C : Contract} {Γ : Ctx} (φ : Fml C Γ) (σ : State C Γ) : TRes (State C []) :=
  match φ with
  | .modal _ P _ _ => (Prog.run σ P).map fun o => o.st.glob
  | _ => .error .revert

namespace SimpleStorage

open Solidity.Examples.Benchmark.SimpleStorage
local instance : InContract := ⟨SimpleStorage⟩

def setCall : Fml SimpleStorage [] := dl!{ [ set(x); ] true }
def getCall : Fml SimpleStorage [] := dl!{ [ uint y = get(); ] true }

/-- `requires true; ensures storedData == x;` of
`function set(uint x) { storedData = x; }`: it always returns. The contract
has no other state variable, so the frame is `true`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, storedData) = se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  refine ofValidTrue (args := call_part% 0 setCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures \result == storedData; assignable \nothing;` of
`function get() returns (uint) { return storedData; }`. -/
theorem get_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = find(storage, storedData) }
      cdlIn![old, oldNet, uint r]{ find(storage, storedData) = find(old, storedData) } := by
  refine ofValidTrue (args := call_part% 0 getCall) ?_
  sol_symex; sol_close

end SimpleStorage

namespace Mapping

open Solidity.Examples.Benchmark.Mapping
local instance : InContract := ⟨Mapping⟩

def getCall : Fml Mapping [] := dl!{ [ uint y = get(a); ] true }
def setCall : Fml Mapping [] := dl!{ [ set(a, i); ] true }
def removeCall : Fml Mapping [] := dl!{ [ remove(a); ] true }

/-- `requires true; ensures \result == myMap[_addr]; assignable \nothing;` of
`function get(address _addr) returns (uint256) { return myMap[_addr]; }`:
the frame keeps every key. -/
theorem get_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint r]{ r = find(storage, myMap[se1]) }
      cdlIn![uint se1, old, oldNet, uint r]{
        ∀ uint k; find(storage, myMap[k]) = find(old, myMap[k]) } := by
  refine ofValidTrue (args := call_part% 0 getCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures myMap[_addr] == _i; assignable myMap[_addr];` of
`function set(address _addr, uint256 _i) { myMap[_addr] = _i; }`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet]{ find(storage, myMap[se1]) = se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, myMap[k]) = find(old, myMap[k])) } := by
  refine ofValidTrue (args := call_part% 0 setCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures myMap[_addr] == 0; assignable myMap[_addr];` of
`function remove(address _addr) { delete myMap[_addr]; }`: nothing is asked
of the old entry. -/
theorem remove_total :
    TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, myMap[se1]) = 0 }
      cdlIn![uint se1, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, myMap[k]) = find(old, myMap[k])) } := by
  refine ofValidTrue (args := call_part% 0 removeCall) ?_
  sol_symex; sol_close

/-- `⟨ set(a, i); uint y = get(a); ⟩ y == i`, whatever the old entry: both
calls return, by `set_total` and `get_total`. -/
theorem setGet : ⊨ᶠ dl!{ ⟨ set(a, i); uint y = get(a); ⟩ y == i } := by
  total_contract .nonpayable set_total
  · sol_symex; sol_close
  · sol_symex; sol_close

/-- The port's `remove_spec` without its premise `myMap[a] + 0 == myMap[a]`. -/
theorem remove_noPremise : ⊢ dl!{ [ remove(a); ] myMap[a] == 0 } := by
  sol_prove

/-- …and at the diamond, by `remove_total`. -/
theorem removeReturns : ⊨ᶠ dl!{ ⟨ remove(a); ⟩ myMap[a] == 0 } := by
  total_contract .nonpayable remove_total
  all_goals (sol_symex; sol_close)

end Mapping

end Solidity.Examples.TotalSpecs.StorageMapping
