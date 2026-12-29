import Solidity.Correctness.Panic.Preimages.Slots
import Solidity.Semantics.Panic.Run
import Solidity.Semantics.IntrinsicStorage.Preimages.Calls
import Solidity.Semantics.TransientWorld

/-! A body that writes the mapping entry `m[1]` in the handler that catches its own function's
panic: the current observer misses the write. Overview:
`Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages.Checks

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage

/-- `mapping(uint => uint) m;` -/
def book : Contract := { vars := [("m", .ref (.mapping .uint (.prim .uint)))] }

def catalog : Unit → Contract := fun _ => book

def self : ContractWorld.Address := ⟨⟨1, by decide⟩, by decide +kernel⟩

def world : ContractWorld.World catalog :=
  { accounts := fun a => if a = self then some ⟨(), Storage.init book⟩ else none,
    funds := fun _ => PrimTy.dflt .uint }

def context : ContractWorld.Context := { sender := ⟨⟨2, by decide⟩, by decide +kernel⟩ }

variable {Γ : Ctx}

def lit (n : Int) (h : PrimTy.inRange .uint n = true) : Val book Γ .uint := .simple (.lit n h)

/-- `m[1] = 5;` -/
def write : Stmt book Γ Γ :=
  .assign (.index .map (.loc (.root "m" rfl)) (lit 1 rfl)) (.val (lit 5 rfl))

/-- `1 / 0`, in a block. -/
def divide : Stmt book [] [] :=
  .block (.cons (.declLocal .uint (.user "y")
    (some (.binop .div rfl rfl (lit 1 rfl) (lit 0 rfl)))) .nil)

/-- The entry `m[1]`. -/
def cell : SRef book (.prim .uint) :=
  (SRef.ofRoot (C := book) (T := .ref (.mapping .uint (.prim .uint))) "m" rfl).index .map ⟨1, rfl⟩

/-- Its hash input: the key 1, then the slot 0 of `m`. -/
theorem cell_ancestry : ancestry (reference cell) = [.entry 1 0] := by with_unfolding_all rfl

def start : State book [] :=
  { storage := Storage.resetTransient (Storage.init book), H := [], heap := Heap.empty, env := (),
    selfBalance := PrimTy.dflt .uint, net := [], tx := context.tx world.resetTransient self }

/-- The entry of a storage. -/
def value (st : Storage book) : Option Int := (st.find cell).bind word

/-- `try this.f() {} catch Panic(uint) { m[1] = 5; } catch {}`, where `f` divides by zero. -/
def catchBody : Prog book [] [] :=
  .cons (.tryCall ⟨.lit 1 rfl, "f", [], .call, .unknown⟩ .nil .nil .nil .none
    (.cons write .nil) .nil .nil (.cons divide .nil) true) .nil

/-- **The existing preimages do not serve the panic-carrying run**: it completes with
`m[1] = 5`, while the current observer, at any bound, takes the other handler and lists no slot,
so the word it changes is not listed. -/
theorem observer_misses : (∀ n, (Observe.program n catchBody start).inputs.slots = []) ∧
    ∃ o, Run.program catchBody start = .ok o ∧ value o.st.storage = some 5 ∧
      ∀ n, ¬ Listed start.storage o.st.storage (Observe.program n catchBody start).inputs.slots := by
  have run : (match Run.program catchBody start with
    | .ok o => decide (value o.st.storage = some 5)
    | .error _ => false) = true := by decide +kernel
  split at run
  · rename_i o ran
    have five := of_decide_eq_true run
    refine ⟨fun _ => rfl, o, ran, five, fun _ lists =>
      List.not_mem_nil (a := encoded (.entry 1 0)) (lists _ cell ?_ (.entry 1 0)
        (by rw [cell_ancestry]; exact List.mem_cons_self ..))⟩
    show value o.st.storage ≠ value start.storage
    rw [five]; decide +kernel
  · cases run

end Solidity.Correctness.Panic.Preimages.Checks
