import Solidity.Correctness.Panic.Preimages.Frames

/-! Bodies that write the mapping entry `m[1]`: one completes, one then panics, and one writes
it in the handler that catches its own function's panic. Overview:
`Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages.Checks

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage
open SessionLaw (transact call)

/-- `mapping(uint => uint) m;` -/
def book : Contract := { vars := [("m", .ref (.mapping .uint (.prim .uint)))] }

def catalog : Unit → Contract := fun _ => book

def self : ContractWorld.Address := ⟨⟨1, by decide⟩, by decide +kernel⟩

def world : ContractWorld.World catalog :=
  { accounts := fun a => if a = self then some ⟨(), Storage.init book⟩ else none,
    funds := fun _ => PrimTy.dflt .uint }

def context : ContractWorld.Context := { sender := ⟨⟨2, by decide⟩, by decide +kernel⟩ }

def entry (body : Prog book [] []) : ContractWorld.Entry (catalog ()) Roadmap.Bytes :=
  ⟨[], body, fun _ => .ok [], false⟩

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

theorem start_enters (body : Prog book [] []) :
    world.resetTransient.storage? (⟨self⟩ : ContractWorld.Handle ()) = some start.storage ∧
    world.resetTransient.enter (k := ()) self context start.storage (entry body).payable =
      .ok start := ⟨rfl, rfl⟩

/-- The entry of a storage. -/
def value (st : Storage book) : Option Int := (st.find cell).bind word

/-- The entry in the world's instance. -/
def committed (w : ContractWorld.World catalog) : Option Int :=
  (w.storage? (⟨self⟩ : ContractWorld.Handle ())).bind value

/-- **Write, then succeed**: the call commits `m[1] = 5`, and lists its hash input. -/
theorem write_lists : ∃ next,
    call world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context = .ok (next, []) ∧
    committed next = some 5 ∧ encoded (.entry 1 0) ∈
      (callInputs world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context).slots := by
  have run : (match call world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context with
    | .ok (next, r) => decide (r = [] ∧ committed next = some 5)
    | .error _ => false) = true := by decide +kernel
  split at run
  · rename_i next r ran
    obtain ⟨rfl, five⟩ := of_decide_eq_true run
    obtain ⟨st, t, hs, ht, lists⟩ := call_lists ran
    refine ⟨next, ran, five, lists _ cell ?_ _ (by rw [cell_ancestry]; exact List.mem_cons_self ..)⟩
    rw [(start_enters .nil).1] at hs
    cases hs
    have : committed next = value t := by
      simp only [committed, ContractWorld.World.storage?, ht]; rfl
    show value t ≠ value start.storage
    rw [← this, five]; decide +kernel
  · cases run

/-- **Write, then panic**: the transaction halts with the code of a division by zero and the
entry is 0 again, but its hash input stays listed. -/
theorem panic_lists : ∃ origin,
    transact world (fun w => call w ⟨self⟩ (entry (.cons write (.cons divide .nil))) context) =
      (world.resetTransient, .error (.body (.intrinsic .divZero origin))) ∧
    committed world.resetTransient = some 0 ∧
    encoded (.entry 1 0) ∈ (callInputs world.resetTransient ⟨self⟩
      (entry (.cons write (.cons divide .nil))) context).slots := by
  have ran : ∃ origin, Run.program (.cons write (.cons divide .nil)) start =
      .error (.intrinsic .divZero origin) := by
    have code : (match Run.program (.cons write (.cons divide .nil)) start with
      | .error (.intrinsic c _) => decide (c = .divZero)
      | _ => false) = true := by decide +kernel
    split at code
    · rename_i ran; cases of_decide_eq_true code; exact ⟨_, ran⟩
    · cases code
  obtain ⟨origin, ran⟩ := ran
  have halted := SessionLaw.call_body_error (w := world.resetTransient) (r := ⟨self⟩)
    (ctx := context) (entry := entry (.cons write (.cons divide .nil))) rfl (start_enters .nil).1
    (start_enters .nil).2 ran
  have rolled : transact world (fun w => call w ⟨self⟩
      (entry (.cons write (.cons divide .nil))) context) =
      (world.resetTransient, .error (.body (.intrinsic .divZero origin))) := by
    simp only [transact, halted]
  have lists := (call_rollback (congrArg Prod.snd rolled)).2
  refine ⟨origin, rolled, by decide +kernel, ?_⟩
  have h : (match Run.stmt (write (Γ := [])) start with
    | .ok o => decide (value o.st.storage = some 5)
    | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i o wrote
    refine lists _ _ o.st.storage rfl (start_enters .nil).1 (start_enters .nil).2 ?_ _ cell ?_ _
      (by rw [cell_ancestry]; exact List.mem_cons_self ..)
    · show passes (.cons write (.cons divide .nil)) start _
      rw [passes]
      exact .inr (.inr ⟨o, wrote, by rw [passes]; exact .inl rfl⟩)
    · show value o.st.storage ≠ value start.storage
      rw [of_decide_eq_true h]; decide +kernel
  · cases h

/-! ## The current observer misses a self-catch -/

/-- `try this.f() {} catch Panic(uint) { m[1] = 5; } catch {}`, where `f` divides by zero. -/
def catchBody : Prog book [] [] :=
  .cons (.tryCall ⟨.lit 1 rfl, "f", [], .call, .unknown⟩ .nil .nil .nil .none
    (.cons write .nil) .nil .nil (.cons divide .nil) true) .nil

/-- **The existing preimages do not serve the panic-carrying run**: it completes with
`m[1] = 5`, while the current observer, at any bound, takes the other handler and lists no
slot. The replay lists the entry's hash input. -/
theorem observer_misses : (∀ n, (Observe.program n catchBody start).inputs.slots = []) ∧
    (∃ o, Run.program catchBody start = .ok o ∧ value o.st.storage = some 5) ∧
    encoded (.entry 1 0) ∈ (Replay.program catchBody start).inputs.slots := by
  have run : (match Run.program catchBody start with
    | .ok o => decide (value o.st.storage = some 5)
    | .error _ => false) = true := by decide +kernel
  split at run
  · rename_i o ran
    have five := of_decide_eq_true run
    refine ⟨fun n => rfl, ⟨o, ran, five⟩, ?_⟩
    refine (good_program catchBody start o ran).2 _ cell ?_ _
      (by rw [cell_ancestry]; exact List.mem_cons_self ..)
    show value o.st.storage ≠ value start.storage
    rw [five]; decide +kernel
  · cases run

end Solidity.Correctness.Panic.Preimages.Checks
