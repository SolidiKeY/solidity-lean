import Solidity.WordLevel.Extension.LocalStorage
import Solidity.Yul.Layout.View

/-! `x = n; x = x + one; n = x;` on `uint n;`, with the locals `uint x, one` above base 1. -/

namespace Solidity.Examples.WordLevel.Extension.LocalStorage

open Solidity.WordLevel Solidity.Goals.Shrink

/-- `uint n;` -/
def counter : Contract := { vars := [("n", .prim .uint)] }
theorem counter_frag : Frag counter := ⟨by decide, by decide⟩

abbrev Locals : Ctx := [.val .uint, .val .uint]
def pn : TPath counter .uint := .root .here
def x : Idx Locals (.val .uint) := .here
def one : Idx Locals (.val .uint) := .there .here

def u (k : Nat) (h : PrimTy.uint.inRange k = true := by decide +kernel) : PrimTy.uint.Denote := ⟨k, h⟩
def uMax : PrimTy.uint.Denote := u (2 ^ 256 - 1)

/-- `n = v`, `x = 0`, `one = 1`. -/
def start (v : PrimTy.uint.Denote) : State counter Locals :=
  { storage := .cons (.prim v) .nil, H := [], heap := Heap.empty, env := (u 0, u 1, ()) }
def words (y : Nat) : Nat := if y = 1 then 1 else 0
def machine (v : PrimTy.uint.Denote) : Evm.Machine :=
  { encode (start v).storage with mem := fun y => ew (words y) }
def wstate (v : PrimTy.uint.Denote) : WState := ⟨words, physOf (machine v)⟩

theorem start_rel (v : PrimTy.uint.Denote) : LocalRel 1 (start v).env (wstate v) := by
  intro p i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

theorem start_sim (v : PrimTy.uint.Denote) : SimB (wstate v) (machine v) :=
  ⟨rfl, fun _ => rfl, fun y => by
    show words y < 2 ^ 256
    unfold words; split <;> decide⟩

def increment : Prog counter Locals Locals := loadBinStoreProg .add rfl x pn x x one pn
def incrementWord (P : Params) : WState → Option WState :=
  runLoadBinStore Yul.Layout.view.geometry P 1 .add rfl x pn x x one pn
def incrementCode (P : Params) : List Evm.Instr :=
  loadBinStoreCode Yul.Layout.view.geometry P 1 .add x pn x x one pn

example : increment = .cons (.assignLocal x (.read (.root "n" rfl)))
    (.cons (.assignLocal x (.binop .add rfl rfl (.simple (.local x)) (.simple (.local one))))
      (.cons (.assign (.root "n" rfl) (.val (.simple (.local x)))) .nil)) := rfl

/-- From `n = 41` the three runs succeed with `n = x = 42`: in typed storage, in the word local
at level 2 and in the machine's slot 0. -/
example (P : Params) : ∃ (o : Out counter (start (u 41)).H Locals) (ws' : WState) (m' : Evm.Machine),
    Prog.run (start (u 41)) increment = .ok o ∧
    incrementWord P (wstate (u 41)) = some ws' ∧
    Evm.run (incrementCode P) (machine (u 41)) = .ok m' 0 ∧
    pn.get o.st.storage = u 42 ∧ ws'.locals 2 = 42 ∧ (m'.store.cells (.root 0)).val = 42 ∧
    m'.stack = [] := by
  have h := load_bin_store Yul.Layout.view_geometric P counter_frag (by decide)
    (encode_rel Yul.Layout.view_geometric P counter_frag (start (u 41)).storage)
    (start_rel (u 41)) (start_sim (u 41)) (op := .add) rfl (by decide) (by decide) rfl
    x pn x x one pn
  have hi := loadBinStoreProg_run (start (u 41)) (op := .add) (by decide) (by decide) rfl
    x pn x x one pn
  have hv : BinOp.add.evalT (p := .uint) rfl
      (TEnv.get x (TEnv.set x (pn.get (start (u 41)).storage) (start (u 41)).env))
      (TEnv.get one (TEnv.set x (pn.get (start (u 41)).storage) (start (u 41)).env)) =
        some (u 42) := by decide +kernel
  rw [hv] at h hi
  obtain ⟨ws', m', hw, he, hl, hs, hr, hk⟩ := h
  refine ⟨_, ws', m', hi, hw, he, rfl, hl .uint x, ?_, hk⟩
  have hn := (rel_iff Yul.Layout.view_geometric P counter_frag.2 _ _).mp (hs.phys ▸ hr) _ .here
  exact Tree.leaf.inj (Option.some.inj hn)

/-- From `n = 2^256 - 1` the intrinsic run and the code revert; the word run has no result. -/
example (P : Params) : Prog.run (start uMax) increment = .error .revert ∧
    incrementWord P (wstate uMax) = none ∧
    Evm.run (incrementCode P) (machine uMax) = .revert := by
  have h := loadBinStoreProg_evm Yul.Layout.view_geometric P counter_frag (by decide) (start uMax)
    (encode_rel Yul.Layout.view_geometric P counter_frag (start uMax).storage)
    (start_rel uMax) (start_sim uMax) (op := .add) rfl (by decide) (by decide) rfl
    x pn x x one pn
  have hi := loadBinStoreProg_run (start uMax) (op := .add) (by decide) (by decide) rfl
    x pn x x one pn
  have hv : BinOp.add.evalT (p := .uint) rfl
      (TEnv.get x (TEnv.set x (pn.get (start uMax).storage) (start uMax).env))
      (TEnv.get one (TEnv.set x (pn.get (start uMax).storage) (start uMax).env)) =
        none := by decide +kernel
  rw [hv] at hi
  rw [hi] at h
  exact ⟨hi, h.2⟩

/-- At base 0 the store's temporary is the cell of `one`: storing `x = 5` overwrites its 1. -/
example (P : Params) : Evm.lvl 0 one = tmp ∧
    ((storeLocal Yul.Layout.view.geometry P 0 pn x).run Yul.Layout.view.geometry P
      ⟨fun y => if y = 1 then 5 else 1, physOf (machine (u 0))⟩).map (·.locals 0) = some 5 := by
  refine ⟨rfl, ?_⟩
  simp only [storeLocal, WStmt.run, WExpr.eval, Option.map_some, Option.bind_some]
  rfl

/-- info: 'Solidity.WordLevel.load_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms load_local
/-- info: 'Solidity.WordLevel.store_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms store_local
/-- info: 'Solidity.WordLevel.load_bin_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms load_bin_store
/-- info: 'Solidity.WordLevel.loadBinStoreProg_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loadBinStoreProg_run
/-- info: 'Solidity.WordLevel.loadBinStoreProg_evm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loadBinStoreProg_evm

end Solidity.Examples.WordLevel.Extension.LocalStorage
