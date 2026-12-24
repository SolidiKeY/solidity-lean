import Solidity.Calculus.Recursion
import Solidity.Calculus.TotalRecursion.Transfer
import Solidity.Examples.Benchmark.Inheritance.AbstractHook
import Solidity.Examples.Benchmark.Inheritance.ExplicitBase
import Solidity.Examples.Benchmark.Inheritance.SuperInConstructor
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Run

/-! Total specifications along chains of internal calls: the hook of
`AbstractHook`, the explicit base call of `ExplicitBase` and the `super` chain
of `SuperInConstructor`.  A caller's body is run up to its call, which is then
proved by the callee's total specification (`total_contract`), not by its body.

Each `TotalSpec` has `requires true`, for a call from any context that returns
its `uint` any way.  Its "returns" is the diamond's (exhaustion aside); the
constructor's is a run that is `.ok`.  A formula compares values, not whole
storages, so "keeps the whole storage" is said of the typed run (`Keeps`). -/

namespace Solidity.Examples.TotalSpecs.StaticDispatch

open scoped Scoped

/-- A total specification of a function without parameters that returns a
`uint` and requires nothing, from its obligation: there is no input to revert on. -/
theorem total_of_valid {C : Contract} {Γ Γ' Γf : Ctx} {body : Prog C [.val .uint] Γf}
    {ens frame : Fml C ([.val .uint] ++ (Olds ++ []))} (ret : CallRet Γ [.val .uint] Γ')
    (h : Fml.Valid (FunContract.obligation (Γ := []) (ps := []) (.val .uint (.user "r") none) body
      .tt (.and ens frame) .diamond)) :
    TotalSpec (ps := []) ret body .tt ens frame :=
  ⟨FunContract.forall_val (FunContract.ofValidCtx (ps := []) [] h) ret,
    fun _ hn => absurd trivial hn⟩

/-- A total specification read at a body with the same runs.  An inlined callee's
fresh locals are numbered by its call site, so `B_f`'s body inside `C_f` is
`B_f`'s own up to these names, which no run reads. -/
theorem total_of_run_eq {C : Contract} {Γ Γ' rs ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body body' : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame)
    (run : ∀ σ, Prog.run σ body = Prog.run σ body' := by exact fun _ => rfl)
    (ext : body.ext = body'.ext := by rfl) :
    TotalSpec ret body' req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · rw [← run, ← ext]; exact h.normal σ hq
  · rw [← run]; exact h.revert σ hq

/-- Every call of `f` that returns leaves the storage it was entered with. -/
def Keeps {C : Contract} {Γf : Ctx} (f : Name) (body : Prog C [.val .uint] Γf) : Prop :=
  ∀ {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State C Γ) (o : Out C σ.H Γ'),
    Stmt.run σ (.call (ps := []) f .nil ret body) = .ok o → o.st.storage = σ.storage

/-- A body within `view` keeps the storage (`Stmt.run_frame`). -/
theorem keeps_of_view {C : Contract} {Γf : Ctx} {f : Name} {body : Prog C [.val .uint] Γf}
    (h : Prog.within .view body = true) : Keeps f body := by
  intro Γ Γ' ret σ o run
  have hw : Stmt.within .view (.call (ps := []) f .nil ret body) = true := by
    cases ret with
    | val => exact h
    | rets bs => cases bs with | snoc bs => cases bs; exact h
  exact ((Stmt.run_frame _ hw 0 run).1.keeps nofun).1

/-- Where the callee's `uint` lands: the local on top. -/
abbrev top {Γ : Ctx} (n : Nat) : CallRet (.val .uint :: Γ) [.val .uint] (.val .uint :: Γ) :=
  .val .uint (.fresh "se" n) (some .here)

/-- A valid diamond over a program that cannot be exhausted
(`TotalRecursion.Unbounded`) is a run that returns, from every typed state. -/
theorem returns_of_diamond {C : Contract} {Γ : Ctx} {P : Prog C [] Γ} {φ : Fml C Γ}
    (hq : TotalRecursion.Unbounded P P) (h : Fml.Valid (.modal .diamond P .nil φ))
    (σ : State C []) :
    ∃ o, Prog.run σ P = .ok o ∧ holds o.st φ := by
  refine hq.returns (σ := σ) (k := fun o => o.st) (p := (holds · φ)) ?_
  have h := (holds_modal_iff σ _ _ _).1 (h σ)
  unfold Prog.runSt at h
  revert h
  cases Prog.run σ P <;> exact id

/-- A valid diamond holds of a run that returned. -/
theorem holds_of_diamond {C : Contract} {Γ : Ctx} {P : Prog C [] Γ} {φ : Fml C Γ}
    (h : Fml.Valid (.modal .diamond P .nil φ)) (σ : State C []) (o : Out C σ.H Γ)
    (run : Prog.run σ P = .ok o) : holds o.st φ := by
  have h := (holds_modal_iff σ _ _ _).1 (h σ)
  unfold Prog.runSt at h
  rw [run] at h
  exact h.1

/-- `Unbounded P P` of internal calls and straight-line statements. -/
local macro "unbounded" : tactic => `(tactic|
  repeat' first
    | exact .nil | exact rfl
    | apply TotalRecursion.Unbounded.call | apply TotalRecursion.Unbounded.own)

namespace AbstractHook

open Solidity.Examples.Benchmark.Inheritance.AbstractHook
local instance : InContract := ⟨C⟩

def aCall : Fml C [] := dl!{ ∀ uint x; [ x = a(); ] true }
def bCall : Fml C [] := dl!{ ∀ uint x; [ x = b(); ] true }

/-- `C.a()`, the hook: `return 42;`. -/
theorem a_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 aCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 42 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_symex; sol_close

/-- `V.b()`: `return a();`, by `a_total` at the call. -/
theorem b_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 bCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 42 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_step; sol_step
  total_contract .pure (a_total (top 2))
  all_goals (sol_symex; sol_close)

theorem a_keeps : Keeps "a" (call_part% 2 aCall) := keeps_of_view rfl
theorem b_keeps : Keeps "b" (call_part% 2 bCall) := keeps_of_view rfl

end AbstractHook

namespace ExplicitBase

open Solidity.Examples.Benchmark.Inheritance.ExplicitBase
local instance : InContract := ⟨Derived⟩

def baseBaseCall : Fml Derived [] := dl!{ ∀ uint x; [ x = BaseBase_g(); ] true }
def baseCall : Fml Derived [] := dl!{ ∀ uint x; [ x = Base_g(); ] true }
def fCall : Fml Derived [] := dl!{ ∀ uint x; [ x = f(); ] true }
def gCall : Fml Derived [] := dl!{ ∀ uint x; [ x = g(); ] true }

/-- `BaseBase.g()`: `return 1;`. -/
theorem BaseBase_g_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 baseBaseCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 1 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_symex; sol_close

/-- `Base.g()`: `return 2;`. -/
theorem Base_g_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 baseCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 2 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_symex; sol_close

/-- `f()`: `return BaseBase.g();`, by `BaseBase_g_total` at the call. -/
theorem f_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 fCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 1 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_step; sol_step
  total_contract .pure (BaseBase_g_total (top 2))
  all_goals (sol_symex; sol_close)

/-- `g()`, `Derived`'s: `return 3;`. -/
theorem g_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 gCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = 3 } cdlIn![old, oldNet, uint r]{ true } := by
  apply total_of_valid
  sol_symex; sol_close

theorem BaseBase_g_keeps : Keeps "BaseBase_g" (call_part% 2 baseBaseCall) := keeps_of_view rfl
theorem Base_g_keeps : Keeps "Base_g" (call_part% 2 baseCall) := keeps_of_view rfl
theorem f_keeps : Keeps "f" (call_part% 2 fCall) := keeps_of_view rfl
theorem g_keeps : Keeps "g" (call_part% 2 gCall) := keeps_of_view rfl

end ExplicitBase

namespace SuperInConstructor

open Solidity.Examples.Benchmark.Inheritance.SuperInConstructor
local instance : InContract := ⟨D⟩

def aCall : Fml D [] := dl!{ ∀ uint x; [ x = A_f(); ] true }
def bCall : Fml D [] := dl!{ ∀ uint x; [ x = B_f(); ] true }
def cCall : Fml D [] := dl!{ ∀ uint x; [ x = C_f(); ] true }
def fCall : Fml D [] := dl!{ ∀ uint x; [ x = f(); ] true }

/-- `A.f()`: `return 1;`. -/
theorem A_f_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 aCall) cdlIn![]{ true } cdlIn![old, oldNet, uint r]{ r = 1 }
      cdlIn![old, oldNet, uint r]{ find(storage, data) = find(old, data) } := by
  apply total_of_valid
  sol_symex; sol_close

/-- `B.f()`: `return super.f() | 2;`, `super` being `A`: by `A_f_total`. -/
theorem B_f_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 bCall) cdlIn![]{ true } cdlIn![old, oldNet, uint r]{ r = 3 }
      cdlIn![old, oldNet, uint r]{ find(storage, data) = find(old, data) } := by
  apply total_of_valid
  sol_step; sol_step; sol_step
  total_contract .pure (A_f_total (top 3))
  all_goals (sol_symex; sol_close)

/-- `C.f()`: `return super.f() | 4;`, `super` being `B`: by `B_f_total`. -/
theorem C_f_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 cCall) cdlIn![]{ true } cdlIn![old, oldNet, uint r]{ r = 7 }
      cdlIn![old, oldNet, uint r]{ find(storage, data) = find(old, data) } := by
  apply total_of_valid
  sol_step; sol_step; sol_step
  total_contract .pure (total_of_run_eq (B_f_total (top 3)))
  all_goals (sol_symex; sol_close)

/-- `data = super.f() | 8;`, `super` being `C`: by `C_f_total`. -/
theorem constructor_diamond : ⊨ᶠ dl!{ ⟨ constructor(); ⟩ data == 15 } := by
  sol_step; sol_step; sol_step
  total_contract .pure (total_of_run_eq (C_f_total (top 2)))
  all_goals (sol_symex; sol_close)

/-- **The constructor returns from every typed state** (`.ok`, not exhausted)
and leaves `data = 15`.  (A deployment refuses `msg.value` before this program.) -/
theorem constructor_returns (σ : State D []) :
    ∃ o, Prog.run σ sol{ constructor(); } = .ok o ∧ holds o.st dl!{ data == 15 } := by
  refine returns_of_diamond ?_ constructor_diamond σ
  unbounded

/-- `D.f()`: `return data;`. -/
theorem f_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret (call_part% 2 fCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = find(old, data) }
      cdlIn![old, oldNet, uint r]{ find(storage, data) = find(old, data) } := by
  apply total_of_valid
  sol_symex; sol_close

theorem A_f_keeps : Keeps "A_f" (call_part% 2 aCall) := keeps_of_view rfl
theorem B_f_keeps : Keeps "B_f" (call_part% 2 bCall) := keeps_of_view rfl
theorem C_f_keeps : Keeps "C_f" (call_part% 2 cCall) := keeps_of_view rfl
theorem f_keeps : Keeps "f" (call_part% 2 fCall) := keeps_of_view rfl

end SuperInConstructor

/-! ## Control: `C`'s `super` read as its own parent `A` -/

namespace OwnParent

/-- `SuperInConstructor.D`, but `C_f` calls `A_f`, not the linearized `B_f`. -/
def D : Contract := contract!{
  uint256 data;
  function A_f() public virtual returns (uint256 r) { return 1; }
  function B_f() public virtual override returns (uint256 r) { return A_f() | 2; }
  function C_f() public virtual override returns (uint256 r) { return A_f() | 4; }
  constructor() { data = C_f() | 8; }
  function f() public override returns (uint256 r) { return data; }
}

local instance : InContract := ⟨D⟩

/--
info: ok
balance 0
data = 13
-/
#guard_msgs in #deploy D()

theorem constructor_diamond : ⊨ᶠ dl!{ ⟨ constructor(); ⟩ data == 13 } := by
  sol_symex; sol_close

/-- The variant's constructor returns and leaves `(1 | 4) | 8 = 13`. -/
theorem constructor_returns (σ : State D []) :
    ∃ o, Prog.run σ sol{ constructor(); } = .ok o ∧ holds o.st dl!{ data == 13 } := by
  refine returns_of_diamond ?_ constructor_diamond σ
  unbounded

theorem constructor_not_15_diamond : ⊨ᶠ dl!{ ⟨ constructor(); ⟩ data != 15 } := by
  sol_symex; sol_close

/-- …so from no typed state does it leave the linearized order's `15`. -/
theorem constructor_not_15 (σ : State D []) (o : Out D σ.H [])
    (run : Prog.run σ sol{ constructor(); } = .ok o) : ¬ holds o.st dl!{ data == 15 } := by
  exact holds_of_diamond constructor_not_15_diamond σ o run

end OwnParent

/-! ## Axioms -/

open Lean Elab Command in run_elab do
  let env ← getEnv
  let ns := `Solidity.Examples.TotalSpecs.StaticDispatch
  let thms := env.constants.map₂.toList.filterMap fun (decl, info) =>
    if ns.isPrefixOf decl && info matches .thmInfo _ then some decl else none
  let (_, deps) := ((thms.forM CollectAxioms.collect).run env).run {}
  unless thms.contains (ns ++ `SuperInConstructor.constructor_returns) &&
      deps.axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {deps.axioms}"

end Solidity.Examples.TotalSpecs.StaticDispatch
