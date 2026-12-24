import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-! A total specification from those of the callees: `convert(v)` calls `take(v)`, then
`issue(v)`.  Where both `requires` hold it meets its `ensures` at the diamond
(`convert_normal`) and returns (`convert_returns`); where either fails it reverts
(`convert_reverts_first`, `convert_reverts_second`).

`convert_normal` and `convert_reverts_first` use the callees' specifications alone; of a body
the use rule checks only the syntactic `Prog.within` and `writesRets`.  The diamond accepts an
exhausted run, so `convert_returns` and `convert_reverts_second` need one more syntactic fact:
the statements of the callees halt only by a revert (`Prog.revOnly`, `call_revertOnly`). -/

namespace Solidity.Examples.TotalSpecs.Composed

open scoped Scoped

/-- `take` reverts if `v` exceeds `reserve`, `issue` on overflow. -/
def Exchange : Contract := contract!{
  uint reserve;
  uint issued;
  function take(uint v) { require(v <= reserve); reserve -= v; }
  function issue(uint v) { issued += v; }
  function convert(uint v) { take(v); issue(v); }
}

local instance : InContract := ⟨Exchange⟩

def takeCall : Fml Exchange [] := dl!{ [ take(v); ] true }
def issueCall : Fml Exchange [] := dl!{ [ issue(v); ] true }
def convertCall : Fml Exchange [] := dl!{ [ convert(v); ] true }

/-- `v <= reserve`, what `take(v)` requires. -/
abbrev covered : Fml Exchange [.val .uint] := cdlIn![uint v]{ v <= reserve }

/-- `issued + v <= type(uint).max`, what `issue(v)` requires. -/
abbrev fits : Fml Exchange [.val .uint] := cdlIn![uint v]{
  issued + v <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- The parameter `v` of each function, for `Fml.allArgs`, which reads its name and type only. -/
def param {Γ : Ctx} : Args Exchange Γ [.val .uint] :=
  Args.nil.snoc .uint (.user "v") (.simple (.lit 0 rfl))

/-! ## The callees -/

/-- `requires v <= reserve; ensures reserve == \old(reserve) - v && issued ==
\old(issued);`, a revert otherwise; the ledger is left open. -/
theorem take_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 takeCall) covered
      cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v }
      cdlIn![uint v, old, oldNet]{ find(storage, issued) = find(old, issued) } := by
  refine TotalSpec.ofValid' (args := param) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires issued + v <= type(uint).max; ensures issued == \old(issued) + v &&
reserve == \old(reserve);`, a revert otherwise; the ledger is left open. -/
theorem issue_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 issueCall) fits
      cdlIn![uint v, old, oldNet]{ find(storage, issued) = find(old, issued) + v }
      cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) } := by
  refine TotalSpec.ofValid' (args := param) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## The caller -/

/-- **Both hold: `convert(v)` meets**, at the diamond, `ensures reserve == \old(reserve) - v &&
issued == \old(issued) + v`, each call by its callee's specification (`useTotalC`). -/
theorem convert_normal {Γ : Ctx} :
    FunContract (CallRet.none (Γ := Γ)) (call_part% 2 convertCall) (.and covered fits)
      (.and cdlIn![uint v, old, oldNet]{
          find(storage, reserve) = find(old, reserve) - v ∧
            find(storage, issued) = find(old, issued) + v }
        cdlIn![uint v, old, oldNet]{ true }) .diamond := by
  refine FunContract.ofValid' (args := param) ?_
  sol_step
  total_contract .nonpayable take_total
  case pre => sol_symex; sol_close
  case post =>
    -- `se2 = v;` and the frame of `take`, up to the call of `issue`
    sol_step; sol_step; sol_step
    total_contract .nonpayable issue_total
    all_goals (sol_symex; sol_close)

/-- `take(v);` and `issue(v);` as `convert`'s body has them. -/
abbrev takeStmt : Stmt Exchange [.val .uint] [.val .uint] :=
  .call "take" (Args.nil.snoc .uint (.fresh "se" 2) (.simple (.local .here))) .none
    (call_part% 2 takeCall)
@[inherit_doc takeStmt] abbrev issueStmt : Stmt Exchange [.val .uint] [.val .uint] :=
  .call "issue" (Args.nil.snoc .uint (.fresh "se" 3) (.simple (.local .here))) .none
    (call_part% 2 issueCall)

/-- `convert`'s body is the two calls. -/
theorem convert_body : (call_part% 2 convertCall) = .cons takeStmt (.cons issueStmt .nil) := rfl

/-- `convert`'s body is outside the class of `TotalSpec.ofValid'`: it calls. -/
theorem convert_not_revOnly : (call_part% 2 convertCall).revOnly = false := rfl

/-- A call of a body of revert-only statements halts only by a revert. -/
theorem call_revertOnly {C : Contract} {Γ rs Γ' ps Γf : Ctx} (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (hb : body.revOnly = true)
    (σ : State C Γ) : (Stmt.run σ (.call f args ret body)).RevertOnly := by
  show (TRun.call args ret body.ext body.runR σ).RevertOnly
  rw [TRun.call_eq]
  refine TRes.RevertOnly.bind (args.evalT_revertOnly σ) fun a => ?_
  rw [TRun.callFrom_eq]
  exact TRes.RevertOnly.map' (Prog.run_revertOnly body hb _) _

/-- **Both hold: `convert(v)` returns** a state where its `ensures` holds: `convert_normal`,
and neither call can exhaust (`call_revertOnly`). -/
theorem convert_returns (σ : State Exchange [.val .uint]) (h₁ : holds σ covered)
    (h₂ : holds σ fits) :
    ∃ o, Prog.run σ (call_part% 2 convertCall) = .ok o ∧
      holds (State.withOlds [] σ.net σ.storage o.st) cdlIn![uint v, old, oldNet]{
        find(storage, reserve) = find(old, reserve) - v ∧
          find(storage, issued) = find(old, issued) + v } := by
  have hf := convert_normal (Γ := []) σ ⟨h₁, h₂⟩
  change Modality.diamond.afterRunTR _ ((Prog.run σ (.cons takeStmt (.cons issueStmt .nil))).map _)
    at hf
  rw [convert_body]
  cases hc : Prog.run σ (.cons takeStmt (.cons issueStmt .nil)) with
  | ok o => rw [hc] at hf; exact ⟨o, rfl, hf.1.1⟩
  | error e =>
    have he : e = .revert := by
      cases ht : Stmt.run σ takeStmt with
      | error e' =>
        rw [Taclets.LoopRun.run_cons_error ht] at hc
        cases hc; exact call_revertOnly _ _ _ _ rfl σ _ ht
      | ok o =>
        cases hi : Stmt.run o.st issueStmt with
        | error e' =>
          rw [Prog.run_cons_ok ht, Taclets.LoopRun.run_cons_error hi] at hc
          cases hc; exact call_revertOnly _ _ _ _ rfl o.st _ hi
        | ok o' => rw [Prog.run_cons_ok ht, Prog.run_cons_ok hi] at hc; cases hc
    subst he
    rw [hc] at hf
    exact nomatch hf.1

/-- **The first fails: `convert(v)` reverts**, by `take`'s specification. -/
theorem convert_reverts_first (σ : State Exchange [.val .uint]) (h : ¬ holds σ covered) :
    ∃ e, Prog.run σ (call_part% 2 convertCall) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  let ⟨e, he, hr⟩ := take_total.revert.call_reverts "take" (σ := σ) rfl h
  ⟨e, Taclets.LoopRun.run_cons_error he, hr⟩

/-- **`take(v);` alone where only `fits` fails**: by `take`'s specification it leaves, at the
diamond, `reserve` lowered by `v`, and `issue`'s requirement still fails. -/
theorem take_prefix {Γ : Ctx} :
    FunContract (CallRet.none (Γ := Γ)) (.cons takeStmt .nil) (.and covered (.not fits))
      cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v ∧
          ¬ (issued + v <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      .diamond := by
  refine FunContract.ofValid' (args := param) ?_
  sol_step
  total_contract .nonpayable take_total
  all_goals (sol_symex; sol_close)

/-- **Only the second fails: `convert(v)` reverts**, though `take(v)` returned with
`reserve` lowered by `v`: the run ends in `.error`, which carries no state, so that write
does not survive.  By the two specifications and, for `take(v)` to return and not exhaust,
`call_revertOnly`. -/
theorem convert_reverts_second (σ : State Exchange [.val .uint]) (h₁ : holds σ covered)
    (h₂ : ¬ holds σ fits) :
    (∃ o, Stmt.run σ takeStmt = .ok o ∧
      holds (State.withOlds [] σ.net σ.storage o.st)
        cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v }) ∧
    ∃ e, Prog.run σ (call_part% 2 convertCall) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have hf := take_prefix (Γ := []) σ ⟨h₁, h₂⟩
  have hr := call_revertOnly "take" (Args.nil.snoc .uint (.fresh "se" 2) (.simple (.local .here)))
    .none (call_part% 2 takeCall) rfl σ
  change Modality.diamond.afterRunTR _ ((Prog.run σ (.cons takeStmt .nil)).map _) at hf
  cases ho : Stmt.run σ takeStmt with
  | error e =>
    rw [Taclets.LoopRun.run_cons_error ho] at hf
    exact nomatch (hr e ho).symm.trans hf.1
  | ok o =>
    rw [Prog.run_cons_ok ho] at hf
    obtain ⟨e, he, hq⟩ := issue_total.revert.call_reverts "issue" (σ := o.st)
      (args := Args.nil.snoc .uint (.fresh "se" 3) (.simple (.local .here))) rfl hf.1.2
    refine ⟨⟨o, rfl, hf.1.1⟩, e, ?_, hq⟩
    rw [convert_body, Prog.run_cons_ok ho, Taclets.LoopRun.run_cons_error he]
    rfl

/-- **The total specification of `convert`**: `requires v <= reserve && issued + v <=
type(uint).max; ensures reserve == \old(reserve) - v && issued == \old(issued) + v;`, a
revert otherwise.  Its frame is `true`: `convert` writes both state variables, and
the ledger is left open.  Built from
the two halves, since `TotalSpec.ofValid'` takes no calls (`convert_not_revOnly`). -/
theorem convert_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 convertCall) (.and covered fits)
      cdlIn![uint v, old, oldNet]{
        find(storage, reserve) = find(old, reserve) - v ∧
          find(storage, issued) = find(old, issued) + v }
      cdlIn![uint v, old, oldNet]{ true } where
  normal := convert_normal
  revert σ h := by
    by_cases h₁ : holds σ covered
    · exact (convert_reverts_second σ h₁ fun h₂ => h ⟨h₁, h₂⟩).2
    · exact convert_reverts_first σ h₁

/-- `reserve == 5 && issued == 7 → ⟨ convert(3); ⟩ reserve == 2 && issued == 10`, by
`convert_total`: `convert` is itself a callee with a total specification. -/
theorem convertReturns : ⊨ᶠ dl!{ (reserve == 5 ∧ issued == 7) →
    ⟨ convert(3); ⟩ (reserve == 2 ∧ issued == 10) } := by
  total_contract .nonpayable convert_total
  all_goals (sol_symex; sol_close)

/-! ## Control: the overflow condition is needed -/

/-- `reserve == 1` and `issued == type(uint).max`, at the address `1`. -/
def drained : State Exchange [] :=
  { State.init Exchange with
    storage := (((Storage.init Exchange).save ⟨"reserve", rfl, .nil⟩
      (.prim ⟨1, by decide⟩)).bind (·.save ⟨"issued", rfl, .nil⟩
        (.prim ⟨Semantics.uintBound - 1, by decide⟩))).getD (Storage.init Exchange)
    tx := { selfAddress := ⟨1, by decide⟩ } }

/-- `drained`, entered with `v == 1`. -/
def full : State Exchange [.val .uint] := drained.withEnv (⟨1, by decide⟩, ())

/-- At `full`, `take`'s requirement holds, `issue`'s fails and `convert(v)` reverts. -/
theorem full_reverts : holds full covered ∧ ¬ holds full fits ∧
    Prog.run full (call_part% 2 convertCall) = .error .revert :=
  ⟨rfl, ⟨(fun h => nomatch (show none = some true from h)), rfl⟩⟩

/-- **Control: `requires v <= reserve` alone, the overflow condition left out, is no total
specification of `convert`**, whatever its `ensures` and frame: at `full` it holds and
`convert(v)` reverts. -/
theorem convert_not_total_covered {Γ : Ctx}
    (ens frame : Fml Exchange ([] ++ (Olds ++ [.val .uint]))) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 convertCall) covered ens frame :=
  TotalSpec.not_of_reverts full full_reverts.1 ⟨.revert, full_reverts.2.2, .inl rfl⟩

/-- The program returns from `drained`, so each `assert` in it holds. -/
abbrev Passes {Γ : Ctx} (P : Prog Exchange [] Γ) : Prop :=
  (Prog.run drained P).toOption.isSome = true

/-- From `drained`, `take(1);` alone writes `reserve`, and a caller that catches the revert
of `convert(1)` finds both variables as they were: the write of `take` is undone. -/
theorem drained_rolled_back :
    Passes sol{ take(1); assert(reserve == 0); } ∧
      Passes sol{ try this.convert(1) { assert(false); } catch { }; assert(reserve == 1);
        assert(issued ==
          115792089237316195423570985008687907853269984665640564039457584007913129639935); } :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `Passes` sees a failed `assert`. -/
theorem drained_assert_fails : ¬ Passes sol{ assert(reserve == 0); } := by decide +kernel

-- `convert_total` rests on both callee specifications and both of its halves.
/-- info: 'Solidity.Examples.TotalSpecs.Composed.convert_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convert_total

/-- info: 'Solidity.Examples.TotalSpecs.Composed.convert_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convert_returns

/-- info: 'Solidity.Examples.TotalSpecs.Composed.convertReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convertReturns

/-- info: 'Solidity.Examples.TotalSpecs.Composed.convert_not_total_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convert_not_total_covered

/-- info: 'Solidity.Examples.TotalSpecs.Composed.drained_rolled_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms drained_rolled_back

end Solidity.Examples.TotalSpecs.Composed
