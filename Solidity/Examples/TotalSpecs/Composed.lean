import Solidity.Calculus.TotalRecursion.Transfer
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-! A total specification from those of the callees: `convert(v)` calls `take(v)`, then
`issue(v)`.  The composition is proved of **any** two bodies `tb`, `ib` that meet the
specifications `TakeSpec` and `IssueSpec` (`convertOf tb ib`), so no proof can read a callee
body; the side conditions of the use rule, `Prog.within` and `writesRets`, are premises.
Where both `requires` hold it returns with its `ensures`, in the sense of a total
specification (the diamond, exhaustion accepted: `convertOf_normal`); where the first fails
it reverts (`convertOf_reverts_first`); where only the second fails it ends in a revert or
exhausted, never in a state (`convertOf_halts_second`).

The specifications do not exclude exhaustion, and no more follows from them: a body that
meets `TakeSpec` and exhausts (`exhausting_take`) gives a `convertOf` that neither returns
nor reverts (`convertOf_not_strict`).  Where `take` never exhausts (`Quiet`), the total
specification of `convertOf` holds (`convertOf_total`); where neither callee does, it returns
a state (`convertOf_returns`).  For the source's functions `Quiet` is read from the kinds of
their statements (`quiet_of_revOnly`), which `convert_normal` does not need. -/

namespace Solidity.Examples.TotalSpecs.Composed

open TotalRecursion (Quiet call_quiet seq_quiet)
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

/-- `[ take(v); ] true`, read for its call by `call_part%`. -/
def takeCall : Fml Exchange [] := dl!{ [ take(v); ] true }
/-- `[ issue(v); ] true`, likewise. -/
def issueCall : Fml Exchange [] := dl!{ [ issue(v); ] true }
/-- `[ convert(v); ] true`, likewise. -/
def convertCall : Fml Exchange [] := dl!{ [ convert(v); ] true }

/-- `v <= reserve`, what `take(v)` requires. -/
abbrev covered : Fml Exchange [.val .uint] := cdlIn![uint v]{ v <= reserve }

/-- `issued + v <= type(uint).max`, what `issue(v)` requires. -/
abbrev fits : Fml Exchange [.val .uint] := cdlIn![uint v]{
  issued + v <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- The parameter `v` of each function, for `Fml.allArgs`, which reads its name and type only. -/
def param {Γ : Ctx} : Args Exchange Γ [.val .uint] :=
  Args.nil.snoc .uint (.user "v") (.simple (.lit 0 rfl))

/-! ## The specifications of the callees -/

/-- `requires v <= reserve; ensures reserve == \old(reserve) - v && issued ==
\old(issued);`, a revert otherwise; the ledger is left open. -/
abbrev TakeSpec (tb : Prog Exchange [.val .uint] [.val .uint]) : Prop :=
  TotalSpec (CallRet.none (Γ := [])) (ps := [.val .uint]) tb covered
    cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v }
    cdlIn![uint v, old, oldNet]{ find(storage, issued) = find(old, issued) }

/-- `requires issued + v <= type(uint).max; ensures issued == \old(issued) + v &&
reserve == \old(reserve);`, a revert otherwise; the ledger is left open. -/
abbrev IssueSpec (ib : Prog Exchange [.val .uint] [.val .uint]) : Prop :=
  TotalSpec (CallRet.none (Γ := [])) (ps := [.val .uint]) ib fits
    cdlIn![uint v, old, oldNet]{ find(storage, issued) = find(old, issued) + v }
    cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) }

/-- `take` meets its specification. -/
theorem take_total : TakeSpec (call_part% 2 takeCall) := by
  refine TotalSpec.ofValid' (args := param) ?_ ?_ <;> (sol_symex; sol_close)

/-- `issue` meets its specification. -/
theorem issue_total : IssueSpec (call_part% 2 issueCall) := by
  refine TotalSpec.ofValid' (args := param) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## The caller, of any two callees that meet them -/

section AnyCallees

variable {tb ib : Prog Exchange [.val .uint] [.val .uint]}

/-- A specification of a callee without results reads nothing of the caller's context. -/
theorem spec_at {b : Prog Exchange [.val .uint] [.val .uint]} {req : Fml Exchange [.val .uint]}
    {ens frame : Fml Exchange ([] ++ (Olds ++ [.val .uint]))} {Γ : Ctx}
    (h : TotalSpec (CallRet.none (Γ := [])) (ps := [.val .uint]) b req ens frame) :
    TotalSpec (CallRet.none (Γ := Γ)) (ps := [.val .uint]) b req ens frame :=
  ⟨h.normal, h.revert⟩

/-- `f(v);` with the callee body `b`, its parameter the call's fresh `se<n>`. -/
abbrev callStmt (f : Name) (n : Nat) (b : Prog Exchange [.val .uint] [.val .uint]) :
    Stmt Exchange [.val .uint] [.val .uint] :=
  .call f (Args.nil.snoc .uint (.fresh "se" n) (.simple (.local .here))) .none b

/-- `take(v);` with the callee body `b`. -/
abbrev takeStmt := callStmt "take" 2

/-- `issue(v);` with the callee body `b`. -/
abbrev issueStmt := callStmt "issue" 3

/-- `take(v); issue(v);` with the callee bodies `tb` and `ib`. -/
abbrev convertOf (tb ib : Prog Exchange [.val .uint] [.val .uint]) :
    Prog Exchange [.val .uint] [.val .uint] :=
  .cons (takeStmt tb) (.cons (issueStmt ib) .nil)

/-- `ensures reserve == \old(reserve) - v && issued == \old(issued) + v`. -/
abbrev converted : Fml Exchange ([] ++ (Olds ++ [.val .uint])) := cdlIn![uint v, old, oldNet]{
  find(storage, reserve) = find(old, reserve) - v ∧
    find(storage, issued) = find(old, issued) + v }

/-- **Both hold: `convert(v)` returns with `converted`**, as a total specification says it
(the diamond), from the two specifications alone (`useTotalC`; `Prog.within` and `writesRets`
are the side conditions of that rule). -/
theorem convertOf_normal {Γ : Ctx} (ht : TakeSpec tb) (hi : IssueSpec ib)
    (wt : Prog.within .nonpayable tb = true) (rt : writesRets 0 tb = true)
    (wi : Prog.within .nonpayable ib = true) (ri : writesRets 0 ib = true) :
    FunContract (CallRet.none (Γ := Γ)) (ps := [.val .uint]) (convertOf tb ib)
      (.and covered fits) (.and converted cdlIn![uint v, old, oldNet]{ true }) .diamond := by
  refine FunContract.ofValid' (args := param) ?_
  sol_step
  refine useTotalC (H := ((Hyps.nil.all _ _).pre _).upd _ _) (μ := .nonpayable)
    (spec_at ht) ?pre ?post wt rt
  case pre => sol_symex; sol_close
  case post =>
    -- `se2 = v;` and the frame of `take` popped (the last `upd`), up to the call of `issue`
    sol_step; sol_step; sol_step
    refine useTotalC (H := (((((((Hyps.nil.all _ _).pre _).upd _ _).bind _ _ _).upd _ _).upd _ _
      ).havoc.pre _).upd _ _)
      (μ := .nonpayable) (spec_at hi) ?pre ?post wi ri
    all_goals (sol_symex; sol_close)

/-- **The first fails: `convert(v)` reverts**, by `take`'s specification. -/
theorem convertOf_reverts_first (ht : TakeSpec tb) (σ : State Exchange [.val .uint])
    (h : ¬ holds σ covered) :
    ∃ e, Prog.run σ (convertOf tb ib) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) :=
  let ⟨e, he, hr⟩ := (spec_at ht).revert.call_reverts "take" (σ := σ) rfl h
  ⟨e, Taclets.LoopRun.run_cons_error he, hr⟩

/-- `take(v);` alone where only `fits` fails: at the diamond, `reserve` is lowered by `v`,
and `issue`'s requirement still fails. -/
theorem take_prefix (ht : TakeSpec tb)
    (wt : Prog.within .nonpayable tb = true) (rt : writesRets 0 tb = true) :
    FunContract (CallRet.none (Γ := [])) (ps := [.val .uint]) (.cons (takeStmt tb) .nil)
      (.and covered (.not fits))
      cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v ∧
          ¬ (issued + v <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      .diamond := by
  refine FunContract.ofValid' (args := param) ?_
  sol_step
  refine useTotalC (H := ((Hyps.nil.all _ _).pre _).upd _ _) (μ := .nonpayable)
    (spec_at ht) ?pre ?post wt rt
  all_goals (sol_symex; sol_close)

/-- **Only the second fails: `convert(v)` leaves no state**, by the two specifications
(with the side conditions of the use rule for `take`).  Either `take(v)` exhausts, or it
returns with `reserve` lowered by `v` and `convert(v)` then reverts: the run ends in
`.error`, which carries no state, so that write does not survive. -/
theorem convertOf_halts_second (ht : TakeSpec tb) (hi : IssueSpec ib)
    (wt : Prog.within .nonpayable tb = true) (rt : writesRets 0 tb = true)
    (σ : State Exchange [.val .uint]) (h₁ : holds σ covered) (h₂ : ¬ holds σ fits) :
    (Stmt.run σ (takeStmt tb) = .error .exhausted ∧
      Prog.run σ (convertOf tb ib) = .error .exhausted) ∨
    ((∃ o, Stmt.run σ (takeStmt tb) = .ok o ∧
        holds (State.withOlds [] σ.net σ.storage o.st)
          cdlIn![uint v, old, oldNet]{ find(storage, reserve) = find(old, reserve) - v }) ∧
      ∃ e, Prog.run σ (convertOf tb ib) = .error e ∧
        (e = .revert ∨ ∃ d, e = .revertWith d)) := by
  have hf := take_prefix ht wt rt σ ⟨h₁, h₂⟩
  change Modality.diamond.afterRunTR _ ((Prog.run σ (.cons (takeStmt tb) .nil)).map _) at hf
  cases ho : Stmt.run σ (takeStmt tb) with
  | error e =>
    rw [Taclets.LoopRun.run_cons_error ho] at hf
    obtain rfl : e = .exhausted := hf.1
    exact .inl ⟨rfl, Taclets.LoopRun.run_cons_error ho⟩
  | ok o =>
    rw [Prog.run_cons_ok ho] at hf
    obtain ⟨e, he, hq⟩ := (spec_at hi).revert.call_reverts "issue" (σ := o.st)
      (args := Args.nil.snoc .uint (.fresh "se" 3) (.simple (.local .here))) rfl hf.1.2
    refine .inr ⟨⟨o, rfl, hf.1.1⟩, e, ?_, hq⟩
    rw [Prog.run_cons_ok ho, Taclets.LoopRun.run_cons_error he]
    rfl

/-! ### Exhaustion -/

/-- **The callees never exhaust: `convert(v)` returns a state** where `converted` holds. -/
theorem convertOf_returns (ht : TakeSpec tb) (hi : IssueSpec ib)
    (wt : Prog.within .nonpayable tb = true) (rt : writesRets 0 tb = true)
    (wi : Prog.within .nonpayable ib = true) (ri : writesRets 0 ib = true)
    (qt : ∀ σ, Quiet (Prog.run σ tb)) (qi : ∀ σ, Quiet (Prog.run σ ib))
    (σ : State Exchange [.val .uint]) (h₁ : holds σ covered) (h₂ : holds σ fits) :
    ∃ o, Prog.run σ (convertOf tb ib) = .ok o ∧
      holds (State.withOlds [] σ.net σ.storage o.st) converted := by
  have hf := convertOf_normal (Γ := []) ht hi wt rt wi ri σ ⟨h₁, h₂⟩
  have hq : Quiet (Prog.run σ (convertOf tb ib)) :=
    seq_quiet (call_quiet _ _ _ qt) (seq_quiet (call_quiet _ _ _ qi) fun _ => Quiet.ok _) σ
  change Modality.diamond.afterRunTR _ ((Prog.run σ (convertOf tb ib)).map _) at hf
  cases hc : Prog.run σ (convertOf tb ib) with
  | ok o => rw [hc] at hf; exact ⟨o, rfl, hf.1.1⟩
  | error e => rw [hc] at hf hq; exact absurd (congrArg _ hf.1) hq

/-- **The total specification of `convert`, of any two callees that meet theirs**, `take`
never exhausted: `requires v <= reserve && issued + v <= type(uint).max;` with `converted`,
a revert otherwise.  Its frame is `true`: `convert` writes both state variables, and the
ledger is left open.  Built from the two halves (`convert_not_revOnly`). -/
theorem convertOf_total {Γ : Ctx} (ht : TakeSpec tb) (hi : IssueSpec ib)
    (wt : Prog.within .nonpayable tb = true) (rt : writesRets 0 tb = true)
    (wi : Prog.within .nonpayable ib = true) (ri : writesRets 0 ib = true)
    (qt : ∀ σ, Quiet (Prog.run σ tb)) :
    TotalSpec (CallRet.none (Γ := Γ)) (ps := [.val .uint]) (convertOf tb ib) (.and covered fits)
      converted cdlIn![uint v, old, oldNet]{ true } where
  normal := convertOf_normal ht hi wt rt wi ri
  revert σ h := by
    by_cases h₁ : holds σ covered
    · rcases convertOf_halts_second ht hi wt rt σ h₁ fun h₂ => h ⟨h₁, h₂⟩ with ⟨hx, _⟩ | h
      · exact absurd hx (call_quiet _ _ _ qt σ)
      · exact h.2
    · exact convertOf_reverts_first ht σ h₁

end AnyCallees

/-- `require(v <= reserve);` -/
abbrev guardStmt : Stmt Exchange [.val .uint] [.val .uint] :=
  .require (.binop .le rfl rfl (.simple (.local .here)) (.read (.root "reserve" rfl)))

/-- `require(v <= reserve);`, then the exhausted bottom frame of a recursive call. -/
def exhausting : Prog Exchange [.val .uint] [.val .uint] := .cons guardStmt Prog.recBase

/-- `require(v <= reserve);` returns where `v <= reserve` and reverts elsewhere. -/
theorem guard_total : TotalSpec (CallRet.none (Γ := [])) (ps := [.val .uint])
    (.cons guardStmt .nil) covered cdlIn![uint v, old, oldNet]{ true }
      cdlIn![uint v, old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := param) ?_ ?_ <;> (sol_symex; sol_close)

/-- `exhausting` meets `take`'s specification: where `v <= reserve` it exhausts, which the
diamond accepts, and elsewhere it reverts. -/
theorem exhausting_take : TakeSpec exhausting := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · change Modality.diamond.afterRunTR _ ((Prog.run σ (.cons guardStmt Prog.recBase)).map _)
    cases hs : Stmt.run σ guardStmt with
    | ok o => rw [Prog.run_cons_ok hs]; exact ⟨rfl, nofun⟩
    | error e =>
      have hg := guard_total.normal σ h
      change Modality.diamond.afterRunTR _ ((Prog.run σ (.cons guardStmt .nil)).map _) at hg
      rw [Taclets.LoopRun.run_cons_error hs] at hg ⊢
      exact ⟨hg.1, by cases hg.1; exact nofun⟩
  · obtain ⟨e, he, hr⟩ := guard_total.revert σ h
    refine ⟨e, ?_, hr⟩
    change Prog.run σ (.cons guardStmt .nil) = _ at he
    change Prog.run σ (.cons guardStmt Prog.recBase) = _
    cases hs : Stmt.run σ guardStmt with
    | ok o => rw [Prog.run_cons_ok hs] at he; cases he
    | error e' =>
      rw [Taclets.LoopRun.run_cons_error hs] at he ⊢
      exact he

/-! ## The source's functions -/

/-- `convert`'s body is the two calls. -/
theorem convert_body :
    (call_part% 2 convertCall) = convertOf (call_part% 2 takeCall) (call_part% 2 issueCall) := rfl

/-- `convert`'s body is outside the class of `TotalSpec.ofValid'`: it calls. -/
theorem convert_not_revOnly : (call_part% 2 convertCall).revOnly = false := rfl

/-- A body of statements that halt only by a revert never exhausts. -/
theorem quiet_of_revOnly {b : Prog Exchange [.val .uint] [.val .uint]} (hb : b.revOnly = true)
    (σ : State Exchange [.val .uint]) : Quiet (Prog.run σ b) :=
  (Prog.run_revertOnly b hb σ).ends.2

/-- **Both hold: the source's `convert(v)` returns with `converted`** (the diamond), the
instance of `convertOf_normal`: its callees' specifications and the use rule's checks. -/
theorem convert_normal {Γ : Ctx} :
    FunContract (CallRet.none (Γ := Γ)) (call_part% 2 convertCall) (.and covered fits)
      (.and converted cdlIn![uint v, old, oldNet]{ true }) .diamond :=
  convertOf_normal take_total issue_total rfl rfl rfl rfl

/-- **The total specification of `convert`**, the instance of `convertOf_total`; that `take`
never exhausts is read from its statements (`quiet_of_revOnly`). -/
theorem convert_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 convertCall) (.and covered fits)
      converted cdlIn![uint v, old, oldNet]{ true } :=
  convertOf_total take_total issue_total rfl rfl rfl rfl (quiet_of_revOnly rfl)

/-- **`convert(v)` returns a state** where both hold, the instance of `convertOf_returns`;
that the callees never exhaust is read from their statements (`quiet_of_revOnly`). -/
theorem convert_returns (σ : State Exchange [.val .uint]) (h₁ : holds σ covered)
    (h₂ : holds σ fits) : ∃ o, Prog.run σ (call_part% 2 convertCall) = .ok o ∧
      holds (State.withOlds [] σ.net σ.storage o.st) converted :=
  convertOf_returns take_total issue_total rfl rfl rfl rfl (quiet_of_revOnly rfl)
    (quiet_of_revOnly rfl) σ h₁ h₂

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

/-- `reserve == 1`, `issued == 0`, entered with `v == 1`. -/
def ready : State Exchange [.val .uint] :=
  { State.init Exchange with
    storage := ((Storage.init Exchange).save ⟨"reserve", rfl, .nil⟩
      (.prim ⟨1, by decide⟩)).getD (Storage.init Exchange)
    env := (⟨1, by decide⟩, ()) }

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

/-- **A strict return does not follow from the two specifications**: the callees
`exhausting` and the source's `issue` meet them, both requirements hold at `ready`
(`reserve == 1`, `issued == 0`, `v == 1`), and the run exhausts.  At `full`, where only the
second fails (`full_reverts`), it does not revert either.  Both callees also meet the side
conditions of the use rule. -/
theorem convertOf_not_strict :
    (TakeSpec exhausting ∧ Prog.within .nonpayable exhausting = true ∧
        writesRets 0 exhausting = true) ∧
      (IssueSpec (call_part% 2 issueCall) ∧
        Prog.within .nonpayable (call_part% 2 issueCall) = true ∧
        writesRets 0 (call_part% 2 issueCall) = true) ∧
      (holds ready covered ∧ holds ready fits ∧
        Prog.run ready (convertOf exhausting (call_part% 2 issueCall)) = .error .exhausted) ∧
      Prog.run full (convertOf exhausting (call_part% 2 issueCall)) = .error .exhausted :=
  ⟨⟨exhausting_take, rfl, rfl⟩, ⟨issue_total, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The program returns from `drained`, so no `assert` it reaches outside a caught
call fails. -/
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

-- The theorems listed rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``convertOf_normal, ``convertOf_total, ``convertOf_returns,
      ``convertOf_not_strict, ``convert_normal, ``convert_total, ``convert_returns,
      ``convertReturns, ``convert_not_total_covered,
      ``drained_rolled_back] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.Composed
