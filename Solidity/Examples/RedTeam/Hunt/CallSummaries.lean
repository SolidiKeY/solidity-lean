import Solidity.Automation.Summary.Sound
import Solidity.Calculus.Recursion
import Solidity.Examples.RedTeam.Calculus.DiamondRecursion
import Solidity.Examples.Summaries.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Hunt: a call summary used where it does not hold

Attacked: `Specification.Certified` and its use at a call (`Specification.use`), the verdict cache
(`Cache.check`), and the summary derived from a body (`internalCallSummary`). A run is explicit
where a claim is refuted: `sol_refute` finds and certifies a failing run of the formula.

| Attack | Outcome | Witness |
|---|---|---|
| 1. a changed body of `f`; the same `f` over a changed callee, another contract with one key | refused | `Cached.edited_run`, `Cached.edited_refused`; `Cached.same_key`, `Cached.new_run`, `Cached.new_refused` |
| 1. any cache and verifier for a summary that has no certificate; another key in one bucket | no positive verdict; no hit | `never_proved`; `lookup_insert_ne` |
| 2. `requires` false at the call | refused | `Requires.run`, `Requires.pre_refused` |
| 3. a write that `ensures` does not mention | the caller loses the location | `Unmentioned.run`, `Unmentioned.caller_refused` |
| 3. the same write declared `view` or `pure`, a written parameter | refused | `Unmentioned.readonly_refused`, `Unmentioned.parameter_refused` |
| 3. a derived summary of a body that writes storage | none exists | `Derived.writer_none`, `Derived.writer_run` |
| 4. revert; panic | revert, box: the claim holds; revert, diamond and panic, both: refused | `Halts.undo_claim`, `Halts.undo_diamond`; `Halts.bad_refused` |
| 4. `while (true) { }` | box: the claim holds; diamond: refused | `Halts.loop_box`, `Halts.loop_diverges`, `Halts.loop_diamond` |
| 5. a storage parameter bound to an array the callee writes by name | the naive `ensures` is refused | `Alias.run`, `Alias.naive_refused`, `Alias.caller_refused` |
| 5. two storage parameters bound to one array | the caller's claim is refuted | `Alias.both_run` |
| 5. a write through a memory parameter | refused | `Alias.zero_run`, `Alias.zero_refused` |
| 6. a false `ensures` proved from itself | the induction step fails | `Recursive.zero_run`, `Recursive.zero_refused`, `Recursive.step_refused` |
| 6. unbounded recursion under the diamond | **accepted** | `Recursive.spin_certified`, `Recursive.spin_run` |

**The accepted case is a known defect, not a new one.** `RedTeam/Calculus/DiamondRecursion.lean`
catalogues it for the recursive-contract rule (`spinEnds`): the diamond accepts `exhausted`, where
the bottom frame of a recursive call halts (`docs/solc-alignment.md`, "Exhaustion"). New here is
only its reach: the same `ensures false` is a `Specification.Certified` diamond summary, so a cache
may store it. `callSummarySound` stays true, since `Modality.onTHalt` admits that halt.

The key strings are the caller's: `Cached.same_key` shows two contracts with one `leafKey`, whose
use on a function that calls another is outside what `Support.lean` offers it for. The verdict's
type, not the key, is what keeps the old certificate from the new body.
-/

namespace Solidity.HuntCallSummaries
open Solidity.Automation.Summary Solidity.Examples.Summaries.Support

section General

variable {C : Contract} {ps rs Γf : Ctx}

/-- A body that halts from every state, in a way the modality rejects, has no certificate unless
`requires` is false everywhere. -/
theorem halt_refused {s : Specification C ps [] Γf} {e : THalt}
    (run : ∀ σ, Prog.run σ s.body = .error e) (bad : ¬ s.modality.onTHalt e ∨ e = .panic)
    (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified := by
  intro c
  obtain ⟨σ, hr⟩ := hr
  have h := c.contract (Γ := []) .none σ hr
  have halt : Prog.run ((CallRet.none (Γ := [])).enterT σ).st s.body = .error e := run σ
  rw [halt] at h
  rcases bad with bad | rfl
  · exact bad h.1
  · exact h.2 rfl

/-- Where the claim after the call is false and "pre" holds, no certificate yields "post". -/
theorem post_refused {s : Specification C ps rs Γf} (c : s.Certified) {Γ Γ' Γ₂ Γ₀ : Ctx} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀}
    {φ : Fml C Γ₀} {H : Hyps C [] Γ}
    (run : ¬ Fml.Valid (H.wrap (.modal s.modality (.cons (.call f args ret s.body) ω) κ φ)))
    (pre : Fml.Valid (H.wrap (Fml.callPre args s.requires s.modality))) :
    ¬ Fml.Valid (H.wrap (Fml.callPost s.mutability args ret s.ensures ω κ φ s.modality)) :=
  fun post => run (s.use c pre post)

/-- An entry is never read at another key, even in the same bucket. -/
theorem lookup_insert_ne {valid : Key → Prop} (cache : Cache valid) {k k' : Key} (hk : k ≠ k')
    (v : Verdict valid k) : (cache.insert k v).lookup k' = cache.lookup k' := by
  unfold Cache.lookup Cache.insert
  dsimp only
  rw [Std.HashMap.getD_insert]
  split
  · rename_i same
    rw [← eq_of_beq same]
    exact dif_neg hk
  · rfl

/-- Without a certificate every cache and verifier answers "refuted" or nothing, at any key. -/
theorem never_proved {P : Prop} (no : ¬ P) (cache : Cache fun _ => P) (k : Key)
    (verify : (k : Key) → Option (Verdict (fun _ => P) k)) {v : Verdict (fun _ => P) k}
    (_ : (cache.check k verify).1 = some v) : ∃ h, v = .refuted h := by
  cases v with
  | proved p => exact (no p).elim
  | refuted h => exact ⟨h, rfl⟩
end General

/-! ## 1. A cached summary at a changed body, or at another contract -/
namespace Cached
/-- `f` calls `g`; `edited` is a changed body of `f`. -/
def Old : Contract := contract!{
  function g(uint x) pure returns (uint r) { r = x; }
  function f(uint x) pure returns (uint r) { r = g(x); }
  function edited(uint x) pure returns (uint r) { r = x + 1; } }

/-- The same names and the same `f`; `g` differs. -/
def New : Contract := contract!{
  function g(uint x) pure returns (uint r) { r = x + 1; }
  function f(uint x) pure returns (uint r) { r = g(x); } }

/-- A `pure` box specification of `f`. -/
def spec {C : Contract} (body : Prog C [.val .uint, .val .uint] [.val .uint, .val .uint])
    (ens : Fml C [.val .uint, .oldNet, .old, .val .uint]) :
    Specification C [.val .uint] [.val .uint] [.val .uint, .val .uint] :=
  { body, requires := .tt, ensures := ens, mutability := .pure }

/-- A key that omits the callee is the same for both contracts. -/
def key (C : Contract) : Key := leafKey C "f" "r=x; pure; box"
theorem same_key : key Old = key New := by
  unfold key leafKey
  rw [show Semantics.lookupBy "f" Old.funs = Semantics.lookupBy "f" New.funs from rfl]
  rfl
section
local instance : InContract := ⟨Old⟩
open scoped Solidity.Scoped

/-- `f` returns its argument. -/
def old := spec (summary_body dl!{ [ y = f(7); ] true })
    cdlIn![uint x, old, oldNet, uint r]{ r == x }
theorem old_certified : old.Certified := by
  apply certifyScalar _ ?_ rfl rfl
  sol_prove

/-- The same clauses at the changed body, in the same contract. -/
def edited := spec (summary_body dl!{ [ y = edited(7); ] true }) old.ensures
theorem edited_run : ¬ (⊨ᶠ dl!{ [ uint y = edited(7); ] y == 7 }) := by sol_refute
theorem edited_refused : ¬ edited.Certified := fun c => edited_run (by summary_calls 1 edited c)

/-- The old contract's certificate is stored at the shared key. -/
theorem old_hit (verify : (k : Key) → Option (Verdict (fun _ => old.Certified) k)) :
    ((({} : Cache fun _ => old.Certified).insert (key New) (.proved old_certified)).check
      (key New) verify).1 = some (.proved old_certified) := by
  rw [Cache.check_hit _ _ _ _ (Cache.lookup_insert _ _ _)]
end
section
local instance : InContract := ⟨New⟩
open scoped Solidity.Scoped

/-- The same clauses at the new contract. -/
def new := spec (summary_body dl!{ [ y = f(7); ] true })
    cdlIn![uint x, old, oldNet, uint r]{ r == x }

/-- There `f(7)` need not return `7`. -/
theorem new_run : ¬ (⊨ᶠ dl!{ [ uint y = f(7); ] y == 7 }) := by sol_refute
theorem new_refused : ¬ new.Certified := fun c => new_run (by summary_calls 1 new c)

end
end Cached

/-! ## 2. A call whose `requires` does not hold -/
namespace Requires
def C : Contract := contract!{
  function pick(uint x) pure returns (uint r) { if (x < 10) { r = 1; } else { r = 2; } } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped
def pick : Specification C [.val .uint] [.val .uint] [.val .uint, .val .uint] :=
  { body := summary_body dl!{ [ y = pick(7); ] true }
    requires := cdlIn![uint x]{ x < 10 }
    ensures := cdlIn![uint x, old, oldNet, uint r]{ r == 1 }
    mutability := .pure }
theorem certified : pick.Certified := by
  apply certifyScalar _ ?_ rfl rfl
  sol_prove

/-- Where `requires` holds the summary is used. -/
theorem used : ⊨ᶠ dl!{ [ uint y = pick(7); ] y == 1 } := by summary_calls 1 pick certified

/-- `pick(20)` need not return `1`. -/
theorem run : ¬ (⊨ᶠ dl!{ [ uint y = pick(20); ] y == 1 }) := by sol_refute

/-- `(20)`. -/
def twenty (Γ : Ctx) : Args C Γ [.val .uint] :=
  .snoc .nil .uint (.user "x") (.simple (.lit 20 rfl))

/-- "pre" is false at `pick(20)` in every state, under both modalities. -/
theorem pre_refused {Γ : Ctx} (σ : State C Γ) (m : Modality) :
    ¬ holds σ (Fml.callPre (twenty Γ) pick.requires m) := by
  intro h
  have h := (holds_callPre h).2 _ rfl
  simp only [pick, holds_eq] at h
  cases h
end Requires

/-! ## 3. A write that the summary does not mention -/
namespace Unmentioned
def C : Contract := contract!{
  uint a; uint b;
  function two() { a = 1; b = 2; }
  function clobber(uint x) pure returns (uint r) { r = 1; x = 0; } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped

/-- `ensures` is silent about `b`. -/
def two : Specification C [] [] [] :=
  { body := summary_body dl!{ [ two(); ] true }
    requires := cdlIn![]{ true }
    ensures := cdlIn![old, oldNet]{ a == 1 } }
theorem certified : two.Certified := by
  apply certifyVoid _ .nil ?_ rfl rfl
  sol_prove

/-- `b` does not keep its value. -/
theorem run : ¬ (⊨ᶠ dl!{ b == 0 → [ two(); ] b == 0 }) := by sol_refute

/-- Nor does the summary's "post" say that it does. -/
theorem caller_refused : ¬ (⊨ᶠ Fml.imp cdlIn![]{ b == 0 } (Fml.callPost two.mutability .nil
    (.none (Γ := [])) two.ensures .nil .nil cdlIn![]{ b == 0 } two.modality)) :=
  post_refused certified (H := Hyps.nil.pre cdlIn![]{ b == 0 }) (f := "two") run (by
    show ⊨ᶠ Fml.imp _ (Fml.callPre (.nil : Args C [] []) two.requires two.modality)
    unfold Fml.callPre two
    sol_prove)

/-- No specification calls that body `view` or `pure`, whatever its clauses. -/
theorem readonly_refused (s : Specification C [] [] []) (hb : s.body = two.body)
    (hm : s.mutability ≠ .nonpayable) : ¬ s.Certified := by
  intro c
  have h := c.within
  rw [hb] at h
  revert h hm
  cases s.mutability with
  | nonpayable => exact fun hm => (hm rfl).elim
  | pure => exact fun _ => nofun
  | view => exact fun _ => nofun

/-- A body that writes its parameter has none either: "post" reads the argument there. -/
theorem parameter_refused (s : Specification C [.val .uint] [.val .uint] [.val .uint, .val .uint])
    (hb : s.body = summary_body dl!{ [ y = clobber(7); ] true }) : ¬ s.Certified := by
  intro c
  have h := c.writes (Γ := []) (.val .uint (.user "r") none)
  rw [hb] at h
  cases h
end Unmentioned

/-! ### The summary derived from a body -/
namespace Derived
def C : Contract := contract!{
  uint a;
  function set(uint x) returns (uint r) { a = x; r = x; }
  function writer(uint x) returns (uint r) { r = set(x); } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped

/-- `writer` has no derived summary at any arguments and target. -/
theorem writer_none {Γ : Ctx} (args : Args C Γ [.val .uint]) (r : Var)
    (res : Option (Idx Γ (.val .uint))) :
    CallRet.summary? args (.val .uint r res)
      (summary_body dl!{ [ y = writer(7); ] true }) = none := by
  cases res <;> rfl

/-- A summary of the value alone would keep `a`. -/
theorem writer_run : ¬ (⊨ᶠ dl!{ [ a = 5; uint y = writer(7); ] a == 5 }) := by sol_refute
end Derived

/-! ## 4. A callee that reverts, panics or does not terminate -/
namespace Halts
def C : Contract := contract!{
  function undo() pure { revert(); } function bad() pure { assert(false); }
  function loop() pure { while (true) { } } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped

/-- `ensures false`. -/
def never (body : Prog C [] []) (m : Modality) : Specification C [] [] [] :=
  { body, requires := .tt, ensures := .ff, modality := m, mutability := .pure }

/-- The three bodies, each taken from an elaborated call. -/
def undo := summary_body dl!{ [ undo(); ] true }
def bad := summary_body dl!{ [ bad(); ] true }
def loop := summary_body dl!{ [ loop(); ] true }

/-- The box admits `ensures false` of a body that always reverts. -/
theorem undo_box : (never undo .box).Certified := by
  apply certifyVoid _ .nil ?_ rfl rfl
  sol_prove

/-- What the caller gets is true: `undo();` never returns. -/
theorem undo_claim : ⊨ᶠ dl!{ [ undo(); ] false } := by summary_calls 1 (never undo .box) undo_box

/-- No diamond summary of `undo` whose `requires` can hold. -/
theorem undo_diamond (s : Specification C [] [] []) (hb : s.body = undo)
    (hm : s.modality = .diamond) (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified :=
  halt_refused (e := .revert) (fun _ => by rw [hb]; rfl) (by rw [hm]; exact .inl nofun) hr

/-- No summary of `bad`, of either modality, whose `requires` can hold. -/
theorem bad_refused (s : Specification C [] [] []) (hb : s.body = bad)
    (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified :=
  halt_refused (e := .panic) (fun _ => by rw [hb]; rfl) (.inr rfl) hr

/-- `while (true) { }` diverges from every state. -/
theorem loop_diverges (σ : State C []) : Prog.run σ loop = .error .diverge :=
  Taclets.LoopRun.run_cons_error (by
    rw [Stmt.run_loop]
    exact Taclets.LoopRun.run_of_fixed rfl)

/-- The box admits it: no run returns. -/
theorem loop_box : (never loop .box).Certified := by
  refine ⟨fun ret σ _ => ?_, rfl, fun ret => by
    cases ret with | none => rfl | rets bs => cases bs; rfl⟩
  rw [show Prog.run (ret.enterT σ).st (never loop .box).body = _ from loop_diverges _]
  exact ⟨trivial, nofun⟩

/-- No diamond summary of `loop` whose `requires` can hold. -/
theorem loop_diamond (s : Specification C [] [] []) (hb : s.body = loop)
    (hm : s.modality = .diamond) (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified :=
  halt_refused (hb ▸ loop_diverges) (by rw [hm]; exact .inl nofun) hr
end Halts

/-! ## 5. Arguments that alias what the callee writes -/
namespace Alias
def C : Contract := contract!{
  uint[] u; uint[] v;
  function set(uint[] storage p) { p[0] = 1; u[0] = 2; }
  function both(uint[] storage p, uint[] storage q) { p[0] = 1; q[0] = 2; }
  function zero(Person memory m) { m.age = 0; } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped
abbrev One : Ctx := [.alias (.array (.prim .uint))]
def set (ens : Fml C ([] ++ (Olds ++ One))) : Specification C One [] One :=
  { body := summary_body dl!{ [ set(v); ] true }, requires := .tt, ensures := ens }

/-- `ensures` as if `p` were never `u`. -/
def naive := set cdlIn![uint[] storage p, old, oldNet]{ p[0] == 1 }

/-- `set(u)` need not leave `1` in `u[0]`, nor need two parameters bound to one array. -/
theorem run : ¬ (⊨ᶠ dl!{ [ u.push(); set(u); ] u[0] == 1 }) := by sol_refute
theorem both_run : ¬ (⊨ᶠ dl!{ [ u.push(); both(u, u); ] u[0] == 1 }) := by sol_refute

/-- After `u.push();`. -/
def pushed : State C [] :=
  match Prog.run (State.init C) (sol{ u.push(); } : Prog C [] []) with
  | .ok o => o.st
  | .error _ => State.init C

/-- `set` entered with `p` bound to `u`. -/
def aliased : State C One :=
  pushed.push (t := .alias (.array (.prim .uint))) (some (SRef.ofRoot "u" rfl))
theorem returns : ∃ o, Prog.run aliased naive.body = .ok o := by
  have h : (match Prog.run aliased naive.body with | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  cases hb : Prog.run aliased naive.body with
  | error e => rw [hb] at h; cases h
  | ok o => exact ⟨o, rfl⟩

/-- The state that run ends in. -/
def final : State C ([] ++ (Olds ++ One)) :=
  match Prog.run aliased naive.body with
  | .ok o => (o.st.drop naive.body.ext).withOlds [] aliased.net aliased.storage
  | .error _ => aliased.withOlds [] aliased.net aliased.storage

/-- The naive summary has no certificate: a summary must hold at an aliased parameter too. -/
theorem naive_refused : ¬ naive.Certified := by
  intro c
  obtain ⟨o, run⟩ := returns
  have h := c.contract (Γ := []) .none aliased trivial
  have entered : Prog.run ((CallRet.none (Γ := [])).enterT aliased).st naive.body = .ok o := run
  rw [entered] at h
  have last : holds final naive.ensures := by
    unfold final
    rw [run]
    exact h.1
  revert last
  simp only [naive, set, holds_eq]
  decide +kernel

/-- A summary that says nothing of the entries has one. -/
theorem silent_certified : (set .tt).Certified := by
  apply certifyVoid _ (.snocStorage .nil _ (.user "p") (.loc (.root "v" rfl))) ?_ rfl rfl
  sol_prove

/-- `(u)`. -/
def args : Args C [] One := .snocStorage .nil _ (.user "p") (.loc (.root "u" rfl))

/-- `[ set(u); ] u[0] == 1`. -/
def claim : Fml C [] :=
  .modal .box (.cons (.call "set" args .none (set .tt).body) .nil) .nil cdlIn![]{ u[0] == 1 }
theorem claim_run : ¬ (⊨ᶠ claim) := by sol_refute

/-- Whatever a certified box summary of `set` ensures, `set(u)` does not give `u[0] == 1`. -/
theorem caller_refused (s : Specification C One [] One) (c : s.Certified)
    (hb : s.body = (set .tt).body) (hm : s.modality = .box)
    (pre : ⊨ᶠ Fml.callPre args s.requires s.modality) :
    ¬ (⊨ᶠ Fml.callPost s.mutability args (.none (Γ := [])) s.ensures .nil .nil
      cdlIn![]{ u[0] == 1 } s.modality) :=
  post_refused c (H := .nil) (f := "set") (by rw [hb, hm]; exact claim_run) pre

/-- `m.age = 0;` on a memory parameter. -/
def zero := summary_body dl!{ [ Person memory m; zero(m); ] true }

/-- The caller's object changes. -/
theorem zero_run : ¬ (⊨ᶠ dl!{ [ Person memory m; m.age = 5; zero(m); ] m.age == 5 }) := by
  sol_refute

/-- "post" keeps the heap; this body writes it, so no specification of it has a certificate. -/
theorem zero_refused (s : Specification C [.mem (.struct "Person")] [] [.mem (.struct "Person")])
    (hb : s.body = zero) : ¬ s.Certified := by
  intro c
  have h := c.within
  rw [hb] at h
  revert h
  cases s.mutability <;> exact nofun
end Alias

/-! ## 6. A recursive function whose summary is used in its own proof -/
namespace Recursive
open Solidity.Examples.RedTeam.Calculus.DiamondRecursion

open Lean Elab Meta Term in
/-- The body of the first recursive call in a formula (`summary_body` reads a `Stmt.call`). -/
elab "rec_body " φ:term : term => do
  let mut e ← whnf (← elabTerm φ none)
  while e.isAppOf ``Fml.all do e ← whnf e.getAppArgs.back!
  let P ← whnf e.getAppArgs[e.getAppArgs.size - 3]!
  let s ← whnf P.getAppArgs[P.getAppArgs.size - 2]!
  unless s.isAppOf ``Stmt.callRec do throwError "expected a recursive call"
  return (mkApp s.getAppArgs.back! (mkConst ``Unit.unit)).headBeta
def C : Contract := contract!{
  function zero(uint n) pure returns (uint r) { if (n == 0) { return 0; } return zero(n - 1); } }

/-- A recursive contract is a certificate where every return is a value. -/
theorem certified_of_rec {C : Contract} {ps rs : Ctx} {s : Specification C ps rs (rs ++ ps)}
    (h : RecContract s.mutability s.body s.requires s.ensures s.modality)
    (hn : ∀ {Γ Γ' : Ctx} (ret : CallRet Γ rs Γ'), ret.nVals = rs.length) : s.Certified :=
  ⟨h.1, h.2.1, fun ret => (hn ret).symm ▸ h.2.2⟩
section
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped

/-- `ensures r == 1`, false of the frame that returns `0`. -/
def zero : Specification C [.val .uint] [.val .uint] [.val .uint, .val .uint] :=
  { body := rec_body dl!{ [ y = zero(7); ] true }
    requires := .tt
    ensures := cdlIn![uint n, old, oldNet, uint r]{ r == 1 }
    mutability := .pure }

/-- `zero(3)` need not return `1`. -/
theorem zero_run : ¬ (⊨ᶠ dl!{ [ uint y = zero(3); ] y == 1 }) := by sol_refute
theorem zero_refused : ¬ zero.Certified := fun c => zero_run (by
  sol_symex_rec
  have hc : RecContract .pure zero.body zero.requires zero.ensures .box :=
    ⟨c.contract, c.within, c.writes (Γ := []) (.val .uint (.user "r") none)⟩
  rec_contract hc
  all_goals (sol_symex; sol_close))

/-- `zero` is an unrolling. -/
theorem zero_unrolls : ∃ step d, zero.body = recUnroll Prog.recBase step d := ⟨_, _, rfl⟩

/-- So the induction that uses the summary for the recursive call has no step: a frame need not
return `1` where the frame below it does. -/
theorem step_refused {step : Nat → (Unit → Prog C _ _) → Prog C _ _} {d : Nat}
    (hb : zero.body = recUnroll Prog.recBase step d) :
    ¬ ∀ n t, RecContract .pure (t ()) zero.requires zero.ensures .box →
      RecContract .pure (step n t) zero.requires zero.ensures .box := fun hs =>
  zero_refused (certified_of_rec (hb ▸ RecContract.unroll hs d)
    (fun ret => by cases ret with | val => rfl | rets _ => rfl))
end
local instance : InContract := ⟨Spin⟩
open scoped Solidity.Scoped

/-- `function spin() { spin(); }` with `ensures false`. -/
def spin (m : Modality) : Specification Spin [] [] [] :=
  { body := rec_body dl!{ [ spin(); ] true }, requires := .tt, ensures := .ff
    modality := m, mutability := .pure }

/-- Accepted under both modalities. The box claim is true; the diamond one is the known defect. -/
theorem spin_certified (m : Modality) : (spin m).Certified := by
  refine certified_of_rec ?_ (fun ret => by cases ret with | none => rfl | rets _ => rfl)
  unfold spin
  dsimp only
  cases m <;> rec_induct

/-- No run returns: each ends at the bottom frame of the unrolling. -/
theorem spin_run (σ : State Spin []) :
    Prog.run σ (spin .diamond).body = .error .exhausted := by
  have h := (spin_certified .diamond).contract (Γ := []) .none σ trivial
  revert h
  change Modality.afterRunTR _ _ ((Prog.run σ (spin .diamond).body).map _) → _
  cases Prog.run σ (spin .diamond).body with
  | ok o => exact fun h => (h.1 trivial).elim
  | error e => exact fun h => congrArg _ h.1
end Recursive

open Lean Elab Command in
-- Every theorem of this file at once, in one walk of what they depend on.
run_elab do
  let env ← getEnv
  let names := env.constants.map₂.toList.filterMap fun (n, i) =>
    if i matches .thmInfo _ then some n else none
  let (_, found) := ((names.forM CollectAxioms.collect).run env).run {}
  unless names.contains ``Recursive.spin_run &&
      found.axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "unexpected logical dependencies: {found.axioms}"

end Solidity.HuntCallSummaries
