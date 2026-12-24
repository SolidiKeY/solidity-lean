import Solidity.Automation.Summary.Sound
import Solidity.Calculus.Recursion
import Solidity.Examples.RedTeam.Calculus.DiamondRecursion
import Solidity.Examples.Summaries.Support
import Solidity.Tools.Counterexample

/-! # Hunt: call summaries and their cache (draft) -/

namespace Solidity.HuntCallSummaries

open Solidity.Automation.Summary Solidity.Examples.Summaries.Support

section General

variable {C : Contract} {ps rs Γf : Ctx}

/-- A body that halts where `requires` holds, in a way the modality rejects, has no certificate. -/
theorem halt_refused {s : Specification C ps rs Γf} {Γ Γ' : Ctx} (ret : CallRet Γ rs Γ')
    (σ : State C ps) (pre : holds σ s.requires) {e : THalt}
    (run : Prog.run (ret.enterT σ).st s.body = .error e)
    (bad : ¬ s.modality.onTHalt e ∨ e = .panic) : ¬ s.Certified := by
  intro c
  have h := c.contract ret σ pre
  rw [run] at h
  rcases bad with bad | rfl
  · exact bad h.1
  · exact h.2 rfl

/-- A body that returns where `requires` holds and `ensures` does not has no certificate. -/
theorem post_refused {s : Specification C ps rs Γf} {Γ Γ' : Ctx} (ret : CallRet Γ rs Γ')
    (σ : State C ps) (pre : holds σ s.requires) {o : Out C (ret.enterT σ).st.H Γf}
    (run : Prog.run (ret.enterT σ).st s.body = .ok o)
    (bad : ¬ holds ((o.st.drop s.body.ext).withOlds rs σ.net σ.storage) s.ensures) :
    ¬ s.Certified := by
  intro c
  have h := c.contract ret σ pre
  rw [run] at h
  exact bad h.1

/-- Another key's entry is never read, even in the same bucket. -/
theorem lookup_insert_ne {valid : Key → Prop} (cache : Cache valid) {k k' : Key} (hk : k ≠ k')
    (v : Verdict valid k) (hf : cache.fingerprint k = cache.fingerprint k') :
    (cache.insert k v).lookup k' = cache.lookup k' := by
  unfold Cache.lookup Cache.insert
  dsimp only
  rw [hf, Std.HashMap.getD_insert_self]
  exact dif_neg hk

end General

/-! ## 1 -/
namespace Cached

def Old : Contract := contract!{ function f(uint x) pure returns (uint r) { r = x; } }
def New : Contract := contract!{ function f(uint x) pure returns (uint r) { r = x + 1; } }

section
local instance : InContract := ⟨Old⟩
open scoped Solidity.Scoped
def old : Specification Old [.val .uint] [.val .uint] [.val .uint, .val .uint] :=
  { body := summary_body dl!{ [ y = f(7); ] true }
    requires := cdlIn![uint x]{ x < 1000 }
    ensures := cdlIn![uint x, old, oldNet, uint r]{ r == x }
    mutability := .pure }
theorem old_certified : old.Certified := by
  apply certifyScalar _ ?_ rfl rfl
  sol_prove
  all_goals (sol_leaf; sol_close)
end

section
local instance : InContract := ⟨New⟩
open scoped Solidity.Scoped
def new : Specification New [.val .uint] [.val .uint] [.val .uint, .val .uint] :=
  { body := summary_body dl!{ [ y = f(7); ] true }
    requires := cdlIn![uint x]{ x < 1000 }
    ensures := cdlIn![uint x, old, oldNet, uint r]{ r == x }
    mutability := .pure }
theorem new_run : ¬ (⊨ᶠ dl!{ [ uint y = f(7); ] y == 7 }) := by sol_refute
theorem new_refused : ¬ new.Certified := fun c => new_run (by summary_calls 1 new c)
end

end Cached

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
  all_goals (sol_leaf; sol_close)
theorem run : ¬ (⊨ᶠ dl!{ [ uint y = pick(20); ] y == 1 }) := by sol_refute
def twenty (Γ : Ctx) : Args C Γ [.val .uint] :=
  .snoc .nil .uint (.user "x") (.simple (.lit 20 rfl))
theorem pre_refused {Γ : Ctx} (σ : State C Γ) (m : Modality) :
    ¬ holds σ (Fml.callPre (twenty Γ) pick.requires m) := by
  intro h
  have h := (holds_callPre h).2 _ rfl
  simp only [pick, holds_eq] at h
  cases h
end Requires

namespace Unmentioned
def C : Contract := contract!{
  uint a; uint b;
  function two() { a = 1; b = 2; }
  function clobber(uint x) pure returns (uint r) { r = 1; x = 0; } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped
def two : Specification C [] [] [] :=
  { body := summary_body dl!{ [ two(); ] true }
    requires := cdlIn![]{ true }
    ensures := cdlIn![old, oldNet]{ a == 1 } }
theorem certified : two.Certified := by
  apply certifyVoid _ .nil ?_ rfl rfl
  sol_prove
  all_goals (sol_leaf; sol_close)
theorem run : ¬ (⊨ᶠ dl!{ [ b = 5; two(); ] b == 5 }) := by sol_refute
theorem run' : ¬ (⊨ᶠ dl!{ [ two(); ] b == 5 }) := by sol_refute
theorem post_refused : ¬ Fml.Valid (Fml.callPost two.mutability .nil (.none (Γ := []))
    two.ensures .nil .nil cdlIn![]{ b == 5 } two.modality) := fun post =>
  run' (by
    summary_use two certified
    · sol_prove
    · exact post)
theorem readonly_refused {μ : Mutability} (hμ : μ ≠ .nonpayable) (s : Specification C [] [] [])
    (hb : s.body = two.body) (hm : s.mutability = μ) : ¬ s.Certified := by
  intro c
  have h := c.within
  rw [hb, hm] at h
  cases μ with
  | nonpayable => exact hμ rfl
  | pure => cases h
  | view => cases h
theorem parameter_refused (s : Specification C [.val .uint] [.val .uint] [.val .uint, .val .uint])
    (hb : s.body = summary_body dl!{ [ y = clobber(7); ] true }) : ¬ s.Certified := by
  intro c
  have h := c.writes (Γ := []) (.val .uint (.user "r") none)
  rw [hb] at h
  cases h
end Unmentioned

namespace Halts
def C : Contract := contract!{
  function undo() pure { revert(); }
  function bad() pure { assert(false); }
  function loop() pure { while (true) { } } }
local instance : InContract := ⟨C⟩
open scoped Solidity.Scoped
def claim (body : Prog C [] []) (m : Modality) : Specification C [] [] [] :=
  { body, requires := .tt, ensures := .ff, modality := m, mutability := .pure }
def undo := summary_body dl!{ [ undo(); ] true }
def bad := summary_body dl!{ [ bad(); ] true }
def loop := summary_body dl!{ [ loop(); ] true }
theorem undo_box : (claim undo .box).Certified := by
  apply certifyVoid _ .nil ?_ rfl rfl
  sol_prove
theorem undo_claim : ⊨ᶠ dl!{ [ undo(); ] false } := by summary_calls 1 (claim undo .box) undo_box
theorem undo_diamond (s : Specification C [] [] []) (hb : s.body = undo)
    (hm : s.modality = .diamond) (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified := by
  obtain ⟨σ, hr⟩ := hr
  refine halt_refused (Γ := []) .none σ hr (e := .revert) (by rw [hb]; rfl) ?_
  rw [hm]; exact .inl nofun
theorem bad_refused (s : Specification C [] [] []) (hb : s.body = bad)
    (hr : ∃ σ, holds σ s.requires) : ¬ s.Certified := by
  obtain ⟨σ, hr⟩ := hr
  exact halt_refused (Γ := []) .none σ hr (e := .panic) (by rw [hb]; rfl) (.inr rfl)
theorem loop_diverges (σ : State C []) : Prog.run σ loop = .error .diverge := by
  have never : ∀ (n : Nat) (o : Out C σ.H []), ∃ o', TLoop.iterN
      (fun o : Out C σ.H [] => (Prog.run o.st (.nil : Prog C [] [])).map
        fun o' => ⟨o'.st.drop (Prog.nil (C := C) (Γ := [])).ext, o.ext.trans o'.ext⟩)
      (fun o => (Except.ok true : TRes Bool)) n o = .inl o' := by
    intro n
    induction n with
    | zero => exact fun o => ⟨o, rfl⟩
    | succ n ih => exact fun o => ih _
  have h : TLoop.run
      (fun o : Out C σ.H [] => (Prog.run o.st (.nil : Prog C [] [])).map
        fun o' => ⟨o'.st.drop (Prog.nil (C := C) (Γ := [])).ext, o.ext.trans o'.ext⟩)
      (fun o => (Except.ok true : TRes Bool)) ⟨σ, List.prefix_refl _⟩ = .error .diverge := by
    unfold TLoop.run
    refine dif_neg ?_
    rintro ⟨r, n, h⟩
    obtain ⟨o', e⟩ := never n ⟨σ, List.prefix_refl _⟩
    rw [e] at h
    cases h
  have hs : Stmt.run σ (.loop .auto (.simple (.bool true)) .nil) = .error .diverge := by
    rw [Stmt.run_loop]
    exact h
  show TRun.seq (Stmt.loop .auto (.simple (.bool true)) .nil).runR Prog.nil.runR σ = _
  simp only [TRun.seq, Stmt.run] at hs ⊢
  rw [hs]
end Halts

end Solidity.HuntCallSummaries
