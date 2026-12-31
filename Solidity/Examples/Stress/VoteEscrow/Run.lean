import Solidity.Examples.Stress.VoteEscrow.Contract
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Calculus.Sum.Rules
import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.SumInvariants.Accounting

/-! Step lemmas over `MappingSum.After`: each reads the value or reference one statement uses,
where `Calculus/Sum/Rules.lean` only keeps an invariant. They follow the run with callbacks
off, as `⊨ᶠ` does, and say nothing about a run that reverts. -/
namespace Solidity.Examples.Stress.VoteEscrow
open MappingSum
/-- What holds after the run of `P`, `P` with no `assert`, holds under the box. -/
theorem box_after {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {P : Prog C Γ Δ} {φ : Fml C Δ} (ha : P.asserts = false)
    (h : After σ P.runC (fun t => holds t φ)) : holds σ (.modal .box P .nil φ) := by
  have hn := Prog.run_ne_panic ha σ
  rw [Prog.run, Prog.runR_eq] at hn
  show Modality.afterRunTR .box _ (do let o ← Prog.run σ P; pure o.st)
  rw [Prog.run, Prog.runR_eq]
  cases hr : P.runC σ with
  | ok o => exact ⟨h o hr, nofun⟩
  | error e => exact ⟨trivial, fun he => hn (by rw [hr]; cases he; rfl)⟩

section
variable {C : Contract} {Γ Δ Ξ : Ctx} {H : HTy} {hh : Heap H} {net : Ledger} {sb : Word} {tx : TTx}
variable {s : Storage C} {env : TEnv C H Γ} {R : State C Ξ → Prop}
local notation "⟪" s ", " e "⟫" => (State.mk s H hh e net sb tx)
/-- Weaken what a run leaves. -/ theorem After.mono {σ : State C Γ} {P : TStep C Γ Ξ} {Q : State C Ξ → Prop} (h : After σ P Q) (hq : ∀ t, Q t → R t) :
    After σ P R := fun o ho => hq _ (h o ho)
/-- `if (c) revert E(…);`: the run goes on where `c` is false. -/ theorem guard {σ : State C Γ} {next : TStep C Γ Ξ} {c : Val C Γ .bool} (b : Bool) {Γ₁ : Ctx} {h₁ : Ext Γ Γ₁}
    {a : TStep C Γ Γ₁} (hc : c.evalT σ = .ok b) (ha : ∀ o, a σ ≠ .ok o) (h : b = false → After σ next R) :
    After σ (TRun.seq (TRun.ite c h₁ a .refl TRun.nil) next) R := seq fun o' ho => by
  obtain ⟨v, hv, ho⟩ := tbind_ok_inv ho; rw [hc] at hv; cases hv
  cases b
  · rw [if_neg (by decide)] at ho; obtain ⟨x, hx, rfl⟩ := tmap_ok_inv ho; cases hx; exact h rfl
  · rw [if_pos rfl] at ho; obtain ⟨x, hx, _⟩ := tmap_ok_inv ho; exact absurd hx (ha x)
/-- `if (c) … else …`, `c` known. -/ theorem fork {R : State C Γ → Prop} {σ : State C Γ} {c : Val C Γ .bool} (b : Bool) {Γ₁ Γ₂ : Ctx} {h₁ : Ext Γ Γ₁} {h₂ : Ext Γ Γ₂}
    {x : TStep C Γ Γ₁} {y : TStep C Γ Γ₂} (hc : c.evalT σ = .ok b)
    (h : b = true → After σ x fun t => R (t.drop h₁)) (h' : b = false → After σ y fun t => R (t.drop h₂)) :
    After σ (TRun.ite c h₁ x h₂ y) R := fun o ho => by
  obtain ⟨v, hv, ho⟩ := tbind_ok_inv ho; rw [hc] at hv; cases hv
  cases b
  · rw [if_neg (by decide)] at ho; obtain ⟨z, hz, rfl⟩ := tmap_ok_inv ho; exact h' rfl z hz
  · rw [if_pos rfl] at ho; obtain ⟨z, hz, rfl⟩ := tmap_ok_inv ho; exact h rfl z hz
/-- `f(args);`: the callee's body, then what follows. -/ theorem call {ps rs Γf Γ' : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {next : TStep C Γ' Ξ} (a : TEnv C H ps)
    (ha : args.evalT ⟪s, env⟫ = .ok a)
    (h : After (ret.enterT ⟪s, a⟫).st body fun u => ∀ e : H <+: u.H,
      After ⟨u.storage, u.H, u.heap, ret.leaveT (TEnv.wk e Γ env) (TEnv.take rs (TEnv.drop ext u.env)), u.net, u.selfBalance, u.tx⟩ next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.call args ret ext body) next) R := seq fun o ho => by
  obtain ⟨a', ha', ho⟩ := tbind_ok_inv ho; rw [ha] at ha'; cases ha'
  obtain ⟨x, hx, he⟩ := tbind_ok_inv ho; cases he; exact h x hx _
/-- `T x = v;` -/ theorem declV {p : PrimTy} {v : Val C Γ p} {next : TStep C (.val p :: Γ) Ξ}
    (h : ∀ x, v.evalT ⟪s, env⟫ = .ok x → After (State.mk (Γ := .val p :: Γ) s H hh (x, env) net sb tx) next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.declLocal p (some v)) next) R := seq fun o ho => by
  obtain ⟨y, hy, ho⟩ := tbind_ok_inv ho; cases ho; exact h y hy
/-- `T x = v;`, `v` known. -/ theorem declE {p : PrimTy} {v : Val C Γ p} {next : TStep C (.val p :: Γ) Ξ} (x : p.Denote) (hv : v.evalT ⟪s, env⟫ = .ok x)
    (h : After (State.mk (Γ := .val p :: Γ) s H hh (x, env) net sb tx) next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.declLocal p (some v)) next) R :=
  declV fun y hy => by rw [hv] at hy; cases hy; exact h
/-- A storage read, its reference and value known. -/ theorem ev_read {p : PrimTy} {l : Loc C Γ (.prim p)} {r v} {σ : State C Γ} (hr : l.resolveT σ = .ok r)
    (hf : σ.storage.find r = some (.prim v)) : (Val.read l).evalT σ = .ok v := by
  show (l.resolveT σ >>= _) = _
  rw [hr]; show (TRes.ofOpt (σ.storage.find r) >>= _) = _; rw [hf]; rfl
/-- `b.f`, `b` known. -/ theorem field_eq {n f : Name} {T : Ty} {b : SPath C Γ (.ref (.struct n))} {h : C.fieldType n f = some T} {σ : State C Γ} {r}
    (hb : b.resolveT σ = .ok r) : (Loc.field b f h).resolveT σ = .ok (r.field h) := by
  show (b.resolveT σ >>= _) = _; rw [hb]; rfl
/-- `a ⊕ b`, both operands known. -/ theorem bin_eq {p : PrimTy} {op : BinOp} {h : op.accepts p = true} {a b : Val C Γ p} {x y} {σ : State C Γ} (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) (hs : op.shortT x = none) : (Val.binop op h rfl a b).evalT σ = TRes.ofOpt (op.evalT h x y) := by
  show (a.evalT σ >>= fun x => _) = _
  rw [ha]; show (match op.shortT x with | some y => _ | none => _) = _
  rw [hs]; show (b.evalT σ >>= _) = _
  rw [hb]; rfl
/-- `a ⊕ b`, the right operand known. -/ theorem bin_inv {C : Contract} {Γ : Ctx} {p : PrimTy} {op : BinOp} {h : op.accepts p = true} {a b : Val C Γ p} {σ : State C Γ} {y : p.Denote} {q}
    (hb : b.evalT σ = .ok y) (hs : ∀ x : p.Denote, op.shortT x = none) (hv : (Val.binop op h rfl a b).evalT σ = .ok q) :
    ∃ x, a.evalT σ = .ok x ∧ TRes.ofOpt (op.evalT h x y) = .ok q := by
  obtain ⟨x, hx, _⟩ := tbind_ok_inv hv
  exact ⟨x, hx, (bin_eq hx hb (hs x)).symm.trans hv⟩
/-- `x = v;` on a local. -/ theorem setV {p : PrimTy} {i : Idx Γ (.val p)} {v : Val C Γ p} {next : TStep C Γ Ξ}
    (h : ∀ x, v.evalT ⟪s, env⟫ = .ok x → After ⟪s, TEnv.set i x env⟫ next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.assignLocal i v) next) R := seq fun o ho => by
  obtain ⟨y, hy, ho⟩ := tbind_ok_inv ho; cases ho; exact h y hy
/-- `l = v;` on storage, `v` known. -/ theorem setE {p : PrimTy} {l : Loc C Γ (.prim p)} {v : Val C Γ p} {next : TStep C Γ Ξ} (x : p.Denote)
    (r : SRef C (.prim p)) (hv : v.evalT ⟪s, env⟫ = .ok x) (hl : l.resolveT ⟪s, env⟫ = .ok r)
    (h : ∀ s', s.save r (.prim x) = some s' → After ⟪s', env⟫ next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.assign l (.val v)) next) R := seq fun o ho => by
  obtain ⟨y, hy, ho⟩ := tbind_ok_inv ho; obtain ⟨y, he, rfl⟩ := tmap_ok_inv hy; rw [hv] at he; cases he
  obtain ⟨y, hy, ho⟩ := tbind_ok_inv ho; rw [hl] at hy; cases hy
  obtain ⟨t, ht, ho⟩ := tbind_ok_inv ho; cases ho; exact h t (TRes.ofOpt_ok ht)
/-- `T storage p = q;` -/ theorem declA {Q : RefTy} {q : SPath C Γ (.ref Q)} {next : TStep C (.alias Q :: Γ) Ξ}
    (r : SRef C (.ref Q)) (hv : q.resolveT ⟪s, env⟫ = .ok r)
    (h : After (State.mk (Γ := .alias Q :: Γ) s H hh (some r, env) net sb tx) next R) :
    After ⟪s, env⟫ (TRun.seq (TRun.declStorage Q (some (.path q))) next) R := seq fun o ho => by
  obtain ⟨y, hy, ho⟩ := tbind_ok_inv ho; obtain ⟨z, hz, hy⟩ := tbind_ok_inv hy
  rw [hv] at hz; cases hz; cases hy; cases ho; exact h
/-- A `revert` leaves no state. -/ theorem norev {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {next : TStep C Γ Δ} (o) : TRun.seq (fun _ => .error .revert) next σ ≠ .ok o := by
  intro h; cases h
end
end Solidity.Examples.Stress.VoteEscrow
