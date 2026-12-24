import Solidity.Examples.Stress.CdpVault.Contract
import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.SumInvariants.Operations
import Solidity.Examples.SumInvariants.Accounting
/-!
# CdpVault: rules for committed runs
Continuation rules (`After`) beyond those of `Solidity.Calculus.Sum.Rules` that keep the value a
step computed, the storage cells of a position, and what the two internal functions with the
price do. `Post` is what `mint` and `withdraw` establish; the runs are in `CdpVault.lean`.
-/
namespace Solidity.Examples.Stress.CdpVault.Runs
open MappingSum
open Semantics (lookupBy)
attribute [local semireducible] Path.append Path.index
section
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}
theorem declV {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
theorem declRef {R : RefTy} {p : SPath C Γ (.ref R)} {Q : State C (.alias R :: Γ) → Prop}
    (h : ∀ r, p.resolveT σ = .ok r → Q (σ.push (t := .alias R) (some r))) :
    After σ (TRun.declStorage R (some (.path p))) Q := by
  intro o hr; obtain ⟨⟨st, r⟩, hv, he⟩ := tbind_ok_inv hr
  obtain ⟨r', hr', hx⟩ := tbind_ok_inv hv; cases hx; cases he; exact h r hr'
theorem localV {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {R : State C Γ → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- A branch, with the value of its condition. -/
theorem iteV {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {P : TStep C Γ Δ} {P' : TStep C Γ Ξ}
    {R : State C Γ → Prop} (yes : After σ P (fun t => R (t.drop a)))
    (no : c.evalT σ = .ok false → After σ P' (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b P') R := by
  intro o hr; obtain ⟨v, hv, h⟩ := tbind_ok_inv hr
  split at h <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
  · exact yes x hx
  · rename_i hf; exact no (by rw [hv]; cases v; rfl; exact (hf rfl).elim) x hx
/-- `if (c) revert …;`: only the runs past the guard go on. -/
theorem guardV {c : Val C Γ .bool} {a : Ext Γ Δ} {P : TStep C Γ Δ} {R : State C Γ → Prop}
    (stop : ∀ o, P σ ≠ .ok o) (go : c.evalT σ = .ok false → R σ) : After σ (TRun.ite c a P .refl TRun.nil) R :=
  iteV (fun o h => (stop o h).elim) fun h => done (go h)
theorem assignV {P : PrimTy} {l : Loc C Γ (.prim P)} {e : Val C Γ P} {p : SRef C (.prim P)}
    {R : State C Γ → Prop} (hl : l.resolveT σ = .ok p)
    (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'; obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he; exact h v t hv (TRes.ofOpt_ok ht)
theorem callV {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ e : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he; exact h a ha x hx _
/-- `try I(a).g(…) returns (…) { ok } catch { revert … }`: `ok` runs on some returned words. -/
theorem tryV {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {call : ExtCall C Γ} {rets : Binders ρ}
    {h₁ : Ext (ρ ++ Γ) Γ₁} {ok : TStep C (ρ ++ Γ) Γ₁} {h₂ : Ext Γ Γ₂} {err : TStep C Γ Γ₂}
    {code : CodeBinder κ} {h₃ : Ext (κ ++ Γ) Γ₃} {pnc : TStep C (κ ++ Γ) Γ₃}
    {h₄ : Ext Γ Γ₄} {other : TStep C Γ Γ₄} {sargs : Args C Γ ps} {hs : Ext (ρ ++ ps) Γf}
    {sbody : TStep C (ρ ++ ps) Γf} {R : State C Γ → Prop}
    (he : ∀ τ o, err τ ≠ .ok o) (hp : ∀ τ o, pnc τ ≠ .ok o) (ho : ∀ τ o, other τ ≠ .ok o)
    (h : ∀ r, After (σ.withEnv (TEnv.append ρ r σ.env)) ok (fun t => R (t.drop ((Ext.append Γ ρ).trans h₁)))) :
    After σ (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody false) R := by
  intro o hr; unfold TRun.tryCall at hr; split at hr
  · cases hr
  rw [if_neg (by simp)] at hr; split at hr; · cases hr
  · obtain ⟨⟨r, rest⟩, hd, hr⟩ := tbind_ok_inv hr
    obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr; exact h r x hx
  all_goals (obtain ⟨x, hx, _⟩ := tmap_ok_inv hr; first
    | exact (he _ _ hx).elim | exact (hp _ _ hx).elim | exact (ho _ _ hx).elim)
theorem readV {l : Loc C Γ (.prim .uint)} {p : SRef C (.prim .uint)} {v : Word}
    (h : (Val.read l).evalT σ = .ok v) (hl : l.resolveT σ = .ok p) : v.val = readWord σ.storage p := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr; obtain ⟨w, hw, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hw]; cases w; rfl
/-- A send may move ether; it leaves the storage. -/
theorem sendV {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {R : State C Γ → Prop}
    (h : ∀ u : State C Γ, u.storage = σ.storage → R u) : After σ (TRun.send pv r a) R := by
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; cases hr; exact h _ rfl
/-- The operands of a checked `+` or `*`, or a wrapping `-`, that returned. -/
theorem numV {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint} {a b : Val C Γ .uint}
    {v : Word} (hop : op = .add ∨ op = .mul ∨ op = .subW) (h : (Val.binop op ha hq a b).evalT σ = .ok v) :
    ∃ x y, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ compoundT op .uint x.val y.val = some v := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  rcases hop with rfl | rfl | rfl <;> (obtain ⟨y, hy, h⟩ := tbind_ok_inv h; exact ⟨x, y, hx, hy, TRes.ofOpt_ok h⟩)
theorem geV {ha : BinOp.ge.accepts .uint = true} {hq : BinOp.ret .ge .uint = .bool} {a b : Val C Γ .uint}
    (h : (Val.binop (C := C) .ge ha hq a b).evalT σ = .ok true) :
    ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ y.val ≤ x.val := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  exact ⟨x, y, hx, hy, of_decide_eq_true (Option.some.inj (TRes.ofOpt_ok h))⟩
end
abbrev V := CdpVaultTry
abbrev posName : Name := "Position{collateral:uint;debt:uint}"
def posRef (a : Word) : SRef V (.ref (.struct posName)) := ⟨"positions", rfl, .key a .nil⟩
def cell (a : Word) (f : Name) (h : Semantics.lookupBy f (Semantics.structDef posName) = some (Ty.prim .uint)) :
    SRef V (.prim .uint) := ⟨"positions", rfl, .key a (.field h .nil)⟩
def coll (s : Storage V) (a : Word) : Int := readWord s (cell a "collateral" rfl)
def debt (s : Storage V) (a : Word) : Int := readWord s (cell a "debt" rfl)
def ratio (s : Storage V) : Int := readWord s (.ofRoot "minRatio" rfl)
def price (s : Storage V) : Int := readWord s (.ofRoot "lastPrice" rfl)
theorem cell_apart {a b : Word} {f g : Name} {hf hg} (h : a ≠ b ∨ f ≠ g) :
    Theory.diverges (cell a f hf).labels (cell b g hg).labels = true := by
  unfold SRef.labels; change Theory.diverges [.root "positions", .key ⟨.uint, a⟩, .field f]
    [.root "positions", .key ⟨.uint, b⟩, .field g] = true
  by_cases e : a = b <;> simp_all [Theory.diverges]
theorem root_apart {T : Ty} {r : SRef V T} {q : SRef V (.prim .uint)} (h : r.root ≠ q.root) :
    Theory.diverges r.labels q.labels = true := by
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact h
theorem posV {Γ} {σ : State V Γ} {h i r} 
    (hr : (SPath.loc (Loc.index .map (.loc (.root "positions" h)) (.simple i))).resolveT σ = .ok r) : r = posRef (i.evalT σ) := by
  obtain ⟨_, h1, hr⟩ := tbind_ok_inv hr; cases h1; obtain ⟨_, h1, hr⟩ := tbind_ok_inv hr; cases h1
  obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; cases hr; rfl
/-- A halting block: every declaration in it may halt or go on, and it ends in `revert`. -/
macro "halts" : tactic => `(tactic|
  (intro _ h; repeat (first | (cases h; done) | (obtain ⟨_, _, h⟩ := tbind_ok_inv h))))
/-- Past an `if (c) revert …;`. -/
macro "past_guard" : tactic => `(tactic| (apply seq; apply guardV; · halts))
/-- Past a `try` whose `catch` reverts. -/
macro "past_try" : tactic => `(tactic| (apply seq; apply tryV <;> try (intro _ _ h; cases h; done)))
/-- Past an assignment to the storage reference `p`. -/
macro "writes " p:term:max : tactic => `(tactic| (apply seq; refine assignV (p := $p) (hl := ?_) ?_; rfl))
open Lean Elab Term Meta in
/-- `bodyOf[P]{ g }`: the body of the first call of `g` inlined in the program `P`. -/
elab "bodyOf[" p:term "]{ " g:ident " }" : term => do
  let e ← instantiateMVars (← elabTermAndSynthesize p none)
  let some c := e.find? fun x => x.isAppOf ``Stmt.call &&
      (x.getAppArgs.any fun a => a == toExpr g.getId.toString) | throwError "no call of {g}"
  return c.appArg!
theorem weaken {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {P : TStep C Γ Δ} {Q R : State C Δ → Prop} (h : After σ P Q)
    (w : ∀ t, Q t → R t) : After σ P R := fun o ho => w _ (h o ho)
/-- `_fetchPrice()`: the price it returns is the one it stores. -/
theorem fetch_run (σ : State V _) : After σ bodyOf[sumCall[V]{ mint }]{ _fetchPrice }.runC fun u =>
    ∃ p : Word, σ.storage.save (.ofRoot "lastPrice" rfl) (.prim p) = some u.storage ∧
      TEnv.get (.there .here) u.env = p ∧ u.tx = σ.tx := by
  obtain ⟨st, H, hp, ⟨p0, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [Prog.runC, Stmt.runC]; apply seq; apply decl; intro _; past_try; intro r
  apply seq; apply decl; intro _; apply seq; apply branch
  all_goals
    first | apply done | (apply seq; apply decl; intro _; apply seq; apply localWrite; intro _; apply done)
    past_guard; intro _; apply seq; apply localWrite; intro p; apply done
    writes (.ofRoot "lastPrice" rfl); intro _ s1 h h1; cases h; apply done; exact ⟨p, h1, rfl, rfl⟩
/-- `_requireSafe(collateral, debt, price)` returns only when the ratio holds, and changes nothing. -/
theorem safe_run (σ : State V _) : After σ bodyOf[sumCall[V]{ mint }]{ _requireSafe }.runC fun u =>
    u.storage = σ.storage ∧ u.tx = σ.tx ∧
      σ.env.2.1.val * ratio σ.storage ≤ σ.env.2.2.1.val * σ.env.1.val := by
  obtain ⟨st, H, hp, ⟨p, d, c, ⟨⟩⟩, net, sb, tx⟩ := σ
  simp only [Prog.runC, Stmt.runC]; apply seq; apply decl; intro _; apply seq; apply callV; intro x hx; cases hx
  apply seq; apply localV; intro b hb; apply done; intro e; past_guard; intro hg; apply done
  cases b; · cases hg
  obtain ⟨x, y, hx, hy, le⟩ := geV hb
  obtain ⟨c', p', h1, h2, hx⟩ := numV (.inr (.inl rfl)) hx; cases h1; cases h2
  obtain ⟨d', m, h1, h2, hy⟩ := numV (.inr (.inl rfl)) hy; cases h1
  have h2 := readV (p := .ofRoot "minRatio" rfl) h2 rfl
  rw [SumInvariants.Accounting.checked hx, SumInvariants.Accounting.checked hy, h2] at le; exact ⟨rfl, rfl, le⟩
/-- `t` has every position of `s` but the one of `me`. -/
def Others (s t : Storage V) (me : Word) : Prop := ∀ b, b ≠ me → coll t b = coll s b ∧ debt t b = debt s b
variable {s t u : Storage V} {me : Word}
/-- A write to another state variable leaves every cell a position or the ratio reads. -/
theorem other_root {T : Ty} {r : SRef V T} {v} (h : s.save r v = some t) (hr : r.root ≠ "positions")
    (hm : r.root ≠ "minRatio") : (∀ b, coll t b = coll s b ∧ debt t b = debt s b) ∧ ratio t = ratio s :=
  ⟨fun _ => ⟨read_frame (root_apart hr) h, read_frame (root_apart hr) h⟩, read_frame (root_apart hm) h⟩
/-- A write to the position of `me` leaves the others, the ratio and the price. -/
theorem other_pos {f h v} (hs : s.save (cell me f h) v = some t) :
    Others s t me ∧ ratio t = ratio s ∧ price t = price s := by
  refine ⟨fun _ hb => ?_, read_frame (root_apart ?_) hs, read_frame (root_apart ?_) hs⟩
  · constructor <;> exact read_frame (cell_apart (.inl (Ne.symm hb))) hs
  all_goals (change "positions" ≠ _; decide)
/-- After a call by `me` from storage `s`: `me` has collateral `c` and debt `d`, no other position moved, and the
position of `me`, if it has debt, meets the ratio at the stored price. -/
structure Post (s t : Storage V) (me : Word) (c d : Int) : Prop where
  coll : coll t me = c
  debt : debt t me = d
  others : Others s t me
  ratio : ratio t = ratio s
  safe : Runs.debt t me ≠ 0 → Runs.debt t me * Runs.ratio t ≤ Runs.coll t me * price t
/-- Writes to other state variables than the price keep it. -/
theorem Post.write {c d} (k : Post s t me c d) {T : Ty} {r : SRef V T} {v}
    (h : t.save r v = some u) (h1 : r.root ≠ "positions") (h2 : r.root ≠ "minRatio") (h3 : r.root ≠ "lastPrice") :
    Post s u me c d := by
  have o := other_root h h1 h2
  refine ⟨(o.1 me).1.trans k.coll, (o.1 me).2.trans k.debt, fun b hb => ?_, o.2.trans k.ratio, ?_⟩
  · rw [(o.1 b).1, (o.1 b).2]; exact k.others b hb
  · rw [(o.1 me).1, (o.1 me).2, o.2, show price u = price t from read_frame (root_apart h3) h]; exact k.safe
/-- What `mint` writes up to the debt. -/
theorem mint_writes {s1 s2 s4 : Storage V} {d p c x : Word} {a : Int} {e}
    (h1 : s.save (.ofRoot (T := .prim .bool) "entered" rfl) e = some s1)
    (h2 : s1.save (.ofRoot "lastPrice" rfl) (.prim p) = some s2)
    (h4 : s2.save (cell me "debt" rfl) (.prim d) = some s4)
    (hx : x.val = debt s1 me) (hd : d.val = x.val + a) (hc : c.val = coll s2 me)
    (safe : d.val * ratio s2 ≤ c.val * p.val) :
    Post s s4 me (coll s me) (debt s me + a) := by
  have k1 := other_root h1 (by decide) (by decide); have k2 := other_root h2 (by decide) (by decide)
  have k4 := other_pos h4
  have hD : debt s4 me = d.val := read_save h4
  have hC : coll s4 me = coll s2 me := read_frame (cell_apart (.inr (by decide))) h4
  have hp : price s4 = p.val := k4.2.2.trans (read_save h2)
  refine ⟨by rw [hC, (k2.1 me).1, (k1.1 me).1], by rw [hD, hd, hx, (k1.1 me).2], fun b hb => ?_,
    by rw [k4.2.1, k2.2, k1.2], fun _ => by rw [hD, k4.2.1, hC, hp, ← hc]; exact safe⟩
  rw [(k4.1 b hb).1, (k4.1 b hb).2, (k2.1 b).1, (k2.1 b).2, (k1.1 b).1, (k1.1 b).2]; exact ⟨rfl, rfl⟩
/-- What `withdraw` writes before the ratio check: all of `Post` but the ratio. -/
theorem withdraw_writes {s1 s2 s3 : Storage V} {c v a : Word} {e t}
    (h1 : s.save (.ofRoot (T := .prim .bool) "entered" rfl) e = some s1) (hc : c.val = coll s1 me)
    (h2 : s1.save (cell me "collateral" rfl) (.prim v) = some s2) (hv : v.val = c.val - a.val)
    (h3 : s2.save (.ofRoot (T := .prim .uint) "totalCollateral" rfl) t = some s3) :
    coll s3 me = coll s me - a.val ∧ debt s3 me = debt s me ∧ Others s s3 me ∧ ratio s3 = ratio s := by
  have k1 := other_root h1 (by decide) (by decide); have k2 := other_pos h2
  have k3 := other_root h3 (by decide) (by decide)
  have hC : coll s2 me = v.val := read_save h2
  have hD : debt s2 me = debt s1 me := read_frame (cell_apart (.inr (by decide))) h2
  refine ⟨by rw [(k3.1 me).1, hC, hv, hc, (k1.1 me).1], by rw [(k3.1 me).2, hD, (k1.1 me).2], fun b hb => ?_,
    by rw [k3.2, k2.2.1, k1.2]⟩
  rw [(k3.1 b).1, (k3.1 b).2, (k2.1 b hb).1, (k2.1 b hb).2, (k1.1 b).1, (k1.1 b).2]; exact ⟨rfl, rfl⟩
/-- The price is stored and the ratio checked against it. -/
theorem checked_price {p x y : Word} {c d : Int}
    (k : coll t me = c ∧ debt t me = d ∧ Others s t me ∧ ratio t = ratio s)
    (h : t.save (.ofRoot "lastPrice" rfl) (.prim p) = some u) (hx : x.val = coll u me) (hy : y.val = debt u me)
    (safe : y.val * ratio u ≤ x.val * p.val) : Post s u me c d := by
  have o := other_root h (by decide) (by decide)
  refine ⟨(o.1 me).1.trans k.1, (o.1 me).2.trans k.2.1, fun b hb => ?_, o.2.trans k.2.2.2, fun _ => ?_⟩
  · rw [(o.1 b).1, (o.1 b).2]; exact k.2.2.1 b hb
  · rw [← hx, ← hy, show price u = p.val from read_save h]; exact safe
/-- `c - a` in `unchecked`, past the guard `c < a`. -/
theorem within {Γ} {σ : State V Γ} {i j : Simple V Γ .uint} {ha} {hq : BinOp.ret .lt .uint = .bool} {v : Word}
    (hg : (Val.binop (C := V) .lt ha hq (.simple i) (.simple j)).evalT σ = .ok (false : Bool))
    (hv : compoundT .subW .uint (i.evalT σ).val (j.evalT σ).val = some v) :
    v.val = (i.evalT σ).val - (j.evalT σ).val := by
  obtain ⟨_, h, hg⟩ := tbind_ok_inv hg; cases h; obtain ⟨_, h, hg⟩ := tbind_ok_inv hg; cases h
  have hg : decide ((i.evalT σ).val < (j.evalT σ).val) = false := Option.some.inj (TRes.ofOpt_ok hg)
  have hv := SumInvariants.Accounting.checked (x := ((i.evalT σ).val - (j.evalT σ).val) % Semantics.uintBound) hv
  have := word_bounds (i.evalT σ); have := word_bounds (j.evalT σ)
  simp only [decide_eq_false_iff_not] at hg
  rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]
/-- The test `position.debt != 0`, failed. -/
theorem noDebt {Γ} {σ : State V Γ} {l : Loc V Γ (.prim .uint)} {me : Word} {ha h0}
    {hq : BinOp.ret .neB .uint = .bool} (hl : l.resolveT σ = .ok (cell me "debt" rfl))
    (h : (Val.binop (C := V) .neB ha hq (.read l) (.simple (.lit 0 h0))).evalT σ = .ok (false : Bool)) :
    debt σ.storage me = 0 := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; obtain ⟨_, h1, h⟩ := tbind_ok_inv h; cases h1; have := readV hx hl
  have h : (!decide (x.val = 0)) = false := Option.some.inj (TRes.ofOpt_ok h)
  unfold debt; rw [← this]; simpa using h
/-- Every open position of `s` but that of `me` meets the ratio at the price stored in `t`. -/
def OthersSafe (s t : Storage V) (me : Word) : Prop :=
  ∀ b, b ≠ me → debt s b ≠ 0 → debt s b * ratio s ≤ coll s b * price t
/-- Every open position meets the ratio at the stored price. -/
def Safe (t : Storage V) : Prop := ∀ b, debt t b ≠ 0 → debt t b * ratio t ≤ coll t b * price t
theorem Post.all {c d} (k : Post s t me c d) (h : OthersSafe s t me) : Safe t := by
  intro b hb; by_cases e : b = me
  · subst e; exact k.safe hb
  · rw [(k.others b e).2] at hb ⊢; rw [(k.others b e).1, k.ratio]; exact h b e hb
end Solidity.Examples.Stress.CdpVault.Runs
