import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.TotalSpecs.Support
/-!
# ERC20Burnable: total specifications on a two-key allowance frame
For the port `Benchmark/Tokens/ERC20Burnable.lean`, `spend_total`, `burnCore_total`, `burn_total` and
`burnFrom_total` say: where `requires` holds the body returns with `ensures` and the frame, elsewhere
it reverts. No `requires` says that the supply covers `amount`; `ensures` has both word cases, and
`supply_always_falls_false` refutes that the supply always falls by `amount`. The port's four
obligations, assignable clauses included, follow as `⊨ᶠ`, not `⊢`: `allowance_valid`,
`burnCore_valid`, `burn_valid` and `burnFrom_valid`. `sol_close` runs out of heartbeats on the
returning runs of `_spendAllowance` and `_burn`, so their proofs are on the typed run (`Runs`).
The diamond accepts an exhausted run, hence `Exact.halts` for callees.
-/
namespace Solidity.Examples.TotalSpecs.ERC20Burnable
open MappingSum Solidity.Examples.Benchmark.Tokens.ERC20Burnable
open SumInvariants.Burnable (bal sup Burned root_frame amount account)
open scoped Scoped
local instance : InContract := ⟨ERC20Burnable⟩
attribute [local semireducible] Path.append Path.index
variable {C : Contract}
/-! ## Terms that read a word -/
section Terms
variable {Γ : Ctx} {τ : State C Γ} {s : Tm C Γ .st} {S : Storage C} {a b c : Tm C Γ (.val .uint)}
  {m n k : Int}
/-- A total reference holds a word, the one `readWord` reads. -/
theorem find_word (st : Storage C) {p : SRef C (.prim .uint)} (ht : p.path.total = true) :
    ∃ v : Word, st.find p = some (.prim v) ∧ v.val = readWord st p := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total st p ht)
  cases v; exact ⟨_, hv, by unfold readWord; rw [hv]⟩
/-- A total reference to a mapping has a slot for every key. -/
theorem check_key {V : Ty} (st : Storage C) {r : SRef C (.ref (.mapping .uint V))} (x : Word)
    (ht : r.path.total = true) : st.checkIndex r .map x = some () :=
  CloseS.checkIndex_map_total st r.root r.hroot r.path ht x
/-- The term `t` reads the integer `n`. -/
inductive Reads (τ : State C Γ) (t : Tm C Γ (.val .uint)) (n : Int) : Prop
  | of (w : Word) (eval : t.denote τ = some w) (val : w.val = n)
/-- The path `p` is the total reference `r`. -/
inductive Slot (τ : State C Γ) {T : Ty} (p : Tm C Γ (.path T)) (r : SRef C T) : Prop
  | of (eval : p.eval τ = some r) (total : r.path.total = true)
/-- `find(s, p)` reads the word at `p`. -/
theorem Reads.find {p : Tm C Γ (.path (.prim .uint))} {r : SRef C (.prim .uint)}
    (hs : s.eval τ = some S) (hp : Slot τ p r) : Reads τ (.app2 .find s p) (readWord S r) := by
  obtain ⟨hp, ht⟩ := hp; obtain ⟨v, hv, e⟩ := find_word S ht
  refine ⟨v, Tm.denote_eval τ (.app2 .find s p) v ?_, e⟩
  show (do let v ← (← s.eval τ).find (← p.eval τ); some v.view) = _
  rw [hs, hp]; show (S.find r).bind _ = _; rw [hv]; rfl
/-- `p[a]` is the slot at the key `a` reads. -/
theorem Slot.key {V : Ty} {p : Tm C Γ (.path (.ref (.mapping .uint V)))} {r x}
    (hp : Slot τ p r) (ha : a.eval τ = some x) (ht : (r.index .map x).path.total = true := by rfl) :
    Slot τ (.app2 (.at .map) p a) (r.index .map x) := by
  obtain ⟨hp, h⟩ := hp; refine ⟨?_, ht⟩
  show (do τ.glob.storage.atT .map (← p.eval τ) (← a.eval τ)) = _
  rw [hp, ha]; show (τ.glob.storage.checkIndex r .map x).bind _ = _; rw [check_key _ x h]; rfl
/-- An equation of words is one of integers. -/
theorem Reads.eq (ha : Reads τ a m) (hb : Reads τ b n) : holds τ (.eq a b) ↔ m = n := by
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  show a.denote τ = b.denote τ ↔ _; rw [hx, hy, Option.some.injEq]; exact Subtype.ext_iff
/-- An operator with a value `g`, on two words. -/ theorem Reads.op {q : PrimTy}
    {o : Op2 C (.val .uint) (.val .uint) (.val q)} {g : Word → Word → Option q.Denote}
    {f : Int → Int → Option q.Denote}
    (ho : ∀ a b : Tm C Γ (.val .uint), (Tm.app2 o a b).denote τ = (a.denote τ).bind fun x =>
    (b.denote τ).bind (g x)) (hg : ∀ x y, g x y = f x.val y.val) (ha : Reads τ a m)
    (hb : Reads τ b n) : (Tm.app2 o a b).denote τ = f m n := by
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [ho, hx, hy]; exact hg x y
/-- `a - b`, checked. -/ theorem Reads.sub {h} (ha : Reads τ a m) (hb : Reads τ b n) :
    (Tm.app2 (.binop .sub h) a b).denote τ = PrimTy.uint.ofInt? (m - n) :=
  Reads.op (f := fun x y => PrimTy.uint.ofInt? (x - y)) (fun _ _ => rfl) (fun _ _ => rfl) ha hb
/-- An arithmetic term whose exact result is a word reads it. -/ theorem Reads.ofInt
    (h : c.denote τ = PrimTy.uint.ofInt? k) (hk : 0 ≤ k ∧ k < Semantics.uintBound) : Reads τ c k :=
  ⟨⟨k, decide_eq_true hk⟩, h.trans (dif_pos _), rfl⟩
/-- An equation with an arithmetic term, whose exact result need not be a word. -/
theorem Reads.eqInt (hc : Reads τ c k) (h : a.denote τ = PrimTy.uint.ofInt? m) :
    holds τ (.eq c a) ↔ k = m := by
  obtain ⟨z, hz, rfl⟩ := hc; show c.denote τ = a.denote τ ↔ _
  rw [hz, h]; unfold PrimTy.ofInt?; dsimp only; split
  · rw [Option.some.injEq]; exact Subtype.ext_iff
  · rename_i hn; exact ⟨nofun, fun e => absurd (e ▸ z.2) hn⟩
/-- `c = a - b`. -/
theorem Reads.eqSub {h} (hc : Reads τ c k) (ha : Reads τ a m) (hb : Reads τ b n) :
    holds τ (.eq c (.app2 (.binop .sub h) a b)) ↔ k = m - n := hc.eqInt (Reads.sub ha hb)
/-- A comparison that is true. -/ theorem Reads.cmp (R : Int → Int → Prop)
    [∀ x y, Decidable (R x y)] {o : Op2 C (.val .uint) (.val .uint) (.val .bool)}
    {g : Word → Word → Option Bool}
    (ho : ∀ a b : Tm C Γ (.val .uint), (Tm.app2 o a b).denote τ = (a.denote τ).bind fun x =>
    (b.denote τ).bind (g x)) (hg : ∀ x y, g x y = some (decide (R x.val y.val))) (ha : Reads τ a m)
    (hb : Reads τ b n) : holds τ (.eq (.app2 o a b) (.app0 (.lit true))) ↔ R m n := by
  show (Tm.app2 o a b).denote τ = some true ↔ _
  rw [Reads.op (q := .bool) (f := fun x y => some (decide (R x y))) ho hg ha hb, Option.some.injEq,
    decide_eq_true_iff]
/-- `a >= b`. -/ theorem Reads.ge {h} (ha : Reads τ a m) (hb : Reads τ b n) :
    holds τ (.eq (.app2 (.binop .ge h) a b) (.app0 (.lit true))) ↔ m ≥ n :=
  Reads.cmp (· ≥ ·) (fun _ _ => rfl) (fun _ _ => rfl) ha hb
end Terms
/-! ## Runs that either return or revert -/
section Runs
variable {Γ Δ Ξ : Ctx} {σ : State C Γ} {P : Prop} {Q : State C Δ → Prop} {next : TStep C Γ Δ}
/-- `P` decides a result: where it holds, the run returns with `Q`; otherwise it reverts. -/
def Decides {H : HTy} (r : TRes (Out C H Δ)) (P : Prop) (Q : State C Δ → Prop) : Prop :=
  (P → ∃ o, r = .ok o ∧ Q o.st) ∧
    (¬ P → ∃ e, r = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d))
/-- `P` decides the run of `step` from `σ`. -/
abbrev Runs (σ : State C Γ) (step : TStep C Γ Δ) (P : Prop) (Q : State C Δ → Prop) : Prop :=
  Decides (step σ) P Q
/-- What follows the run changes only its result. -/ theorem Decides.map {H K : HTy}
    {r : TRes (Out C H Ξ)} {g : Out C H Ξ → Out C K Δ} {R : State C Ξ → Prop} (k : Decides r P R)
    (h : ∀ o, R o.st → Q (g o).st) : Decides (r.map g) P Q :=
  ⟨fun hp => let ⟨o, e, q⟩ := k.1 hp; ⟨g o, by rw [e]; rfl, h o q⟩,
    fun hp => let ⟨e, he, r⟩ := k.2 hp; ⟨e, by rw [he]; rfl, r⟩⟩
/-- A step that returns, then the rest. -/ theorem Runs.seq {s : TStep C Γ Ξ} {next : TStep C Ξ Δ}
    {o} (h : s σ = .ok o) (k : Runs o.st next P Q) : Runs σ (TRun.seq s next) P Q := by
  unfold Runs; rw [TRun.seq_ok h]; exact k.map fun _ h => h
/-- The empty program. -/
theorem Runs.nil {Q : State C Γ → Prop} (hp : P) (h : Q σ) : Runs σ TRun.nil P Q :=
  ⟨fun _ => ⟨_, rfl, h⟩, fun n => absurd hp n⟩
/-- `require(c);` -/ theorem Runs.require {c : Val C Γ .bool} {b : Bool} (hc : c.evalT σ = .ok b)
    (no : b = false → ¬ P) (yes : b = true → Runs σ next P Q) :
    Runs σ (TRun.seq (TRun.require c) next) P Q := by
  cases b with
  | false => exact ⟨fun p => absurd p (no rfl), fun _ =>
      ⟨.revert, TRun.seq_err (by unfold TRun.require; rw [hc]; rfl), .inl rfl⟩⟩
  | true => exact .seq (o := ⟨σ, List.prefix_refl _⟩) (by unfold TRun.require; rw [hc]; rfl) (yes rfl)
/-- `T x = e;` -/
theorem Runs.decl {p : PrimTy} {e : Val C Γ p} {v : p.Denote} {next : TStep C (.val p :: Γ) Δ}
    (he : e.evalT σ = .ok v) (k : Runs (σ.push (t := .val p) v) next P Q) :
    Runs σ (TRun.seq (TRun.declLocal p (some e)) next) P Q :=
  .seq (o := ⟨σ.push (t := .val p) v, List.prefix_refl _⟩)
    (by unfold TRun.declLocal; dsimp only; rw [he]; rfl) k
/-- `l = e;` at a word that is always there. -/ theorem Runs.assign {l : Loc C Γ (.prim .uint)}
    {e : Val C Γ .uint} {v : Word} {p : SRef C (.prim .uint)} (he : e.evalT σ = .ok v)
    (hl : l.resolveT σ = .ok p) (ht : p.path.total = true)
    (k : ∀ t, σ.storage.save p (.prim v) = some t → Runs (σ.withStorage t) next P Q) :
    Runs σ (TRun.seq (TRun.assign l (.val e)) next) P Q := by
  obtain ⟨t, hs⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total _ p ht (.prim v))
  refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (k t hs)
  show ((e.evalT σ >>= fun v => pure (SVal.prim v)) >>= fun sv =>
    l.resolveT σ >>= fun r => TRes.ofOpt (σ.storage.save r sv) >>= _) = _
  rw [he, hl]; show (TRes.ofOpt (σ.storage.save p (.prim v)) >>= _) = _; rw [hs]; rfl
/-- An `if` that ends the program. -/ theorem Runs.ite {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {b : Bool}
    {x : Ext Γ Γ₁} {y : Ext Γ Γ₂} {thn : TStep C Γ Γ₁} {els : TStep C Γ Γ₂} {Q : State C Γ → Prop}
    (hc : c.evalT σ = .ok b) (yes : b = true → Runs σ thn P (fun t => Q (t.drop x)))
    (no : b = false → Runs σ els P (fun t => Q (t.drop y))) :
    Runs σ (TRun.seq (TRun.ite c x thn y els) TRun.nil) P Q := by
  unfold Runs TRun.seq TRun.ite; rw [hc]; cases b
  · refine cast (congrArg (Decides · P Q) ?_)
      ((no rfl).map (g := fun o => (⟨o.st.drop y, o.ext⟩ : Out C σ.H Γ)) fun _ h => h)
    cases els σ <;> simp only [bind, Except.bind, boolT] <;> rfl
  · refine cast (congrArg (Decides · P Q) ?_)
      ((yes rfl).map (g := fun o => (⟨o.st.drop x, o.ext⟩ : Out C σ.H Γ)) fun _ h => h)
    cases thn σ <;> simp only [bind, Except.bind, boolT] <;> rfl
/-- `l[i]` resolves to the slot at the key `i` reads. -/ theorem resolve_key {V : Ty}
    {l : Loc C Γ (.ref (.mapping .uint V))} {r : SRef C _} {i : Val C Γ .uint} {x : Word}
    (hl : l.resolveT σ = .ok r) (hi : i.evalT σ = .ok x) (ht : r.path.total = true) :
    (Loc.index .map (.loc l) i).resolveT σ = .ok (r.index .map x) := by
  show (l.resolveT σ >>= fun r => i.evalT σ >>= fun k =>
    TRes.ofOpt (σ.storage.checkIndex r .map k) >>= fun _ => pure (r.index .map k)) = _
  rw [hl, hi]; show (TRes.ofOpt (σ.storage.checkIndex r .map x) >>= _) = _; rw [check_key _ x ht]; rfl
/-- A storage read returns the word there. -/ theorem eval_read {l : Loc C Γ (.prim .uint)}
    {p : SRef C (.prim .uint)} (hl : l.resolveT σ = .ok p) (ht : p.path.total = true) : ∃ v :
    Word, (Val.read l).evalT σ = .ok v ∧ v.val = readWord σ.storage p := by
  obtain ⟨v, hv, e⟩ := find_word σ.storage ht; refine ⟨v, ?_, e⟩
  show (l.resolveT σ >>= fun r => TRes.ofOpt (σ.storage.find r) >>= fun v => pure v.view) = _
  rw [hl]; show (TRes.ofOpt (σ.storage.find p) >>= _) = _; rw [hv]; rfl
/-- An unchecked `x - y` wraps. -/
theorem eval_subW {x y : Val C Γ .uint} {ha hq} {a b : Word} (hx : x.evalT σ = .ok a)
    (hy : y.evalT σ = .ok b) : ∃ v : Word, (Val.binop .subW ha hq x y : Val C Γ .uint).evalT σ =
      .ok v ∧ v.val = (a.val - b.val) % Semantics.uintBound := by
  refine ⟨⟨_, decide_eq_true ⟨Int.emod_nonneg _ (by decide),
    Int.emod_lt_of_pos _ (by decide)⟩⟩, ?_, rfl⟩
  show (x.evalT σ >>= fun x => y.evalT σ >>= fun y => TRes.ofOpt (BinOp.subW.evalT ha x y)) = _
  rw [hx, hy]; exact congrArg TRes.ofOpt (dif_pos _)
/-- `req` decides every run of a void body, with `ens` and `frame` where it returns. -/
abbrev Exact {ps Γf : Ctx} (body : Prog C ([] ++ ps) Γf) (req : Fml C ps)
    (ens frame : Fml C ([] ++ (Olds ++ ps))) : Prop :=
  ∀ σ : State C ps, Runs σ body.runC (holds σ req) fun u =>
    holds ((u.drop body.ext).withOlds [] σ.net σ.storage) (.and ens frame)
/-- Such a body has the total specification. -/ theorem Exact.total {ps Γf : Ctx}
    {body : Prog C ([] ++ ps) Γf} {req ens frame} (h : Exact body req ens frame) :
    TotalSpec (CallRet.none (Γ := Γ)) body req ens frame := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩ <;> unfold Prog.run <;> rw [Prog.runR_eq]
  · obtain ⟨o, e, q⟩ := (h σ).1 hq; exact show Modality.diamond.afterRunTR _ (Except.map _ _) from
      (show body.runC _ = _ from e) ▸ ⟨q, nofun⟩
  · exact (h σ).2 hq
/-- Such a body is never exhausted: it returns or reverts. -/
theorem Exact.halts {ps Γf : Ctx} {body : Prog C ([] ++ ps) Γf} {req ens frame}
    (h : Exact body req ens frame) (σ) : Prog.run σ body ≠ .error .exhausted := by
  unfold Prog.run; rw [Prog.runR_eq]; intro e
  by_cases hp : holds σ req
  · obtain ⟨o, h, -⟩ := (h σ).1 hp; rw [h] at e; cases e
  · obtain ⟨x, h, r⟩ := (h σ).2 hp; rw [h] at e; cases e; rcases r with r | ⟨_, r⟩ <;> cases r
/-- A run that returns changes the storage and the ledgers, but not the parameters. -/
theorem kept {ps Γf : Ctx} {body : Prog C ([] ++ ps) Γf} {σ : State C ps} {o : Out C σ.H Γf}
    (hB : Prog.run σ body = .ok o) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets 0 body = true) : ∃ st nt sb env,
      o = ⟨{ σ with storage := st, net := nt, selfBalance := sb, env := env }, List.prefix_refl _⟩ ∧
        o.st.drop body.ext = σ.havoc st nt sb := by
  obtain ⟨⟨hH, hheap, -, htx, -⟩, hag⟩ := Prog.run_frame (μ := .nonpayable) body hμ 0 hB
  obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
  dsimp only at hH hheap htx hag; subst hH; cases hheap; subst htx
  exact ⟨st, net, sb, env, rfl, congrArg
    (fun e => { σ with storage := st, net := net, selfBalance := sb, env := e })
    (TLocAgree.drop_eq (ρ := []) hag hw)⟩
/-- `f(args);` by the total specification of a void function `f`. -/
theorem Runs.call {ps Γf : Ctx} {args : Args C Γ ps} {body : Prog C ([] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([] ++ (Olds ++ ps))} {a : TEnv C σ.H ps}
    (hc : TotalSpec (CallRet.none (Γ := Γ)) body req ens frame)
    (hx : ∀ τ, Prog.run τ body ≠ .error .exhausted) (ha : args.evalT σ = .ok a)
    (no : ¬ holds (σ.withEnv a) req → ¬ P) (yes : holds (σ.withEnv a) req → ∀ st nt sb,
      holds (((σ.withEnv a).havoc st nt sb).withOlds [] σ.net σ.storage) (.and ens frame) →
      Runs (σ.havoc st nt sb) next P Q)
    (hμ : Prog.within .nonpayable body = true := by rfl) (hw : writesRets 0 body = true := by rfl) :
    Runs σ (TRun.seq (TRun.call args .none body.ext body.runC) next) P Q := by
  have hrun : TRun.call args (CallRet.none (Γ := Γ)) body.ext body.runC σ =
      TRun.callFrom .none body.ext body.runR σ ⟨σ.withEnv a, List.prefix_refl _⟩ := by
    rw [TRun.call_eq, ha, Prog.runR_eq]; rfl
  unfold TRun.callFrom at hrun
  by_cases hq : holds (σ.withEnv a) req
  · have hn := hc.normal _ hq
    change Modality.diamond.afterRunTR _ ((body.runR (σ.withEnv a)).map _) at hn
    cases hB : body.runR (σ.withEnv a) with
    | error e => rw [hB] at hn; exact absurd (hB.trans (congrArg _ hn.1)) (hx _)
    | ok o =>
      rw [hB] at hn; dsimp only at hrun; rw [hB] at hrun
      obtain ⟨st, nt, sb, env, e, hd⟩ := kept hB hμ hw
      subst e; refine .seq hrun ?_
      have := yes hq st nt sb (by rw [← hd]; exact hn.1)
      dsimp only [bind, Except.bind, pure, Except.pure]; rw [TEnv.wk_self]; exact this
  · obtain ⟨e, he, hr⟩ := hc.revert _ hq
    exact ⟨fun p => absurd p (no hq), fun _ => ⟨e, TRun.seq_err (by
      rw [hrun, show body.runR (σ.withEnv a) = .error e from he]; rfl), hr⟩⟩
end Runs
/-! ## What the functions do to the storage -/
/-- `_allowances[o][s]`. -/ abbrev allow (o s : Word) : SRef ERC20Burnable (.prim .uint) :=
  ((SRef.ofRoot "_allowances" rfl).index .map o).index .map s
/-- **The two-key frame**: after a write at `_allowances[o][s]` every other pair reads as before. -/
theorem allow_frame {st t : Storage ERC20Burnable} {o s : Word} {x : SVal (.prim .uint)}
    (hs : st.save (allow o s) x = some t) {o' s' : Word} (ne : ¬(o' = o ∧ s' = s)) :
    readWord t (allow o' s') = readWord st (allow o' s') := by
  apply read_frame _ hs; unfold SRef.labels
  change Theory.diverges [.root "_allowances", .key ⟨.uint, o⟩, .key ⟨.uint, s⟩]
    [.root "_allowances", .key ⟨.uint, o'⟩, .key ⟨.uint, s'⟩] = true
  by_cases h : o = o'
  · simp [Theory.diverges, h, show s ≠ s' from fun e => ne ⟨h.symm, e.symm⟩]
  · simp [Theory.diverges, h]
/-- The largest word. -/
abbrev MAX : Int := 115792089237316195423570985008687907853269984665640564039457584007913129639935
/-! ## The specifications -/
/-- `_spendAllowance`: the allowance is the maximum, or covers `amount` between nonzero addresses. -/
abbrev spendReq := cdlIn![uint se1, uint se2, uint se3]{
  _allowances[se1][se2] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
  (se3 <= _allowances[se1][se2] ∧ se1 != 0 ∧ se2 != 0) }
/-- The maximal allowance stays; any other falls by `amount`. -/
abbrev spendEns := cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
  (find(old, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    find(storage, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
  (¬ find(old, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    find(storage, _allowances[se1][se2]) = find(old, _allowances[se1][se2]) - se3) }
/-- `assignable _allowances[owner][spender];` -/
abbrev spendFrame := cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) ∧
  (∀ uint k; find(storage, _balances[k]) = find(old, _balances[k])) ∧
  (∀ uint k; ∀ uint j; (¬ (k = se1 ∧ j = se2) →
    find(storage, _allowances[k][j]) = find(old, _allowances[k][j]))) }
/-- `_burn`: the account is nonzero and its balance covers `amount`. -/
abbrev burnReq := cdlIn![uint se1, uint se2]{ se1 != 0 ∧ _balances[se1] >= se2 }
/-- The debit, and both word cases of the supply. -/
abbrev burnEns := cdlIn![uint se1, uint se2, old, oldNet]{
  (¬ se1 = 0 ∧ find(storage, _balances[se1]) = find(old, _balances[se1]) - se2) ∧
  (find(old, _totalSupply) >= se2 → find(storage, _totalSupply) = find(old, _totalSupply) - se2) ∧
  (find(old, _totalSupply) < se2 → find(storage, _totalSupply) =
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se2 - find(old, _totalSupply)) + 1) }
/-- `assignable _balances[account], _totalSupply;` -/
abbrev burnFrame := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint k; (¬ k = se1 → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
  (∀ uint k; ∀ uint j; find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) }
/-- `burn`: `burnReq` at `msg.sender`. -/
abbrev selfReq := cdlIn![uint se1]{ msg.sender != 0 ∧ _balances[msg.sender] >= se1 }
/-- `burnEns` at `msg.sender`. -/
abbrev selfEns := cdlIn![uint se1, old, oldNet]{ (¬ msg.sender = 0 ∧
    find(storage, _balances[msg.sender]) = find(old, _balances[msg.sender]) - se1) ∧
  (find(old, _totalSupply) >= se1 → find(storage, _totalSupply) = find(old, _totalSupply) - se1) ∧
  (find(old, _totalSupply) < se1 → find(storage, _totalSupply) =
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se1 - find(old, _totalSupply)) + 1) }
/-- `assignable _balances[msg.sender], _totalSupply;` -/
abbrev selfFrame := cdlIn![uint se1, old, oldNet]{
  (∀ uint k; (¬ k = msg.sender → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
  (∀ uint k; ∀ uint j; find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) }
/-- `burnFrom`: `spendReq` at the spender `msg.sender`, and `burnReq`. -/
abbrev fromReq := cdlIn![uint se1, uint se2]{
  (_allowances[se1][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
    (se2 <= _allowances[se1][msg.sender] ∧ se1 != 0 ∧ msg.sender != 0)) ∧ (se1 != 0 ∧ _balances[se1] >= se2) }
/-- `burnEns`, and `spendEns` at the spender `msg.sender`. -/
abbrev fromEns := cdlIn![uint se1, uint se2, old, oldNet]{
  ((¬ se1 = 0 ∧ find(storage, _balances[se1]) = find(old, _balances[se1]) - se2) ∧
  (find(old, _totalSupply) >= se2 → find(storage, _totalSupply) = find(old, _totalSupply) - se2) ∧
  (find(old, _totalSupply) < se2 → find(storage, _totalSupply) =
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se2 - find(old, _totalSupply)) + 1)) ∧
  (find(old, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    find(storage, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
  (¬ find(old, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    find(storage, _allowances[se1][msg.sender]) = find(old, _allowances[se1][msg.sender]) - se2) }
/-- `assignable _balances[account], _totalSupply, _allowances[account][msg.sender];` -/
abbrev fromFrame := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint k; (¬ k = se1 → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
  (∀ uint k; ∀ uint j; (¬ (k = se1 ∧ j = msg.sender) →
    find(storage, _allowances[k][j]) = find(old, _allowances[k][j]))) }
/-! ## What the specifications say of the storage -/
/-- What a term of the specifications reads. -/ local macro "term" : tactic => `(tactic| first
  | exact .find rfl (.key (.key ⟨rfl, rfl⟩ rfl) rfl) | exact .find rfl (.key ⟨rfl, rfl⟩ rfl)
  | exact .find rfl ⟨rfl, rfl⟩ | exact ⟨_, rfl, rfl⟩)
/-- The clause of the supply below the amount: none of its operations leaves the word range. -/
theorem wraps {Γ : Ctx} {τ : State C Γ} {r s a : Tm C Γ (.val .uint)} {x y z : Int}
    {h₁ h₂ h₃ h₄ h₅} (hr : Reads τ r x) (hs : Reads τ s y) (ha : Reads τ a z) :
    holds τ (.imp (.eq (.app2 (.binop .lt h₁) s a) (.app0 (.lit true)))
      (.eq r (.app2 (.binop .add h₂) (.app2 (.binop .sub h₃)
        (.app0 (.lit (PrimTy.uint.ofLit MAX h₄))) (.app2 (.binop .sub h₅) a s))
        (.app0 (.lit (PrimTy.uint.ofLit 1 rfl)))))) ↔ (y < z → x = MAX - (z - y) + 1) := by
  refine imp_congr_ctx (Reads.cmp (· < ·) (fun _ _ => rfl) (fun _ _ => rfl) hs ha) fun h =>
    hr.eqInt (Reads.op (f := fun x y => PrimTy.uint.ofInt? (x + y)) (fun _ _ => rfl) (fun _ _ => rfl)
      (.ofInt (Reads.sub ⟨_, rfl, rfl⟩ (.ofInt (Reads.sub ha hs) ?_)) ?_) ⟨_, rfl, rfl⟩)
  all_goals
    obtain ⟨u, _, rfl⟩ := hs; obtain ⟨v, _, rfl⟩ := ha; show _ ≤ _ ∧ _ < _
    have := word_bounds u; have := word_bounds v; unfold MAX Semantics.uintBound at *
    constructor <;> omega
/-- What a formula of the specifications says: `formula` proves `holds τ φ ↔ p` and finds `p`. -/
local macro "formula" : tactic => `(tactic| repeat' (first
  | apply and_congr | apply not_congr | (apply Reads.eqSub <;> term)
  | (apply Reads.eq <;> term) | (apply Reads.ge <;> term)
  | (refine Reads.cmp (· ≤ ·) (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ <;> term)
  | exact wraps (by term) (by term) (by term) | apply imp_congr
  | (apply forall_congr'; intro _)))
/-- `requires` of `_burn`. -/
theorem burnReq_iff (σ : State ERC20Burnable [.val .uint, .val .uint]) : holds σ burnReq ↔
    (TEnv.get (.there .here) σ.env).val ≠ 0 ∧ (TEnv.get .here σ.env).val ≤
      readWord σ.storage (bal.cell (TEnv.get (.there .here) σ.env)) := by formula
/-- `ensures` and frame of `_spendAllowance`, of `_burn` and of `burnFrom`. -/
def spendPost (σ : State ERC20Burnable [.val .uint, .val .uint, .val .uint]) (n s) :=
  show holds (σ.withOlds [] n s) (.and spendEns spendFrame) ↔ _ by formula
@[inherit_doc spendPost] def burnPost (σ : State ERC20Burnable [.val .uint, .val .uint]) (n s) :=
  show holds (σ.withOlds [] n s) (.and burnEns burnFrame) ↔ _ by formula
@[inherit_doc spendPost] def fromPost (σ : State ERC20Burnable [.val .uint, .val .uint]) (n s) :=
  show holds (σ.withOlds [] n s) (.and fromEns fromFrame) ↔ _ by formula
/-! ## The four total specifications -/
section Bodies
variable {Γ : Ctx} {σ : State ERC20Burnable Γ} {x y : Val ERC20Burnable Γ .uint} {a b : Word}
/-- `_allowances[x][y]` as a location of a statement. -/
theorem resolve_allow {h : ERC20Burnable.rootType "_allowances" = some _}
    (hx : x.evalT σ = .ok a) (hy : y.evalT σ = .ok b) : (Loc.index .map
      (.loc (.index .map (.loc (.root "_allowances" h)) x)) y).resolveT σ = .ok (allow a b) :=
  resolve_key (r := (SRef.ofRoot "_allowances" h).index .map a)
    (resolve_key (r := SRef.ofRoot _ h) rfl hx rfl) hy rfl
/-- `_balances[x]` as a location of a statement. -/
theorem resolve_bal {h : ERC20Burnable.rootType "_balances" = some _} (hx : x.evalT σ = .ok a) :
    (Loc.index .map (.loc (.root "_balances" h)) x).resolveT σ = .ok (bal.cell a) :=
  resolve_key (r := SRef.ofRoot _ h) rfl hx rfl
end Bodies
/-- `x != y` is false. -/
theorem not_ne {x y : Int} (h : (!decide (x = y)) = false) : x = y := by simpa using h
/-- `x != y` is true. -/
theorem ne_of {x y : Int} (h : (!decide (x = y)) = true) : x ≠ y := by simpa using h
/-- The bodies of `_spendAllowance`, `_burn`, `burn` and `burnFrom`. -/
abbrev spendBody := call_part% 2 (dl!{ [ _spendAllowance(o, s, a); ] true } : Fml ERC20Burnable [])
abbrev coreBody := call_part% 2 (dl!{ [ _burn(o, a); ] true } : Fml ERC20Burnable [])
abbrev burnBody := call_part% 2 (dl!{ [ burn(a); ] true } : Fml ERC20Burnable [])
abbrev fromBody := call_part% 2 (dl!{ [ burnFrom(o, a); ] true } : Fml ERC20Burnable [])
/-- Every run of `_spendAllowance`. -/
theorem spend_runs : Exact spendBody spendReq spendEns spendFrame := by
  intro σ; let o : Word := TEnv.get (.there (.there .here)) σ.env
  let p : Word := TEnv.get (.there .here) σ.env; let a : Word := TEnv.get .here σ.env
  have hP : holds σ spendReq ↔ readWord σ.storage (allow o p) = MAX ∨
      a.val ≤ readWord σ.storage (allow o p) ∧ o.val ≠ 0 ∧ p.val ≠ 0 := by
    rw [Decidable.or_iff_not_not_and_not]; formula
  rw [hP]; simp only [Prog.runC, Stmt.runC]
  obtain ⟨w, hr, hw⟩ := eval_read (σ := σ) (resolve_allow (h := rfl) (a := o) (b := p)
    (x := .simple (.local (.there (.there .here)))) (y := .simple (.local (.there .here))) rfl rfl) rfl
  refine .decl hr (.ite rfl (fun h => ?_) fun h => ?_)
  · have hm : readWord σ.storage (allow o p) ≠ MAX := hw ▸ ne_of h
    refine .require rfl (fun hn k => k.elim hm fun k => of_decide_eq_false hn (hw ▸ k.1)) fun h₁ =>
      .require rfl (fun hn k => k.elim hm fun k => k.2.1 (not_ne hn)) fun h₂ =>
      .require rfl (fun hn k => k.elim hm fun k => k.2.2 (not_ne hn)) fun h₃ => ?_
    have hc : a.val ≤ readWord σ.storage (allow o p) := hw ▸ of_decide_eq_true h₁
    obtain ⟨v, hv, hvv⟩ := eval_subW (σ := σ.push (t := .val .uint) w) (ha := rfl) (hq := rfl)
      (x := .simple (.local .here)) (y := .simple (.local (.there .here))) (a := w) (b := a) rfl rfl
    have := bounds σ.storage (allow o p); have := PrimTy.uint_nonneg a
    rw [hw, Int.emod_eq_of_lt (by omega) (by omega)] at hvv
    refine .assign hv (resolve_allow (a := o) (b := p) rfl rfl) rfl fun t hs =>
      .nil (.inr ⟨hc, ne_of h₂, ne_of h₃⟩) ((spendPost _ _ _).2 ?_)
    exact ⟨⟨fun h => absurd h hm, fun _ => (read_save hs).trans hvv⟩,
      root_frame (by exact (by decide : "_allowances" ≠ "_totalSupply")) hs,
      fun k => root_frame (by exact (by decide : "_allowances" ≠ "_balances")) hs,
      fun k j ne => allow_frame hs fun h => ne ⟨congrArg _ h.1, congrArg _ h.2⟩⟩
  · have hm : readWord σ.storage (allow o p) = MAX := hw ▸ not_ne h
    exact .nil (.inl hm) ((spendPost _ _ _).2
      ⟨⟨id, fun h => absurd hm h⟩, rfl, fun _ => rfl, fun _ _ _ => rfl⟩)
/-- Every run of `_burn`. `Burned` states the supply modulo the word size. -/
theorem core_runs : Exact coreBody burnReq burnEns burnFrame := by
  intro σ; let k : Word := TEnv.get (.there .here) σ.env; let a : Word := TEnv.get .here σ.env
  rw [burnReq_iff]; simp only [Prog.runC, Stmt.runC]
  obtain ⟨w, hr, hw⟩ := eval_read (σ := σ) (resolve_bal (h := rfl) (a := k)
    (x := .simple (.local (.there .here))) rfl) rfl
  refine .require rfl (fun hn p => p.1 (not_ne hn)) fun h₀ => .decl hr
    (.require rfl (fun hn p => of_decide_eq_false hn (hw ▸ p.2)) fun h₂ => ?_)
  have hc : a.val ≤ readWord σ.storage (bal.cell k) := hw ▸ of_decide_eq_true h₂
  obtain ⟨v, hv, hvv⟩ := eval_subW (σ := σ.push (t := .val .uint) w) (ha := rfl) (hq := rfl)
    (x := .simple (.local .here)) (y := .simple (.local (.there .here))) (a := w) (b := a) rfl rfl
  refine .assign hv (resolve_bal (a := k) rfl) rfl fun t hs => ?_
  obtain ⟨z, hz, hzz⟩ := eval_read (σ := (σ.push (t := .val .uint) w).withStorage t)
    (l := .root "_totalSupply" rfl) (p := sup) rfl rfl
  obtain ⟨x, hx, hxx⟩ := eval_subW (y := .simple (.local (.there .here))) (ha := rfl) (hq := rfl)
    (b := a) hz rfl
  refine .assign hx rfl rfl fun u hu => .nil ⟨ne_of h₀, hc⟩ ((burnPost _ _ _).2 ?_)
  have hb : Burned bal sup σ.storage u k a := .of_writes
    (by exact (by decide : "_balances" ≠ "_totalSupply")) hc (hw ▸ hvv) hs (hzz ▸ hxx) hu
  have := bounds σ.storage sup; have := word_bounds a
  refine ⟨⟨⟨ne_of h₀, hb.debited⟩, fun hle => hb.supply.trans ?_, fun hlt => hb.supply.trans ?_⟩,
    fun j hj => hb.others j fun e => hj (congrArg _ e), fun i j =>
      (root_frame (by exact (by decide : "_totalSupply" ≠ "_allowances")) hu).trans
        (root_frame (by exact (by decide : "_balances" ≠ "_allowances")) hs)⟩
  · have hle : readWord σ.storage sup ≥ a.val := hle
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have hlt : readWord σ.storage sup < a.val := hlt
    show _ = MAX - (a.val - readWord σ.storage sup) + 1
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold MAX Semantics.uintBound; omega
/-- `_spendAllowance`: `spendReq`, `spendEns` and `spendFrame`. -/
theorem spend_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ))
    spendBody spendReq spendEns spendFrame := spend_runs.total
/-- `_burn`: `burnReq`, `burnEns` and `burnFrame`. -/
theorem burnCore_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ))
    coreBody burnReq burnEns burnFrame := core_runs.total
/-- `burn`: `_burn(msg.sender, amount);` by `burnCore_total`. -/
theorem burn_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) burnBody selfReq selfEns selfFrame :=
  Exact.total fun σ => .decl (v := σ.tx.msgSender) rfl (.call (body := coreBody) burnCore_total
    core_runs.halts rfl (fun n p => n p) fun q _ _ _ h => .nil q h)
/-- `burnFrom`: `_spendAllowance(account, msg.sender, amount); _burn(account, amount);` by
`spend_total` and `burnCore_total`. -/
theorem burnFrom_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) fromBody fromReq fromEns fromFrame := by
  refine Exact.total fun σ => .decl (v := σ.tx.msgSender) rfl (.call (body := spendBody) spend_total
    spend_runs.halts rfl (fun n p => n p.1) fun q st nt sb h => ?_)
  obtain ⟨hs, hsup, hbal, ho⟩ := (spendPost _ _ _).1 h
  have hbal (k) : readWord st (bal.cell k) = readWord σ.storage (bal.cell k) := hbal k
  have hsup : readWord st sup = readWord σ.storage sup := hsup
  have hb (k a : Word) : k.val ≠ 0 ∧ a.val ≤ readWord st (bal.cell k) ↔
      k.val ≠ 0 ∧ a.val ≤ readWord σ.storage (bal.cell k) := by rw [hbal]
  refine .call (body := coreBody) burnCore_total core_runs.halts rfl
    (fun n p => n ((burnReq_iff _).2 ((hb _ _).2 ((burnReq_iff σ).1 p.2)))) fun r st' _ _ h' =>
      .nil ⟨q, (burnReq_iff σ).2 ((hb _ _).1 ((burnReq_iff _).1 r))⟩ ((fromPost _ _ _).2 ?_)
  obtain ⟨⟨⟨h₀, hd⟩, hge, hlt⟩, hrest, hall⟩ := (burnPost _ _ _).1 h'
  have hall (i j) : readWord st' (allow i j) = readWord st (allow i j) := hall i j
  exact ⟨⟨⟨⟨h₀, hd.trans (hbal _ ▸ rfl)⟩, fun h => (hge (hsup ▸ h)).trans (hsup ▸ rfl),
      fun h => (hlt (hsup ▸ h)).trans (hsup ▸ rfl)⟩, fun h => (hall ..).trans (hs.1 h),
      fun h => (hall ..).trans (hs.2 h)⟩, fun j hj => (hrest j hj).trans (hbal j),
    fun i j ne => (hall i j).trans (ho i j ne)⟩
/-! ## The obligations of the port, assignable clauses included -/
/-- The call at the head of a port obligation by the total specification `h` of its callee. -/
local macro "by_total " o:ident h:ident : tactic => `(tactic| (
  unfold $o; total_contract .nonpayable ⟨($h (Γ := [])).normal, ($h (Γ := [])).revert⟩
  all_goals (sol_symex; sol_close)))
/-- `_spendAllowance(owner, spender, amount);` by `spend_total`. -/
theorem allowance_valid : ⊨ᶠ allowance_obligation := by by_total allowance_obligation spend_total
/-- `_burn(account, amount);` by `burnCore_total`. -/
theorem burnCore_valid : ⊨ᶠ burnCore_obligation := by by_total burnCore_obligation burnCore_total
/-- `burn(amount);` by `burn_total`. -/
theorem burn_valid : ⊨ᶠ burn_obligation := by by_total burn_obligation burn_total
/-- `burnFrom(account, amount);` by `burnFrom_total`. -/
theorem burnFrom_valid : ⊨ᶠ burnFrom_obligation := by by_total burnFrom_obligation burnFrom_total
/-! ## Control -/
/-- `_totalSupply == \old(_totalSupply) - amount`, in both word cases. -/
abbrev alwaysEns := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) - se2 }
/-- **Control**: `_burn` does not have the ensures that the supply always falls by `amount`, with
any other clauses. At the typed store of `unchecked_wraps` the balance covers `amount` and the
supply is below it. -/
theorem supply_always_falls_false {frame} {m : Modality} :
    ¬ FunContract (CallRet.none (Γ := [])) coreBody burnReq (.and alwaysEns frame) m := by
  intro hf
  obtain ⟨σ, o, -, hr, hs, hk, ha, -⟩ := SumInvariants.Burnable.unchecked_wraps
  let τ : State ERC20Burnable [.val .uint, .val .uint] := { State.init ERC20Burnable with
    storage := σ.storage, env := (amount σ, account σ, ()) }
  have hq : holds τ burnReq := (burnReq_iff τ).2
    ⟨by show (account σ).val ≠ 0; omega, (SumInvariants.Burnable.burnCore_run hr).covered⟩
  obtain ⟨u, hu, -⟩ := (core_runs τ).1 hq
  obtain ⟨st, nt, sb, env, rfl, hd⟩ := kept (σ := τ) (body := coreBody)
    (by unfold Prog.run; rw [Prog.runR_eq]; exact hu) rfl rfl
  have h := hf τ hq; change m.afterRunTR _ ((Prog.run τ _).map _) at h
  unfold Prog.run at h; rw [Prog.runR_eq, hu] at h
  have h := h.1.1; dsimp only at h; rw [hd] at h
  have h : readWord st sup = readWord σ.storage sup - (amount σ).val := Iff.mp (by formula) h
  have := bounds st sup; omega
open Lean Elab Command in run_elab do -- the results rest on the standard axioms only
  for d in [``allow_frame, ``spend_total, ``burnCore_total, ``burn_total, ``burnFrom_total,
      ``allowance_valid, ``burnCore_valid, ``burn_valid, ``burnFrom_valid,
      ``supply_always_falls_false] do
    let deps ← collectAxioms d
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axioms of {d}: {deps}"
end Solidity.Examples.TotalSpecs.ERC20Burnable
