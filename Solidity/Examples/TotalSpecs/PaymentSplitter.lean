import Solidity.Calculus.LabelledOld.Simulation
import Solidity.Calculus.PaymentConditions
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.SumInvariants.PaymentSplitter
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support

/-!
# Payment splitter: when `release` succeeds, and what it does

For the contract of `Examples/Benchmark/Defi/PaymentSplitter.lean`, in the plain run (no callbacks).

* `pendingPayment_total`, `releasable_total`: total specifications, a revert where `requires` fails. The
  clauses are checked, so the bound on the product is written as a division.
* `release_exact`: `release` returns exactly where `Succeeds` holds, and otherwise reverts. `Succeeds` is `Owed`
  (shares, a nonzero pending payment, room in the released total, funds) and the recipient's acceptance. The
  clauses here do not read it, hence a statement of runs and no `TotalSpec`; `refused`: `Owed` is not enough.
* `release_effects`: the words, balance and ledger it leaves; `Paid` treats the contract as its own payee apart.
  `Effects.room`: the unchecked credit does not wrap, by the checked subtraction (`credit_room`).
* `release_valid`: the port's `release_obligation` is valid (`⊨ᶠ`; no derivation `⊢` is given).
* `release_once`: the same call right after a successful one to another account reverts. `self_again`: to the
  contract itself it can succeed. `paid_once`: a payment followed by that revert. `nothing_due`: a revert, for an account with shares, because nothing is due.
-/
namespace Solidity.Examples.TotalSpecs.PaymentSplitter
open MappingSum Support PaymentConditions
open Semantics (uintBound)
open Benchmark.Defi.PaymentSplitter (PaymentSplitter release_obligation)
open SumInvariants.PaymentSplitter (shares released totalShares totalReleased release account Booked OnlyEntry read_off)
open SumInvariants.FeeOnTransfer (word)
open scoped Scoped
local instance : InContract := ⟨PaymentSplitter⟩
attribute [local semireducible] Path.append Path.index
/-! ## Runs that return exactly under a condition and otherwise revert -/
section Rules
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {p p' : Prop}
/-- `P` returns, in a state with `Q`, exactly where `p` holds; elsewhere it reverts. -/
def Exact (σ : State C Γ) (P : TStep C Γ Δ) (p : Prop) (Q : State C Δ → Prop) : Prop :=
  (p → ∃ o, P σ = .ok o ∧ Q o.st) ∧ (¬ p → P σ = .error .revert)
/-- The same of an evaluated word, whose integer is `x`. -/
def Value (r : TRes Word) (p : Prop) (x : Int) : Prop :=
  (p → ∃ v, r = .ok v ∧ v.val = x) ∧ (¬ p → r = .error .revert)
theorem Exact.iff {P : TStep C Γ Δ} {Q} (h : Exact σ P p Q) (e : p ↔ p') : Exact σ P p' Q := propext e ▸ h
theorem Exact.imp {P : TStep C Γ Δ} {Q R} (h : Exact σ P p Q) (k : ∀ t, Q t → R t) : Exact σ P p R :=
  ⟨fun hp => let ⟨o, ho, hq⟩ := h.1 hp; ⟨o, ho, k _ hq⟩, h.2⟩
theorem Exact.ok {P : TStep C Γ Δ} {Q o} (h : Exact σ P p Q) (hr : P σ = .ok o) : p ∧ Q o.st := by
  by_cases hp : p
  · obtain ⟨o', ho, hq⟩ := h.1 hp; cases ho.symm.trans hr; exact ⟨hp, hq⟩
  · cases (h.2 hp).symm.trans hr
theorem Exact.seq {s : TStep C Γ Δ} {n : TStep C Δ Ξ} {Q R} (h : Exact σ s p Q)
    (k : p → ∀ t, Q t → Exact t n p' R) : Exact σ (TRun.seq s n) (p ∧ p') R := by
  refine ⟨fun ⟨hp, hp'⟩ => ?_, fun hn => ?_⟩ <;> unfold TRun.seq
  · obtain ⟨o, ho, hq⟩ := h.1 hp; obtain ⟨u, hu, hr⟩ := (k hp _ hq).1 hp'
    rw [ho]; exact ⟨⟨u.st, o.ext.trans u.ext⟩, by simp only [hu]; rfl, hr⟩
  · by_cases hp : p
    · obtain ⟨o, ho, hq⟩ := h.1 hp
      rw [ho]; simp only [(k hp _ hq).2 fun hp' => hn ⟨hp, hp'⟩]; rfl
    · rw [h.2 hp]
theorem Exact.step {s : TStep C Γ Δ} {n : TStep C Δ Ξ} {Q R} (h : Exact σ s True Q)
    (k : ∀ t, Q t → Exact t n p R) : Exact σ (TRun.seq s n) p R :=
  (h.seq fun _ => k).iff ⟨And.right, fun h => ⟨trivial, h⟩⟩
theorem Exact.last {s : TStep C Γ Δ} {Q R} (h : Exact σ s p Q) (k : ∀ t, Q t → R t) :
    Exact σ (TRun.seq s TRun.nil) p R :=
  (h.seq (p' := True) fun _ t hq => ⟨fun _ => ⟨_, rfl, k t hq⟩, fun h => absurd trivial h⟩).iff
    ⟨And.left, fun h => ⟨h, trivial⟩⟩
/-- A step that evaluates one word and then cannot fail. -/
theorem Exact.eval {P : TStep C Γ Δ} {r : TRes Word} {x} {f : Word → State C Δ} {q : ∀ v, σ.H <+: (f v).H}
    (h : Value r p x) (e : P σ = r.bind fun v => .ok ⟨f v, q v⟩) : Exact σ P p (fun t => ∃ v : Word, v.val = x ∧ t = f v) :=
  ⟨fun hp => let ⟨v, hv, hx⟩ := h.1 hp; ⟨_, by rw [e, hv]; rfl, v, hx, rfl⟩, fun hp => by rw [e, h.2 hp]; rfl⟩
theorem Exact.decl {e : Val C Γ .uint} {x} (h : Value (e.evalT σ) p x) : Exact σ (TRun.declLocal .uint (some e)) p
    (fun t => ∃ v : Word, v.val = x ∧ t = σ.push (t := .val .uint) v) := .eval (q := fun _ => List.prefix_refl _) h rfl
theorem Exact.set {i : Idx Γ (.val .uint)} {e : Val C Γ .uint} {x} (h : Value (e.evalT σ) p x) : Exact σ (TRun.assignLocal i e) p
    (fun t => ∃ v : Word, v.val = x ∧ t = σ.setLocal i v) := .eval (q := fun _ => List.prefix_refl _) h rfl
theorem Exact.zero {n : TStep C (.val .uint :: Γ) Ξ} {R} (h : Exact (σ.push (t := .val .uint) (PrimTy.dflt .uint)) n p R) :
    Exact σ (TRun.seq (TRun.declLocal .uint none) n) p R :=
  .step (Q := (· = _)) ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => absurd trivial h⟩ fun _ ht => ht ▸ h
theorem Exact.guard {c : Val C Γ .bool} {b : Bool} (h : c.evalT σ = .ok b) (e : b = true ↔ p) :
    Exact σ (TRun.require c) p (· = σ) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> unfold TRun.require <;> simp only [h]
  · cases e.2 hp; exact ⟨_, rfl, rfl⟩
  · cases b with | false => rfl | true => exact absurd (e.1 rfl) hp
theorem Exact.pay {r a : Val C Γ .uint} {k v : Word} (hr : r.evalT σ = .ok k) (ha : a.evalT σ = .ok v) :
    Exact σ (TRun.transfer r a) (σ.canPay k v = true) (· = σ.pay k v.val) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> unfold TRun.transfer <;> simp only [hr, ha, bind, Except.bind, hp]
  · exact ⟨_, rfl, rfl⟩
  · rfl
/-- A body with one returned word: it returns `x` and changes nothing but its own locals. -/
def Returns {ps Γf : Ctx} (σ : State C (.val .uint :: ps)) (body : TStep C (.val .uint :: ps) Γf)
    (ext : Ext (.val .uint :: ps) Γf) (p : Prop) (x : Int) : Prop :=
  Exact σ body p fun t => ∃ e : TEnv C σ.H Γf, t = σ.withEnv e ∧ (TEnv.drop ext e).2 = σ.env.2 ∧
    ((TEnv.drop ext e).1 : Word).val = x
theorem Exact.called {ps rs Γf Γ' : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {a} {Q : State C Γf → Prop} (ha : args.evalT σ = .ok a)
    (h : Exact (ret.enterT (σ.withEnv a)).st body p Q) : Exact σ (TRun.call args ret ext body) p fun t => ∃ u, Q u ∧
      ∃ x : σ.H <+: u.H, t = u.withEnv (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> unfold TRun.call <;> simp only [ha, bind, Except.bind]
  · obtain ⟨o, ho, hq⟩ := h.1 hp; rw [ho]
    exact ⟨_, rfl, o.st, hq, (ret.enterT (σ.withEnv a)).ext.trans o.ext, rfl⟩
  · rw [h.2 hp]
theorem Exact.call {ps Γf : Ctx} {args : Args C Γ ps} {r : Var} {i : Idx Γ (.val .uint)}
    {ext : Ext (.val .uint :: ps) Γf} {body : TStep C (.val .uint :: ps) Γf} {a x} (ha : args.evalT σ = .ok a)
    (h : Returns ((σ.withEnv a).push (t := .val .uint) (PrimTy.dflt .uint)) body ext p x) :
    Exact σ (TRun.call args (.val .uint r (some i)) ext body) p (fun t => ∃ v : Word, v.val = x ∧ t = σ.setLocal i v) :=
  (Exact.called (ret := .val .uint r (some i)) ha h).imp fun _ ⟨_, ⟨_, he, _, hx⟩, y, ht⟩ =>
    ⟨_, hx, by subst he; rw [ht, TEnv.wk_self]; rfl⟩
theorem find_word (s : Storage C) (q : SRef C (.prim .uint)) (h : q.path.total = true) :
    s.find q = some (.prim (word s q)) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (s.find_ne_none_total q h)
  cases v with | prim v => rw [hv]; congr; apply Subtype.ext; show _ = readWord s q; unfold readWord; rw [hv]
theorem read_word {l : Loc C Γ (.prim .uint)} {q} (hl : l.resolveT σ = .ok q) (h : q.path.total = true) :
    (Val.read l).evalT σ = .ok (word σ.storage q) :=
  SumInvariants.FeeOnTransfer.read_ok hl (by rw [find_word _ _ h]; rfl)
theorem Value.of {r : TRes Word} {v : Word} {x : Int} (h : r = .ok v) (e : v.val = x) : Value r True x :=
  ⟨fun _ => ⟨v, h, e⟩, fun h => absurd trivial h⟩
theorem Value.iff {r : TRes Word} {x : Int} (h : Value r p x) (e : p ↔ p') : Value r p' x := propext e ▸ h
theorem Value.int {x : Int} : Value (TRes.ofOpt (PrimTy.uint.ofInt? x)) (0 ≤ x ∧ x < uintBound) x := by
  change Value (TRes.ofOpt (if h : PrimTy.uint.inRange x = true then some (⟨x, h⟩ : Word) else none)) _ _
  split <;> rename_i h
  · exact (Value.of rfl rfl).iff ⟨fun _ => of_decide_eq_true h, fun _ => trivial⟩
  · exact ⟨fun hx => absurd (decide_eq_true hx) h, fun _ => rfl⟩
theorem Value.bin {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint} {x y : Val C Γ .uint}
    {w : Word} {a c : Int} (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div)
    (hx : Value (x.evalT σ) p a) (hy : y.evalT σ = .ok w)
    (h : p → 0 ≤ a → a < uintBound → Value (TRes.ofOpt (compoundT op .uint a w.val)) p' c) :
    Value ((Val.binop op ha hq x y).evalT σ) (p ∧ p') c := by
  by_cases hp : p
  · obtain ⟨v, hv, rfl⟩ := hx.1 hp
    have e : (Val.binop op ha hq x y).evalT σ = TRes.ofOpt (compoundT op .uint v.val w.val) := by
      rcases hop with rfl | rfl | rfl | rfl <;> (unfold Val.evalT; rw [hv, hy]; rfl)
    rw [e]; exact (h hp (word_bounds v).1 (word_bounds v).2).iff (by simp only [hp, true_and])
  · refine ⟨fun h => absurd h.1 hp, fun _ => ?_⟩
    unfold Val.evalT; rw [hx.2 hp]; rfl
theorem div_word {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b ∧ a / b ≤ a :=
  ⟨Int.ediv_nonneg ha hb, Int.ediv_le_self b ha⟩
theorem div_value {a : Int} {w : Word} (h0 : 0 ≤ a) (h1 : a < uintBound) :
    Value (TRes.ofOpt (compoundT .div .uint a w.val)) (w.val ≠ 0) (a / w.val) := by
  have hd := div_word h0 (word_bounds w).1
  by_cases h : w.val = 0
  · refine ⟨fun hn => absurd h hn, fun _ => ?_⟩; unfold compoundT BinOp.arithInt; simp only [h]; rfl
  · have e : compoundT .div .uint a w.val = PrimTy.uint.ofInt? (a / w.val) := by
      unfold compoundT BinOp.arithInt; simp only [h, if_false, Option.bind_some, Int.tdiv_eq_ediv_of_nonneg h0]
    rw [e]; exact Value.int.iff ⟨fun _ => h, fun _ => ⟨hd.1, by omega⟩⟩
/-- The word `r` returned was saved at `q`. -/
def Saved (σ : State C Γ) (q : SRef C (.prim .uint)) (r : TRes Word) (t : State C Γ) : Prop :=
  ∃ v s', r = .ok v ∧ σ.storage.save q (.prim v) = some s' ∧ t = σ.withStorage s'
theorem Exact.save {P : TStep C Γ Γ} {r : TRes Word} {x} (q : SRef C (.prim .uint)) (hq : q.path.total = true) (h : Value r p x)
    (e : P σ = r.bind fun v => (TRes.ofOpt (σ.storage.save q (.prim v))).bind fun s => .ok ⟨σ.withStorage s, List.prefix_refl _⟩) :
    Exact σ P p (Saved σ q r) := by
  refine ⟨fun hp => ?_, fun hp => by rw [e, h.2 hp]; rfl⟩
  obtain ⟨v, hv, -⟩ := h.1 hp; obtain ⟨s', hs⟩ := Option.ne_none_iff_exists'.1 (σ.storage.save_ne_none_total q hq (.prim v))
  exact ⟨⟨σ.withStorage s', List.prefix_refl _⟩, by rw [e, hv]; simp only [Except.bind, hs]; rfl, v, s', hv, hs, rfl⟩
theorem Exact.add {n : Name} {h : C.rootType n = some (.prim .uint)} {a : Val C Γ .uint} {w : Word} (ha : a.evalT σ = .ok w) :
    Exact σ (TRun.opAssign .add (.root n h) a) (readWord σ.storage (.ofRoot n h) + w.val < uintBound)
      (Saved σ (.ofRoot n h) (TRes.ofOpt (compoundT .add .uint (readWord σ.storage (.ofRoot n h)) w.val))) := by
  have b := bounds σ.storage (.ofRoot n h); have bw := word_bounds w
  refine .save (.ofRoot n h) rfl (Value.int.iff ⟨And.right, fun h => ⟨by omega, h⟩⟩) ?_
  unfold TRun.opAssign; simp only [ha, bind, Except.bind, OpLoc.storeT, opStoreT, find_word _ (.ofRoot n h) rfl]; rfl
theorem Exact.addW {l : Loc C Γ (.prim .uint)} {q} {a : Simple C Γ .uint} {ha hq} (hl : l.resolveT σ = .ok q) (h : q.path.total = true) :
    Exact σ (TRun.assign l (.val (.binop .addW ha hq (.read l) (.simple a)))) True
      (Saved σ q (TRes.ofOpt (compoundT .addW .uint (readWord σ.storage q) (a.evalT σ).val))) := by
  refine .save q h (Value.int.iff ⟨fun _ => trivial, fun _ => ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩⟩) ?_
  have he : (Val.binop .addW ha hq (.read l) (.simple a)).evalT σ =
    TRes.ofOpt (compoundT .addW .uint (readWord σ.storage q) (a.evalT σ).val) := by unfold Val.evalT; rw [read_word hl h]; rfl
  unfold TRun.assign; simp only [Src.valueT, he, hl, bind, Except.bind]
  cases TRes.ofOpt (compoundT .addW .uint (readWord σ.storage q) (a.evalT σ).val) <;> rfl
theorem run_of {P : Prog C Γ Δ} : Prog.run σ P = P.runC σ := by unfold Prog.run; rw [Prog.runR_eq]
end Rules
/-! ## The exact conditions -/
/-- `_pendingPayment(k, t, d)` returns: the product fits, the total shares are nonzero, the quotient covers `d`. -/
def Pays (s : Storage PaymentSplitter) (k : Word) (t d : Int) : Prop :=
  readWord s totalShares ≠ 0 ∧ t * readWord s (shares.cell k) < uintBound ∧
    d ≤ t * readWord s (shares.cell k) / readWord s totalShares
/-- What it returns. -/
def due (s : Storage PaymentSplitter) (k : Word) (t d : Int) : Int := t * readWord s (shares.cell k) / readWord s totalShares - d
/-- `releasable(k)` returns with a balance of `b`: the total received fits as well. -/
def Releases (s : Storage PaymentSplitter) (k : Word) (b : Int) : Prop :=
  b + readWord s totalReleased < uintBound ∧
    Pays s k (b + readWord s totalReleased) (readWord s (released.cell k))
/-- What it returns: the pending payment. -/
def pending (s : Storage PaymentSplitter) (k : Word) (b : Int) : Int :=
  due s k (b + readWord s totalReleased) (readWord s (released.cell k))
/-- What `release(k)` requires of the contract itself. -/
def Owed {Γ : Ctx} (σ : State PaymentSplitter Γ) (k : Word) : Prop :=
  0 < readWord σ.storage (shares.cell k) ∧ Releases σ.storage k σ.selfBalance.val ∧
    pending σ.storage k σ.selfBalance.val ≠ 0 ∧ readWord σ.storage totalReleased + pending σ.storage k σ.selfBalance.val < uintBound ∧
    pending σ.storage k σ.selfBalance.val ≤ σ.selfBalance.val
/-- `release(k)` returns: `Owed`, and the recipient accepts the payment. -/
def Succeeds {Γ : Ctx} (σ : State PaymentSplitter Γ) (k : Word) : Prop := Owed σ k ∧
  ∀ v : Word, v.val = pending σ.storage k σ.selfBalance.val → RecipientAccepts σ k v

def pCall : Fml PaymentSplitter [] := dl!{ [ _pendingPayment(a, t, r); ] true }
def rCall : Fml PaymentSplitter [] := dl!{ [ releasable(a); ] true }
theorem pending_exact (σ : State PaymentSplitter [.val .uint, .val .uint, .val .uint, .val .uint]) {k t r z : Word}
    (hσ : σ.env = (z, (r, (t, (k, ()))))) : Returns σ (call_part% 2 pCall).runC (call_part% 2 pCall).ext
      (Pays σ.storage k t.val r.val) (due σ.storage k t.val r.val) := by
  unfold Returns; simp only [Prog.runC, Stmt.runC]
  obtain ⟨s, H, hp, env, net, bal, tx⟩ := σ; dsimp only at hσ; subst hσ
  have br := word_bounds r; have hm := Int.mul_nonneg (word_bounds t).1 (bounds s (shares.cell k)).1
  refine (Exact.last (.set (.bin (w := r) (.inr (.inl rfl)) (.bin (w := word s totalShares) (.inr (.inr (.inr rfl)))
    (.bin (p := True) (w := word s (shares.cell k)) (.inr (.inr (.inl rfl))) (.of (v := t) rfl rfl) (read_word rfl rfl)
      fun _ _ _ => .int) (read_word rfl rfl) fun _ h0 h1 => div_value h0 h1) rfl fun _ _ _ => .int))
    fun _ ⟨_, hv, ht⟩ => ht ▸ ⟨_, rfl, rfl, hv⟩).iff ?_
  have hd := div_word hm (bounds s totalShares).1
  unfold Pays word; dsimp only; constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩; exact ⟨h2, h1.2, by omega⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨⟨⟨trivial, hm, h1⟩, h2⟩, by omega, by omega⟩
theorem releasable_exact (σ : State PaymentSplitter [.val .uint, .val .uint]) {k z : Word} (hσ : σ.env = (z, (k, ()))) :
    Returns σ (call_part% 2 rCall).runC (call_part% 2 rCall).ext (Releases σ.storage k σ.selfBalance.val)
      (pending σ.storage k σ.selfBalance.val) := by
  unfold Returns; simp only [Prog.runC, Stmt.runC]
  obtain ⟨s, H, hp, env, net, bal, tx⟩ := σ; dsimp only at hσ; subst hσ
  have hb := word_bounds bal; have h0 := bounds s totalReleased
  refine .zero <| .step (.call (x := readWord s totalReleased) rfl
    (.last (.set (.of (read_word rfl rfl) rfl)) fun _ ⟨v, hv, ht⟩ => ht ▸ ⟨_, rfl, rfl, hv⟩)) fun _ ⟨r, hr, ht⟩ => ?_
  subst ht; have hr : r.val = readWord s totalReleased := hr
  refine .seq (.iff (.decl (.bin (w := r) (p := True) (a := bal.val) (.inl rfl) (.of (v := bal) rfl rfl) rfl
    fun _ _ _ => .int)) (p' := bal.val + readWord s totalReleased < uintBound)
    (by rw [hr]; exact ⟨fun h => h.2.2, fun h => ⟨trivial, by omega, h⟩⟩)) fun hq _ ⟨q, hq, ht⟩ => ?_
  subst ht; refine .step (.decl (.of (v := k) rfl rfl)) fun _ ⟨k', hk, ht⟩ => ?_; cases Subtype.ext hk; subst ht
  refine .step (.decl (.of (v := q) rfl rfl)) fun _ ⟨q', hq', ht⟩ => ?_; cases Subtype.ext hq'; subst ht
  refine .zero <| .step (.call (x := readWord s (released.cell k)) rfl
    (.last (.set (.of (read_word rfl rfl) rfl)) fun _ ⟨v, hv, ht⟩ => ht ▸ ⟨_, rfl, rfl, hv⟩)) fun _ ⟨d, hd, ht⟩ => ?_
  subst ht; refine .last (.call (x := pending s k bal.val) rfl ?_) fun _ ⟨v, hv, ht⟩ => ht ▸ ⟨_, rfl, rfl, hv⟩
  have := pending_exact (k := k) (t := q) (r := d) (z := PrimTy.dflt .uint)
    ⟨s, H, hp, (PrimTy.dflt .uint, (d, (q, (k, ())))), net, bal, tx⟩ rfl
  unfold pending; rw [hr] at hq; rw [hq, hd] at this; exact this
/-- **The unchecked credit has room**, from the checked subtraction that returned: the old entry plus the
payment is the quotient it subtracted from. (`release_credit_always` says so of the entry a run leaves.) -/
theorem credit_room {s : Storage PaymentSplitter} {k : Word} {b : Int} (hb : 0 ≤ b) (h : Releases s k b) :
    0 ≤ pending s k b ∧ readWord s (released.cell k) + pending s k b < uintBound := by
  obtain ⟨-, -, h1, h3⟩ := h
  have := div_word (Int.mul_nonneg (Int.add_nonneg hb (bounds s totalReleased).1) (bounds s (shares.cell k)).1)
    (bounds s totalShares).1
  unfold pending due; omega
variable {σ : State PaymentSplitter [.oldNet, .old, .val .uint]}
/-- **`release` returns exactly where `Succeeds` holds**, having booked and paid the pending payment; else it reverts. -/
theorem release_exact (σ : State PaymentSplitter [.oldNet, .old, .val .uint]) :
    Exact σ (Prog.run · release) (Succeeds σ (account σ)) fun t => ∃ v s',
      v.val = pending σ.storage (account σ) σ.selfBalance.val ∧ Booked σ.storage (account σ) v s' ∧
      t = (σ.withStorage s').pay (account σ) v.val := by
  rw [show (Prog.run · release) = release.runC from funext fun _ => run_of]; simp only [Prog.runC, Stmt.runC]
  obtain ⟨s, H, hp, ⟨n₀, s₀, k, ⟨⟩⟩, net, bal, tx⟩ := σ
  refine .last (.called (C := PaymentSplitter) (ps := [.val .uint]) (a := (k, ())) (Q := fun t => ∃ v s',
    v.val = pending s k bal.val ∧ Booked s k v s' ∧
    t = (State.pay (Γ := [.val .uint]) ⟨s', H, hp, (k, ()), net, bal, tx⟩ k v.val).push (t := .val .uint) v) rfl ?_)
    fun _ ⟨u, ⟨v, s', hv, hb, hu⟩, x, ht⟩ => ⟨v, s', hv, hb, by subst hu; rw [ht, TEnv.wk_self]; rfl⟩
  unfold Succeeds Owed; simp only [and_assoc]
  refine .seq (.guard (b := decide (0 < readWord s (shares.cell k))) (by
    unfold Val.evalT; rw [read_word (q := shares.cell k) rfl rfl]; rfl) decide_eq_true_iff) fun _ _ ht => ?_
  subst ht; refine .zero <| .seq (.call rfl (releasable_exact _ rfl)) fun hr _ ⟨v, hv, ht⟩ => ?_
  subst ht; change v.val = pending s k bal.val at hv
  refine .seq (.guard (b := !decide (v.val = 0)) rfl
    (by rw [← hv]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq])) fun _ _ ht => ?_
  subst ht; rw [← hv]
  refine .seq (.add (w := v) rfl) fun _ _ ⟨x, s₁, hx, hs₁, ht⟩ => ?_
  subst ht; refine .step (.addW (q := released.cell k) rfl rfl) fun _ ⟨y, s₂, hy, hs₂, ht⟩ => ?_
  subst ht; refine (Exact.last (.pay (k := k) (v := v) rfl rfl) fun _ ht => ?_).iff ?_
  · subst ht; exact ⟨v, s₂, rfl, ⟨hv ▸ (credit_room (word_bounds bal).1 hr).2, x, y, s₁,
      TRes.ofOpt_ok hx, hs₁, TRes.ofOpt_ok hy, hs₂⟩, rfl⟩
  · rw [canPay_iff]; exact and_congr Iff.rfl ⟨fun h w hw => (Subtype.ext hw : w = v) ▸ h, fun h => h v rfl⟩
/-- What `a` has paid in, as `net(a)` reads it. -/
def paidIn {Γ : Ctx} (σ : State PaymentSplitter Γ) (a : Word) : Int := (Semantics.lookupBy a σ.net).getD 0
/-- The balance and the ledger after a payment of `v` to `k`; the contract paying itself changes neither. -/
def Paid {Γ : Ctx} (σ t : State PaymentSplitter Γ) (k v : Word) : Prop :=
  (k = σ.tx.selfAddress → t.selfBalance = σ.selfBalance ∧ t.net = σ.net) ∧
  (k ≠ σ.tx.selfAddress → t.selfBalance.val = σ.selfBalance.val - v.val ∧
    paidIn t k = paidIn σ k - v.val ∧ ∀ j, j ≠ k → paidIn t j = paidIn σ j)
theorem pay_words {Γ : Ctx} (σ : State PaymentSplitter Γ) (k v : Word) (h : v.val ≤ σ.selfBalance.val) :
    Paid σ (σ.pay k v.val) k v := by
  refine ⟨fun e => ?_, fun e => ⟨(pay_balance h).trans (if_neg e), ?_⟩⟩
  · have e := congrArg Subtype.val e; unfold State.pay; simp only [e, if_true, and_self]
  · have e : k.val ≠ σ.tx.selfAddress.val := fun h => e (Subtype.ext h)
    unfold paidIn State.pay; simp only [e, if_false, Close.lookupBy_setBy_int, if_true]
    exact ⟨rfl, fun j hj => by rw [if_neg hj]⟩
/-- What a successful `release` to `k` did, `v` the payment, on both totals, both mappings,
the balance and the ledger (`_payees` and the heap are not described). -/
structure Effects (σ t : State PaymentSplitter [.oldNet, .old, .val .uint]) (k v : Word) : Prop where
  amount : v.val = pending σ.storage k σ.selfBalance.val
  room : readWord σ.storage (released.cell k) + v.val < uintBound
  total : readWord t.storage totalReleased = readWord σ.storage totalReleased + v.val
  entry : readWord t.storage (released.cell k) = readWord σ.storage (released.cell k) + v.val
  others : OnlyEntry k σ.storage t.storage
  supply : readWord t.storage totalShares = readWord σ.storage totalShares
  paid : Paid σ t k v
  env : t.env = σ.env
  tx : t.tx = σ.tx
theorem release_effects {o} (hr : Prog.run σ release = .ok o) : ∃ v, Effects σ o.st (account σ) v := by
  obtain ⟨hs, v, s', hv, hb, ht⟩ := (release_exact σ).ok hr
  have hw := hb.words hb.guard; obtain ⟨-, _, _, _, -, h1, -, h2⟩ := id hb
  have hT := (read_off (r := released.cell _) (q := totalShares) (show "_released" ≠ "_totalShares" by decide) h2).trans
    (read_off (show "_totalReleased" ≠ "_totalShares" by decide) h1)
  rw [ht]; exact ⟨v, hv, hb.guard, hw.1, hw.2, hb.onlyEntry, hT,
    pay_words (σ.withStorage s') (account σ) v (hv ▸ hs.1.2.2.2.2), rfl, rfl⟩
/-- **No second release**: after a successful one to another account, the same call reverts. -/
theorem release_once {o} (hr : Prog.run σ release = .ok o) (hne : account σ ≠ σ.tx.selfAddress) :
    Prog.run o.st release = .error .revert := by
  obtain ⟨v, e⟩ := release_effects hr
  refine (release_exact o.st).2 fun h => h.1.2.2.1 ?_
  have ha : account o.st = account σ := congrArg (·.2.2.1) e.env
  have hv := e.amount; unfold pending due at hv ⊢
  rw [ha, e.total, e.entry, e.supply, e.others.2, (e.paid.2 hne).1,
    show σ.selfBalance.val - v.val + (readWord σ.storage totalReleased + v.val) =
      σ.selfBalance.val + readWord σ.storage totalReleased by omega]
  omega

/-! ## What the clauses say of the words -/
section Clauses
variable {o o' : Option Word} {x y : Int} {ps Γf Γ Γ' : Ctx}
/-- A term of a clause has the value `x`. -/
def Num (o : Option Word) (x : Int) : Prop := ∃ w : Word, o = some w ∧ w.val = x
theorem Num.mk {w : Word} : Num (some w) w.val := ⟨w, rfl, rfl⟩
theorem Num.of {o : Option Word} {p : Prop} (h : Value (TRes.ofOpt o) p x) (hp : p) : Num o x :=
  let ⟨w, hw, e⟩ := h.1 hp; ⟨w, TRes.ofOpt_ok hw, e⟩
theorem Num.eq (h : Num o x) (h' : Num o' y) : o = o' ↔ x = y := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
theorem Num.add (hx : Num o x) (hy : Num o' y) (hb : x + y < uintBound) (h : _ = true := rfl) :
    Num (o.bind fun a => binopT .add h a o') (x + y) := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact .of Value.int ⟨Int.add_nonneg (word_bounds a).1 (word_bounds b).1, hb⟩
theorem Num.sub (hx : Num o x) (hy : Num o' y) (hb : y ≤ x) (h : _ = true := rfl) :
    Num (o.bind fun a => binopT .sub h a o') (x - y) := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact .of Value.int ⟨by omega, by have := word_bounds a; have := word_bounds b; omega⟩
theorem Num.mul (hx : Num o x) (hy : Num o' y) (hb : x * y < uintBound) (h : _ = true := rfl) :
    Num (o.bind fun a => binopT .mul h a o') (x * y) := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact .of Value.int ⟨Int.mul_nonneg (word_bounds a).1 (word_bounds b).1, hb⟩
theorem Num.div (hx : Num o x) (hy : Num o' y) (hb : y ≠ 0) (h : _ = true := rfl) :
    Num (o.bind fun a => binopT .div h a o') (x / y) := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact .of (div_value (word_bounds a).1 (word_bounds a).2) hb
theorem Num.gt (hx : Num o x) (hy : Num o' y) (h : BinOp.gt.accepts .uint = true := rfl) :
    (o.bind fun a => binopT .gt h a o') = some true ↔ y < x := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact Iff.trans ⟨Option.some.inj, congrArg some⟩ decide_eq_true_iff
theorem Num.le (hx : Num o x) (hy : Num o' y) (h : BinOp.le.accepts .uint = true := rfl) :
    (o.bind fun a => binopT .le h a o') = some true ↔ x ≤ y := by
  obtain ⟨⟨a, rfl, rfl⟩, b, rfl, rfl⟩ := And.intro hx hy; exact Iff.trans ⟨Option.some.inj, congrArg some⟩ decide_eq_true_iff
theorem Num.find (s : Storage PaymentSplitter) (q : SRef PaymentSplitter (.prim .uint)) (h : q.path.total = true := by rfl) :
    Num (some (s.obs.word (.ref q))) (readWord s q) := by
  refine ⟨_, rfl, ?_⟩; rw [Decide.obs_word_ref_find, find_word s q h]; rfl
/-- The largest word, as a clause writes it. -/
abbrev maxWord : Word := PrimTy.uint.ofLit 115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl
theorem maxWord_val : maxWord.val = uintBound - 1 := by decide
/-- The clauses of `requires`, as written, say `Pays`. -/
theorem pays_iff (s : Storage PaymentSplitter) (k : Word) {ot od : Option Word} {t d : Int} (ht : Num ot t) (hd : Num od d) :
    (¬ some (s.obs.word (.ref totalShares)) = some (PrimTy.uint.ofLit 0 rfl) ∧
      (¬ some (s.obs.word (.ref (shares.cell k))) = some (PrimTy.uint.ofLit 0 rfl) → (ot.bind fun x =>
        binopT .le rfl x ((some maxWord).bind fun x => binopT .div rfl x (some (s.obs.word (.ref (shares.cell k)))))) = some true) ∧
      (od.bind fun x => binopT .le rfl x ((ot.bind fun x => binopT .mul rfl x (some (s.obs.word (.ref (shares.cell k))))).bind
        fun x => binopT .div rfl x (some (s.obs.word (.ref totalShares))))) = some true) ↔ Pays s k t d := by
  have hS := Num.find s (shares.cell k); have hT := Num.find s totalShares; have b1 := (bounds s (shares.cell k)).1
  have e : (readWord s (shares.cell k) ≠ 0 → t ≤ (uintBound - 1) / readWord s (shares.cell k)) ↔
      t * readWord s (shares.cell k) < uintBound := by
    by_cases h : readWord s (shares.cell k) = 0
    · rw [h, Int.mul_zero]; exact ⟨fun _ => by decide, fun _ h => absurd rfl h⟩
    · rw [Int.le_ediv_iff_mul_le (by omega)]; exact ⟨fun h' => by have := h' h; omega, fun h' _ => by omega⟩
  rw [Num.eq hT .mk, Num.eq hS .mk, show (PrimTy.uint.ofLit 0 rfl).val = 0 from rfl]
  refine (and_congr_right fun _ => and_congr ((imp_congr_right fun h1 =>
    (Num.le ht (.div .mk hS h1)).trans (by rw [maxWord_val])).trans e) Iff.rfl).trans ?_
  exact and_congr_right fun h0 => and_congr_right fun h1 => Num.le hd (.div (.mul ht hS h1) hT h0)
/-- A total specification from a run that returns exactly where `requires` holds. -/
theorem ofReturns {r : Var} {i : Option (Idx Γ (.val .uint))} {body : Prog PaymentSplitter (.val .uint :: ps) Γf}
    {req : Fml PaymentSplitter ps} {ens frame : Fml PaymentSplitter ([.val .uint] ++ (Olds ++ ps))}
    {p : State PaymentSplitter ps → Prop} {x : State PaymentSplitter ps → Int}
    (h : ∀ σ : State PaymentSplitter ps, Returns (σ.push (t := .val .uint) (PrimTy.dflt .uint)) body.runC body.ext (p σ) (x σ))
    (hq : ∀ σ : State PaymentSplitter ps, holds σ req ↔ p σ)
    (he : ∀ (σ : State PaymentSplitter ps) (v : Word), p σ → v.val = x σ →
      holds (State.withOlds [.val .uint] σ.net σ.storage (σ.push (t := .val .uint) v)) (.and ens frame)) :
    TotalSpec (.val .uint r i) body req ens frame := by
  constructor <;> intro σ hs <;>
    rw [run_of, show ((CallRet.val .uint r i).enterT σ).st = σ.push (t := .val .uint) (PrimTy.dflt .uint) from rfl]
  · obtain ⟨o, ho, e, ht, h2, h1⟩ := (h σ).1 ((hq σ).1 hs)
    rw [ho]; refine ⟨?_, fun h => nomatch h⟩
    have e' : o.st.drop body.ext = σ.push (t := .val .uint) (TEnv.drop body.ext e).1 := by
      rw [ht]; exact congrArg (State.withEnv σ) (Prod.ext rfl h2)
    change holds (State.withOlds [.val .uint] σ.net σ.storage (o.st.drop body.ext)) _
    rw [e']; exact he σ _ ((hq σ).1 hs) h1
  · exact ⟨_, (h σ).2 fun h => hs ((hq σ).2 h), .inl rfl⟩
end Clauses
/-- `_pendingPayment(se1, se2, se3)`: where the product fits, the total shares are nonzero and the quotient
covers `se3`, it returns the difference and leaves both totals and both mappings; otherwise it reverts. -/
theorem pendingPayment_total : TotalSpec (call_part% 1 pCall) (call_part% 2 pCall)
      cdlIn![uint se1, uint se2, uint se3]{ _totalShares != 0 ∧
        (_shares[se1] != 0 → se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / _shares[se1]) ∧
        se3 <= se2 * _shares[se1] / _totalShares }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{ res = se2 * _shares[se1] / _totalShares - se3 }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet, uint res]{
        find(storage, _totalShares) = find(old, _totalShares) ∧ find(storage, _totalReleased) = find(old, _totalReleased) ∧
        (∀ uint k; (find(storage, _shares[k]) = find(old, _shares[k]) ∧ find(storage, _released[k]) = find(old, _released[k]))) } := by
  refine ofReturns (fun σ => pending_exact (k := σ.env.2.2.1) (t := σ.env.2.1) (r := σ.env.1) _ rfl)
    (fun σ => pays_iff σ.storage σ.env.2.2.1 .mk .mk) fun σ v hp hv => ?_
  exact ⟨(Num.eq .mk (.sub (.div (.mul .mk (.find σ.storage (shares.cell σ.env.2.2.1)) hp.2.1)
    (.find σ.storage totalShares) hp.1) .mk hp.2.2)).2 hv, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- `releasable(se1)`: the same, where the balance plus the released total fits as well. -/
theorem releasable_total : TotalSpec (call_part% 1 rCall) (call_part% 2 rCall)
      cdlIn![uint se1]{
        address(this).balance <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalReleased ∧
        _totalShares != 0 ∧ (_shares[se1] != 0 → address(this).balance + _totalReleased <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 / _shares[se1]) ∧
        _released[se1] <= (address(this).balance + _totalReleased) * _shares[se1] / _totalShares }
      cdlIn![uint se1, old, oldNet, uint res]{
        res = (address(this).balance + _totalReleased) * _shares[se1] / _totalShares - _released[se1] }
      cdlIn![uint se1, old, oldNet, uint res]{
        find(storage, _totalShares) = find(old, _totalShares) ∧ find(storage, _totalReleased) = find(old, _totalReleased) ∧
        (∀ uint k; (find(storage, _shares[k]) = find(old, _shares[k]) ∧ find(storage, _released[k]) = find(old, _released[k]))) } := by
  refine ofReturns (fun σ => releasable_exact (k := σ.env.1) _ rfl) (fun σ => ?_) fun σ v hp hv => ?_
  · have hR := Num.find σ.storage totalReleased; have hb := (bounds σ.storage totalReleased).2
    have hB : σ.selfBalance.val ≤ maxWord.val - readWord σ.storage totalReleased ↔
      σ.selfBalance.val + readWord σ.storage totalReleased < uintBound := by rw [maxWord_val]; omega
    refine (and_congr ((Num.le (o := some σ.selfBalance) .mk (.sub .mk hR (by rw [maxWord_val]; omega))).trans hB) Iff.rfl).trans ?_
    exact and_congr_right fun h => pays_iff σ.storage σ.env.1 (.add (o := some σ.selfBalance) .mk hR h)
      (.find σ.storage (released.cell σ.env.1))
  · exact ⟨(Num.eq .mk (.sub (.div (.mul (.add (o := some σ.selfBalance) .mk (.find σ.storage totalReleased) hp.1)
      (.find σ.storage (shares.cell σ.env.1)) hp.2.2.1) (.find σ.storage totalShares) hp.2.1)
      (.find σ.storage (released.cell σ.env.1)) hp.2.2.2)).2 hv, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem net_eq {a b : Int} (h : a = b) : some (BinOp.eqB.cmpZ a b) = some true := congrArg some (decide_eq_true h)
theorem net_less {o : Option Word} {x y z : Int} (h : Num o z) (e : x = y - z) :
    ((some x).bind fun a => (((some y).bind fun b => (Option.map (fun w : Word => w.val) o).bind fun c =>
      some (BinOp.sub.evalZ b c)).bind fun b => some (BinOp.eqB.cmpZ a b))) = some true := by
  obtain ⟨w, rfl, rfl⟩ := h; exact net_eq e
/-- **The port's `release_obligation` is valid**: every clause holds after every run that returns. -/
theorem release_valid : ⊨ᶠ release_obligation := by
  intro σ a _; refine (LabelledOld.holds_snapAt .entry _ _).2 ((holds_modal_iff _ _ _ _).2 ?_)
  change Modality.box.afterRunTR _ (((Prog.run (State.snap (σ.push (t := .val .uint) a)) release).map (·.st)).bind _)
  by_cases hs : Succeeds (State.snap (σ.push (t := .val .uint) a)) a
  · obtain ⟨o, hr, -⟩ := (release_exact _).1 hs
    obtain ⟨⟨h1, h2, h3, -, h5⟩, -⟩ := hs
    obtain ⟨v, e⟩ := release_effects hr
    rw [show Prog.run _ release = _ from hr]
    refine ⟨show holds o.st _ from ?_, fun h => nomatch h⟩
    obtain ⟨⟨s', H, hp, env, net, bal, tx⟩, hx⟩ := o
    obtain ⟨hv, -, hw, hw', ⟨-, hS⟩, hT, ⟨hself, hne⟩, henv, htx⟩ := e
    dsimp only at henv htx; subst henv htx
    have h0 := (credit_room (word_bounds σ.selfBalance).1 h2).1; have hS := hS a
    simp only [State.snap, State.push, State.withEnv, account, TEnv.olds] at h1 h2 h3 h0 hv hw hw' hS hT
    rw [← hv] at h3 h0
    have hR := Num.sub (.find s' totalReleased) (.find σ.storage totalReleased) (by omega)
    refine ⟨(Num.gt (.find σ.storage (shares.cell a)) .mk).2 h1, fun hn => ?_, ?_, ?_, fun hn => ?_, fun he => ?_⟩
    · have hb : bal.val = σ.selfBalance.val - v.val := (hne fun h => hn (congrArg some h)).1
      have hs : bal.val + readWord s' totalReleased = σ.selfBalance.val + readWord σ.storage totalReleased := by omega
      refine (Num.eq (.find s' (released.cell a)) (.div (.mul (.add (o := some bal) .mk (.find s' totalReleased)
        (hs ▸ h2.1)) (.find s' (shares.cell a)) (hs ▸ hS ▸ h2.2.2.1)) (.find s' totalShares) (hT ▸ h2.2.1))).2 ?_
      rw [hs, hS, hT, hw', hv]; unfold pending due; omega
    · exact (Num.eq hR (.sub (.find s' (released.cell a)) (.find σ.storage (released.cell a)) (by omega))).2 (by omega)
    · exact (Num.gt (.find s' totalReleased) (.find σ.storage totalReleased)).2 (by omega)
    · refine net_less hR ((hne fun h => hn (congrArg some h)).2.1.trans ?_)
      rw [show readWord s' totalReleased - _ = v.val by omega]; rfl
    · exact net_eq (congrArg (fun l => (Semantics.lookupBy a l).getD 0) (hself (Option.some.inj he)).2)
  · rw [show Prog.run _ release = _ from (release_exact _).2 hs]; exact ⟨trivial, fun h => nomatch h⟩

/-! ## Controls -/
/-- Account 7 has `mine` of `total` shares and nothing is released yet; the contract is `this`. -/
def world (this total mine balance : Nat) (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    State PaymentSplitter [.oldNet, .old, .val .uint] :=
  let s := (((Storage.init _).save totalShares (.prim (uintOfNat total))).bind
    (·.save (shares.cell (uintOfNat 7)) (.prim (uintOfNat mine)))).getD (Storage.init _)
  let σ := (State.ofStorage s).withEnv (Δ := [.oldNet, .old, .val .uint]) ([], s, uintOfNat 7, ())
  { σ with selfBalance := uintOfNat balance, tx := { σ.tx with selfAddress := uintOfNat this, ext := ext } }
/-- One of two shares and a balance of 1: `1 * 1 / 2 = 0` is due, so `release` reverts. -/
theorem nothing_due : let σ := world 0 2 1 1 []
    0 < readWord σ.storage (shares.cell (account σ)) ∧ Releases σ.storage (account σ) σ.selfBalance.val ∧
      pending σ.storage (account σ) σ.selfBalance.val = 0 ∧ Prog.run σ release = .error .revert := by
  have h : pending (world 0 2 1 1 []).storage (account (world 0 2 1 1 [])) (world 0 2 1 1 []).selfBalance.val = 0 := by
    unfold pending due; decide +kernel
  exact ⟨by decide +kernel, by unfold Releases Pays; decide +kernel, h, (release_exact _).2 fun hs => hs.1.2.2.1 h⟩
/-- `Owed` holds but the recipient refuses the payment, so `release` reverts. -/
theorem refused : let σ := world 0 1 1 1 [(sendKey (uintOfNat 7) (uintOfNat 1), .error [])]
    Owed σ (account σ) ∧ Prog.run σ release = .error .revert := by
  refine ⟨by unfold Owed Releases Pays pending due; decide +kernel, (release_exact _).2 fun hs => ?_⟩
  exact absurd (hs.2 (uintOfNat 1) (by unfold pending due; decide +kernel)) (by unfold RecipientAccepts; decide +kernel)
/-- With an accepting recipient the same release to account 7 returns: `release_once` is not vacuous. -/
theorem paid_once : ∃ o, Prog.run (world 0 1 1 1 []) release = .ok o ∧ Prog.run o.st release = .error .revert := by
  obtain ⟨o, ho, -⟩ := (release_exact (world 0 1 1 1 [])).1
    ⟨by unfold Owed Releases Pays pending due; decide +kernel, fun _ _ => (recipient_iff ..).2 (.inl rfl)⟩
  exact ⟨o, ho, release_once ho (by decide +kernel)⟩
/-- The contract as its own payee keeps its balance, so it can release again: `release_once` needs its premise. -/
theorem self_again : ∃ o o', Prog.run (world 7 1 1 1 []) release = .ok o ∧ Prog.run o.st release = .ok o' := by
  have h : (match Prog.run (world 7 1 1 1 []) release with
    | .ok o => (match Prog.run o.st release with | .ok _ => true | .error _ => false)
    | .error _ => false) = true := by decide +kernel
  split at h <;> try cases h
  rename_i o ho; split at h <;> cases h
  rename_i o' ho'; exact ⟨o, o', ho, ho'⟩
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.pendingPayment_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pendingPayment_total
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.releasable_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms releasable_total
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.release_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_once
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.release_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_valid
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.nothing_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nothing_due
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refused
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.paid_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paid_once
/-- info: 'Solidity.Examples.TotalSpecs.PaymentSplitter.self_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms self_again
end Solidity.Examples.TotalSpecs.PaymentSplitter
