import Solidity.Examples.Stress.PredictionMarket.Books
import Solidity.Examples.SumInvariants.WrappedEther

/-! # Runs of the market

The boxes of `Books`, read on a committed run as facts about integers (`redeem_run`,
`buy_run`, …), and the whole specification of `buy` (`buy_spec`). The automation proves
`buy_moves`, which has the unchecked credit as `+%` and no booking of the received ether;
`buy_spec` adds both by hand. -/

namespace Solidity.Examples.Stress.PredictionMarket
open MappingSum MappingSum.Runs
open scoped Scoped
abbrev M := PredictionMarket
abbrev yes : MapSlot M := ⟨"yesShares", rfl⟩
abbrev no : MapSlot M := ⟨"noShares", rfl⟩

attribute [local semireducible] Path.append Path.index
section Terms
variable {C : Contract} {Γ : Ctx} {τ : State C Γ} {a b : Tm C Γ (.val .uint)} {m n : Int}
/-- The term has the value `n`. -/
def Is (τ : State C Γ) (t : Tm C Γ (.val .uint)) (n : Int) : Prop := ∃ v : Word, t.denote τ = some v ∧ v.val = n
/-- Where the term has a value, it is `n`. -/
def May (τ : State C Γ) (t : Tm C Γ (.val .uint)) (n : Int) : Prop := ∀ v : Word, t.denote τ = some v → v.val = n
theorem Is.may (h : Is τ a n) : May τ a n := by
  obtain ⟨v, hv, e⟩ := h; intro w hw; rw [hv] at hw; cases hw; exact e
theorem Is.eq (ha : Is τ a m) (hb : May τ b n) (h : holds τ (.eq a b)) : m = n := by
  obtain ⟨v, hv, e⟩ := ha; rw [holds_eq, hv] at h; exact e.symm.trans (hb v h.symm)
theorem Is.to_eq (ha : Is τ a m) (hb : Is τ b n) (h : m = n) : holds τ (.eq a b) := by
  obtain ⟨v, hv, e⟩ := ha; obtain ⟨w, hw, e'⟩ := hb
  rw [holds_eq, hv, hw]; exact congrArg some (Subtype.ext (e.trans (h.trans e'.symm)))
theorem Is.le {e : Tm C Γ (.val .bool)} {h : BinOp.le.accepts .uint = true} (ha : Is τ a m) (hb : Is τ b n)
    (he : e.denote τ = some true) (hm : m ≤ n) : holds τ (.eq (.app2 (.binop .le h) a b) e) := by
  obtain ⟨v, hv, ev⟩ := ha; obtain ⟨w, hw, ew⟩ := hb
  rw [holds_eq, he]
  show (a.denote τ).bind (fun x => (b.denote τ).bind fun y => some (decide (x.val ≤ y.val))) = _
  rw [hv, hw]; exact congrArg some (decide_eq_true (by rw [ev, ew]; exact hm))
theorem Is.find {st : Tm C Γ .st} {l : Tm C Γ (.path (.prim .uint))} {s : Storage C} {p : SRef C (.prim .uint)}
    (hs : st.eval τ = some s) (hl : l.eval τ = some p) (hd : (s.find p).isSome) :
    Is τ (.app2 .find st l) (readWord s p) := by
  obtain ⟨v, hv, e⟩ := eval_find hs hl hd; exact ⟨v, Tm.denote_eval τ _ _ hv, e⟩
theorem May.add {h : BinOp.add.accepts .uint = true} (ha : May τ a m) (hb : May τ b n) :
    May τ (.app2 (.binop .add h) a b) (m + n) := by
  intro v hv; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [← ha x hx, ← hb y hy]; exact SumInvariants.Accounting.checked hv
theorem May.mul {h : BinOp.mul.accepts .uint = true} (ha : May τ a m) (hb : May τ b n) :
    May τ (.app2 (.binop .mul h) a b) (m * n) := by
  intro v hv; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [← ha x hx, ← hb y hy]; exact SumInvariants.Accounting.checked hv
/-- Division has a value only for a divisor other than zero. -/
theorem May.div {h : BinOp.div.accepts .uint = true} (ha : May τ a m) (hb : May τ b n) :
    ∀ v : Word, (Tm.app2 (.binop .div h) a b).denote τ = some v → v.val = m / n ∧ n ≠ 0 := by
  intro v hv; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [← ha x hx, ← hb y hy]
  have hv : (if y.val = 0 then none else some (x.val.tdiv y.val)).bind PrimTy.uint.ofInt? = some v := hv
  split at hv
  · cases hv
  · exact ⟨(SumInvariants.Accounting.checked hv).trans (Int.tdiv_eq_ediv_of_nonneg (word_bounds x).1), ‹_›⟩
theorem May.addW {h : BinOp.addW.accepts .uint = true} (ha : May τ a m) (hb : May τ b n) :
    May τ (.app2 (.binop .addW h) a b) ((m + n) % Semantics.uintBound) := by
  intro v hv; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [← ha x hx, ← hb y hy]; exact SumInvariants.Accounting.checked hv
theorem Is.quot {h : BinOp.div.accepts .uint = true} {r : Tm C Γ (.val .uint)} {q : Int} (hr : Is τ r q)
    (ha : May τ a m) (hb : May τ b n) (e : holds τ (.eq r (.app2 (.binop .div h) a b))) : q = m / n ∧ n ≠ 0 := by
  obtain ⟨v, hv, ev⟩ := hr; rw [holds_eq, hv] at e; have := ha.div hb v e.symm; exact ev ▸ this
end Terms

/-- The words of the storage the property is about. -/
abbrev tY (s : Storage M) : Int := readWord s (.ofRoot "totalYes" rfl)
abbrev tN (s : Storage M) : Int := readWord s (.ofRoot "totalNo" rfl)
abbrev out (s : Storage M) : Int := readWord s (.ofRoot "paidOut" rfl)
abbrev oc (s : Storage M) : Int := readWord s (.ofRoot "outcome" rfl)
abbrev Y (s : Storage M) (k : Word) : Int := readWord s (yes.cell k)
abbrev N (s : Storage M) (k : Word) : Int := readWord s (no.cell k)
/-- The program of a formula `[ P ] φ`. -/
def prog {Γ Δ : Ctx} : (φ : Fml M Γ) → (match φ with | .modal (Γ₁ := Γ₁) _ _ _ _ => Γ₁ = Δ | _ => False) → Prog M Γ Δ
  | .modal _ P _ _, h => h ▸ P
/-- **A box theorem over `old`, read on a run** of the program without `old`. -/
theorem box_run {Γ Γ' Δ : Ctx} {P : Prog M Γ Γ'} {th : Thin Γ' Δ} {P' : Prog M (.old :: Γ) Δ} {φ : Fml M Δ} {w : Var}
    {σ : State M Γ} {o : Out M σ.H Γ'}
    (h : holds σ (.upd .box (.decl .nil w (.store (.app0 .storage))) (.modal .box P' .nil φ)))
    (hr : P.run σ = .ok o) (hw : P.wk (.drop .refl) = ⟨Δ, th, P'⟩) :
    ∃ d : TEnv M o.st.H Δ, TEnv.off th d = [⟨.old, σ.storage⟩] ∧ holds (o.st.lift th d) φ := by
  have h := Upd.afterT.of_lands h (Upd.lands_decl (Upd.lands_nil _) _ rfl)
  have hr' := Prog.run_wk P (.drop .refl) σ (Δ := .old :: Γ) (σ.storage, σ.env)
  rw [hw, hr] at hr'
  change Modality.afterRunTR .box _ (Prog.runFrames (σ.lift (.drop .refl) (σ.storage, σ.env)) P' .nil) at h
  unfold Prog.runFrames at h
  cases hp : P'.run (σ.lift (.drop .refl) (σ.storage, σ.env)) with
  | error => rw [hp] at hr'; exact hr'.elim
  | ok b =>
    rw [hp] at hr' h; obtain ⟨d, hd, rfl⟩ := hr'
    exact ⟨d, hd, h.1⟩

/-- The formula below a leading `∀`. -/
def under {Γ : Ctx} {p : PrimTy} : (φ : Fml M Γ) → (match φ with | .all _ q _ => q = p | _ => False) → Fml M (.val p :: Γ)
  | .all _ _ ψ, h => h ▸ ψ
theorem root_total (s : Storage M) (n : Name) (h : M.rootType n = some (.prim .uint)) :
    (s.find (.ofRoot n h)).isSome = true := by
  change (((s.get h).find .nil)).isSome = true
  cases s.get h; rfl
abbrev setOracleC : Prog M [.val .uint] [.val .uint] := prog (under dl!{ ∀ uint a; [ setOracle(a); ] true } rfl) rfl
abbrev constructorC : Prog M [.val .uint, .val .uint, .val .uint] [.val .uint, .val .uint, .val .uint] :=
  prog (under (under (under dl!{ ∀ uint a; ∀ uint b; ∀ uint c; [ constructor(a, b, c); ] true } rfl) rfl) rfl) rfl
abbrev resolveC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ resolve(a); ] true } rfl) rfl
abbrev redeemC : Prog M [] [.val .uint] := prog dl!{ [ uint r; r = redeem(); ] true } rfl
local macro "term_is" : tactic => `(tactic| first
  | exact Is.find rfl rfl (root_total _ _ _) | exact Is.find rfl rfl (MapSlot.total _ _ _) | exact ⟨_, rfl, rfl⟩)
local macro "read " h:term : term => `(Is.eq (by term_is) (Is.may (by term_is)) $h)
/-- Totals and shares are kept, except perhaps the shares of `k`. -/
structure Others (s t : Storage M) (k : Word) : Prop where
  atY : ∀ j, j ≠ k → Y t j = Y s j
  atN : ∀ j, j ≠ k → N t j = N s j
/-- Totals, `paidOut` and shares are kept. -/
structure Same (s t : Storage M) : Prop where
  out : out t = out s
  tY : tY t = tY s
  tN : tN t = tN s
  atY : ∀ k, Y t k = Y s k
  atN : ∀ k, N t k = N s k
/-- What `buy` does with `v` wei of `k`. -/
def Bought (s t : Storage M) (k : Word) (v : Int) : Prop :=
  oc s = 0 ∧ oc t = oc s ∧ out t = out s ∧ Others s t k ∧
  ((tY t = tY s + v ∧ Y t k = Y s k + v ∧ tN t = tN s ∧ N t k = N s k) ∨
   (tN t = tN s + v ∧ N t k = N s k + v ∧ tY t = tY s ∧ Y t k = Y s k))
/-- What `resolve` does: it names a side only where somebody holds it. -/
def Decided (s t : Storage M) : Prop :=
  oc s = 0 ∧ (oc t = 3 ∨ (oc t = 1 ∧ tY t ≠ 0) ∨ (oc t = 2 ∧ tN t ≠ 0)) ∧ Same s t
/-- What `redeem` does: it pays `k` its part of the pot, rounded down, and burns the winning shares. -/
def Redeemed (s t : Storage M) (k : Word) (r : Int) : Prop :=
  oc t = oc s ∧ out t = out s + r ∧ tY t = tY s ∧ tN t = tN s ∧ Others s t k ∧
  ((oc s = 1 ∧ r = (tY s + tN s) * Y s k / tY s ∧ Y t k = 0 ∧ N t k = N s k) ∨
   (oc s = 2 ∧ r = (tY s + tN s) * N s k / tN s ∧ N t k = 0 ∧ Y t k = Y s k))
/-- What `refund` does: it pays back both stakes of `k` and burns them. -/
def Refunded (s t : Storage M) (k : Word) (r : Int) : Prop :=
  oc s = 3 ∧ oc t = oc s ∧ out t = out s + r ∧ tY t = tY s ∧ tN t = tN s ∧ Others s t k ∧
  r = Y s k + N s k ∧ Y t k = 0 ∧ N t k = 0
theorem tx_run {Γ Δ : Ctx} {P : Prog M Γ Δ} {σ : State M Γ} {o} (hw : P.within .nonpayable = true) (h : P.run σ = .ok o) : o.st.tx = σ.tx :=
  (Prog.run_frame P hw 0 h).1.tx
/-- The state without its first local. -/
abbrev pop {p : PrimTy} {Γ : Ctx} (σ : State M (.val p :: Γ)) : State M Γ := { σ with env := σ.env.2 }
abbrev setPausedC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ setPaused(a); ] true } rfl) rfl
abbrev voidExpiredC : Prog M [] [] := prog dl!{ [ voidExpired(); ] true } rfl
abbrev refundC : Prog M [] [.val .uint] := prog dl!{ [ uint r; r = refund(); ] true } rfl
abbrev buyC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ buy(a); ] true } rfl) rfl
theorem or_cases {Γ : Ctx} {τ : State M Γ} {a b : Fml M Γ} (h : holds τ (.not (.and (.not a) (.not b)))) :
    holds τ a ∨ holds τ b :=
  Classical.byContradiction fun e => h (not_or.mp e)
theorem word_eq {Γ : Ctx} {τ : State M Γ} {a b : Tm M Γ (.val .uint)} {x y : Word} (ha : a.denote τ = some x)
    (hb : b.denote τ = some y) (h : holds τ (.eq a b)) : x = y := by
  rw [holds_eq, ha, hb] at h; exact Option.some.inj h
local macro "books " h:term : term => `(⟨read ($h).1, read ($h).2.1, read ($h).2.2.1,
  fun k => read (($h).2.2.2 k).1, fun k => read (($h).2.2.2 k).2⟩)
theorem constructor_run {σ : State M [.val .uint, .val .uint, .val .uint]} {o} (hr : constructorC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, hd, h, hs⟩ := box_run (constructor_books.fmlValid (pop (pop (pop σ))) σ.env.2.2.1 σ.env.2.1 σ.env.1) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  exact ⟨read h, books hs⟩
theorem setOracle_run {σ : State M [.val .uint]} {o} (hr : setOracleC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, hd, h, hs⟩ := box_run (setOracle_books.fmlValid (pop σ) σ.env.1) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  exact ⟨read h, books hs⟩
theorem setPaused_run {σ : State M [.val .bool]} {o} (hr : setPausedC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, hd, h, hs⟩ := box_run (setPaused_books.fmlValid (pop σ) σ.env.1) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  exact ⟨read h, books hs⟩
theorem voidExpired_run {σ : State M []} {o} (hr : voidExpiredC.run σ = .ok o) :
    oc σ.storage = 0 ∧ oc o.st.storage = 3 ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, hd, h, h', hs⟩ := box_run (voidExpired_books.fmlValid σ) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  exact ⟨read h, read h', books hs⟩
theorem resolve_run {σ : State M [.val .bool]} {o} (hr : resolveC.run σ = .ok o) :
    Decided σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, hd, h, h', hs⟩ := box_run (resolve_books.fmlValid (pop σ) σ.env.1) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  refine ⟨read h, ?_, books hs⟩
  rcases or_cases h' with h | h
  · exact .inl (read h)
  · refine .inr ((or_cases h).imp ?_ ?_) <;>
      exact fun h => ⟨read h.1, fun e => h.2 (Is.to_eq (by term_is) (by term_is) e)⟩
theorem redeem_run {σ : State M []} {o} (hr : redeemC.run σ = .ok o) :
    Redeemed σ.storage o.st.storage σ.tx.msgSender o.st.env.1.val := by
  obtain ⟨⟨x, d, u⟩, hd, h1, h2, h3, h4, h5, h6⟩ := box_run (redeem_books.fmlValid σ) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  have e1 : oc o.st.storage = oc σ.storage := read h1
  have e3 : tY o.st.storage = tY σ.storage := read h3
  have e4 : tN o.st.storage = tN σ.storage := read h4
  refine ⟨e1, Is.eq (by term_is) (May.add (Is.may (by term_is)) (Is.may (by term_is))) h2, e3, e4,
    ⟨fun j hj => read (h6 j fun e => hj ((word_eq rfl rfl e).trans hk)).1, fun j hj => read (h6 j fun e => hj ((word_eq rfl rfl e).trans hk)).2⟩, ?_⟩
  rw [← e1, ← e3, ← e4, ← hk]
  refine (or_cases h5).imp ?_ ?_ <;>
    exact fun h => ⟨read h.1, (Is.quot (by term_is) (((Is.may (by term_is)).add (Is.may (by term_is))).mul (Is.may (by term_is)))
      (Is.may (by term_is)) h.2.1).1, read h.2.2.1, read h.2.2.2⟩
theorem refund_run {σ : State M []} {o} (hr : refundC.run σ = .ok o) :
    Refunded σ.storage o.st.storage σ.tx.msgSender o.st.env.1.val := by
  obtain ⟨⟨x, d, u⟩, hd, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := box_run (refund_books.fmlValid σ) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  refine ⟨read h0, read h1, Is.eq (by term_is) (May.add (Is.may (by term_is)) (Is.may (by term_is))) h2, read h3, read h4,
    ⟨fun j hj => read (h8 j fun e => hj ((word_eq rfl rfl e).trans hk)).1, fun j hj => read (h8 j fun e => hj ((word_eq rfl rfl e).trans hk)).2⟩, ?_⟩
  rw [← hk]
  exact ⟨Is.eq (by term_is) (May.add (Is.may (by term_is)) (Is.may (by term_is))) h5, read h6, read h7⟩
local macro "read_add " h:term : term => `(Is.eq (by term_is) (May.add (Is.may (by term_is)) (Is.may (by term_is))) $h)
local macro "read_addW " h:term : term => `(Is.eq (by term_is) (May.addW (Is.may (by term_is)) (Is.may (by term_is))) $h)
/-- The unchecked credit does not wrap: the share is at most the total, whose own sum was checked. -/
theorem credited {x x' t t' v : Int} {y y' z z' : Int} (hx : x' = (x + v) % Semantics.uintBound) (ht : t' = t + v)
    (hle : x ≤ t) (hb : t' < Semantics.uintBound) (h0 : 0 ≤ x) (hv : 0 ≤ v) (a : y' = y) (b : z' = z) :
    t' = t + v ∧ x' = x + v ∧ z' = z ∧ y' = y :=
  ⟨ht, hx.trans (Int.emod_eq_of_lt (by omega) (by omega)), b, a⟩
theorem buy_run {σ : State M [.val .bool]} {o} (hr : buyC.run σ = .ok o)
    (hY : Y σ.storage σ.tx.msgSender ≤ tY σ.storage) (hN : N σ.storage σ.tx.msgSender ≤ tN σ.storage) :
    Bought σ.storage o.st.storage σ.tx.msgSender σ.tx.msgValue.val := by
  obtain ⟨⟨d, u⟩, hd, -, h0, h1, h2, h3, h4, h5, h6⟩ := box_run (buy_moves.fmlValid (pop σ) σ.env.1
    ⟨Is.le (by term_is) (by term_is) rfl hY, Is.le (by term_is) (by term_is) rfl hN⟩) hr rfl
  obtain rfl : d = σ.storage := by cases hd; rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  have hv : o.st.tx.msgValue.val = σ.tx.msgValue.val := congrArg (·.msgValue.val) (tx_run rfl hr)
  refine ⟨read h0.1.1.1, read h6.1.1.1, read h6.1.1.2, 
    ⟨fun j hj => read (h5 j fun e => hj ((word_eq rfl rfl e).trans hk)).1, 
     fun j hj => read (h5 j fun e => hj ((word_eq rfl rfl e).trans hk)).2⟩, ?_⟩
  rw [← hk] at hY hN; rw [← hk, ← hv]
  cases hb : o.st.env.1
  · have hf : ∀ {x : Bool}, some x = some true → x = o.st.env.1 → False := by
      intro x h e; rw [hb] at e; subst e; cases h
    obtain ⟨a, b⟩ := h3 fun e => hf ((holds_eq ..).mp e) rfl
    obtain ⟨c, d⟩ := h4 fun e => hf ((holds_eq ..).mp e) rfl
    exact .inr (credited (read_addW a) (read_add b) hN (bounds _ _).2 (bounds _ _).1 (word_bounds _).1 (read c) (read d))
  · have hf : ∀ {x : Bool}, x = o.st.env.1 → some x = some true := by intro x e; rw [e, hb]
    obtain ⟨a, b⟩ := h1 ((holds_eq ..).mpr (hf rfl))
    obtain ⟨c, d⟩ := h2 ((holds_eq ..).mpr (hf rfl))
    exact .inl (credited (read_addW a) (read_add b) hY (bounds _ _).2 (bounds _ _).1 (word_bounds _).1 (read c) (read d))
/-! ## The whole specification of `buy` -/

theorem Is.le_of {C : Contract} {Γ : Ctx} {τ : State C Γ} {a b : Tm C Γ (.val .uint)} {m n : Int} {e : Tm C Γ (.val .bool)}
    {h : BinOp.le.accepts .uint = true} (ha : Is τ a m) (hb : Is τ b n) (he : e.denote τ = some true)
    (hm : holds τ (.eq (.app2 (.binop .le h) a b) e)) : m ≤ n := by
  obtain ⟨v, hv, ev⟩ := ha; obtain ⟨w, hw, ew⟩ := hb
  rw [holds_eq, he] at hm
  change (a.denote τ).bind (fun x => (b.denote τ).bind fun y => some (decide (x.val ≤ y.val))) = _ at hm
  rw [hv, hw] at hm; rw [← ev, ← ew]; exact of_decide_eq_true (Option.some.inj hm)
theorem Is.add_eq {C : Contract} {Γ : Ctx} {τ : State C Γ} {a b c : Tm C Γ (.val .uint)} {l m n : Int}
    {h : BinOp.add.accepts .uint = true} (hc : Is τ c l) (ha : Is τ a m) (hb : Is τ b n) (e : l = m + n) :
    holds τ (.eq c (.app2 (.binop .add h) a b)) := by
  obtain ⟨u, hu, eu⟩ := hc; obtain ⟨v, hv, ev⟩ := ha; obtain ⟨w, hw, ew⟩ := hb
  rw [holds_eq, hu]
  show _ = (a.denote τ).bind (fun x => (b.denote τ).bind fun y => PrimTy.uint.ofInt? (x.val + y.val))
  rw [hv, hw]; symm
  refine (congrArg PrimTy.uint.ofInt? (?_ : _ = u.val)).trans (dif_pos u.property)
  rw [ev, ew, eu, e]
/-- The unchecked credit of `p`, restated with `+`: `p` is at most the total at `q`, whose sum was checked. -/
theorem unwrap {Γ : Ctx} {τ : State M Γ} {S O : Tm M Γ .st} {k l : Tm M Γ (.path (.prim .uint))} {v : Tm M Γ (.val .uint)}
    {e : Tm M Γ (.val .bool)} {s o : Storage M} {w : Word} (p q : SRef M (.prim .uint))
    (hS : S.eval τ = some s) (hO : O.eval τ = some o) (hk : k.eval τ = some p) (hl : l.eval τ = some q)
    (hv : v.denote τ = some w) (he : e.denote τ = some true)
    (tp : ∀ s : Storage M, (s.find p).isSome) (tq : ∀ s : Storage M, (s.find q).isSome)
    (hle : holds τ (.eq (.app2 (.binop .le rfl) (.app2 .find O k) (.app2 .find O l)) e))
    (h : holds τ (.and (.eq (.app2 .find S k) (.app2 (.binop .addW rfl) (.app2 .find O k) v))
      (.eq (.app2 .find S l) (.app2 (.binop .add rfl) (.app2 .find O l) v)))) :
    holds τ (.and (.eq (.app2 .find S k) (.app2 (.binop .add rfl) (.app2 .find O k) v))
      (.eq (.app2 .find S l) (.app2 (.binop .add rfl) (.app2 .find O l) v))) := by
  have a := Is.find hS hk (tp _); have b := Is.find hO hk (tp _)
  have c := Is.find hS hl (tq _); have d := Is.find hO hl (tq _)
  have f : Is τ v w.val := ⟨w, hv, rfl⟩
  exact ⟨Is.add_eq a b f (credited (y := 0) (z := 0) (a.eq (b.may.addW f.may) h.1) (c.eq (d.may.add f.may) h.2) (Is.le_of b d he hle)
    (bounds _ _).2 (bounds _ _).1 (word_bounds _).1 rfl rfl).2.1, h.2⟩
/-- A call without results, in the two forms the notations write it. -/
theorem call_none {Γ ps Γf : Ctx} {f : Name} {args : Args M Γ ps} {body : Prog M ps Γf} (σ : State M Γ) :
    Prog.run σ (.cons (.call f args .none body) .nil) = Prog.run σ (.cons (.call f args (.rets .nil) body) .nil) := by
  rfl
/-- What a box says of a run. -/
theorem box_ok {Γ Δ : Ctx} {P : Prog M Γ Δ} {φ : Fml M Δ} {τ : State M Γ} {o : Out M τ.H Δ}
    (h : holds τ (.modal .box P .nil φ)) (hr : P.run τ = .ok o) : holds o.st φ := by
  change Modality.afterRunTR .box _ (Prog.runFrames τ P .nil) at h
  unfold Prog.runFrames at h; rw [hr] at h; exact h.1
theorem buy_spec : ⊨ᶠ spec!{ buy } := by
  intro σ b hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hY, hN⟩ := hp
  show Upd.afterT _ _ _ _
  unfold Upd.afterT
  split
  · exact .inl trivial
  intro τ hL
  rename_i g hg
  have hold : some σ.storage = some τ.env.1 := hL.2.2 .here
  obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.mp (show Option.bind _ _ = some g from hg)
  cases hb
  have hs : τ.storage = σ.storage := congrArg State.storage hL.2.1
  have ht : τ.tx = σ.tx := congrArg State.tx hL.2.1
  have hY : Y σ.storage σ.tx.msgSender ≤ tY σ.storage := Is.le_of (by term_is) (by term_is) rfl hY
  have hN : N σ.storage σ.tx.msgSender ≤ tN σ.storage := Is.le_of (by term_is) (by term_is) rfl hN
  rw [← hs, ← ht] at hY hN
  replace hold : τ.env.1 = τ.storage := (Option.some.inj hold).symm.trans hs.symm
  clear hL hs ht
  obtain ⟨st, H, hp, ⟨old, c, u⟩, net, sb, tx⟩ := τ
  obtain rfl : old = st := hold
  refine box_of_runs rfl fun o hr => ?_
  have h := buy_moves.fmlValid ⟨old, H, hp, u, net, sb, tx⟩ c
    ⟨Is.le (by term_is) (by term_is) rfl hY, Is.le (by term_is) (by term_is) rfl hN⟩
  have h := Upd.afterT.of_lands h (Upd.lands_decl (Upd.lands_nil _) _ rfl)
  obtain ⟨⟨p1, p2⟩, h0, h1, h2, h3, h4, h5, h6⟩ := box_ok h ((call_none _).trans hr)
  exact ⟨h0,
    fun e => unwrap (yes.cell _) (.ofRoot "totalYes" rfl) rfl rfl rfl rfl rfl rfl (fun _ => yes.total _ _) (fun _ => root_total _ _ _) p1 (h1 e), h2,
    fun e => unwrap (no.cell _) (.ofRoot "totalNo" rfl) rfl rfl rfl rfl rfl rfl (fun _ => no.total _ _) (fun _ => root_total _ _ _) p2 (h3 e), h4, h5, h6⟩
end Solidity.Examples.Stress.PredictionMarket
