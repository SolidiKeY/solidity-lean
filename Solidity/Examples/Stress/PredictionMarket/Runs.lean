import Solidity.Examples.Stress.PredictionMarket.Books
import Solidity.Examples.SumInvariants.WrappedEther

/-! # Runs of the market

The boxes of `Books` read on a committed run, as facts about integers (`redeem_run`, …), and
the whole specification of `buy` (`buy_spec`). The automation proves `buy_moves`, with the
unchecked credit as `+%` and without the booking of the received ether; both are added by hand. -/

namespace Solidity.Examples.Stress.PredictionMarket
open MappingSum MappingSum.Runs
open scoped Scoped
attribute [local semireducible] Path.append Path.index
abbrev M := PredictionMarket
abbrev yes : MapSlot M := ⟨"yesShares", rfl⟩
abbrev no : MapSlot M := ⟨"noShares", rfl⟩
section Terms
variable {C : Contract} {Γ : Ctx} {τ : State C Γ} {a a' b t t' v : Tm C Γ (.val .uint)} {k l m n : Int}
/-- The term has the value `n`. -/
def Is (τ : State C Γ) (t : Tm C Γ (.val .uint)) (n : Int) : Prop := ∃ v : Word, t.denote τ = some v ∧ v.val = n
/-- Where the term has a value, it is `n`. -/
def May (τ : State C Γ) (t : Tm C Γ (.val .uint)) (n : Int) : Prop := ∀ v : Word, t.denote τ = some v → v.val = n
theorem Is.may (h : Is τ a n) : May τ a n := fun w hw => by obtain ⟨v, hv, e⟩ := h; rw [hv] at hw; cases hw; exact e
theorem Is.bounds (h : Is τ a n) : 0 ≤ n ∧ n < Semantics.uintBound := by obtain ⟨v, -, rfl⟩ := h; exact word_bounds v
theorem Is.eq (ha : Is τ a m) (hb : May τ b n) (h : holds τ (.eq a b)) : m = n := by
  obtain ⟨v, hv, e⟩ := ha; rw [holds_eq, hv] at h; exact e.symm.trans (hb v h.symm)
theorem Is.to_eq (ha : Is τ a m) (hb : Is τ b n) (h : m = n) : holds τ (.eq a b) := by
  obtain ⟨v, hv, e⟩ := ha; obtain ⟨w, hw, e'⟩ := hb; rw [holds_eq, hv, hw, Subtype.ext (e.trans (h.trans e'.symm))]
theorem Is.le_iff {e : Tm C Γ (.val .bool)} {h : BinOp.le.accepts .uint = true} (ha : Is τ a m) (hb : Is τ b n)
    (he : e.denote τ = some true) : holds τ (.eq (.app2 (.binop .le h) a b) e) ↔ m ≤ n := by
  obtain ⟨v, hv, rfl⟩ := ha; obtain ⟨w, hw, rfl⟩ := hb; rw [holds_eq, he]
  show (a.denote τ).bind (fun x => (b.denote τ).bind fun y => some (decide (x.val ≤ y.val))) = _ ↔ _
  rw [hv, hw]; exact Option.some_inj.trans decide_eq_true_iff
theorem Is.find {st : Tm C Γ .st} {l : Tm C Γ (.path (.prim .uint))} {s : Storage C} {p : SRef C (.prim .uint)}
    (hs : st.eval τ = some s) (hl : l.eval τ = some p) (hd : (s.find p).isSome) : Is τ (.app2 .find st l) (readWord s p) := by
  obtain ⟨v, hv, e⟩ := eval_find hs hl hd; exact ⟨v, Tm.denote_eval τ _ _ hv, e⟩
/-- `+`, `*` and `+%`: where the operation has a value, it is `f` of the operands. -/
theorem May.op {o : Op2 C (.val .uint) (.val .uint) (.val .uint)} (f : Int → Int → Int) (ha : May τ a m) (hb : May τ b n)
    (hf : (Tm.app2 o a b).denote τ = (a.denote τ).bind fun x => (b.denote τ).bind fun y => PrimTy.uint.ofInt? (f x.val y.val)) :
    May τ (.app2 o a b) (f m n) := by
  intro v hv; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp (hf.symm.trans hv)
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [← ha x hx, ← hb y hy]; exact SumInvariants.Accounting.checked hv
theorem Is.quot {h : BinOp.div.accepts .uint = true} (ht : Is τ t k) (ha : May τ a m) (hb : May τ b n)
    (e : holds τ (.eq t (.app2 (.binop .div h) a b))) : k = m / n := by
  obtain ⟨v, hv, rfl⟩ := ht; rw [holds_eq, hv] at e; obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp e.symm
  obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.mp hv; rw [← ha x hx, ← hb y hy]
  have hv : (if y.val = 0 then none else some (x.val.tdiv y.val)).bind PrimTy.uint.ofInt? = some v := hv
  split at hv; · cases hv
  exact (SumInvariants.Accounting.checked hv).trans (Int.tdiv_eq_ediv_of_nonneg (word_bounds x).1)
theorem Is.add_eq {h : BinOp.add.accepts .uint = true} (ht : Is τ t k) (ha : Is τ a m) (hb : Is τ b n) (e : k = m + n) :
    holds τ (.eq t (.app2 (.binop .add h) a b)) := by
  obtain ⟨u, hu, rfl⟩ := ht; obtain ⟨v, hv, rfl⟩ := ha; obtain ⟨w, hw, rfl⟩ := hb; rw [holds_eq, hu]
  show _ = (a.denote τ).bind (fun x => (b.denote τ).bind fun y => PrimTy.uint.ofInt? (x.val + y.val))
  rw [hv, hw]; exact ((congrArg PrimTy.uint.ofInt? e.symm).trans (dif_pos u.property)).symm
/-- The unchecked credit `a' = a +% v` does not wrap: `a` is at most the total `t`, whose own sum was checked. -/
theorem unwrap {e : Tm C Γ (.val .bool)} {m' n' : Int} (ha' : Is τ a' m') (ha : Is τ a m) (ht' : Is τ t' n') (ht : Is τ t n)
    (hv : Is τ v k) (he : e.denote τ = some true) (hle : holds τ (.eq (.app2 (.binop .le rfl) a t) e))
    (h : holds τ (.and (.eq a' (.app2 (.binop .addW rfl) a v)) (.eq t' (.app2 (.binop .add rfl) t v)))) :
    holds τ (.and (.eq a' (.app2 (.binop .add rfl) a v)) (.eq t' (.app2 (.binop .add rfl) t v))) := by
  have h1 : m' = (m + k) % Semantics.uintBound := ha'.eq (.op (fun x y => (x + y) % Semantics.uintBound) ha.may hv.may rfl) h.1
  have h2 : n' = n + k := ht'.eq (.op (· + ·) ht.may hv.may rfl) h.2; have h3 := (ha.le_iff ht he).mp hle
  have := ha.bounds; have := hv.bounds; have := ht'.bounds
  exact ⟨ha'.add_eq ha hv (h1.trans (Int.emod_eq_of_lt (by omega) (by omega))), h.2⟩
end Terms
/-! The words of the storage the property is about. -/
abbrev tY (s : Storage M) : Int := readWord s (.ofRoot "totalYes" rfl)
abbrev tN (s : Storage M) : Int := readWord s (.ofRoot "totalNo" rfl)
abbrev out (s : Storage M) : Int := readWord s (.ofRoot "paidOut" rfl)
abbrev oc (s : Storage M) : Int := readWord s (.ofRoot "outcome" rfl)
abbrev Y (s : Storage M) (k : Word) : Int := readWord s (yes.cell k)
abbrev N (s : Storage M) (k : Word) : Int := readWord s (no.cell k)
/-- Totals and shares are kept, except perhaps the shares of `k`. -/
structure Others (s t : Storage M) (k : Word) : Prop where
  (atY : ∀ j, j ≠ k → Y t j = Y s j) (atN : ∀ j, j ≠ k → N t j = N s j)
/-- Totals, `paidOut` and shares are kept. -/
structure Same (s t : Storage M) : Prop where
  (out : out t = out s) (tY : tY t = tY s) (tN : tN t = tN s) (atY : ∀ k, Y t k = Y s k) (atN : ∀ k, N t k = N s k)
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
  r ≠ 0 ∧ oc t = oc s ∧ out t = out s + r ∧ tY t = tY s ∧ tN t = tN s ∧ Others s t k ∧
  ((oc s = 1 ∧ r = (tY s + tN s) * Y s k / tY s ∧ Y t k = 0 ∧ N t k = N s k) ∨
   (oc s = 2 ∧ r = (tY s + tN s) * N s k / tN s ∧ N t k = 0 ∧ Y t k = Y s k))
/-- What `refund` does: it pays back both stakes of `k` and burns them. -/
def Refunded (s t : Storage M) (k : Word) (r : Int) : Prop :=
  oc s = 3 ∧ oc t = oc s ∧ out t = out s + r ∧ tY t = tY s ∧ tN t = tN s ∧ Others s t k ∧
  r = Y s k + N s k ∧ Y t k = 0 ∧ N t k = 0
/-- The program of a formula `[ P ] φ`; the calls below are programs taken this way. -/
def prog {Γ Δ : Ctx} : (φ : Fml M Γ) → (match φ with | .modal (Γ₁ := Γ₁) _ _ _ _ => Γ₁ = Δ | _ => False) → Prog M Γ Δ
  | .modal _ P _ _, h => h ▸ P
/-- The formula below a leading `∀`. -/
def under {Γ : Ctx} {p : PrimTy} : (φ : Fml M Γ) → (match φ with | .all _ q _ => q = p | _ => False) → Fml M (.val p :: Γ)
  | .all _ _ ψ, h => h ▸ ψ
def constructorC : Prog M [.val .uint, .val .uint, .val .uint] [.val .uint, .val .uint, .val .uint] :=
  prog (under (under (under dl!{ ∀ uint a; ∀ uint b; ∀ uint c; [ constructor(a, b, c); ] true } rfl) rfl) rfl) rfl
def buyC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ buy(a); ] true } rfl) rfl
def resolveC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ resolve(a); ] true } rfl) rfl
def voidExpiredC : Prog M [] [] := prog dl!{ [ voidExpired(); ] true } rfl
def redeemC : Prog M [] [.val .uint] := prog dl!{ [ uint r; r = redeem(); ] true } rfl
def refundC : Prog M [] [.val .uint] := prog dl!{ [ uint r; r = refund(); ] true } rfl
def setOracleC : Prog M [.val .uint] [.val .uint] := prog (under dl!{ ∀ uint a; [ setOracle(a); ] true } rfl) rfl
def setPausedC : Prog M [.val .bool] [.val .bool] := prog (under dl!{ ∀ bool a; [ setPaused(a); ] true } rfl) rfl
/-- What a box says of a run. -/
theorem box_ok {Γ Δ : Ctx} {P : Prog M Γ Δ} {φ : Fml M Δ} {τ : State M Γ} {o : Out M τ.H Δ}
    (h : holds τ (.modal .box P .nil φ)) (hr : P.run τ = .ok o) : holds o.st φ := by
  change Modality.afterRunTR .box _ (Prog.runFrames τ P .nil) at h
  unfold Prog.runFrames at h; rw [hr] at h; exact h.1
/-- **A box theorem over `old`, read on a run** of the program without `old`. -/
theorem box_run {Γ Γ' Δ : Ctx} {P : Prog M Γ Γ'} {th : Thin Γ' Δ} {P' : Prog M (.old :: Γ) Δ} {φ : Fml M Δ} {w : Var}
    {σ : State M Γ} {o : Out M σ.H Γ'} (h : holds σ (.upd .box (.decl .nil w (.store (.app0 .storage))) (.modal .box P' .nil φ)))
    (hr : P.run σ = .ok o) (hw : P.wk (.drop .refl) = ⟨Δ, th, P'⟩) :
    ∃ d : TEnv M o.st.H Δ, TEnv.off th d = [⟨.old, σ.storage⟩] ∧ holds (o.st.lift th d) φ := by
  have h := Upd.afterT.of_lands h (Upd.lands_decl (Upd.lands_nil _) _ rfl)
  have hr' := Prog.run_wk P (.drop .refl) σ (Δ := .old :: Γ) (σ.storage, σ.env); rw [hw, hr] at hr'
  change holds (σ.lift (Δ := .old :: Γ) (.drop .refl) (σ.storage, σ.env)) _ at h
  cases hp : P'.run (σ.lift (.drop .refl) (σ.storage, σ.env)) with
  | error => rw [hp] at hr'; exact hr'.elim
  | ok b => rw [hp] at hr'; obtain ⟨d, hd, rfl⟩ := hr'; exact ⟨d, hd, box_ok h hp⟩
theorem root_total (s : Storage M) (n : Name) (h : M.rootType n = some (.prim .uint)) : (s.find (.ofRoot n h)).isSome := by
  change ((s.get h).find .nil).isSome; cases s.get h; rfl
theorem tx_run {Γ Δ : Ctx} {P : Prog M Γ Δ} {σ : State M Γ} {o} (hw : P.within .nonpayable = true) (h : P.run σ = .ok o) :
    o.st.tx = σ.tx := (Prog.run_frame P hw 0 h).1.tx
theorem or_cases {Γ : Ctx} {τ : State M Γ} {a b : Fml M Γ} (h : holds τ (.not (.and (.not a) (.not b)))) : holds τ a ∨ holds τ b :=
  Classical.byContradiction fun e => h (not_or.mp e)
theorem word_eq {Γ : Ctx} {τ : State M Γ} {a b : Tm M Γ (.val .uint)} {x y : Word} (ha : a.denote τ = some x)
    (hb : b.denote τ = some y) (h : holds τ (.eq a b)) : x = y := by rw [holds_eq, ha, hb] at h; exact Option.some.inj h
/-- The state without its first local. -/
abbrev pop {p : PrimTy} {Γ : Ctx} (σ : State M (.val p :: Γ)) : State M Γ := { σ with env := σ.env.2 }
/-! Readers for the clauses: one word, a sum, the unchanged words, the other holders. -/
local macro "term_is" : tactic => `(tactic| first
  | exact Is.find rfl rfl (root_total _ _ _) | exact Is.find rfl rfl (MapSlot.total _ _ _) | exact ⟨_, rfl, rfl⟩)
local macro "read " h:term : term => `(Is.eq (by term_is) (Is.may (by term_is)) $h)
local macro "read_add " h:term : term =>
  `(Is.eq (by term_is) (May.op (· + ·) (Is.may (by term_is)) (Is.may (by term_is)) rfl) $h)
local macro "same " h:term : term => `(⟨read ($h).1, read ($h).2.1, read ($h).2.2.1,
  fun k => read (($h).2.2.2 k).1, fun k => read (($h).2.2.2 k).2⟩)
local macro "others " h:term ", " k:term : term => `(⟨fun j hj => read ($h j fun e => hj ((word_eq rfl rfl e).trans $k)).1,
  fun j hj => read ($h j fun e => hj ((word_eq rfl rfl e).trans $k)).2⟩)
theorem constructor_run {σ : State M [.val .uint, .val .uint, .val .uint]} {o} (hr : constructorC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, ⟨⟩, h, hs⟩ := box_run (constructor_books.fmlValid (pop (pop (pop σ))) σ.env.2.2.1 σ.env.2.1 σ.env.1) hr rfl
  exact ⟨read h, same hs⟩
theorem setOracle_run {σ : State M [.val .uint]} {o} (hr : setOracleC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, ⟨⟩, h, hs⟩ := box_run (setOracle_books.fmlValid (pop σ) σ.env.1) hr rfl; exact ⟨read h, same hs⟩
theorem setPaused_run {σ : State M [.val .bool]} {o} (hr : setPausedC.run σ = .ok o) :
    oc o.st.storage = oc σ.storage ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, ⟨⟩, h, hs⟩ := box_run (setPaused_books.fmlValid (pop σ) σ.env.1) hr rfl; exact ⟨read h, same hs⟩
theorem voidExpired_run {σ : State M []} {o} (hr : voidExpiredC.run σ = .ok o) :
    oc σ.storage = 0 ∧ oc o.st.storage = 3 ∧ Same σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, ⟨⟩, h, h', hs⟩ := box_run (voidExpired_books.fmlValid σ) hr rfl; exact ⟨read h, read h', same hs⟩
theorem resolve_run {σ : State M [.val .bool]} {o} (hr : resolveC.run σ = .ok o) : Decided σ.storage o.st.storage := by
  obtain ⟨⟨d, u⟩, ⟨⟩, h, h', hs⟩ := box_run (resolve_books.fmlValid (pop σ) σ.env.1) hr rfl
  refine ⟨read h, (or_cases h').imp (fun h => read h) fun h => (or_cases h).imp ?_ ?_, same hs⟩ <;>
    exact fun h => ⟨read h.1, fun e => h.2 (Is.to_eq (by term_is) (by term_is) e)⟩
theorem redeem_run {σ : State M []} {o} (hr : redeemC.run σ = .ok o) :
    Redeemed σ.storage o.st.storage σ.tx.msgSender o.st.env.1.val := by
  obtain ⟨⟨x, d, u⟩, ⟨⟩, h0, h1, h2, h3, h4, h5, h6⟩ := box_run (redeem_books.fmlValid σ) hr rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  have e1 : oc o.st.storage = oc σ.storage := read h1; have e3 : tY o.st.storage = tY σ.storage := read h3
  have e4 : tN o.st.storage = tN σ.storage := read h4
  refine ⟨fun e => h0 (Is.to_eq (by term_is) (by term_is) e), e1, read_add h2, e3, e4, others h6, hk, ?_⟩
  rw [← e1, ← e3, ← e4, ← hk]; refine (or_cases h5).imp ?_ ?_ <;> exact fun h => ⟨read h.1, Is.quot (by term_is) (.op (· * ·) (.op (· + ·)
    (Is.may (by term_is)) (Is.may (by term_is)) rfl) (Is.may (by term_is)) rfl) (Is.may (by term_is)) h.2.1, read h.2.2.1, read h.2.2.2⟩
theorem refund_run {σ : State M []} {o} (hr : refundC.run σ = .ok o) :
    Refunded σ.storage o.st.storage σ.tx.msgSender o.st.env.1.val := by
  obtain ⟨⟨x, d, u⟩, ⟨⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := box_run (refund_books.fmlValid σ) hr rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  refine ⟨read h0, read h1, read_add h2, read h3, read h4, others h8, hk, ?_⟩; rw [← hk]; exact ⟨read_add h5, read h6, read h7⟩
/-- `unwrap` at the shares of one side. -/
local macro "unwrapped " m:ident ", " le:term ", " h:term : term => `(unwrap (by exact Is.find rfl rfl (MapSlot.total $m _ _))
  (by exact Is.find rfl rfl (MapSlot.total $m _ _)) (by term_is) (by term_is) (by term_is) rfl $le $h)
theorem buy_run {σ : State M [.val .bool]} {o} (hr : buyC.run σ = .ok o)
    (hY : Y σ.storage σ.tx.msgSender ≤ tY σ.storage) (hN : N σ.storage σ.tx.msgSender ≤ tN σ.storage) :
    Bought σ.storage o.st.storage σ.tx.msgSender σ.tx.msgValue.val := by
  obtain ⟨⟨d, u⟩, ⟨⟩, ⟨p1, p2⟩, h0, h1, h2, h3, h4, h5, h6, -⟩ := box_run (buy_moves.fmlValid (pop σ) σ.env.1
    ⟨(Is.le_iff (by term_is) (by term_is) rfl).mpr hY, (Is.le_iff (by term_is) (by term_is) rfl).mpr hN⟩) hr rfl
  have hk : o.st.tx.msgSender = σ.tx.msgSender := congrArg (·.msgSender) (tx_run rfl hr)
  have hv : o.st.tx.msgValue.val = σ.tx.msgValue.val := congrArg (·.msgValue.val) (tx_run rfl hr)
  refine ⟨read h0.1.1.1, read h6.1.1.1, read h6.1.1.2, others h5, hk, ?_⟩
  rw [← hk, ← hv]; cases hb : o.st.env.1
  · have hf : ∀ {x : Bool}, some x = some true → x = o.st.env.1 → False := by intro x h e; rw [hb] at e; subst e; cases h
    have a := unwrapped no, p2, h3 fun e => hf ((holds_eq ..).mp e) rfl; have c := h4 fun e => hf ((holds_eq ..).mp e) rfl
    exact .inr ⟨read_add a.2, read_add a.1, read c.2, read c.1⟩
  · have hf : ∀ {x : Bool}, x = o.st.env.1 → some x = some true := by intro x e; rw [e, hb]
    have a := unwrapped yes, p1, h1 ((holds_eq ..).mpr (hf rfl)); have c := h2 ((holds_eq ..).mpr (hf rfl))
    exact .inl ⟨read_add a.2, read_add a.1, read c.2, read c.1⟩
/-- A call without results, in the two forms the notations write it. -/
theorem call_none {Γ ps Γf : Ctx} {f : Name} {args : Args M Γ ps} {body : Prog M ps Γf} (σ : State M Γ) :
    Prog.run σ (.cons (.call f args .none body) .nil) = Prog.run σ (.cons (.call f args (.rets .nil) body) .nil) := rfl
/-- **The whole `spec!` of `buy`.** -/
theorem buy_spec : ⊨ᶠ spec!{ buy } := by
  intro σ b hp; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hY, hN⟩ := hp
  show Upd.afterT _ _ _ _; unfold Upd.afterT; split; · exact .inl trivial
  rename_i g hg; intro τ hL; have hold : some σ.storage = some τ.env.1 := hL.2.2 .here
  obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.mp (show Option.bind _ _ = some g from hg); cases hb
  have hs : τ.storage = σ.storage := congrArg State.storage hL.2.1; have ht : τ.tx = σ.tx := congrArg State.tx hL.2.1
  have hY : Y σ.storage σ.tx.msgSender ≤ tY σ.storage := (Is.le_iff (by term_is) (by term_is) rfl).mp hY
  have hN : N σ.storage σ.tx.msgSender ≤ tN σ.storage := (Is.le_iff (by term_is) (by term_is) rfl).mp hN
  rw [← hs, ← ht] at hY hN; replace hold : τ.env.1 = τ.storage := (Option.some.inj hold).symm.trans hs.symm; clear hL hs ht
  obtain ⟨st, H, hp, ⟨old, c, u⟩, net, sb, tx⟩ := τ; obtain rfl : old = st := hold
  refine box_of_runs rfl fun o hr => ?_
  have h := buy_moves.fmlValid ⟨old, H, hp, u, net, sb, tx⟩ c
    ⟨(Is.le_iff (by term_is) (by term_is) rfl).mpr hY, (Is.le_iff (by term_is) (by term_is) rfl).mpr hN⟩
  obtain ⟨⟨p1, p2⟩, h0, h1, h2, h3, h4, h5, h6, h7⟩ := box_ok (Upd.afterT.of_lands h (Upd.lands_decl (Upd.lands_nil _) _ rfl)) ((call_none _).trans hr)
  exact ⟨h0, fun e => unwrapped yes, p1, h1 e, h2, fun e => unwrapped no, p2, h3 e, h4, h5, h6, h7⟩
end Solidity.Examples.Stress.PredictionMarket
