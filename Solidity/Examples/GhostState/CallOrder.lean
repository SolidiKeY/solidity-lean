import Solidity.Calculus.Sum.Syntax
import Solidity.Calculus.Sum.Update
import Solidity.Calculus.GhostState.Rules
import Solidity.Semantics.RunFrame

/-!
# A ghost phase records which call came first

`FixedPrice` has one `uint price`, 0 while not set.  The ghost integer `opened`
counts the calls of `open`, which no state variable does.  Both annotated
functions keep `0 <= opened && (price != 0 <==> opened == 1) && opened <= 1`
(`open_keeps`, `buy_keeps`).  Without `0 <= opened` it is not inductive
(`bare_not_inductive`), but holds in every state reached from deployment with
`opened == 0` (`reached_inv`).

Erasure (`GProg.run_erase`) carries this to the contract, which has no ghost
code.  In every finite sequence of returning calls from the empty storage,
`open` occurs at most once and before every `buy` (`open_first`), and `price`
does not change after `open` (`price_fixed`).  The control `Reopening` adds
`close`, which sets `price` back to 0: there a sequence of returning calls opens
twice, once after a `buy` (`reopens`).
-/

namespace Solidity.Examples.GhostState.CallOrder

open Solidity.GhostState
open Solidity.MappingSum (Word readWord read_save)

/-- A price set once, by `open`. -/
def FixedPrice : Contract := contract!{
  uint price;
  function «open»(uint p) public { require(price == 0); require(p != 0); price = p; }
  function buy(uint v) public { require(price != 0); require(v >= price); }
}

/-- The contract's own call `open(p)`, `p` a parameter. -/
def plainOpen : Prog FixedPrice [.val .uint] [.val .uint] := sumCall[FixedPrice]{ «open» }

/-- The contract's own call `buy(v)`, `v` a parameter. -/
def plainBuy : Prog FixedPrice [.val .uint] [.val .uint] := sumCall[FixedPrice]{ buy }

/-! ## The annotated program -/

/-- The ghost fields: `ghost int opened;`. -/
abbrev Fields : GCtx := [.int]

/-- `opened` -/
abbrev opened {Δ : GCtx} : GVar Fields Δ .int := .field .here

/-- `price == 0`, `p != 0`, `price != 0` and `v >= price`. -/
abbrev unset : Val FixedPrice [.val .uint] .bool :=
  .binop .eqB rfl rfl (.read (.root "price" rfl)) (.simple (.lit 0 rfl))
@[inherit_doc unset] abbrev nonzero : Val FixedPrice [.val .uint] .bool :=
  .binop .neB rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))
@[inherit_doc unset] abbrev isSet : Val FixedPrice [.val .uint] .bool :=
  .binop .neB rfl rfl (.read (.root "price" rfl)) (.simple (.lit 0 rfl))
@[inherit_doc unset] abbrev enough : Val FixedPrice [.val .uint] .bool :=
  .binop .ge rfl rfl (.simple (.local .here)) (.read (.root "price" rfl))

/-- The body of `open`, with its ghost line. -/
abbrev openBody : GProg FixedPrice Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.code (.require unset)) ; gp{ (.code (.require nonzero)) ;
    gp{ ghost opened := (.op .add (.var opened) (.num 1)) ;
      gp{ (.code (.assign (.root "price" rfl) (.val (.simple (.local .here))))) ; gp{ } } } } }

/-- The body of `buy`, which has no ghost line. -/
abbrev buyBody : GProg FixedPrice Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.code (.require isSet)) ; gp{ (.code (.require enough)) ; gp{ } } }

/-- A call `f(x)`, `x` the caller's local, of an annotated body. -/
abbrev callOf (f : Name) (body : GProg FixedPrice Fields [.val .uint] [] [.val .uint] []) :
    GProg FixedPrice Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.call f (.snoc .nil .uint (.fresh "se" 1) (.simple (.local .here))) (.rets .nil) body) ;
    gp{ } }

/-- **The erasure of `open` is the contract's own function.** -/
theorem erase_open : (callOf "open" openBody).erase = plainOpen := rfl

/-- **The erasure of `buy` is the contract's own function.** -/
theorem erase_buy : (callOf "buy" buyBody).erase = plainBuy := rfl

/-- The slot of `price`. -/
abbrev priceAt : SRef FixedPrice (.prim .uint) := .ofRoot "price" rfl

/-- The price a storage holds. -/
abbrev priceOf (s : Storage FixedPrice) : Int := readWord s priceAt

/-- `price`, read by the program. -/
private theorem price_eval {Γ : Ctx} (σ : State FixedPrice Γ) :
    ∃ w : Word, (Val.read (.root "price" rfl) : Val FixedPrice Γ .uint).evalT σ = .ok w ∧
      priceOf σ.storage = w.val := by
  rcases h : σ.storage.find priceAt with _ | ⟨⟨w⟩⟩
  · cases h
  · refine ⟨w, ?_, by unfold priceOf readWord; rw [h]⟩
    show (TRes.ofOpt (σ.storage.find priceAt) >>= fun v => pure v.view) = _
    rw [h]; rfl

/-- The tests that read `price`, on the storage. -/
private theorem conditions_eval (σ : State FixedPrice [.val .uint]) :
    unset.evalT σ = .ok (decide (priceOf σ.storage = 0)) ∧
    isSet.evalT σ = .ok (!decide (priceOf σ.storage = 0)) ∧
    enough.evalT σ = .ok (decide (priceOf σ.storage ≤ σ.env.1.val)) := by
  obtain ⟨w, h, e⟩ := price_eval σ
  rw [e]
  refine ⟨by unfold Val.evalT; rw [h]; rfl, by unfold Val.evalT; rw [h]; rfl, ?_⟩
  show (Val.evalT σ (.read (.root "price" rfl)) >>= fun y : Word =>
    TRes.ofOpt (some (show PrimTy.bool.Denote from decide (y.val ≤ σ.env.1.val)))) = _
  rw [h]; rfl

/-- `require(c);` goes on in the same state, or reverts. -/
private theorem require_run {c : Val FixedPrice [.val .uint] .bool}
    {P : GProg FixedPrice Fields [.val .uint] [] [.val .uint] []}
    {σ : State FixedPrice [.val .uint]} {g : GSt Fields []} {b : Bool} (h : c.evalT σ = .ok b) :
    (GProg.stmt (.code (.require c)) P).run σ g = if b then P.run σ g else .error .revert := by
  show ((c.evalT σ >>= _).map _ >>= _) = _
  rw [h]
  cases b with
  | false => rfl
  | true =>
    show (P.run σ g >>= _) = P.run σ g
    cases P.run σ g <;> rfl

/-- A call of an annotated body ends as the body does, in the storage and the
ghost fields the body leaves. -/
private theorem call_run (f : Name) (body : GProg FixedPrice Fields [.val .uint] [] [.val .uint] [])
    (σ : State FixedPrice [.val .uint]) (g : GSt Fields []) :
    ∃ k : _ → Out FixedPrice σ.H [.val .uint] × GSt Fields [], (callOf f body).run σ g =
      (body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩).map k ∧
      ∀ q, (k q).1.st.storage = q.1.st.storage ∧ (k q).2.fields = q.2.fields := by
  refine ⟨fun q => (⟨q.1.st.withEnv (TEnv.wk q.1.ext _ σ.env), q.1.ext⟩, ⟨q.2.fields, ()⟩), ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  show (body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ >>= _) >>= _ = _
  cases body.run (σ.withEnv (σ.env.1, ())) ⟨g.fields, ()⟩ <;> rfl

/-- `open(p)` reverts, which it does only at a set price or at `p == 0`, or it
found no price, set `p != 0`, and raised `opened`. -/
theorem open_run (σ : State FixedPrice [.val .uint]) (g : GSt Fields []) :
    ((callOf "open" openBody).run σ g = .error .revert ∧
      ¬ (priceOf σ.storage = 0 ∧ σ.env.1.val ≠ 0)) ∨
    ∃ o, (callOf "open" openBody).run σ g = .ok o ∧ priceOf σ.storage = 0 ∧ σ.env.1.val ≠ 0 ∧
      priceOf o.1.st.storage = σ.env.1.val ∧ o.2.fields.1 = g.fields.1 + 1 := by
  obtain ⟨k, hk, hq⟩ := call_run "open" openBody σ g
  rw [require_run (conditions_eval _).1, require_run (b := !decide (σ.env.1.val = 0)) rfl] at hk
  split at hk <;> rename_i h₀
  · replace h₀ : priceOf σ.storage = 0 := of_decide_eq_true h₀
    split at hk <;> rename_i h₁
    · exact .inr ⟨_, hk, h₀, by simpa using h₁,
        by rw [(hq _).1]; exact read_save (s := σ.storage) rfl, congrArg (·.1) (hq _).2⟩
    · exact .inl ⟨hk, fun h => h₁ (by simpa using h.2)⟩
  · exact .inl ⟨hk, fun h => h₀ (decide_eq_true h.1)⟩

/-- `buy(v)` reverts, or it found a price that `v` covers, and changed neither
the storage nor `opened`. -/
theorem buy_run (σ : State FixedPrice [.val .uint]) (g : GSt Fields []) :
    (callOf "buy" buyBody).run σ g = .error .revert ∨
    ∃ o, (callOf "buy" buyBody).run σ g = .ok o ∧ priceOf σ.storage ≠ 0 ∧
      priceOf σ.storage ≤ σ.env.1.val ∧ o.1.st.storage = σ.storage ∧ o.2.fields = g.fields := by
  obtain ⟨k, hk, hq⟩ := call_run "buy" buyBody σ g
  rw [require_run (conditions_eval _).2.1, require_run (conditions_eval _).2.2] at hk
  split at hk <;> rename_i h₀
  · split at hk <;> rename_i h₁
    · exact .inr ⟨_, hk, by simpa using h₀, of_decide_eq_true h₁, hq _⟩
    · exact .inl hk
  · exact .inl hk

/-! ## The invariant -/

/-- `price == 0`, a statement of the logic. -/
abbrev priceIsZero {Γ : Ctx} {Δ : GCtx} : GSpec FixedPrice Fields Γ Δ :=
  .eq (.toInt (.read (.val (.app2 .find (.app0 .storage) (.app0 (.root "price" rfl)))))) (.num 0)

/-- `(price != 0 <==> opened == 1) && opened <= 1` -/
abbrev bareInv {Γ : Ctx} {Δ : GCtx} : GSpec FixedPrice Fields Γ Δ :=
  .and (.and (.imp (.not priceIsZero) (.eq (.var opened) (.num 1)))
    (.imp (.eq (.var opened) (.num 1)) (.not priceIsZero))) (.le (.var opened) (.num 1))

/-- `0 <= opened && (price != 0 <==> opened == 1) && opened <= 1` -/
abbrev inv {Γ : Ctx} {Δ : GCtx} : GSpec FixedPrice Fields Γ Δ :=
  .and (.le (.num 0) (.var opened)) bareInv

/-- `inv`, of the price `x` and `opened == n`. -/
abbrev Inv (x n : Int) : Prop := 0 ≤ n ∧ (x ≠ 0 ↔ n = 1) ∧ n ≤ 1

/-- `bareInv`, read in the storage and the ghost field. -/
theorem bareInv_sat {Γ : Ctx} {Δ : GCtx} (σ : State FixedPrice Γ) (g : GSt Fields Δ) :
    (bareInv (Γ := Γ) (Δ := Δ)).sat σ g ↔
      (priceOf σ.storage ≠ 0 ↔ g.fields.1 = (1 : Int)) ∧ g.fields.1 ≤ (1 : Int) := by
  have e : toInt (p := .uint)
      (((σ.storage.find priceAt).map SVal.view).getD (PrimTy.dflt .uint)) = priceOf σ.storage := by
    unfold priceOf readWord
    rcases σ.storage.find priceAt with _ | ⟨⟨_⟩⟩ <;> rfl
  rw [← e]
  exact ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩⟩

/-- `inv`, read in the storage and the ghost field. -/
theorem inv_sat {Γ : Ctx} {Δ : GCtx} (σ : State FixedPrice Γ) (g : GSt Fields Δ) :
    (inv (Γ := Γ) (Δ := Δ)).sat σ g ↔ Inv (priceOf σ.storage) g.fields.1 :=
  and_congr Iff.rfl (bareInv_sat σ g)

/-- **`open` keeps the invariant**, from every runtime and every ghost state:
a run that ends ends in it, and none panics. -/
theorem open_keeps (σ : State FixedPrice [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp inv dl{ ghostRun[.box] (callOf "open" openBody) ; inv }).sat σ g := by
  intro hi
  have hi := (inv_sat σ g).mp hi
  show Modality.box.afterRunTR _ ((callOf "open" openBody).run σ g)
  rcases open_run σ g with ⟨h, -⟩ | ⟨o, h, h₀, h₁, hs, hg⟩
  · rw [h]; exact ⟨trivial, nofun⟩
  · have step : ∀ {n x y : Int}, Inv x n → x = 0 → y ≠ 0 → Inv y (n + 1) := by omega
    rw [h]
    exact ⟨(inv_sat _ _).mpr (by rw [hs, hg]; exact step hi h₀ h₁), nofun⟩

/-- **`buy` keeps the invariant**, likewise. -/
theorem buy_keeps (σ : State FixedPrice [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp inv dl{ ghostRun[.box] (callOf "buy" buyBody) ; inv }).sat σ g := by
  intro hi
  show Modality.box.afterRunTR _ ((callOf "buy" buyBody).run σ g)
  rcases buy_run σ g with h | ⟨o, h, -, -, hs, hg⟩
  · rw [h]; exact ⟨trivial, nofun⟩
  · rw [h]
    exact ⟨(inv_sat _ _).mpr (by rw [hs, hg]; exact (inv_sat σ g).mp hi), nofun⟩

/-- A state of a call `f(x)` on the storage `s`. -/
private def calling {C : Contract} (s : Storage C) (x : Word) : State C [.val .uint] :=
  ((State.init C).withStorage s).push (t := .val .uint) x

/-- Without `0 <= opened` the invariant is not kept: from `price == 0` and
`opened == -1`, `open(1)` sets the price at `opened == 0`. -/
theorem bare_not_inductive : ∃ (σ : State FixedPrice [.val .uint]) (g : GSt Fields []),
    bareInv.sat σ g ∧ ¬ (dl{ ghostRun[.box] (callOf "open" openBody) ; bareInv }).sat σ g := by
  refine ⟨calling (Storage.init _) ⟨1, rfl⟩, ⟨((-1 : Int), ()), ()⟩, (bareInv_sat _ _).mpr ?_,
    fun h => ?_⟩
  · exact ⟨⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩, by decide⟩
  · change Modality.box.afterRunTR _ ((callOf "open" openBody).run _ _) at h
    rcases open_run (calling (Storage.init _) ⟨1, rfl⟩) ⟨((-1 : Int), ()), ()⟩ with
      ⟨-, hr⟩ | ⟨o, hr, -, -, hs, hg⟩
    · exact hr ⟨rfl, by decide⟩
    · rw [hr] at h
      exact absurd (((bareInv_sat _ _).mp h.1).1.mp (by rw [hs]; decide)) (by rw [hg]; decide)

/-! ## Sequences of calls -/

/-- A call with its argument; `close()` is one of the control only. -/
inductive Call where
  | «open» (p : Word)
  | buy (v : Word)
  | close

/-- Is it a call of `open`? -/
def Call.isOpen : Call → Bool
  | .open _ => true | _ => false

/-- The number of calls of `open` in a sequence. -/
abbrev opens (l : List Call) : Nat := l.countP Call.isOpen

/-- A finite sequence of calls, first call first, each a `step`. -/
inductive Calls {S : Type} (step : Call → S → S → Prop) : S → List Call → S → Prop where
  | nil (s : S) : Calls step s [] s
  | cons {s t u : S} {c : Call} {l : List Call} (h : step c s t) (r : Calls step t l u) :
      Calls step s (c :: l) u

/-- A sequence splits where its list of calls does. -/
theorem Calls.split {S : Type} {step : Call → S → S → Prop} {l' : List Call} {u : S} :
    {l : List Call} → {s : S} → Calls step s (l ++ l') u →
      ∃ t, Calls step s l t ∧ Calls step t l' u
  | [], s, h => ⟨s, .nil s, h⟩
  | _ :: _, _, .cons h r => let ⟨t, a, b⟩ := r.split; ⟨t, .cons h a, b⟩

/-- `P` returns on the storage `s`, called with locals that `args` admits,
from any sender and with any other state, and leaves the storage `t`. -/
def Returns {C : Contract} {Γ : Ctx} (P : Prog C Γ Γ) (args : State C Γ → Prop)
    (s t : Storage C) : Prop :=
  ∃ σ : State C Γ, σ.storage = s ∧ args σ ∧ ∃ o, Prog.run σ P = .ok o ∧ o.st.storage = t

/-- A returning call of the contract. -/
def Step : Call → Storage FixedPrice → Storage FixedPrice → Prop
  | .open p => Returns plainOpen (·.env.1 = p)
  | .buy v => Returns plainBuy (·.env.1 = v)
  | .close => fun _ _ => False

/-- A storage with the ghost fields. -/
abbrev Ghosted : Type := Storage FixedPrice × GSt Fields []

/-- A returning call of an annotated function. -/
def GReturns (P : GProg FixedPrice Fields [.val .uint] [] [.val .uint] []) (x : Word)
    (s t : Ghosted) : Prop :=
  ∃ σ : State FixedPrice [.val .uint], σ.storage = s.1 ∧ σ.env.1 = x ∧
    ∃ o, P.run σ s.2 = .ok o ∧ (o.1.st.storage, o.2) = t

/-- A returning call of the annotated contract. -/
def GStep : Call → Ghosted → Ghosted → Prop
  | .open p => GReturns (callOf "open" openBody) p
  | .buy v => GReturns (callOf "buy" buyBody) v
  | .close => fun _ _ => False

/-- **Erasure, read backwards**: a returning call is one of the annotated
function, from every ghost state. -/
private theorem annotate {P : GProg FixedPrice Fields [.val .uint] [] [.val .uint] []} {x : Word}
    {s t : Storage FixedPrice} (h : Returns P.erase (·.env.1 = x) s t) (g : GSt Fields []) :
    ∃ g', GReturns P x (s, g) (t, g') := by
  obtain ⟨σ, hs, hx, o, hr, ht⟩ := h
  obtain ⟨p, hp, e⟩ := tmap_ok_inv ((P.run_erase σ g).trans hr)
  exact ⟨p.2, σ, hs, hx, p, hp, by rw [e, ht]⟩

/-- Every sequence of returning calls is one of the annotated contract. -/
theorem ghosted {s t : Storage FixedPrice} {l : List Call} (h : Calls Step s l t)
    (g : GSt Fields []) : ∃ g', Calls GStep (s, g) l (t, g') := by
  induction h generalizing g with
  | nil s => exact ⟨g, .nil _⟩
  | @cons _ _ _ c _ h _ ih =>
    obtain ⟨g₁, h₁⟩ : ∃ g₁, GStep c _ (_, g₁) := by
      cases c with
      | «open» p => exact annotate (P := callOf "open" openBody) h g
      | buy v => exact annotate (P := callOf "buy" buyBody) h g
      | close => exact h.elim
    exact (ih g₁).imp fun _ => .cons h₁

/-- A call that keeps `inv` keeps it as a step. -/
private theorem keeps_inv {P : GProg FixedPrice Fields [.val .uint] [] [.val .uint] []}
    (hk : ∀ σ g, (GSpec.imp inv dl{ ghostRun[.box] P ; inv }).sat σ g) {x : Word} {s t : Ghosted}
    (h : GReturns P x s t) (hi : Inv (priceOf s.1) s.2.fields.1) :
    Inv (priceOf t.1) t.2.fields.1 := by
  obtain ⟨σ, hs, -, o, hr, rfl⟩ := h
  have hb : Modality.box.afterRunTR _ (P.run σ s.2) :=
    hk σ s.2 ((inv_sat σ s.2).mpr (by rw [hs]; exact hi))
  rw [hr] at hb
  exact (inv_sat _ _).mp hb.1

/-- **The invariant holds after every sequence of returning calls** from a
state in which it holds. -/
theorem calls_inv {s t : Ghosted} {l : List Call} (h : Calls GStep s l t)
    (hi : Inv (priceOf s.1) s.2.fields.1) : Inv (priceOf t.1) t.2.fields.1 := by
  induction h with
  | nil => exact hi
  | @cons _ _ _ c _ h _ ih =>
    refine ih ?_
    cases c with
    | «open» => exact keeps_inv open_keeps h hi
    | buy => exact keeps_inv buy_keeps h hi
    | close => exact h.elim

/-- `open` as a step. -/
private theorem open_step {p : Word} {s t : Ghosted} (h : GStep (.open p) s t) :
    priceOf s.1 = 0 ∧ t.2.fields.1 = s.2.fields.1 + 1 := by
  obtain ⟨σ, hs, -, o, hr, rfl⟩ := h
  rcases open_run σ s.2 with ⟨e, -⟩ | ⟨_, e, h₀, -, -, h₁⟩ <;> cases hr.symm.trans e
  exact ⟨hs ▸ h₀, h₁⟩

/-- `buy` as a step. -/
private theorem buy_step {v : Word} {s t : Ghosted} (h : GStep (.buy v) s t) :
    priceOf s.1 ≠ 0 ∧ t.1 = s.1 ∧ t.2.fields = s.2.fields := by
  obtain ⟨σ, hs, -, o, hr, rfl⟩ := h
  rcases buy_run σ s.2 with e | ⟨_, e, h₀, -, h₁, h₂⟩ <;> cases hr.symm.trans e
  exact ⟨hs ▸ h₀, h₁.trans hs, h₂⟩

/-- `opened` counts the calls of `open`. -/
theorem opened_counts {s t : Ghosted} {l : List Call} (h : Calls GStep s l t) :
    t.2.fields.1 = s.2.fields.1 + (opens l : Int) := by
  induction h with
  | nil => exact (Int.add_zero _).symm
  | @cons _ _ _ c l h _ ih =>
    cases c with
    | «open» p =>
      have add : ∀ (a : Int) (n : Nat), a + 1 + n = a + (n + 1 : Nat) := by omega
      have e : opens (.open p :: l) = opens l + 1 := List.countP_cons_of_pos rfl
      rw [ih, (open_step h).2, e]; exact add _ _
    | buy v =>
      have e : opens (.buy v :: l) = opens l := List.countP_cons_of_neg Bool.false_ne_true
      rw [ih, (buy_step h).2.2, e]
    | close => exact h.elim

/-- The deployed contract: the empty storage and `opened == 0`. -/
def deployed : Ghosted := (Storage.init FixedPrice, ⟨((0 : Int), ()), ()⟩)

/-- **The invariant**: after every sequence of returning calls from the empty
storage and `opened == 0`, `price` is not 0 exactly when `opened` is 1, and
`opened` is at most 1. -/
theorem reached_inv {t : Ghosted} {l : List Call} (h : Calls GStep deployed l t) :
    (priceOf t.1 ≠ 0 ↔ t.2.fields.1 = (1 : Int)) ∧ t.2.fields.1 ≤ (1 : Int) :=
  (calls_inv h ⟨by decide, ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩, by decide⟩).2

/-! ## The contract without ghost code -/

/-- The invariant without its ghost variable: `price` is set exactly when
`open` was called, which was at most once. -/
theorem price_opens {t : Storage FixedPrice} {l : List Call}
    (h : Calls Step (Storage.init _) l t) : (priceOf t ≠ 0 ↔ opens l = 1) ∧ opens l ≤ 1 := by
  obtain ⟨g, h⟩ := ghosted h deployed.2
  have count : ∀ {x a : Int} {n : Nat}, (x ≠ 0 ↔ a = 1) ∧ a ≤ 1 → a = 0 + n →
      (x ≠ 0 ↔ n = 1) ∧ n ≤ 1 := by omega
  exact count (reached_inv h) (opened_counts h)

/-- `open` occurs at most once, and before every `buy`: one before it, none
after it. -/
def OpenFirst (l : List Call) : Prop :=
  opens l ≤ 1 ∧ ∀ l₁ v l₂, l = l₁ ++ .buy v :: l₂ → opens l₁ = 1 ∧ opens l₂ = 0

/-- **In every finite sequence of returning calls from the empty storage,
`open` occurs at most once, and before every `buy`.** -/
theorem open_first {t : Storage FixedPrice} {l : List Call}
    (h : Calls Step (Storage.init _) l t) : OpenFirst l := by
  refine ⟨(price_opens h).2, ?_⟩
  rintro l₁ v l₂ rfl
  have hl := (price_opens h).2
  have e : opens (l₁ ++ .buy v :: l₂) = opens l₁ + opens l₂ :=
    List.countP_append.trans (congrArg (_ + ·) (List.countP_cons_of_neg Bool.false_ne_true))
  obtain ⟨s, h₁, h₂⟩ := h.split
  cases h₂ with
  | cons hb _ =>
    obtain ⟨_, hb⟩ := annotate (P := callOf "buy" buyBody) hb deployed.2
    have h₁ := (price_opens h₁).1.mp (buy_step (v := v) hb).1
    exact ⟨h₁, by omega⟩

/-- No returning call changes a price that is set. -/
private theorem ghosted_kept {s t : Ghosted} {l : List Call} (h : Calls GStep s l t)
    (hp : priceOf s.1 ≠ 0) : priceOf t.1 = priceOf s.1 := by
  induction h with
  | nil => rfl
  | @cons _ _ _ c _ h _ ih =>
    cases c with
    | «open» => exact absurd (open_step h).1 hp
    | buy => rw [← (buy_step h).2.1] at hp ⊢; exact ih hp
    | close => exact h.elim

/-- **`price` does not change after `open`**: whatever calls return after a
sequence with an `open` in it. -/
theorem price_fixed {s t : Storage FixedPrice} {l l' : List Call} {p : Word}
    (h : Calls Step (Storage.init _) l s) (ho : .open p ∈ l) (h' : Calls Step s l' t) :
    priceOf t = priceOf s := by
  have hi := price_opens h
  have : 0 < opens l := List.countP_pos_iff.mpr ⟨_, ho, rfl⟩
  obtain ⟨_, h'⟩ := ghosted h' deployed.2
  exact ghosted_kept h' (hi.1.mpr (by omega))

/-- The storage `P` leaves, called in `σ`. -/
private def after {C : Contract} {Γ : Ctx} (P : Prog C Γ Γ) (σ : State C Γ) : Storage C :=
  ((Prog.run σ P).toOption.map (·.st.storage)).getD σ.storage

private theorem returns_after {C : Contract} {Γ : Ctx} {P : Prog C Γ Γ} {σ : State C Γ}
    {args : State C Γ → Prop} (ha : args σ) (h : (Prog.run σ P).toOption.isSome = true) :
    Returns P args σ.storage (after P σ) := by
  unfold after
  cases hr : Prog.run σ P with
  | error e => rw [hr] at h; exact nomatch h
  | ok o => exact ⟨σ, rfl, ha, o, hr, rfl⟩

/-- The contract does run: `open(5); buy(5);` returns from the empty storage. -/
example : ∃ t, Calls Step (Storage.init _) [.open ⟨5, rfl⟩, .buy ⟨5, rfl⟩] t :=
  let s₁ := after plainOpen (calling (Storage.init _) ⟨5, rfl⟩)
  ⟨_, .cons (t := s₁) (returns_after (σ := calling _ ⟨5, rfl⟩) rfl (by decide +kernel))
    (.cons (returns_after (σ := calling s₁ ⟨5, rfl⟩) rfl (by decide +kernel)) (.nil _))⟩

/-! ## Control: a price that can be closed -/

/-- `FixedPrice` with a `close` that sets `price` back to 0. -/
def Reopening : Contract := contract!{
  uint price;
  function «open»(uint p) public { require(price == 0); require(p != 0); price = p; }
  function buy(uint v) public { require(price != 0); require(v >= price); }
  function close() public { price = 0; }
}

/-- A returning call of the control. -/
def Reopening.Step : Call → Storage Reopening → Storage Reopening → Prop
  | .open p => Returns (Γ := [.val .uint]) sumCall[Reopening]{ «open» } (·.env.1 = p)
  | .buy v => Returns (Γ := [.val .uint]) sumCall[Reopening]{ buy } (·.env.1 = v)
  | .close => Returns (Γ := []) sumCall[Reopening]{ close } fun _ => True

/-- `open(5); buy(5); close(); open(3);` -/
def reopened : List Call := [.open ⟨5, rfl⟩, .buy ⟨5, rfl⟩, .close, .open ⟨3, rfl⟩]

/-- **With `close` the order is lost**: from the empty storage the calls of
`reopened` all return, and both halves of `OpenFirst` fail: `open` occurs
twice, and once after the `buy`. -/
theorem reopens : (∃ t, Calls Reopening.Step (Storage.init _) reopened t) ∧
    opens reopened = 2 ∧ (∃ l₁ v l₂, reopened = l₁ ++ .buy v :: l₂ ∧ opens l₂ = 1) ∧
    ¬ OpenFirst reopened := by
  let s₁ := after sumCall[Reopening]{ «open» } (calling (Storage.init _) ⟨5, rfl⟩)
  let s₂ := after sumCall[Reopening]{ buy } (calling s₁ ⟨5, rfl⟩)
  let s₃ := after sumCall[Reopening]{ close } ((State.init _).withStorage s₂)
  refine ⟨⟨_, .cons (t := s₁) (returns_after (σ := calling _ ⟨5, rfl⟩) rfl (by decide +kernel))
    (.cons (t := s₂) (returns_after (σ := calling s₁ ⟨5, rfl⟩) rfl (by decide +kernel))
      (.cons (t := s₃) (returns_after (σ := (State.init _).withStorage s₂) trivial
        (by decide +kernel)) (.cons (returns_after (σ := calling s₃ ⟨3, rfl⟩) rfl
          (by decide +kernel)) (.nil _))))⟩, rfl, ⟨[_], _, _, rfl, rfl⟩, ?_⟩
  exact fun h => absurd h.1 (by decide)

/-- info: 'Solidity.Examples.GhostState.CallOrder.reached_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reached_inv
/-- info: 'Solidity.Examples.GhostState.CallOrder.open_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_first
/-- info: 'Solidity.Examples.GhostState.CallOrder.price_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms price_fixed
/-- info: 'Solidity.Examples.GhostState.CallOrder.reopens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reopens

end Solidity.Examples.GhostState.CallOrder
