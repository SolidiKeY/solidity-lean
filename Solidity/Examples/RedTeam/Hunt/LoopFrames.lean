import Solidity.Calculus.LoopFrames.Run
import Solidity.Calculus.SoundLoops
import Solidity.Calculus.Surface
import Solidity.Syntax.Splice

/-!
# Loop-frame hunt: a write that the frame misses

**Result: no unsound frame was found**, in either of the two frames that a loop has.

* **The computed frame** (`Prog.fineFrame`, `Calculus/LoopFrames/Footprint.lean`) names locations.
  `computed_sound` and `admitted_sound` rule out a counterexample for every contract, condition,
  body and start state: a run that ends keeps (`Keeps`) all that the frame does not name. No rule
  of the calculus reads this frame yet.
* **The frame of the invariant rules** (`Prog.frame`, `Calculus/Blocks.lean`) names state
  variables, or gives up the whole storage (`some (_, none)`), or refuses the invariant
  (`none`, `rule_refuses`). `rule_sound` says that what the rules take as kept is kept.

These theorems cover memory too, which the programs below leave alone, and speak of runs that end.
`Examples/LoopFrames/Footprints.lean` has checks of the same kind on bodies in the core syntax.

Each section below attacks one point, on programs in Solidity syntax. `Harmless F` says that `F` is
the computed frame and is sound; `Wrong F` that the check refuses the tempting smaller frame `F` and
that a run of that very loop really changes something outside `F`, so the attack is not vacuous.

| Attack | Computed frame | Refused smaller frame |
|---|---|---|
| 1. Local index the body changes | `LocalIndex.frame`, `copied_frame`: `[*]` | `entry_wrong`, `copied_wrong` |
| 2. Index read from storage the loop writes | `StoredIndex.frame`: `[*]` | `entry_wrong` |
| 3. Alias rebound in the body | `Rebound.after_refused`, `second_refused`: none; `before_frame`: the new place | `after_wrong`, `second_wrong`, `before_wrong` |
| 4. `push`, `pop`, `delete` | `Resized.push_frame`, `pop_frame`, `delete_frame`: the whole array; `refused`: none | `push_wrong`, `pop_wrong`, `delete_wrong` |
| 5. Branch, internal call, nested loop | `Inner.branch_frame`, `call_frame`, `nested_frame`, `deep_frame` | `branch_wrong`, `call_wrong`; `nested_refused` with a `#guard` run |
| 6. Condition or update | `Header.condition_frame`, `call_frame`, `update_frame` | `condition_wrong`, `call_wrong`, `update_wrong` |
| 7. Keys equal only at run time | `EqualKeys.frame`, `not_apart` | no candidate; `other_changes`: the loop writes `balances[i]` |

In these programs the elaborator moves the write of a condition or an update into the body (6).
A condition of the scoped syntax is a value (`Val`), which cannot write.
-/

namespace Solidity.HuntLoopFrames

open Solidity.LoopFrames
open Semantics (Selector)
open Theory (diverges)

/-! ## No loop has an unsound frame -/

section General

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- **A computed frame is sound**: whatever the loop's condition and body, a run that returns `.ok`
changes only places of the frame, and only the locals the body is said to write. -/
theorem computed_sound (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    {F : LoopFrame C Γ} (hF : body.fineFrame = some F) {σ : State C Γ} {o : Out C σ.H Γ}
    (h : Stmt.run σ (.loop a c body) = .ok o) :
    Keeps σ F σ o.st ∧ TLocAgree 0 (Prog.writesAt 0 body) σ.env o.st.env := by
  obtain ⟨hk, hl⟩ := Stmt.run_foot (.loop a c body)
    (show Stmt.foot _ AEnv.start = some F from hF) (Rep.start σ) (.refl σ) h
  exact ⟨hk, hl 0⟩

/-- **So is every frame the footprint check admits.** -/
theorem admitted_sound (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    {F : LoopFrame C Γ} (hF : body.admits F = true) {σ : State C Γ} {o : Out C σ.H Γ}
    (h : Stmt.run σ (.loop a c body) = .ok o) : Keeps σ F σ o.st := by
  unfold Prog.admits at hF
  split at hF
  · rename_i hG
    exact (computed_sound a c body hG h).1.of_covers hF
  · cases hF

/-- What the invariant rules take as kept, with the frame `(xs, hv)`: memory, the transaction and
what else `TGFrame` lists, the roots outside `hv` (no root for `none`), the locals not in `xs`. -/
def RuleKeeps (xs : List ((t : LTy) × Idx Γ t)) (hv : Option (List Name))
    (σ τ : State C Γ) : Prop :=
  (∃ μ, TGFrame μ σ τ) ∧ FrameKeeps hv σ τ ∧ ∀ t (i : Idx Γ t),
    (⟨t, i⟩ : (t : LTy) × Idx Γ t) ∉ xs → HEq (TEnv.get i τ.env) (TEnv.get i σ.env)

/-- **The frame of the invariant rules is sound.** -/
theorem rule_sound (a : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    {xs : List ((t : LTy) × Idx Γ t)} {hv : Option (List Name)} (hf : body.frame = some (xs, hv))
    {σ : State C Γ} {o : Out C σ.H Γ} (h : Stmt.run σ (.loop a c body) = .ok o) :
    RuleKeeps xs hv σ o.st := by
  obtain ⟨μ, hw⟩ := Prog.frame_within hf
  rw [Stmt.run_loop] at h
  suffices h' : TGFrame μ σ o.st ∧ FrameKeeps hv σ o.st ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env o.st.env from
    ⟨⟨μ, h'.1⟩, h'.2.1, fun t i hi => h'.2.2 t i (Nat.zero_le _)
      fun hm => hi ((Prog.frame_some hf).2 t i hm)⟩
  refine TLoop.run_induct
    (P := fun x : Out C σ.H Γ => TGFrame μ σ x.st ∧ FrameKeeps hv σ x.st ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env x.st.env)
    (Q := fun r => ∀ o, r = .ok o → TGFrame μ σ o.st ∧ FrameKeeps hv σ o.st ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env o.st.env)
    ⟨.refl σ, .refl hv σ, .refl _⟩ (fun x hx => ?_) (fun _ h => nomatch h) o h
  unfold TLoop.step
  dsimp only
  cases c.evalT x.st with
  | error => exact fun _ h => nomatch h
  | ok v =>
    cases v with
    | false => intro _ h; cases h; exact hx
    | true =>
      dsimp only
      cases hb : Prog.run x.st body with
      | error => exact fun _ h => nomatch h
      | ok o' =>
        obtain ⟨hg, hl⟩ := Prog.run_frame body hw 0 hb
        exact ⟨hx.1.trans (hg.withEnv _), hx.2.1.trans (Prog.frame_keeps hf hb), hx.2.2.trans hl⟩

/-- Without a frame, the invariant rules close the goal to `false` (`whileClose`). -/
theorem rule_refuses (k : Nat) (m : Modality) (I : Val C Γ .bool) (dec : Option (Val C Γ .uint))
    (brk : Bool) (qs : List (LoopQ C Γ)) (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (hf : body.frame = none) : loopStep k m (.inv I dec brk qs) c body = .done false := by
  simp only [loopStep, hf]

end General

/-! ## Finding a write that a frame misses -/

section Missed

variable {C : Contract} {Γ : Ctx} {σ : State C Γ}

/-- The labels the steps take; `none` with a `[*]`. -/
def labels? (σ : State C Γ) : List (FStep C Γ) → Option (List Selector)
  | [] => some []
  | .any :: _ => none
  | .field f :: p => (labels? σ p).map (.field f :: ·)
  | .key v :: p => (labels? σ p).map (.key ⟨_, v.evalT σ⟩ :: ·)
  | .idx v :: p => (labels? σ p).map (.idx (v.evalT σ) :: ·)

/-- The one place of a location without `[*]`. -/
def place? (σ : State C Γ) {T : Ty} (l : FLoc C Γ T) : Option (List Selector) :=
  match l.base with
  | .root r => (labels? σ l.steps).map ([.root r] ++ ·)
  | .alias (R := R) i => (TEnv.get i σ.env : Option (SRef C (.ref R))).bind fun r =>
    (labels? σ l.steps).map (r.labels ++ ·)

theorem labels?_only : {p : List (FStep C Γ)} → {s t : List Selector} →
    labels? σ p = some t → StepsAre σ p s → s = t
  | [], [], _, h, _ => by cases h; rfl
  | [], _ :: _, _, _, hs => hs.elim
  | _ :: _, [], _, _, hs => hs.elim
  | a :: p, x :: s, t, h, ⟨hx, hs⟩ => by
    cases a <;> simp only [labels?, Option.map_eq_some_iff, reduceCtorEq] at h <;>
      obtain ⟨u, hu, rfl⟩ := h <;> rw [labels?_only hu hs, show x = _ from hx]

/-- Where `place?` gives a place, it is the only place of the location. -/
theorem place?_only {T : Ty} {l : FLoc C Γ T} {p q : List Selector} (h : place? σ l = some p)
    (hq : l.At σ q) : q = p := by
  obtain ⟨b, s, hb, hs, rfl⟩ := hq
  unfold place? at h
  split at h <;> rename_i hl <;> rw [hl] at hb
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [labels?_only hu hs, show b = _ from hb]
  · obtain ⟨r, hr, rfl⟩ := hb
    rw [hr] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [labels?_only hu hs]

/-- `q` is outside `F`, yet does not hold in `τ` what it holds in `σ`. -/
def missed (σ τ : State C Γ) (F : LoopFrame C Γ) {T : Ty} (q : SRef C T) : Bool :=
  (F.store.all fun l => (place? σ l.2).any (diverges · q.labels)) &&
    decide (τ.storage.find q ≠ σ.storage.find q)

/-- The length of the state variable `r` is outside `F`, yet changes. -/
def missedLen (σ τ : State C Γ) (F : LoopFrame C Γ) {E : Ty} (r : Name)
    (h : C.rootType r = some (.ref (.array E))) : Bool :=
  (F.store.all fun l => l.2.strictlyBelow (FLoc.root r h : FLoc C Γ (.ref (.array E)))) &&
    decide (τ.storage.len (.ofRoot r h) ≠ σ.storage.len (.ofRoot r h))

theorem not_keeps {τ : State C Γ} {F : LoopFrame C Γ} {T : Ty} {q : SRef C T}
    (h : missed σ τ F q = true) : ¬ Keeps σ F σ τ := by
  simp only [missed, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true,
    decide_eq_true_eq] at h
  rintro ⟨st, hp, e, rfl, hk, -⟩
  refine h.2 (hk.find q fun l hl p hp => ?_)
  obtain ⟨p', hp', hd⟩ := h.1 l hl
  rw [place?_only hp' hp]
  exact hd

theorem not_keeps_len {τ : State C Γ} {F : LoopFrame C Γ} {E : Ty} {r : Name}
    {hr : C.rootType r = some (.ref (.array E))}
    (h : missedLen σ τ F r hr = true) : ¬ Keeps σ F σ τ := by
  simp only [missedLen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rintro ⟨st, hp, e, rfl, hk, -⟩
  refine h.2 (hk.len _ fun l hl p hp => FLoc.strictlyBelow_sound (h.1 l hl) hp ?_)
  exact ⟨[.root r], [], rfl, trivial, CloseS.labels_ofRoot r hr⟩

/-- A loop, with the state `σ` that the statements before it leave. -/
structure Cut (C : Contract) where
  {Γ Γ₁ : Ctx}
  σ : TRes (State C Γ)
  a : LoopAnn C Γ
  c : Val C Γ .bool
  body : Prog C Γ Γ₁
/-- The first loop at the top level of `P`, run from `σ` to it. -/
def cut : {Γ Γ' : Ctx} → TRes (State C Γ) → Prog C Γ Γ' → Option (Cut C)
  | _, _, _, .nil => none
  | _, _, σ, .cons (.loop a c body) _ => some ⟨σ, a, c, body⟩
  | _, _, σ, .cons s P => cut (σ.bind fun σ => (s.run σ).map (·.st)) P
namespace Cut
/-- The loop. -/
abbrev loop (K : Cut C) : Stmt C K.Γ K.Γ := .loop K.a K.c K.body
/-- `t` holds of the state before the loop and of the one after at most `n` turns. -/
def test (K : Cut C) (n : Nat) (t : State C K.Γ → State C K.Γ → Bool) : Bool :=
  match K.σ with
  | .ok σ => match TLoop.iterN (fun o : Out C σ.H K.Γ => (Prog.run o.st K.body).map
        fun o' => ⟨o'.st.drop K.body.ext, o.ext.trans o'.ext⟩)
      (fun o => K.c.evalT o.st) n ⟨σ, List.prefix_refl _⟩ with
    | .inr (.ok o) => t σ o.st
    | _ => false
  | .error _ => false
theorem run_of_test {K : Cut C} {n : Nat} {t : State C K.Γ → State C K.Γ → Bool}
    (h : K.test n t = true) :
    ∃ (σ : State C K.Γ) (o : Out C σ.H K.Γ), Stmt.run σ K.loop = .ok o ∧ t σ o.st = true := by
  unfold test at h
  split at h
  · split at h
    · rename_i hi
      exact ⟨_, _, (Stmt.run_loop _ K.a K.c K.body).trans (TLoop.run_of_iterN hi), h⟩
    · cases h
  · cases h
/-- **`F` would be an unsound frame** of the loop, and the footprint check refuses it. -/
def Wrong (K : Cut C) (F : LoopFrame C K.Γ) : Prop :=
  K.body.admits F = false ∧
    ∃ (σ : State C K.Γ) (o : Out C σ.H K.Γ), Stmt.run σ K.loop = .ok o ∧ ¬ Keeps σ F σ o.st
theorem wrong {K : Cut C} {F : LoopFrame C K.Γ} (n : Nat) {T : Ty} (q : SRef C T)
    (ha : K.body.admits F = false) (h : K.test n (missed · · F q) = true) : K.Wrong F :=
  let ⟨σ, o, hr, h⟩ := run_of_test h; ⟨ha, σ, o, hr, not_keeps h⟩
theorem wrong_len {K : Cut C} {F : LoopFrame C K.Γ} (n : Nat) {E : Ty} {r : Name}
    (hr : C.rootType r = some (.ref (.array E))) (ha : K.body.admits F = false)
    (h : K.test n (missedLen · · F r hr) = true) : K.Wrong F :=
  let ⟨σ, o, hr, h⟩ := run_of_test h; ⟨ha, σ, o, hr, not_keeps_len h⟩
/-- **`F` is the computed frame** of the loop, and every run that ends stays in it. -/
def Harmless (K : Cut C) (F : LoopFrame C K.Γ) : Prop :=
  K.body.fineFrame = some F ∧
    ∀ (σ : State C K.Γ) (o : Out C σ.H K.Γ), Stmt.run σ K.loop = .ok o → Keeps σ F σ o.st
theorem harmless {K : Cut C} {F : LoopFrame C K.Γ} (h : K.body.fineFrame = some F) :
    K.Harmless F := ⟨h, fun _ _ hr => (computed_sound K.a K.c K.body h hr).1⟩
/-- What the invariant rules anonymise: the positions of the locals, and the roots (`none`: all of
the storage). -/
def rule (K : Cut C) : Option (List Nat × Option (List Name)) :=
  K.body.frame.map fun (xs, hv) => (xs.map (·.2.toNat), hv)
end Cut

end Missed

/-! ## The programs -/
def Ledger : Contract := contract!{
  struct Acc { uint balance; uint nonce; }
  mapping(uint => uint) balances;
  mapping(uint => Acc) accounts;
  uint[] values;
  Acc[] list;
  uint cursor;
  function next() internal returns (uint r) { cursor = cursor + 1; r = cursor; }
  function credit(Acc storage a, uint k) internal { a.balance = k; } }

/-- The first loop of `P`, from a fresh store. -/
abbrev firstLoop {Γ : Ctx} (P : Prog Ledger [] Γ)
    (h : (cut (.ok (State.init Ledger)) P).isSome = true := by rfl) : Cut Ledger :=
  (cut (.ok (State.init Ledger)) P).get h

abbrev accR : RefTy := .struct "Acc{balance:uint;nonce:uint}"

section Places

variable {Γ : Ctx}

abbrev balances (k : FKey Ledger Γ .uint) : (T : Ty) × FLoc Ledger Γ T :=
  ⟨.prim .uint, .index .map (.root "balances" rfl) k⟩
/-- `accounts[k].balance` -/
abbrev account (k : FKey Ledger Γ .uint) : (T : Ty) × FLoc Ledger Γ T :=
  ⟨.prim .uint, .field (.index .map (.root "accounts" rfl) k) "balance" rfl⟩
/-- `a.balance` -/
abbrev through (a : Idx Γ (.alias accR)) : (T : Ty) × FLoc Ledger Γ T :=
  ⟨.prim .uint, .field (.alias a) "balance" rfl⟩
abbrev cursor : (T : Ty) × FLoc Ledger Γ T := ⟨.prim .uint, .root "cursor" rfl⟩
abbrev values : (T : Ty) × FLoc Ledger Γ T :=
  ⟨.ref (.array (.prim .uint)), .root "values" rfl⟩
/-- `values[*]`, without the length -/
abbrev elements : (T : Ty) × FLoc Ledger Γ T :=
  ⟨.prim .uint, .index (.arr .dyn) (.root "values" rfl) .any⟩
end Places

/-- `balances[k]`, where it is stored. -/
def balanceAt (k : PrimTy.uint.Denote) : SRef Ledger (.prim .uint) :=
  (SRef.ofRoot "balances" rfl).index .map k

/-- `accounts[1].balance`, where it is stored. -/
def accountOne : SRef Ledger (.prim .uint) :=
  ((SRef.ofRoot "accounts" (T := .ref (.mapping .uint (.ref accR))) rfl).index .map
    ⟨1, rfl⟩).field (f := "balance") rfl

/-- `cursor`, where it is stored. -/
def cursorAt : SRef Ledger (.prim .uint) := .ofRoot "cursor" rfl

/-! ### 1. An index that is a local the body changes -/
namespace LocalIndex
def P := (sol[Ledger]{ uint n = 2; uint i = 0; while (i < n) { balances[i] = 7; i = i + 1; } } :
  Prog Ledger [] _)
abbrev K := firstLoop P
/-- The frame is `balances[*]`. -/
theorem frame : K.Harmless { store := [balances .any] } := Cut.harmless rfl
theorem rule : K.rule = some ([0], some ["balances"]) := by decide +kernel
/-- `balances[i]`, read where the loop starts, misses the second turn. -/
theorem entry_wrong : K.Wrong { store := [balances (.at (.local .here))] } :=
  Cut.wrong 3 (balanceAt ⟨1, rfl⟩) (by decide +kernel) (by decide +kernel)
/-- The index goes through a copy and an alias, both older than the change of `i`. -/
def Copied := (sol[Ledger]{ uint n = 2; uint i = 0;
  while (i < n) { uint k = i; Acc storage a = accounts[k]; i = i + 1; a.balance = 7; } } :
  Prog Ledger [] _)
theorem copied_frame : (firstLoop Copied).Harmless { store := [account .any] } := Cut.harmless rfl
theorem copied_wrong : (firstLoop Copied).Wrong { store := [account (.at (.local .here))] } :=
  Cut.wrong 3 accountOne (by decide +kernel) (by decide +kernel)
end LocalIndex
/-! ### 2. An index read from storage that the loop writes -/
namespace StoredIndex
def P := (sol[Ledger]{ uint n = 2;
  while (cursor < n) { balances[cursor] = 7; cursor = cursor + 1; } } : Prog Ledger [] _)
abbrev K := firstLoop P
/-- The frame is `balances[*], cursor`: a storage read is never a known index. -/
theorem frame : K.Harmless { store := [balances .any, cursor] } := Cut.harmless rfl
theorem rule : K.rule = some ([], some ["balances", "cursor"]) := by decide +kernel
/-- `balances[0]`, the entry `cursor` names where the loop starts, is not enough. -/
theorem entry_wrong : K.Wrong { store := [balances (.at (.lit 0 rfl)), cursor] } :=
  Cut.wrong 3 (balanceAt ⟨1, rfl⟩) (by decide +kernel) (by decide +kernel)
end StoredIndex
/-! ### 3. A storage alias rebound in the body -/
namespace Rebound
/-- Rebound after the write: the second turn writes `accounts[1]`. -/
def After := (sol[Ledger]{ uint n = 2; uint i = 0; Acc storage a = accounts[0];
  while (i < n) { a.balance = 7; a = accounts[1]; i = i + 1; } } : Prog Ledger [] _)
/-- No frame is computed, and the rules give up all of the storage. -/
theorem after_refused : (firstLoop After).body.fineFrame = none := rfl
theorem after_rule : (firstLoop After).rule = some ([0, 1], none) := by decide +kernel
theorem after_wrong : (firstLoop After).Wrong { store := [through .here] } :=
  Cut.wrong 3 accountOne (by decide +kernel) (by decide +kernel)
/-- `a` is bound to `b` in each turn, and `b` is rebound after the write. -/
def Second := (sol[Ledger]{ uint n = 2; uint i = 0;
  Acc storage b = accounts[0]; Acc storage a = accounts[0];
  while (i < n) { a = b; a.balance = 7; b = accounts[1]; i = i + 1; } } : Prog Ledger [] _)
theorem second_refused : (firstLoop Second).body.fineFrame = none := rfl
theorem second_wrong : (firstLoop Second).Wrong { store := [through (.there .here)] } :=
  Cut.wrong 3 accountOne (by decide +kernel) (by decide +kernel)
/-- Rebound before the write, to a place that has a name. -/
def Before := (sol[Ledger]{ bool go = true; Acc storage a = accounts[0];
  while (go) { a = accounts[1]; a.balance = 7; go = false; } } : Prog Ledger [] _)
theorem before_frame : (firstLoop Before).Harmless { store := [account (.at (.lit 1 rfl))] } :=
  Cut.harmless rfl
theorem before_wrong : (firstLoop Before).Wrong { store := [through .here] } :=
  Cut.wrong 2 accountOne (by decide +kernel) (by decide +kernel)
end Rebound
/-! ### 4. `push`, `pop` and `delete` of an array -/
namespace Resized
def Push := (sol[Ledger]{ uint n = 2; uint i = 0;
  while (i < n) { values.push(7); i = i + 1; } } : Prog Ledger [] _)
def Pop := (sol[Ledger]{ values.push(7); values.push(7); uint n = 0;
  while (values.length > n) { values.pop(); } } : Prog Ledger [] _)
def Delete := (sol[Ledger]{ values.push(7); uint n = 0;
  while (values.length > n) { delete values; } } : Prog Ledger [] _)
/-- Each frame is the whole array, its length included. -/
theorem push_frame : (firstLoop Push).Harmless { store := [values] } := Cut.harmless rfl
theorem pop_frame : (firstLoop Pop).Harmless { store := [values] } := Cut.harmless rfl
theorem delete_frame : (firstLoop Delete).Harmless { store := [values] } := Cut.harmless rfl
/-- The invariant rules have no frame for a `push` or a `pop`, so they refuse these loops
(`rule_refuses`); for the `delete` they anonymise the root. -/
theorem rules : (firstLoop Push).rule = none ∧ (firstLoop Pop).rule = none ∧
    (firstLoop Delete).rule = some ([], some ["values"]) := by decide +kernel
/-- `values[*]` misses the length. -/
theorem push_wrong : (firstLoop Push).Wrong { store := [elements] } :=
  Cut.wrong_len 3 (r := "values") rfl (by decide +kernel) (by decide +kernel)
theorem pop_wrong : (firstLoop Pop).Wrong { store := [elements] } :=
  Cut.wrong_len 3 (r := "values") rfl (by decide +kernel) (by decide +kernel)
theorem delete_wrong : (firstLoop Delete).Wrong { store := [elements] } :=
  Cut.wrong_len 3 (r := "values") rfl (by decide +kernel) (by decide +kernel)
/-- A `push()` that is written through at once, by an alias or an operator. -/
def Bound := (sol[Ledger]{ bool go = true;
  while (go) { Acc storage a = list.push(); a.balance = 7; go = false; } } : Prog Ledger [] _)
def Added := (sol[Ledger]{ bool go = true;
  while (go) { values.push() += 7; go = false; } } : Prog Ledger [] _)
theorem refused : (firstLoop Bound).body.fineFrame = none ∧
    (firstLoop Added).body.fineFrame = none := ⟨rfl, rfl⟩
theorem refused_rules : (firstLoop Bound).rule = none ∧
    (firstLoop Added).rule = none := by decide +kernel
end Resized
/-! ### 5. A write in a branch, an internal call or a nested loop -/
namespace Inner
def Branch := (sol[Ledger]{ uint n = 2; uint i = 0;
  while (i < n) { if (i == 0) { cursor = 1; } else { balances[1] = 7; } i = i + 1; } } :
  Prog Ledger [] _)
theorem branch_frame : (firstLoop Branch).Harmless
    { store := [cursor, balances (.at (.lit 1 rfl))] } := Cut.harmless rfl
theorem branch_rule : (firstLoop Branch).rule = some ([0], some ["cursor", "balances"]) := by
  decide +kernel
/-- The branch the first turn takes is not enough. -/
theorem branch_wrong : (firstLoop Branch).Wrong { store := [cursor] } :=
  Cut.wrong 3 (balanceAt ⟨1, rfl⟩) (by decide +kernel) (by decide +kernel)
/-- The callee writes through its parameter. -/
def Call := (sol[Ledger]{ uint n = 2; uint i = 0;
  while (i < n) { credit(accounts[i], 7); i = i + 1; } } : Prog Ledger [] _)
theorem call_frame : (firstLoop Call).Harmless { store := [account .any] } := Cut.harmless rfl
/-- The rules give up all of the storage: the write goes through an alias. -/
theorem call_rule : (firstLoop Call).rule = some ([0], none) := by decide +kernel
theorem call_wrong : (firstLoop Call).Wrong { store := [account (.at (.local .here))] } :=
  Cut.wrong 3 accountOne (by decide +kernel) (by decide +kernel)
/-- The inner loop changes the index of the outer one's write. -/
def Nested := (sol[Ledger]{ uint n = 1; uint i = 0; bool go = true;
  while (go) { while (i < n) { i = i + 1; } balances[i] = 7; go = false; } } : Prog Ledger [] _)

abbrev entry : LoopFrame Ledger (firstLoop Nested).Γ :=
  { store := [balances (.at (.local (.there .here)))] }
theorem nested_frame : (firstLoop Nested).Harmless { store := [balances .any] } := Cut.harmless rfl
theorem nested_rule : (firstLoop Nested).rule = some ([1, 0], some ["balances"]) := by
  decide +kernel
theorem nested_refused : (firstLoop Nested).body.admits entry = false := by decide +kernel

-- The compiled run writes `balances[1]`, outside `balances[i]`. The kernel does not run the inner
-- loop, so this is a check and not a theorem.
#guard (firstLoop Nested).test 2 (missed · · entry (balanceAt ⟨1, rfl⟩))
/-- The write itself is in the inner loop. -/
def Deep := (sol[Ledger]{ uint n = 2; uint i = 0;
  while (i < n) { uint j = 0; while (j < n) { balances[j] = 7; j = j + 1; } i = i + 1; } } :
  Prog Ledger [] _)
theorem deep_frame : (firstLoop Deep).Harmless { store := [balances .any] } := Cut.harmless rfl
end Inner
/-! ### 6. A write in the condition or the update -/
namespace Header
def Condition := (sol[Ledger]{ uint n = 2; while (cursor++ < n) { } } : Prog Ledger [] _)
def CallCondition := (sol[Ledger]{ uint n = 2; while (next() < n) { } } : Prog Ledger [] _)
def Update := (sol[Ledger]{ uint n = 2; uint i = 0;
  for (; i < n; balances[i++] = 7) { } } : Prog Ledger [] _)
theorem condition_frame : (firstLoop Condition).Harmless { store := [cursor] } := Cut.harmless rfl
theorem call_frame : (firstLoop CallCondition).Harmless { store := [cursor] } := Cut.harmless rfl
theorem update_frame : (firstLoop Update).Harmless { store := [balances .any] } := Cut.harmless rfl
theorem rules : (firstLoop Condition).rule = some ([0], some ["cursor"]) ∧
    (firstLoop CallCondition).rule = some ([0], some ["cursor"]) ∧
    (firstLoop Update).rule = some ([0], some ["balances"]) := by decide +kernel
/-- The written body is empty, but the empty frame is wrong. -/
theorem condition_wrong : (firstLoop Condition).Wrong {} :=
  Cut.wrong 4 cursorAt (by decide +kernel) (by decide +kernel)
theorem call_wrong : (firstLoop CallCondition).Wrong {} :=
  Cut.wrong 4 cursorAt (by decide +kernel) (by decide +kernel)
theorem update_wrong : (firstLoop Update).Wrong { store := [balances (.at (.local .here))] } :=
  Cut.wrong 4 (balanceAt ⟨1, rfl⟩) (by decide +kernel) (by decide +kernel)
end Header
/-! ### 7. Two mapping keys that are equal only at run time -/
namespace EqualKeys
def P := (sol[Ledger]{ bool go = true; uint i = 4; uint j = 4;
  while (go) { balances[j] = 7; go = false; } } : Prog Ledger [] _)
abbrev K := firstLoop P

abbrev i : Idx K.Γ (.val .uint) := .there .here
abbrev j : Idx K.Γ (.val .uint) := .here
theorem frame : K.Harmless { store := [balances (.at (.local j))] } := Cut.harmless rfl
theorem rule : K.rule = some ([2], some ["balances"]) := by decide +kernel
/-- `balances[i]` is not said to be unchanged: it is not apart from `balances[j]`. -/
theorem not_apart : (balances (Γ := K.Γ) (.at (.local j))).2.apart
    (balances (Γ := K.Γ) (.at (.local i))).2 = false := by decide +kernel
/-- **To call the two apart would be unsound**: the loop changes the place `balances[i]` names. -/
theorem other_changes : ∃ (σ : State Ledger K.Γ) (o : Out Ledger σ.H K.Γ),
    Stmt.run σ K.loop = .ok o ∧ ∃ q : SRef Ledger (.prim .uint),
      (balances (.at (.local i))).2.At σ q.labels ∧ o.st.storage.find q ≠ σ.storage.find q := by
  have h : K.test 2 (fun σ τ => decide
      (τ.storage.find (balanceAt (TEnv.get i σ.env)) ≠
        σ.storage.find (balanceAt (TEnv.get i σ.env)))) = true := by decide +kernel
  obtain ⟨σ, o, hr, h⟩ := Cut.run_of_test h
  refine ⟨σ, o, hr, _, ?_, of_decide_eq_true h⟩
  exact .index ⟨[.root "balances"], [], rfl, trivial, CloseS.labels_ofRoot _ _⟩
    fun v hv => by cases hv; rfl
end EqualKeys

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let own := env.constants.map₂.toList.filter fun (n, i) =>
    (`Solidity.HuntLoopFrames).isPrefixOf n && i matches .thmInfo _
  unless own.length ≥ 40 do throwError "only {own.length} theorems found"
  let (_, found) := ((own.forM fun (n, _) => CollectAxioms.collect n).run env).run {}
  unless found.axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {found.axioms}"

end Solidity.HuntLoopFrames
