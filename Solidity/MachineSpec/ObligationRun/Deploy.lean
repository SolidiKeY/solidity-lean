import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Pieces
import Solidity.Calculus.Deploy

/-!
# A valid constructor obligation holds of every successful deployment

`deployHolds : DeployHolds Ensured`: from `Proved C "constructor"` and a run
from `State.deploy C tx` that succeeds (`Runs`: some arguments meet the
preconditions `entry` keeps), every `ensures` clause holds in the
reading `Ensured`, and every invariant in a state that ends in the deployed
world. No invariant is assumed. It is one hypothesis of `machineLifetime_of`; the
goal `machineSpecs` stays open.

The obligation starts in any state and first applies its entry update, which
sets storage, ledger and balance to those of `State.deploy` (`deployUpd_lands`):
the storage is `Storage.init C`; the ledger is not added to but replaced, by one
entry of `msg.value` for `msg.sender` (at value `0` too, as in `State.deploy`);
the balance is `msg.value`. A snapshot `old` is the initial storage. The call
stands past the snapshots, and `Past.chain_run` runs it there as `entry` does.

An invariant stands among the postconditions, read past the parameters and the
snapshots. `satIn_of_reads`: it then holds, compiled alone as `stateFml` does, of
the same state without its locals (`SatIn`).
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract}

/-! ## An invariant reads the same past the locals of the obligation -/

/-- `h` keeps the newest local of every name `B` has. -/
private def Sees {B Γ : NCtx} (h : Thin B.ctx Γ.ctx) : Prop :=
  ∀ x r, B.findAny x = .ok r → Γ.findAny x = .ok ⟨r.1, r.2.wk h⟩

private theorem Sees.push {B Γ : NCtx} {h : Thin B.ctx Γ.ctx} (hs : Sees h) (x : Var) (t : LTy) :
    Sees (B := (x, t) :: B) (Γ := (x, t) :: Γ) h.keep := by
  intro y r hr
  simp only [NCtx.findAny] at hr ⊢
  split at hr <;> rename_i hy
  · cases hr; rw [if_pos hy]; rfl
  · obtain ⟨s, hB, hr⟩ := bind_ok hr
    cases hr; rw [if_neg hy, hs y s hB]; rfl

variable {B Γ : NCtx} {h : Thin B.ctx Γ.ctx} {k : SrtK}

/-- The term resolves in `Γ` to what it resolves to in `B`, weakened. -/
private structure Placed (h : Thin B.ctx Γ.ctx) (t : NTm C k) : Prop where
  resolve : t.resolve Γ = (t.resolve B).map fun r => ⟨r.1, r.2.wk h⟩
  check : ∀ s, t.check s Γ = (t.check s B).map (Tm.wk h)

/-- Splits a compilation that succeeded into the steps that did. -/
local macro "steps" h:ident : tactic => `(tactic|
  (try dsimp only at $h:ident) <;> (repeat' first
    | (cases $h:ident; done)
    | (obtain ⟨_, _, $h:ident⟩ := bind_ok $h)
    | split at $h:ident) <;> cases $h:ident)

private theorem widen_wk (text : String) (s' s : Srt) (x : Tm C B.ctx s') :
    NTm.widen text s' s (x.wk h) = (NTm.widen text s' s x).map (Tm.wk h) := by
  unfold NTm.widen
  split
  · rfl
  · split
    · rename_i e; cases e; rfl
    · split <;> rfl
  · rename_i no₁ no₂
    refine (NTm.widen.eq_3 text s' s (x.wk h)
      (fun _ e e' _ => by cases e; cases e'; exact no₁ x rfl rfl HEq.rfl)
      (fun _ _ _ _ e e' _ => by cases e; cases e'; exact no₂ _ _ _ x rfl rfl HEq.rfl)).trans ?_
    split
    · rename_i e; cases e; rfl
    · rfl

private theorem Placed.syn {t : NTm C k} (hc : t.checkAt? = none)
    (hr : t.resolve Γ = (t.resolve B).map fun r => ⟨r.1, r.2.wk h⟩) : Placed h t := by
  refine ⟨hr, fun s => ?_⟩
  simp only [NTm.check, hc, hr]
  cases t.resolve B
  · rfl
  · exact widen_wk ..

private theorem placed_app0 {s : Srt} (o : Op0 C s) (text : String) : Placed h (NTm.app0 o text) :=
  .syn rfl rfl

private theorem placed_num (n : Int) : Placed h (NTerm.num (C := C) n) := by
  refine ⟨?_, fun s => ?_⟩
  · simp only [NTerm.num]
    cases numLit (toString n) n (if n < 0 then .int else .uint) <;> rfl
  · simp only [NTm.check, NTerm.num]
    cases s with
    | val p => cases hn : numLit (toString n) n p <;> simp only [hn] <;> rfl
    | _ => rfl

private theorem placed_pv (hs : Sees h) {x : Var} {r} (hx : B.findAny x = .ok r) :
    Placed h (NTerm.pv (C := C) x) := by
  refine .syn rfl ?_
  simp only [NTerm.pv, NTm.pvV, hx, hs x r hx]
  obtain ⟨t, i⟩ := r
  cases t <;> rfl

/-- A ledger entry, and a difference of `int`s. -/
private theorem placed_net {x : NTerm C} (hx : Placed h x) : Placed h (NTerm.net x) ∧
    ∀ {y} (_ : Placed h y) (text : String), Placed h (NTm.app2 (.zbin .sub rfl) y x text) := by
  refine ⟨.syn rfl ?_, fun {y} hy text => .syn rfl ?_⟩
  · simp only [NTerm.net, NTm.app1, NTm.syn, hx.check]
    cases x.check (.val .uint) B <;> rfl
  · simp only [NTm.app2, NTm.syn, hx.check, hy.check]
    cases y.check .kint B <;> cases x.check .kint B <;> rfl

private theorem Placed.resolveV {t : NTerm C} (ht : Placed h t) :
    t.resolveV Γ = (t.resolveV B).map fun r => ⟨r.1, r.2.wk h⟩ := by
  simp only [NTm.resolveV, ht.resolve]
  rcases t.resolve B with _ | ⟨_ | _, x⟩ <;> rfl

private theorem Placed.pair {a b : NTerm C} (ha : Placed h a) (hb : Placed h b) :
    NTm.resolvePairV a b Γ =
      (NTm.resolvePairV a b B).map fun r => ⟨r.1, r.2.1.wk h, r.2.2.wk h⟩ := by
  unfold NTm.resolvePairV
  rw [ha.resolveV, hb.resolveV, hb.resolve]
  simp only [ha.check, hb.check]
  split
  · rcases b.resolveV B with _ | ⟨v, y⟩
    · rfl
    · show (Except.map _ (a.check v.srt B) >>= _) = Except.map _ (a.check v.srt B >>= _)
      cases a.check v.srt B <;> rfl
  · rcases a.resolveV B with _ | ⟨v, x⟩
    · rfl
    · split
      · show (Except.map _ (b.check v.srt B) >>= _) = Except.map _ (b.check v.srt B >>= _)
        cases b.check v.srt B <;> rfl
      · rcases b.resolve B with _ | ⟨q, y⟩
        · rfl
        · rcases v with (_ | _ | _) | _ <;> cases q
          all_goals first
            | rfl
            | (show (NTm.widen b.text _ _ (y.wk h) >>= _) =
                Except.map _ (NTm.widen b.text _ _ y >>= _)
               rw [widen_wk]
               generalize NTm.widen b.text _ _ y = z
               cases z <;> rfl)

private theorem placed_binop (op : BinOp) {a b : NTerm C} (ha : Placed h a) (hb : Placed h b) :
    Placed h (NTerm.binop op a b) := by
  refine .syn rfl ?_
  simp only [NTerm.binop, ha.pair hb]
  rcases NTm.resolvePairV a b B with _ | ⟨p | _, x, y⟩
  · rfl
  · by_cases a : op.accepts p = true <;>
      simp only [bind, Except.bind, Except.map, a] <;> rfl
  · by_cases a : op.zArith = true <;> by_cases c : op.zCmp = true <;>
      simp only [bind, Except.bind, Except.map, a, c] <;> rfl

private theorem placed_unop (op : UnOp) {a : NTerm C} (ha : Placed h a) :
    Placed h (NTerm.unop op a) := by
  refine .syn rfl ?_
  simp only [NTerm.unop, NTm.syn, NTm.resolveVal, ha.resolve]
  rcases a.resolve B with _ | ⟨_ | _, x⟩ <;> try rfl
  rename_i p
  show (if h : op.accepts p = true then _ else _) =
    Except.map _ (if h : op.accepts p = true then _ else _)
  split <;> rfl

private theorem placed_root (r : Name) : Placed h (NPTerm.root (C := C) r) := by
  refine .syn rfl ?_
  simp only [NPTerm.root, NTm.syn]
  split <;> rfl

/-- A read, a length, a member and an entry of a path. -/
private theorem placed_path {p : NPTerm C} (hp : Placed h p) :
    Placed h (NTerm.find .storage p) ∧ Placed h (NTerm.len .storage p) ∧
      (∀ f, Placed h (NPTerm.field p f)) ∧ ∀ {i}, Placed h i → Placed h (NPTerm.at p i) := by
  refine ⟨.syn rfl ?_, .syn rfl ?_, fun f => .syn rfl ?_, fun {i} hi => .syn rfl ?_⟩ <;>
    simp only [NTerm.find, NTerm.len, NPTerm.field, NPTerm.at, NTm.syn, NTm.arrayPath, NTm.idxAt,
      hp.resolve] <;>
    rcases p.resolve B with _ | ⟨s, x⟩ <;> try rfl
  all_goals cases s <;> try rfl
  all_goals rename_i T; cases T <;> try rfl
  all_goals rename_i R
  · cases R <;> rfl
  iterate 2
    · cases R <;> try rfl
      dsimp only [bind, Except.bind, Except.map]
      generalize NTm.fieldOf (C := C) _ f _ = r
      cases r <;> rfl
  · simp only [hi.check]
    dsimp only [bind, Except.bind, Except.map]
    rcases R.indexTy? with _ | ⟨q, V, it⟩
    · rfl
    · dsimp only
      cases i.check (.val q) B <;> rfl

/-- Where a clause without `\old` is compiled, below the binders `L`. -/
private abbrev underCtx (C : Contract) (L : List (String × PrimTy)) : SpecCtx C :=
  { storage := .storage, ensures := false, locals := L, result := none }

/-- The binders `L` as a named context. -/
private def binders : List (String × PrimTy) → NCtx
  | [] => []
  | (x, p) :: L => (.ofName x, .val p) :: binders L

private theorem binders_find {x : String} {p : PrimTy} : {L : List (String × PrimTy)} →
    lookupBy x L = some p → ∃ r, (binders L).findAny (.ofName x) = .ok r
  | (y, q) :: L, hx => by
    simp only [binders, NCtx.findAny]
    split
    · exact ⟨_, rfl⟩
    · rename_i ne
      rw [lookupBy, if_neg fun e => ne (by rw [e])] at hx
      obtain ⟨r, hr⟩ := binders_find hx
      exact ⟨_, by rw [hr]; rfl⟩

variable {L : List (String × PrimTy)}

/-- No reference local is in scope, so nothing is read from memory. -/
private theorem memPath_none (e : SpecExpr) {r} (hr : e.memPath C (underCtx C L) = .ok r) :
    r = none := by
  cases e <;> simp only [SpecExpr.memPath, lookupBy] at hr
  case field e _ | index e _ =>
    obtain ⟨q, hq, hr⟩ := bind_ok hr
    cases memPath_none e hq
    cases hr; rfl
  all_goals steps hr; rfl
termination_by sizeOf e

/-- What `e` compiles to as a path is `Placed`. -/
private abbrev PathPlaced (C : Contract) (h : Thin (binders L).ctx Γ.ctx) (e : SpecExpr) : Prop :=
  ∀ {r}, e.path C (underCtx C L) = .ok r → Placed h r.2

/-- What `e` compiles to as a value is `Placed`. -/
private abbrev TermPlaced (C : Contract) (h : Thin (binders L).ctx Γ.ctx) (e : SpecExpr) : Prop :=
  ∀ {k r}, e.term C (underCtx C L) k = .ok r → Placed h r.2

/-- What a read compiles to, from the paths it reads. -/
private theorem read_placed {h : Thin (binders L).ctx Γ.ctx} {e : SpecExpr} {r}
    (path : PathPlaced C h e) (len : ∀ {e'}, e = .field e' "length" → PathPlaced C h e')
    (hr : e.read C (underCtx C L) = .ok r) : Placed h r.2 := by
  unfold SpecExpr.read at hr
  split at hr <;> obtain ⟨_, hm, hr⟩ := bind_ok hr <;> cases memPath_none _ hm <;>
    obtain ⟨_, -, hr⟩ := bind_ok hr <;> obtain ⟨⟨T, p⟩, hp, hr⟩ := bind_ok hr
  · have pp : Placed h (NTerm.len .storage p) := (placed_path (len rfl hp)).2.1
    steps hr <;> first | exact pp | exact placed_num _
  · have pp : Placed h (NTerm.find .storage p) := (placed_path (path hp)).1
    steps hr; exact pp

private theorem termPair_placed {h : Thin (binders L).ctx Γ.ctx} {a b : SpecExpr}
    (iha : TermPlaced C h a) (ihb : TermPlaced C h b) {k r}
    (hr : SpecExpr.termPair C (underCtx C L) a b k = .ok r) :
    Placed h r.1.2 ∧ Placed h r.2.2 := by
  simp only [SpecExpr.termPair] at hr
  obtain ⟨x, hx, hr⟩ := bind_ok hr
  obtain ⟨y, hy, hr⟩ := bind_ok hr
  cases hr
  exact ⟨iha hx, ihb hy⟩

/-- **A path or a value of a clause without `\old`** resolves in `Γ` to what it
resolves to below its own binders, weakened. -/
private theorem term_placed {h : Thin (binders L).ctx Γ.ctx} (hs : Sees h) (e : SpecExpr) :
    PathPlaced C h e ∧ TermPlaced C h e := by
  have num {n} : Placed h (NTerm.num (C := C) n) := placed_num n
  have app0 {s} {o : Op0 C s} {t} : Placed h (NTm.app0 o t) := placed_app0 o t
  cases e
  case unop op a =>
    refine ⟨fun hr => (by simp only [SpecExpr.path] at hr; cases hr), fun {k r} hr => ?_⟩
    by_cases special : ∃ n, op = .neg ∧ a = .num n
    · obtain ⟨n, rfl, rfl⟩ := special
      simp only [SpecExpr.term] at hr
      steps hr <;> first | exact app0 | exact num
    · rw [SpecExpr.term.eq_12 _ _ _ _ _ fun n h h' => special ⟨n, h, h'⟩] at hr
      obtain ⟨⟨p, t⟩, ht, hr⟩ := bind_ok hr
      have pt : Placed h t := (term_placed hs a).2 ht
      steps hr <;> first | exact (placed_net pt).2 num _ | exact placed_unop op pt
  case binop op a b =>
    refine ⟨fun hr => (by simp only [SpecExpr.path] at hr; cases hr), fun hr => ?_⟩
    simp only [SpecExpr.term] at hr
    obtain ⟨⟨⟨pa, x⟩, pb, y⟩, hp, hr⟩ := bind_ok hr
    obtain ⟨hx, hy⟩ := termPair_placed (term_placed hs a).2 (term_placed hs b).2 hp
    have both : Placed h (NTerm.binop op x y) := placed_binop op hx hy
    generalize a.isNum = m at hr
    generalize b.isNum = n at hr
    steps hr <;> exact both
  case net e =>
    refine ⟨fun hr => (by simp only [SpecExpr.path] at hr; cases hr), fun hr => ?_⟩
    simp only [SpecExpr.term] at hr
    obtain ⟨⟨p, t⟩, ht, hr⟩ := bind_ok hr
    have ht := (placed_net ((term_placed hs e).2 ht)).1
    steps hr; exact ht
  case name x =>
    have path : PathPlaced C h (.name x) := fun hr => by
      simp only [SpecExpr.path, lookupBy] at hr
      steps hr; exact placed_root _
    refine ⟨path, fun hr => ?_⟩
    simp only [SpecExpr.term] at hr
    steps hr
    · obtain ⟨r, hr⟩ := binders_find ‹_›
      exact placed_pv hs hr
    · exact app0
    · exact read_placed path (fun e => nomatch e) ‹_›
  case field e f =>
    have ih := term_placed hs e
    have path : PathPlaced C h (.field e f) := fun hr => by
      simp only [SpecExpr.path] at hr
      obtain ⟨⟨T, p⟩, hp, hr⟩ := bind_ok hr
      have hp := (placed_path (ih.1 hp)).2.2.1
      steps hr; exact hp _
    have read : ∀ {r}, (SpecExpr.field e f).read C (underCtx C L) = .ok r → Placed h r.2 :=
      read_placed path fun e => by cases e; exact ih.1
    refine ⟨path, fun hr => ?_⟩
    cases e <;> simp only [SpecExpr.term] at hr <;> steps hr <;>
      first | exact app0 | exact num | exact read ‹_›
  case index e i =>
    have path : PathPlaced C h (.index e i) := fun hr => by
      simp only [SpecExpr.path] at hr
      obtain ⟨⟨T, p⟩, hp, hr⟩ := bind_ok hr
      have at' {i} (hi : Placed h i) := (placed_path ((term_placed hs e).1 hp)).2.2.2 hi
      steps hr <;> exact at' ((term_placed hs i).2 ‹_›)
    refine ⟨path, fun hr => ?_⟩
    simp only [SpecExpr.term] at hr
    steps hr
    exact read_placed path (fun e => nomatch e) ‹_›
  all_goals
    refine ⟨fun hr => (by simp only [SpecExpr.path] at hr; cases hr), fun hr => ?_⟩
    simp only [SpecExpr.term] at hr
    first | (obtain ⟨_, -, hr⟩ := bind_ok hr; cases hr) | cases hr
    all_goals first | exact app0 | exact num
termination_by sizeOf e

/-- Where the formula compiles in `Γ` it compiles in `B`, and means there what
it means in `Γ`, of the locals `h` keeps. -/
private def Reads {B Γ : NCtx} (h : Thin B.ctx Γ.ctx) (φ : NRead C) : Prop :=
  ∀ ψ, φ Γ = .ok ψ → ∃ ψ₀, φ B = .ok ψ₀ ∧ ∀ σ : State C Γ.ctx, holds σ ψ ↔ holds (σ.thin h) ψ₀

private theorem Reads.not {φ : NRead C} (hφ : Reads h φ) : Reads h (.not φ) := by
  intro ψ e
  obtain ⟨χ, hχ, e⟩ := bind_ok e
  obtain ⟨χ₀, h₀, m⟩ := hφ _ hχ
  cases e
  exact ⟨.not χ₀, by simp only [NRead.not, h₀]; rfl, fun σ => not_congr (m σ)⟩

/-- A connective of two formulas, of what they say. -/
private theorem Reads.two {φ φ' : NRead C} (hφ : Reads h φ) (hφ' : Reads h φ')
    (G : ∀ {Δ : Ctx}, Fml C Δ → Fml C Δ → Fml C Δ) (P : Prop → Prop → Prop)
    (hG : ∀ {Δ} (σ : State C Δ) (ψ ψ' : Fml C Δ), holds σ (G ψ ψ') ↔ P (holds σ ψ) (holds σ ψ')) :
    Reads h (fun Γ => do pure (G (← φ Γ) (← φ' Γ))) := by
  intro ψ e
  obtain ⟨χ, hχ, e⟩ := bind_ok e
  obtain ⟨χ', hχ', e⟩ := bind_ok e
  obtain ⟨χ₀, h₀, m⟩ := hφ _ hχ
  obtain ⟨χ₀', h₀', m'⟩ := hφ' _ hχ'
  cases e
  exact ⟨G χ₀ χ₀', by simp only [h₀, h₀']; rfl, fun σ => by rw [hG, hG, m, m']⟩

private theorem Reads.and {φ φ' : NRead C} (hφ : Reads h φ) (hφ' : Reads h φ') :
    Reads h (.and φ φ') := hφ.two hφ' .and And fun _ _ _ => Iff.rfl

private theorem Reads.imp {φ φ' : NRead C} (hφ : Reads h φ) (hφ' : Reads h φ') :
    Reads h (.imp φ φ') := hφ.two hφ' .imp (· → ·) fun _ _ _ => Iff.rfl

private theorem Reads.all {φ : NRead C} {x : Var} {p : PrimTy}
    (hφ : Reads (B := (x, .val p) :: B) (Γ := (x, .val p) :: Γ) h.keep φ) :
    Reads h (.all x p φ) := by
  intro ψ e
  obtain ⟨χ, hχ, e⟩ := bind_ok e
  obtain ⟨χ₀, h₀, m⟩ := hφ _ hχ
  cases e
  exact ⟨.all x p χ₀, by simp only [NRead.all, h₀]; rfl,
    fun σ => forall_congr' fun v => m (σ.push (t := .val p) v)⟩

private theorem Reads.eq {a b : NTerm C} (ha : Placed h a) (hb : Placed h b) :
    Reads h (.eq a b) := by
  intro ψ
  simp only [NRead.eq, ha.pair hb]
  rcases NTm.resolvePairV a b B with _ | ⟨_ | _, x, y⟩ <;> intro e <;> cases e
  · exact ⟨_, rfl, fun σ => by rw [holds_eq, Tm.denote_wk, Tm.denote_wk]; rfl⟩
  · refine ⟨_, rfl, fun σ => ?_⟩
    have := Tm.denote_wk h σ (.app2 (.zcmp .eqB rfl) x y)
    exact ⟨fun e => this.symm.trans e, fun e => this.trans e⟩

private theorem map_ok {α β : Type} {f : α → β} : {x : Except String α} → {b : β} →
    x.map f = .ok b → ∃ a, x = .ok a ∧ b = f a
  | .ok a, _, e => ⟨a, rfl, (Except.ok.inj e).symm⟩

private theorem mapM_check {p : PrimTy} : {ts : List (NTerm C)} → (∀ t ∈ ts, Placed h t) →
    ts.mapM (fun t : NTerm C => t.check (.val p) Γ) =
      (ts.mapM fun t : NTerm C => t.check (.val p) B).map (List.map (Tm.wk h))
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [List.mapM_cons, (ht t List.mem_cons_self).check,
      mapM_check fun t m => ht t (List.mem_cons_of_mem _ m)]
    cases t.check (.val p) B <;> cases ts.mapM (fun t : NTerm C => t.check (.val p) B) <;> rfl

/-- **A clause without `\old`** means in `Γ` what it means below its own binders. -/
private theorem fml_reads (e : SpecExpr) {L : List (String × PrimTy)} {Γ : NCtx}
    {h : Thin (binders L).ctx Γ.ctx} (hs : Sees h) {φ : NRead C}
    (hφ : e.fml C (underCtx C L) = .ok φ) : Reads h φ := by
  have cond {e : SpecExpr} {φ} (hφ : SpecExpr.fml.cond C (underCtx C L) e = .ok φ) :
      Reads h φ := by
    unfold SpecExpr.fml.cond at hφ
    obtain ⟨⟨p, t⟩, ht, hφ⟩ := bind_ok hφ
    have ht : Placed h t := (term_placed hs e).2 ht
    steps hφ
    exact .eq ht (placed_app0 _ _)
  have iff {a b : SpecExpr} {φ} (ha : ∀ {φ}, a.fml C (underCtx C L) = .ok φ → Reads h φ)
      (hb : ∀ {φ}, b.fml C (underCtx C L) = .ok φ → Reads h φ)
      (hφ : SpecExpr.fml.iff C (underCtx C L) a b = .ok φ) : Reads h φ := by
    unfold SpecExpr.fml.iff at hφ
    steps hφ
    have ha := ha ‹_›
    have hb := hb ‹_›
    exact (ha.imp hb).and (hb.imp ha)
  cases e
  case bool b => cases b <;> simp only [SpecExpr.fml] at hφ <;> cases hφ <;> intro ψ e <;> cases e <;>
      exact ⟨_, rfl, fun _ => Iff.rfl⟩
  case unop op a =>
    cases op <;> simp only [SpecExpr.fml] at hφ
    case not =>
      steps hφ
      exact (fml_reads a hs ‹_›).not
    all_goals exact cond hφ
  case imp a b =>
    simp only [SpecExpr.fml] at hφ
    steps hφ
    exact (fml_reads a hs ‹_›).imp (fml_reads b hs ‹_›)
  case iff a b =>
    simp only [SpecExpr.fml] at hφ
    exact iff (fml_reads a hs) (fml_reads b hs) hφ
  case all p x e | ex p x e =>
    simp only [SpecExpr.fml] at hφ
    steps hφ
    have body := fml_reads e (L := (x, p) :: L) (hs.push _ _) ‹_›
    first | exact .all body | exact .not (.all (.not body))
  case member p key items =>
    simp only [SpecExpr.fml] at hφ
    obtain ⟨⟨_, k⟩, hk, hφ⟩ := bind_ok hφ
    obtain ⟨ts, hts, hφ⟩ := bind_ok hφ
    cases hφ
    have hts : ∀ t ∈ ts, Placed h t := fun t mt => by
      obtain ⟨item, -, hi⟩ := (mapM_mem hts).2 t mt
      obtain ⟨⟨_, t'⟩, ht, hi⟩ := bind_ok hi
      cases hi
      exact (term_placed hs item).2 ht
    intro ψ e
    obtain ⟨v, hv, e⟩ := bind_ok e
    obtain ⟨vs, hvs, e⟩ := bind_ok e
    cases e
    obtain ⟨u, hu, rfl⟩ := map_ok (((term_placed hs key).2 hk).check _ ▸ hv)
    obtain ⟨us, hus, rfl⟩ := map_ok (mapM_check hts ▸ hvs)
    refine ⟨Fml.finiteMember u us, by dsimp only; rw [hu, hus]; rfl, fun σ => ?_⟩
    rw [holds_finiteMember, holds_finiteMember, Tm.denote_wk]
    refine ⟨fun ⟨_, m, e⟩ => ?_, fun ⟨w, m, e⟩ => ⟨_, List.mem_map_of_mem m, e.trans (Tm.denote_wk ..).symm⟩⟩
    obtain ⟨w, mw, rfl⟩ := List.mem_map.1 m
    exact ⟨w, mw, e.trans (Tm.denote_wk ..)⟩
  case memberFilter p key x items guard =>
    simp only [SpecExpr.fml] at hφ
    split at hφ
    · cases hφ
    obtain ⟨_, -, hφ⟩ := bind_ok hφ
    obtain ⟨⟨_, k⟩, hk, hφ⟩ := bind_ok hφ
    obtain ⟨vs, -, hφ⟩ := bind_ok hφ
    obtain ⟨g, hg, hφ⟩ := bind_ok hφ
    cases hφ
    intro ψ e
    obtain ⟨v, hv, e⟩ := bind_ok e
    obtain ⟨χ, hχ, e⟩ := bind_ok e
    cases e
    obtain ⟨u, hu, rfl⟩ := map_ok (((term_placed hs key).2 hk).check _ ▸ hv)
    obtain ⟨χ₀, h₀, m⟩ := fml_reads guard (L := (x, p) :: L) (hs.push _ _) hg _ hχ
    replace h₀ : g ((.ofName x, .val p) :: binders L) = .ok χ₀ := h₀
    refine ⟨Fml.filteredMember (.ofName x) u vs χ₀, by dsimp only; rw [hu, h₀]; rfl, fun σ => ?_⟩
    simp only [holds_filteredMember, Tm.denote_wk]
    exact exists_congr fun w => and_congr Iff.rfl (and_congr Iff.rfl (m (σ.push (t := .val p) w)))
  case binop op a b =>
    have iha {φ} := fml_reads (φ := φ) a hs
    have ihb {φ} := fml_reads (φ := φ) b hs
    cases op <;> simp only [SpecExpr.fml] at hφ
    case and | or =>
      steps hφ
      first | exact (iha ‹_›).and (ihb ‹_›) | exact ((iha ‹_›).not.and (ihb ‹_›).not).not
    case eqB | neB =>
      obtain ⟨r, hr, hφ⟩ := bind_ok hφ
      have := termPair_placed (term_placed hs a).2 (term_placed hs b).2 hr
      have eq := Reads.eq this.1 this.2
      split at hφ <;> obtain ⟨e, he, hφ⟩ := bind_ok hφ <;> cases hφ
      · first | exact iff iha ihb he | exact (iff iha ihb he).not
      · cases he; first | exact eq | exact eq.not
    all_goals exact cond hφ
  all_goals
    simp only [SpecExpr.fml] at hφ
    first | exact cond hφ | cases hφ
termination_by sizeOf e

/-- **An invariant means the same in the obligation and closed**: compiled in
the obligation's context it compiles in the empty one, and holds there of the
state without its locals. -/
theorem satIn_of_reads {Γ : NCtx} {e : SpecExpr} {φ : NRead C} {ψ : Fml C Γ.ctx}
    (hφ : e.fml C (invCtx C) = .ok φ) (hψ : φ Γ = .ok ψ) {σ : State C Γ.ctx} (h : holds σ ψ) :
    SatIn (σ.thin (Thin.nilTo Γ.ctx)) e := by
  obtain ⟨ψ₀, h₀, m⟩ := fml_reads e (L := []) (h := Thin.nilTo Γ.ctx) (fun _ _ h => nomatch h) hφ _ hψ
  refine ⟨ψ₀, ?_, (m σ).1 h⟩
  unfold stateFml
  exact (congrArg (· >>= fun φ : NRead C => φ []) hφ).trans h₀

/-! ## The deployment -/

/-- No parameter is a snapshot. -/
private theorem params_no_snap {f : Name} {Γ : NCtx} (h : specParams C f = .ok Γ) :
    ∀ {t}, IsSnap t → Idx Γ.ctx t → False := by
  unfold specParams at h
  split at h
  · rename_i d _
    obtain ⟨E, hE, h⟩ := bind_ok h
    cases h
    have all : ∀ y ∈ E, ¬ IsSnap y.2.toLTy := fun y hy => by
      obtain ⟨⟨n, T⟩, -, e⟩ := (mapM_mem hE).2 y hy
      dsimp only at e
      repeat' split at e
      all_goals cases e
      all_goals rintro (e | e) <;> cases e
    clear hE h
    intro t ht i
    induction E with
    | nil => cases i
    | cons y E ih => cases i with
      | here => exact all y List.mem_cons_self ht
      | there i => exact ih (fun y hy => all y (List.mem_cons_of_mem _ hy)) i
  · cases h

/-- An update that takes a snapshot declares it. -/
private theorem resolve_snap {Γ Δ : NCtx} {x : Var} {t : LTy} {e : NUpdElem C} {r : Rhs C Γ.ctx t}
    (hx : e.setsLocal? = some x) (own : e.ownTy? = some t) (fits : ∀ u, e.fits u = true → u = t)
    (hr : Rhs.resolveN Γ t e = .ok r) (hs : Idx Δ.ctx t → False) (U : Upd C Γ.ctx Δ.ctx) (es) :
    Upd.resolveN (fun _ => none) Γ Δ U (e :: es) =
      Upd.resolveN (fun _ => none) Γ ((x, t) :: Δ) (U.decl x r) es := by
  have ty : elemTy (fun _ => none) Γ Δ x e = .ok t := by
    have own' : elemTy.own Γ x e = .ok t := by
      cases e <;> first | (cases own; done) | (cases fits .kint rfl; cases own; done) | (cases own; rfl)
    simp only [elemTy, elemTy.fallback, own']
    split
    · split
      · rename_i ht; cases fits _ ht; rfl
      · rfl
    · rfl
  cases h : Δ.find x t with
  | ok i => exact (hs i.1).elim
  | error =>
    cases e <;> first
      | cases own; done
      | (simp only [Upd.resolveN, hx, ty, hr, h, bind, Except.bind])

/-- **The entry update of a constructor's obligation sets what `State.deploy`
sets**: the storage, the ledger and the balance; the heap, the transaction and the
parameters are those of `σ`. `Γ` holds no snapshot (`hs`). It lands past the
snapshots it takes, and an `old` among them is the initial storage; nothing is said
of the value of a net snapshot. -/
theorem deployUpd_lands {Γ Δ : NCtx} (hs : ∀ {t}, IsSnap t → Idx Γ.ctx t → False)
    {payable old oldNet : Bool} {U : Upd C Γ.ctx Δ.ctx}
    (e : Upd.resolveN (fun _ => none) Γ Γ .nil (entryUpd C true payable old oldNet) = .ok ⟨Δ, U⟩)
    (σ : State C Γ.ctx) : ∃ h d g, Past Γ.names Γ.ctx Δ.names Δ.ctx h ∧
      (∀ s, ⟨LTy.old, s⟩ ∈ TEnv.off h d → s = Storage.init C) ∧
      U.Lands σ g (State.lift h { σ with
        storage := Storage.init C, net := [(σ.tx.msgSender, σ.tx.msgValue.1)],
        selfBalance := σ.tx.msgValue } d) := by
  obtain ⟨h, p⟩ := Past.self Γ hs
  obtain ⟨-, _, k⟩ := p.same (C := C) hs
  have k (a d : TEnv C σ.H Γ.ctx) : TEnv.put h a d = a ∧ TEnv.off h d = [] := k a d
  have no : Idx Γ.ctx .old → False := hs (.inl rfl)
  have no' : Idx Γ.ctx .oldNet → False := hs (.inr rfl)
  have at₀ {t} (i : Idx Γ.ctx t) : Held.OK σ (State.lift h { σ with
      storage := Storage.init C, net := [(σ.tx.msgSender, σ.tx.msgValue.1)],
      selfBalance := σ.tx.msgValue } σ.env) i (.pos i) := by
    simp only [State.lift, (k σ.env σ.env).1]
    rfl
  have start (es) (e : Upd.resolveN (fun _ => none) Γ Γ .nil (.storage .mtSt :: es) = .ok ⟨Δ, U⟩) :
      Upd.resolveN (fun _ => none) Γ Γ (Upd.nil.snoc (.storage (.app0 .mtSt))) es = .ok ⟨Δ, U⟩ := e
  have old_fits : ∀ u, (NUpdElem.store (C := C) oldVar .mtSt).fits u = true → u = .old := by
    intro u h; cases u <;> first | rfl | cases h
  have net_fits : ∀ u, (NUpdElem.saveNetMt (C := C) oldNetVar).fits u = true → u = .oldNet := by
    intro u h; cases u <;> first | rfl | cases h
  replace e := start _ e
  have off {t s} (a : (t : LTy) × t.TDenote C σ.H) :
      (⟨t, s⟩ : (t : LTy) × t.TDenote C σ.H) ∈ a :: TEnv.off h σ.env ↔ ⟨t, s⟩ ∈ [a] := by
    rw [(k σ.env σ.env).2]
  cases old <;> cases oldNet
  · cases e
    exact ⟨h, σ.env, _, p, by rw [(k σ.env σ.env).2]; nofun, rfl, rfl, at₀⟩
  · have e := (resolve_snap rfl rfl net_fits rfl no' _ _).symm.trans e
    cases e
    refine ⟨h.drop, ([], σ.env), _, .snap _ (.inr rfl) p, ?_, rfl, rfl, fun i => ?_⟩
    · intro s m
      cases (List.mem_singleton.1 ((off _).mp m))
    · cases i with
      | here => rfl
      | there i => exact at₀ i
  · have e := (resolve_snap rfl rfl old_fits rfl no _ _).symm.trans e
    cases e
    refine ⟨h.drop, (Storage.init C, σ.env), _, .snap _ (.inl rfl) p, ?_, rfl, rfl, fun i => ?_⟩
    · intro s m
      cases (List.mem_singleton.1 ((off _).mp m)); rfl
    · cases i with
      | here => rfl
      | there i => exact at₀ i
  · have e := (resolve_snap (Δ := (oldVar, .old) :: Γ) rfl rfl net_fits rfl
      (fun i => match i with | .there i => no' i) _ _).symm.trans
      ((resolve_snap rfl rfl old_fits rfl no _ _).symm.trans e)
    cases e
    refine ⟨h.drop.drop, ([], Storage.init C, σ.env), _, .snap _ (.inr rfl) (.snap _ (.inl rfl) p), ?_, rfl, rfl,
      fun i => ?_⟩
    · intro s m
      rcases List.mem_cons.1 m with e | m
      · cases e
      · cases (List.mem_singleton.1 ((off _).mp m)); rfl
    · cases i with
      | here => rfl
      | there i => cases i with
        | here => rfl
        | there i => exact at₀ i

private theorem mapM_all {α β : Type} {f : α → Except String β} : {xs : List α} → {ys : List β} →
    xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | x :: xs, _, h, z, hz => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hs, h⟩ := bind_ok h
    cases h
    cases hz with
    | head => exact ⟨y, List.mem_cons_self, hy⟩
    | tail _ hz =>
      obtain ⟨y', m, e⟩ := mapM_all hs z hz
      exact ⟨y', List.mem_cons_of_mem _ m, e⟩

/-- What each formula of a conjunction says. -/
private theorem conj_holds {φs : List (NRead C)} {Γ : NCtx} {ψ : Fml C Γ.ctx} {σ : State C Γ.ctx}
    (e : NRead.conj φs Γ = .ok ψ) (h : holds σ ψ) {φ : NRead C} (m : φ ∈ φs) :
    ∃ χ, φ Γ = .ok χ ∧ holds σ χ := by
  obtain ⟨ψs, hψs, e⟩ := bind_ok e
  cases e
  obtain ⟨χ, hχ, e⟩ := mapM_all hψs φ m
  exact ⟨χ, e, (holds_conj ψs).1 h χ hχ⟩

/-- **What the call's modality says of a run**: the postconditions hold in the
state the run ends in, and each `old` read there is an `old` of the run's end. -/
private theorem modal_run {Δ : NCtx} {call : SProg C} {posts : List (NRead C)}
    {m : SpecModalContextV1 C Δ call posts} {τ : State C Δ.ctx} (hm : holds τ m.formula)
    {Δ₁ : Ctx} {P : Prog C Δ.ctx Δ₁} (hP : SProg.chain Δ.names Δ.ctx call = .ok ⟨Δ₁, P⟩)
    {b : Out C τ.H Δ₁} (run : P.run τ = .ok b) :
    ∃ ρ : State C m.names.ctx, World.ofState ρ = World.ofState b.st ∧ holds ρ m.post ∧
      ∀ i : Idx m.names.ctx .old, ∃ j : Idx Δ₁ .old, TEnv.get i ρ.env = TEnv.get j b.st.env := by
  revert hm
  obtain ⟨out, Q, hQ, names, -, hctx, post, -, _, rfl⟩ := m
  intro hm
  subst hctx
  cases hQ.symm.trans hP
  refine ⟨b.st, rfl, ?_, fun i => ⟨i, rfl⟩⟩
  have := hm.1
  unfold Prog.runFrames at this
  rw [run] at this
  exact this

/-- **A valid constructor obligation holds of every successful deployment** whose
arguments meet the preconditions `entry` keeps (`Runs`). -/
theorem deployHolds : DeployHolds Ensured := by
  intro C d tx t hd ⟨O, hO, valid⟩ ⟨Γ, pre, Γ', P, hent, H, heap, args, hpre, o, ho, ht⟩
  obtain ⟨w, reqs, hw, hΓ, hP, hst, hpr⟩ := entry_pieces hent
  have sh := shape hw
  replace hst : w.legacy.2.1 = reqs := hst
  obtain ⟨old, oldNet, hU⟩ := sh.update
  replace hU : _ = entryUpd C true w.declaration.payable old oldNet := hU
  have hdecl : w.declaration = d := Option.some.inj (w.declarationEquation.symm.trans hd)
  rw [← specObligationWithContextV1_forget] at hO
  cases hk : specObligationWithContextV1 C "constructor" with
  | error => rw [hk] at hO; cases hO
  | ok k =>
    rw [hk] at hO
    cases hO
    have hk' := hk
    unfold specObligationWithContextV1 at hk'
    obtain ⟨_, e, hk'⟩ := bind_ok hk'
    cases hw.symm.trans e
    obtain ⟨_, e, hk'⟩ := bind_ok hk'
    cases hΓ.symm.trans e
    obtain ⟨_, e, hk'⟩ := bind_ok hk'
    rw [hst] at e
    cases hpr.symm.trans e
    split at hk'
    · rename_i empty
      rw [hU] at empty
      cases empty
    obtain ⟨⟨Δ, U⟩, hR, hk'⟩ := bind_ok hk'
    obtain ⟨m, -, hk'⟩ := bind_ok hk'
    obtain ⟨_, e, hk'⟩ := bind_ok hk'
    cases e
    cases hk'
    rw [hU] at hR
    obtain ⟨h, e, g, past, olds, lands⟩ :=
      deployUpd_lands (params_no_snap hΓ) hR { State.deploy C tx with H, heap, env := args }
    have after := (holds_closeN Γ (valid { State.deploy C tx with H, heap }) args hpre).of_lands lands
    obtain ⟨Δ₁, P', h₁, hP', past', rel⟩ := past.chain_run hP
    have rel := rel { State.deploy C tx with H, heap, env := args } e
    rw [show P.run { State.deploy C tx with H, heap, env := args } = _ from ho] at rel
    cases hb : P'.run (State.lift h { State.deploy C tx with H, heap, env := args } e) with
    | error => rw [hb] at rel; cases rel
    | ok b =>
      rw [hb] at rel
      obtain ⟨d', hd', rfl⟩ := rel
      obtain ⟨ρ, hρ, posts, snap⟩ := modal_run after hP' hb
      have world : World.ofState ρ = t := hρ.trans ht
      have post {φ} (h : φ ∈ w.invariants ++ w.ensures ++ w.frame) :=
        conj_holds m.postEquation posts (w.postsEquation ▸ h)
      refine ⟨fun e he => ?_, ρ.thin (Thin.nilTo _), world, fun e he => ?_⟩
      · obtain ⟨φ, hφ, eφ⟩ := mapM_all w.ensuresEquation e (hdecl ▸ he)
        obtain ⟨χ, hχ, holds⟩ := post (List.mem_append_left _ (List.mem_append_right _ hφ))
        refine ⟨_, hk, ρ, φ, χ, world, fun i _ => ?_, eφ, hχ, holds⟩
        obtain ⟨j, hj⟩ := snap i
        have mem := past'.mem_off (.inl rfl) j (State.lift h₁ o.st d').env
        rw [show TEnv.off h₁ (State.lift h₁ o.st d').env = _ from TEnv.off_put .., hd'] at mem
        obtain ⟨⟨u, s⟩, mem, eq⟩ := List.mem_map.1 mem
        cases congrArg Sigma.fst eq
        cases eq
        exact hj.trans (olds _ mem)
      · obtain ⟨φ, hφ, eφ⟩ := mapM_all sh.invariants e he
        obtain ⟨χ, hχ, holds⟩ := post (List.mem_append_left _ (List.mem_append_left _ hφ))
        exact satIn_of_reads eφ hχ holds

/-- info: 'Solidity.MachineSpec.satIn_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms satIn_of_reads

/-- info: 'Solidity.MachineSpec.deployUpd_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deployUpd_lands

/-- info: 'Solidity.MachineSpec.deployHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deployHolds

end Solidity.MachineSpec
