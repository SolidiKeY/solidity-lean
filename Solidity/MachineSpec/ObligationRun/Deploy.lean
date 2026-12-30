import Solidity.MachineSpec.LifetimeCompose
import Solidity.MachineSpec.ObligationRun.Pieces

/-!
# What a valid obligation says of a deployment: the clause half

The invariants a constructor establishes stand among the postconditions of its
obligation, read past the parameters and the snapshots. `satIn_of_reads`: an
invariant that holds there holds, compiled alone as `stateFml` does, of the same
state without its locals (`SatIn`). `DeployHolds` itself is not proved here.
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

/-- Where a clause without `\\old` is compiled, below the binders `L`. -/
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

/-- **A path or a value of a clause without `\\old`** resolves in `Γ` to what it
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

/-- **A clause without `\\old`** means in `Γ` what it means below its own binders. -/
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

/-- info: 'Solidity.MachineSpec.satIn_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms satIn_of_reads

end Solidity.MachineSpec
