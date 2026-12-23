import Solidity.MachineSpec.ObligationRun.Compile

/-!
# An invariant, in the obligation and in a world

`sat_iff`: `Sat s e` is the invariant `e` as the obligation compiles it, read in
any state with the storage, ledger entries, funds and address of the world `s`,
whatever its parameters, snapshots, memory, transient cells, caller and time.
The premise `Persistent C e` is needed for the last three; `holdsN_congr` is the
statement without it, for two states that agree on them.
-/

namespace Solidity.MachineSpec

open Lifetime Semantics

variable {C : Contract} {K : Name → Prop} {F : Prop} {L : List (String × PrimTy)}
  {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}

/-- A clause that reads no more than `Sees K F L` keeps. -/
structure BlindFml (K : Name → Prop) (F : Prop) (L : List (String × PrimTy)) (r : NRead C) : Prop where
  agree : ∀ {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}, Sees K F L σ τ → Agree
    (fun φ ψ => holds σ φ ↔ holds τ ψ) (r Γ) (r Δ)

theorem BlindFml.not {r : NRead C} (h : BlindFml K F L r) : BlindFml K F L (.not r) :=
  ⟨fun s => (h.agree s).bind fun _ _ e => not_congr e⟩

theorem BlindFml.and {r r' : NRead C} (h : BlindFml K F L r) (h' : BlindFml K F L r') :
    BlindFml K F L (.and r r') :=
  ⟨fun s => (h.agree s).bind fun _ _ e => (h'.agree s).bind fun _ _ e' => and_congr e e'⟩

theorem BlindFml.imp {r r' : NRead C} (h : BlindFml K F L r) (h' : BlindFml K F L r') :
    BlindFml K F L (.imp r r') :=
  ⟨fun s => (h.agree s).bind fun _ _ e => (h'.agree s).bind fun _ _ e' => imp_congr e e'⟩

/-- One more quantified variable, at the same value. -/
theorem Sees.push (h : Sees K F L σ τ) (x : String) {p : PrimTy} (v : p.Denote) :
    Sees (Γ := (.ofName x, .val p) :: Γ) (Δ := (.ofName x, .val p) :: Δ) K F ((x, p) :: L)
      (σ.push (t := .val p) v) (τ.push (t := .val p) v) := by
  refine ⟨h.storage, h.net, h.selfBalance, h.self, h.tx, fun y q hy => ?_⟩
  simp only [NCtx.findAny]
  by_cases e : Var.ofName x = Var.ofName y
  · simp only [if_pos e]
    exact ⟨p, .here, .here, rfl, rfl, rfl⟩
  · simp only [lookupBy] at hy
    split at hy
    · rename_i e'; exact absurd (congrArg Var.ofName e'.symm) e
    · obtain ⟨q, i, j, hi, hj, k⟩ := h.names y q hy
      simp only [if_neg e, hi, hj]
      exact ⟨q, .there i, .there j, rfl, rfl, k⟩

/-- A formula under a quantifier, at every value. -/
theorem BlindFml.under {x : String} {p : PrimTy} {r : NRead C} (h : BlindFml K F ((x, p) :: L) r)
    (s : Sees K F L σ τ) : Agree (fun φ ψ => ∀ v : p.Denote,
      holds (σ.push (t := .val p) v) φ ↔ holds (τ.push (t := .val p) v) ψ)
      (r ((.ofName x, .val p) :: Γ)) (r ((.ofName x, .val p) :: Δ)) := by
  have k := fun v : p.Denote => h.agree (s.push x v)
  revert k
  generalize r ((.ofName x, .val p) :: Γ) = a
  generalize r ((.ofName x, .val p) :: Δ) = b
  intro k
  have k0 := k (PrimTy.dflt p)
  cases a <;> cases b <;> first | exact k0 | exact k0.elim | exact k

theorem BlindFml.all {x : String} {p : PrimTy} {r : NRead C} (h : BlindFml K F ((x, p) :: L) r) :
    BlindFml K F L (.all (.ofName x) p r) :=
  ⟨fun s => (h.under s).bind fun _ _ k => forall_congr' k⟩

theorem Blind.items {ts : List (NTerm C)} (hb : ∀ t ∈ ts, Blind K F L t) (s : Sees K F L σ τ) (p : PrimTy) :
    Agree (fun as bs => as.map (·.denote σ) = bs.map (·.denote τ))
      (ts.mapM fun t => t.check (.val p) Γ) (ts.mapM fun t => t.check (.val p) Δ) := by
  induction ts with
  | nil => exact rfl
  | cons t ts ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine ((hb t List.mem_cons_self).checks s (.prim p)).bind fun a b e => ?_
    refine (ih fun t h => hb t (List.mem_cons_of_mem _ h)).bind fun as bs e' => ?_
    exact List.cons_eq_cons.2 ⟨e, e'⟩

theorem pair_blind {ctx : SpecCtx C} (hc : Plain ctx) {a b : SpecExpr} {k : Bool} {pa pb : NTm.VSort}
    {ta tb : NTerm C} (hf : Fit K F ctx.locals a ∧ Fit K F ctx.locals b)
    (h : SpecExpr.termPair C ctx a b k = .ok ((pa, ta), (pb, tb))) :
    Blind K F ctx.locals ta ∧ Blind K F ctx.locals tb := by
  unfold SpecExpr.termPair at h
  obtain ⟨l, hl, h⟩ := bind_ok h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases h
  exact ⟨term_blind hc a hf.1 hl, term_blind hc b hf.2 hr⟩

theorem fml_blind {ctx : SpecCtx C} (hc : Plain ctx) (e : SpecExpr) (hf : Fit K F ctx.locals e)
    {r : NRead C} (h : e.fml C ctx = .ok r) : BlindFml K F ctx.locals r := by
  have cond : ∀ {e'}, Fit K F ctx.locals e' → SpecExpr.fml.cond C ctx e' = .ok r →
      BlindFml K F ctx.locals r := fun {e'} hf h => by
    unfold SpecExpr.fml.cond at h
    obtain ⟨⟨p, t⟩, ht, h⟩ := bind_ok h
    have hb := term_blind hc e' hf ht
    dsimp only at h
    split at h
    · cases h
      exact ⟨hb.eq (.app0 _ _ fun _ _ _ _ _ => rfl)⟩
    · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
  have iff : ∀ a b, sizeOf a < sizeOf e → sizeOf b < sizeOf e → Fit K F ctx.locals a →
      Fit K F ctx.locals b → ∀ {r}, SpecExpr.fml.iff C ctx a b = .ok r → BlindFml K F ctx.locals r := fun a b ha hb fa fb r h => by
    unfold SpecExpr.fml.iff at h
    obtain ⟨φ, hφ, h⟩ := bind_ok h
    obtain ⟨ψ, hψ, h⟩ := bind_ok h
    cases h
    have hφ := fml_blind hc a fa hφ
    have hψ := fml_blind hc b fb hψ
    exact (hφ.imp hψ).and (hψ.imp hφ)
  unfold SpecExpr.fml at h
  split at h
  · cases h; exact ⟨fun _ => Iff.rfl⟩
  · cases h; exact ⟨fun _ => Iff.rfl⟩
  · obtain ⟨_, ha, h⟩ := bind_ok h
    cases h; exact (fml_blind hc _ (by fit_part hf) ha).not
  · obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hb, h⟩ := bind_ok h
    cases h; exact (fml_blind hc _ (by fit_part hf) ha).and (fml_blind hc _ (by fit_part hf) hb)
  · obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hb, h⟩ := bind_ok h
    cases h; exact ((fml_blind hc _ (by fit_part hf) ha).not.and (fml_blind hc _ (by fit_part hf) hb).not).not
  · obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hb, h⟩ := bind_ok h
    cases h; exact (fml_blind hc _ (by fit_part hf) ha).imp (fml_blind hc _ (by fit_part hf) hb)
  · refine iff _ _ ?_ ?_ (by fit_part hf) (by fit_part hf) h <;> simp only [SpecExpr.iff.sizeOf_spec] <;> omega
  · rename_i p x _
    split at h
    · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
    · obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨_, ha, h⟩ := bind_ok h
      cases h; exact (fml_blind (ctx := { ctx with locals := (x, p) :: ctx.locals }) ⟨hc.1, hc.2, hc.3, hc.4⟩ _
        (hf.under (fun _ hy _ => by rw [SpecExpr.names]; exact hy) fun h => by
          simp only [SpecExpr.any, SpecExpr.foldMap, envNode] at h ⊢; exact h) ha).all
  · rename_i p x _
    split at h
    · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
    · obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨_, ha, h⟩ := bind_ok h
      cases h
      exact (fml_blind (ctx := { ctx with locals := (x, p) :: ctx.locals }) ⟨hc.1, hc.2, hc.3, hc.4⟩ _
        (hf.under (fun _ hy _ => by rw [SpecExpr.names]; exact hy) fun h => by
          simp only [SpecExpr.any, SpecExpr.foldMap, envNode] at h ⊢; exact h) ha).not.all.not
  · rename_i p key items
    obtain ⟨⟨_, t⟩, ht, h⟩ := bind_ok h
    obtain ⟨ts, hts, h⟩ := bind_ok h
    cases h
    refine ⟨fun {_ _ σ τ} s => ((term_blind hc key hf.member.1 ht).checks s (.prim p)).bind fun a b e => ?_⟩
    have hb : ∀ t ∈ ts, Blind K F ctx.locals t := fun t hm => by
      obtain ⟨item, him, hi⟩ := (mapM_mem hts).2 t hm
      obtain ⟨⟨_, _⟩, hi, h⟩ := bind_ok hi
      cases h; exact term_blind hc item (hf.member.2 item him) hi
    refine (Blind.items hb s p).bind fun as bs e' => ?_
    refine Iff.trans (holds_finiteMember _ a as) (Iff.trans ?_ (holds_finiteMember _ b bs).symm)
    have mem {Γ : Ctx} (ρ : State C Γ) (c : Tm C Γ (.val p)) (l : List (Tm C Γ (.val p))) :
        (∃ i, i ∈ l ∧ c.denote ρ = i.denote ρ) ↔ c.denote ρ ∈ l.map (·.denote ρ) := by
      simp only [List.mem_map, eq_comm]
    rw [mem, mem]
    exact iff_of_eq (congr (congrArg _ e') e)
  · rename_i p key x items guard
    split at h
    · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
    · obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨⟨_, t⟩, ht, h⟩ := bind_ok h
      obtain ⟨vs, -, h⟩ := bind_ok h
      obtain ⟨g, hg, h⟩ := bind_ok h
      cases h
      have hg := fml_blind (ctx := { ctx with locals := (x, p) :: ctx.locals })
        ⟨hc.1, hc.2, hc.3, hc.4⟩ guard hf.memberFilter.2 hg
      refine ⟨fun {Γ Δ σ τ} s => ((term_blind hc key hf.memberFilter.1 ht).checks s (.prim p)).bind fun a b e => ?_⟩
      refine (hg.under s).bind fun φ ψ k => ?_
      refine Iff.trans (holds_filteredMember _ _ a vs φ) (Iff.trans ?_ (holds_filteredMember _ _ b vs ψ).symm)
      exact exists_congr fun v => and_congr_right' (and_congr (by rw [e]) (k v))
  · rw [hc.ensures] at h; cases h
  · rename_i op a b _ _
    split at h
    · obtain ⟨⟨⟨pa, ta⟩, pb, tb⟩, ht, h⟩ := bind_ok h
      have ⟨ha, hb⟩ := pair_blind hc hf.binop ht
      have fin : ∀ {q}, BlindFml K F ctx.locals q →
          (pure (if op = .eqB then q else .not q) : Except String (NRead C)) = .ok r →
          BlindFml K F ctx.locals r := fun k h => by cases h; split <;> first | exact k | exact k.not
      dsimp only at h
      split at h
      · obtain ⟨q, hq, h⟩ := bind_ok h
        refine fin (iff _ _ ?_ ?_ hf.binop.1 hf.binop.2 hq) h <;> simp only [SpecExpr.binop.sizeOf_spec] <;> omega
      · exact fin ⟨ha.eq hb⟩ h
    · exact cond hf h
  · exact cond hf h
termination_by sizeOf e

/-! ## The clause in a world -/

/-- A compiled clause holds in `σ`: it compiles in `σ`'s names, to a formula that holds. -/
def HoldsN {Γ : NCtx} (σ : State C Γ.ctx) (r : NRead C) : Prop := ∃ φ, r Γ = .ok φ ∧ holds σ φ

/-- A clause of an invariant means the same in two states that agree on what it reads. -/
theorem holdsN_congr {e : SpecExpr} {r : NRead C} (hr : e.fml C (invCtx C) = .ok r)
    (hf : Fit K F [] e) {σ : State C Γ.ctx} {τ : State C Δ.ctx} (h : Sees K F [] σ τ) :
    HoldsN σ r ↔ HoldsN τ r := by
  have k := (fml_blind (ctx := invCtx C) ⟨rfl, rfl, rfl, rfl⟩ e hf hr).agree h
  unfold HoldsN
  revert k
  generalize r Γ = a
  generalize r Δ = b
  intro k
  cases a <;> cases b
  · exact ⟨nofun, nofun⟩
  · exact k.elim
  · exact k.elim
  · exact ⟨fun ⟨_, e, h⟩ => by cases e; exact ⟨_, rfl, k.1 h⟩,
      fun ⟨_, e, h⟩ => by cases e; exact ⟨_, rfl, k.2 h⟩⟩

/-- **An invariant in a world.** `Sat s e` is the obligation's own clause, read
in any state that commits to `s` but for its time: whatever its parameters,
snapshots, memory, transient cells and caller. This needs `Persistent`. -/
theorem sat_iff {e : SpecExpr} (pers : Persistent C e) {r : NRead C}
    (hr : e.fml C (invCtx C) = .ok r) {s : World C} {σ : State C Γ.ctx}
    (storage : Storage.resetTransient σ.storage = Storage.resetTransient s.storage)
    (net : SameNet σ.net s.net) (balance : σ.selfBalance = s.balance)
    (address : σ.tx.selfAddress = s.address) : Sat s e ↔ HoldsN σ r := by
  have hs : Sat s e ↔ HoldsN (Γ := []) s.observe r := by
    show (∃ φ, (e.fml C (invCtx C) >>= fun φ => φ []) = .ok φ ∧ _) ↔ _
    rw [hr]; rfl
  refine hs.trans (holdsN_congr (K := (· ∉ C.transientRoots)) (F := False) hr
    ⟨fun x hx _ => pers.1 x hx, .inr pers.2⟩
    ⟨fun {_ _} h hk => ?_, fun a => (net a).symm, balance.symm, address.symm, nofun, nofun⟩)
  have k := congrArg (SFields.get · h) storage
  simp only [Storage.resetTransient_get, if_neg hk] at k
  show (Storage.resetTransient s.storage).get h = _
  rw [Storage.resetTransient_get, if_neg hk, k]

/-- `Sat` on a committed world is the clause in the final state of the run. -/
theorem sat_ofState {e : SpecExpr} (pers : Persistent C e) {r : NRead C}
    (hr : e.fml C (invCtx C) = .ok r) (σ : State C Γ.ctx) : Sat (World.ofState σ) e ↔ HoldsN σ r :=
  sat_iff pers hr (Storage.resetTransient_idem _).symm (fun _ => rfl) rfl rfl

/-- An invariant does not read the time, so waiting and a rolled-back call keep it. -/
theorem Sat.atTime {e : SpecExpr} (pers : Persistent C e) (s : World C) (t : PrimTy.uint.Denote) :
    Sat (s.atTime t) e ↔ Sat s e := by
  cases hr : e.fml C (invCtx C) with
  | error =>
    have no : ∀ s : World C, ¬ Sat s e := fun s ⟨φ, h, _⟩ => by
      change (e.fml C (invCtx C) >>= fun φ => φ []) = _ at h
      rw [hr] at h; cases h
    exact ⟨fun h => (no _ h).elim, fun h => (no _ h).elim⟩
  | ok r =>
    exact (sat_iff (Γ := []) (s := s.atTime t) pers hr (σ := s.observe) (Storage.resetTransient_idem _)
      (fun _ => rfl) rfl rfl).trans
      (sat_iff (Γ := []) pers hr (σ := s.observe) (Storage.resetTransient_idem _) (fun _ => rfl) rfl rfl).symm

/-- info: 'Solidity.MachineSpec.holdsN_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holdsN_congr

/-- info: 'Solidity.MachineSpec.sat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sat_iff

end Solidity.MachineSpec
