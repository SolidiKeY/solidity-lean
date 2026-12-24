import Solidity.Calculus.DecideTyped

/-!
# An update that lands at the tracked state

A diamond's context owes that each of its updates lands: its right-hand
sides return.  Asked at the end of a walk, that reads every update again and,
at each write, the whole memory.  Asked where the update is applied it is
local: the tracked memory returns (`AgreesV.mem`), so a write or a read of
it lands where its address is in bounds and its value returns
(`memCondN` at the address alone).  `updLands` is that check, by evaluation;
`false` where it does not see it, never a refusal of the walk.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Semantics

variable {C : Contract} {Γ : Ctx}

/-- A question about the memory whose every word folds to `true`. -/
def asked (q : MemQ C) : Bool :=
  match memCondN memFuel q with
  | some cs => cs.all LTm.isTrueC
  | none => false

/-- A slot value that returns in the memory `X`, of its type there. -/
def mvLands (X : LTm C .mem) {T : Ty} (v : LTm C (.mv T)) : Bool :=
  match v with
  | .app1 o x => match o.refArg x with
    | some ⟨_, t⟩ => asked (.ident t X)
    | none => x.retsS
  | _ => false

/-- A term's own reading always returns. -/
def rets {s : Srt} (w : Option (LTm C s)) : Bool :=
  match w with
  | some w => w.retsS
  | none => false

/-- A question about an argument, once that is read. -/
def askedAt {s : Srt} (w : Option (LTm C s)) (q : LTm C s → Bool) : Bool :=
  match w with
  | some w => q w
  | none => false

/-- `tmLands` at a binary symbol. -/
def op2Lands (ρ : SymS C Γ) {a b s : Srt} (o : Op2 C a b s) (x : Tm C Γ a) (y : Tm C Γ b) : Bool :=
  match o, x, y with
  | .read, .app0 .memory, y => askedAt (y.toL ρ) fun y => asked (.addr y ρ.mem)
  | .iread, .app0 .memory, y => askedAt (y.toL ρ) fun y => asked (.addr y ρ.mem)
  | .mlen, .app0 .memory, y => askedAt (y.toL ρ) fun y => asked (.ident y ρ.mem)
  | .copy _, .app0 .memory, y => askedAt (y.toL ρ) fun y => (svConds y).all LTm.isTrueC
  | .copySt _, .app0 .memory, y => askedAt (y.toL ρ) fun y => (svConds y).all LTm.isTrueC
  | o, x, y => rets ((Tm.app2 o x y).toL ρ)

/-- `tmLands` at a ternary symbol. -/
def op3Lands (ρ : SymS C Γ) {a b c s : Srt} (o : Op3 C a b c s) (x : Tm C Γ a) (y : Tm C Γ b)
    (z : Tm C Γ c) : Bool :=
  match o, x, y, z with
  | .write, .app0 .memory, y, z => (askedAt (y.toL ρ) fun y => asked (.addr y ρ.mem)) &&
      askedAt (z.toL ρ) fun z => mvLands ρ.mem z
  | o, x, y, z => rets ((Tm.app3 o x y z).toL ρ)

/-- Whether a term returns at the tracked state. -/
def tmLands (ρ : SymS C Γ) {s : Srt} (t : Tm C Γ s) : Bool :=
  match t with
  | .app2 o x y => op2Lands ρ o x y
  | .app3 o x y z => op3Lands ρ o x y z
  | t => rets (t.toL ρ)

/-- Whether a right-hand side returns there. -/
def rhsLands (ρ : SymS C Γ) {t : LTy} (r : Rhs C Γ t) : Bool :=
  match r with
  | .val t => tmLands ρ t
  | .mref t => tmLands ρ t
  | .unset => true
  | .zint t => tmLands ρ t
  | _ => false

/-- Whether an element lands there. -/
def elemLands (ρ : SymS C Γ) {Δ : Ctx} (e : UpdElem C Γ Δ) : Bool :=
  match e with
  | .local _ r => rhsLands ρ r
  | .storage s => tmLands ρ s
  | .memory m => tmLands ρ m
  | _ => false

/-- **Whether an update lands at the tracked state.** -/
def updLands (ρ : SymS C Γ) : {Δ : Ctx} → Upd C Γ Δ → Bool
  | _, .nil => true
  | _, .snoc U e => updLands ρ U && elemLands ρ e
  | _, .decl U _ r => updLands ρ U && rhsLands ρ r
  | _, .pop U _ | _, .drop U _ => updLands ρ U

/-! ## Soundness -/

section Sound

variable {g : State C []} {ν : AEnv}

theorem asked_sound {q : MemQ C} (h : asked q = true) : ∃ cs, q.HoldsC g ν cs ∧ AllT g ν cs := by
  unfold asked at h
  split at h
  · rename_i cs hcs
    exact ⟨cs, memCondN_sound _ _ _ hcs, fun c hc =>
      LTm.isTrueC_eval (List.all_eq_true.1 h c hc)⟩
  · cases h

theorem svConds_all {U : Ty} {S : LTm C (.sv U)} (h : (svConds S).all LTm.isTrueC = true) :
    (S.eval g ν : Option (SVal U)).isSome = true :=
  (svConds_iff S).2 fun c hc => LTm.isTrueC_eval (List.all_eq_true.1 h c hc)

theorem addr_lands {T : Ty} {a : LTm C (.addr T)} {X : LTm C .mem}
    (h : asked (.addr a X) = true) {μ : Grown g.H (fun _ => Unit)}
    (hμ : (X.eval g ν : Option (Grown g.H (fun _ => Unit))) = some μ) :
    ∃ ad ra, (a.eval g ν : Option (MAddrT T)) = some ad ∧ ad.resolve μ.H' = some ra ∧
      (μ.heap.readAddr ra).isSome = true := by
  obtain ⟨cs, hq, hc⟩ := asked_sound (g := g) (ν := ν) h
  exact (hq μ hμ).1 hc

theorem ident_lands {R : RefTy} {t : LTm C (.ident R)} {X : LTm C .mem}
    (h : asked (.ident t X) = true) {μ : Grown g.H (fun _ => Unit)}
    (hμ : (X.eval g ν : Option (Grown g.H (fun _ => Unit))) = some μ) :
    ∃ id, (t.eval g ν : Option Nat) = some id ∧ μ.H'[id]? = some R := by
  obtain ⟨cs, hq, hc⟩ := asked_sound (g := g) (ν := ν) h
  exact (hq μ hμ).1 hc

theorem mvLands_sound {T : Ty} {v : LTm C (.mv T)} {X : LTm C .mem} (h : mvLands X v = true)
    {μ : Grown g.H (fun _ => Unit)}
    (hμ : (X.eval g ν : Option (Grown g.H (fun _ => Unit))) = some μ) :
    ∃ w mv, (v.eval g ν : Option (MvT T)) = some w ∧ MvT.toMVal μ.H' T w = some mv := by
  cases v with
  | app1 o x =>
    simp only [mvLands] at h
    split at h
    · rename_i R' t hr
      cases o <;> simp only [Op1.refArg, reduceCtorEq, Option.some.injEq] at hr
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj hr
      cases hh
      obtain ⟨id, hid, hty⟩ := ident_lands h hμ
      refine ⟨id, ⟨id, hty⟩, ?_, ?_⟩
      · rw [LTm.eval_app1, hid]; rfl
      · simp only [MvT.toMVal, HRef.ofId?, hty, dite_true]
    · rename_i hr
      cases o <;> simp only [Op1.refArg, reduceCtorEq] at hr
      obtain ⟨w, hw⟩ := LTm.retsS_eval (g := g) (ν := ν) h
      exact ⟨w, w, by rw [LTm.eval_app1, hw]; rfl, rfl⟩
  | _ => simp only [mvLands, Bool.false_eq_true] at h

theorem rets_sound {s : Srt} {w : Option (LTm C s)} (h : rets w = true) :
    ∃ w', w = some w' ∧ (w'.eval g ν).isSome = true := by
  cases w with
  | none => cases h
  | some w =>
    obtain ⟨v, hv⟩ := LTm.retsS_eval (g := g) (ν := ν) h
    exact ⟨w, rfl, by rw [hv]; rfl⟩

theorem askedAt_some {s : Srt} {w : Option (LTm C s)} {q : LTm C s → Bool}
    (h : askedAt w q = true) : ∃ w', w = some w' ∧ q w' = true := by
  cases w with
  | none => cases h
  | some w => exact ⟨w, rfl, h⟩

theorem toL_memory2 {ρ : SymS C Γ} {b s : Srt} {o : Op2 C .mem b s} {y : Tm C Γ b}
    {y' : LTm C b} {w : LTm C s} (hy : y.toL ρ = some y') (hw : o.toL ρ ρ.mem y' = some w) :
    (Tm.app2 o (.app0 .memory) y).toL ρ = some w := by
  show (some ρ.mem).bind (fun x => (y.toL ρ).bind (o.toL ρ x)) = _
  rw [hy]; exact hw

theorem tmLands_sound {ρ : SymS C Γ} {s : Srt} {t : Tm C Γ s} (h : tmLands ρ t = true)
    (hX : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true) :
    ∃ w, t.toL ρ = some w ∧ (w.eval g ν).isSome = true := by
  obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.1 hX
  unfold tmLands at h
  split at h
  · unfold op2Lands at h
    split at h
    · obtain ⟨a, ha, h⟩ := askedAt_some h
      obtain ⟨ad, ra, had, hra, hrd⟩ := addr_lands h hμ
      refine ⟨_, toL_memory2 ha rfl, ?_⟩
      rw [foldRead2_eval, LTm.eval_app2, hμ, had, Op2.eval_eq_evalM]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hrd
      simp only [Op2.evalM, Grown.readT, Option.bind_eq_bind, Option.bind_some, hra, hv]
      rfl
    · obtain ⟨a, ha, h⟩ := askedAt_some h
      obtain ⟨ad, ra, had, hra, hrd⟩ := addr_lands h hμ
      refine ⟨_, toL_memory2 ha rfl, ?_⟩
      rw [foldRead2_eval, LTm.eval_app2, hμ, had, Op2.eval_eq_evalM]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hrd
      simp only [Op2.evalM, Grown.readT, Option.bind_eq_bind, Option.bind_some, hra, hv]
      rfl
    · obtain ⟨a, ha, h⟩ := askedAt_some h
      obtain ⟨id, hid, hty⟩ := ident_lands h hμ
      refine ⟨_, toL_memory2 ha rfl, ?_⟩
      rw [foldRead2_eval, LTm.mlen_evalT, hμ, Option.bind_some, hid]
      simp only [Option.bind_some, HRef.ofId?, hty, dite_true, Option.map_some, Option.isSome_some]
    · obtain ⟨a, ha, h⟩ := askedAt_some h
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (svConds_all (g := g) (ν := ν) h)
      refine ⟨_, toL_memory2 ha rfl, ?_⟩
      rw [foldRead2_eval, LTm.eval_app2, hμ, hS, Op2.eval_eq_evalM]
      rfl
    · obtain ⟨a, ha, h⟩ := askedAt_some h
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (svConds_all (g := g) (ν := ν) h)
      refine ⟨_, toL_memory2 ha rfl, ?_⟩
      rw [LTm.eval_app2, hμ, hS, Op2.eval_eq_evalM]
      rfl
    · exact rets_sound h
  · unfold op3Lands at h
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨a, ha, h₁⟩ := askedAt_some h.1
      obtain ⟨v, hv, h₂⟩ := askedAt_some h.2
      obtain ⟨ad, ra, had, hra, hrd⟩ := addr_lands h₁ hμ
      obtain ⟨w, mv, hvw, hmv⟩ := mvLands_sound h₂ hμ
      rename_i y z _
      refine ⟨.app3 .write ρ.mem a v, ?_, ?_⟩
      · show (some ρ.mem).bind (fun x => (y.toL ρ).bind fun y' => (z.toL ρ).bind _) = _
        rw [ha, hv]; rfl
      · obtain ⟨hp, hhp⟩ := Option.isSome_iff_exists.1
          ((Heap.writeAddr_isSome μ.heap ra mv).trans hrd)
        rw [LTm.eval_app3, hμ, had, hvw, Op3.eval_eq_evalM]
        simp only [Op3.evalM, Grown.writeT, Option.bind_eq_bind, Option.bind_some, hra, hmv, hhp]
        rfl
    · exact rets_sound h
  · exact rets_sound h

theorem seqL_tt_isSome {s : Srt} {w : LTm C s} (h : (w.eval g ν).isSome = true) :
    ((seqL w (.tt : LTm C (.val .bool))).eval g ν).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  rw [seqL_eval, hv]; rfl

theorem rhsLands_sound {ρ : SymS C Γ} {t : LTy} {r : Rhs C Γ t} (h : rhsLands ρ r = true)
    (hX : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true)
    {b : LTm C t.bs} {gd : LTm C (.val .bool)} (hr : r.toL ρ = some (b, gd)) :
    (gd.eval g ν).isSome = true := by
  unfold rhsLands at h
  split at h
  · obtain ⟨w, hw, hv⟩ := tmLands_sound h hX
    simp only [Rhs.toL, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2]; exact seqL_tt_isSome hv
  · obtain ⟨w, hw, hv⟩ := tmLands_sound h hX
    simp only [Rhs.toL, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2]; exact seqL_tt_isSome hv
  · cases hr; rfl
  · obtain ⟨w, hw, hv⟩ := tmLands_sound h hX
    simp only [Rhs.toL, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2, zRets_eval]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
    exact (Option.isSome_map ..).trans (by rw [show LTm.eval g ν w = _ from hv]; rfl)
  · cases h

theorem elemLands_sound {ρ : SymS C Γ} {Δ : Ctx} {e : UpdElem C Γ Δ} (h : elemLands ρ e = true)
    (hX : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true)
    {ρ₁ ρ₂ : SymS C Δ} {gd : LTm C (.val .bool)} (hr : e.toLS ρ ρ₁ = some (ρ₂, gd)) :
    (gd.eval g ν).isSome = true := by
  unfold elemLands at h
  split at h
  · simp only [UpdElem.toLS, Option.map_eq_some_iff] at hr
    obtain ⟨⟨b, gd'⟩, hr, h'⟩ := hr
    cases h'
    exact rhsLands_sound h hX hr
  · obtain ⟨w, hw, hv⟩ := tmLands_sound h hX
    simp only [UpdElem.toLS, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2]; exact seqL_tt_isSome hv
  · obtain ⟨w, hw, hv⟩ := tmLands_sound h hX
    simp only [UpdElem.toLS, hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.2, seqMemL_tt_eval]; exact seqL_tt_isSome hv
  · cases h

/-- **An update `updLands` accepts lands** in every state the tracked one
stands for. -/
theorem updLands_sound {ρ : SymS C Γ} {τ : State C Γ} (hA : Agrees g ν ρ τ) (hF : ρ.Fresh)
    {Δ : Ctx} {U : Upd C Γ Δ} (h : updLands ρ U = true) {ρ' : SymS C Δ} {gd : LTm C (.val .bool)}
    (hU : U.toLS ρ = some (ρ', gd)) : (U.applyV τ).isSome = true := by
  have hX : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true := by
    have := hA.mem
    cases hm : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))) with
    | some => rfl
    | none => rw [show LTm.eval g ν _ = _ from hm] at this; cases this
  have key : (gd.eval g ν).isSome = true := by
    clear hA hF
    induction U generalizing gd with
    | nil => cases hU; rfl
    | snoc U e ih =>
      simp only [updLands, Bool.and_eq_true] at h
      have hU' : (U.toLS ρ).bind (fun p => (e.toLS ρ p.1).map fun q => (q.1, seqL p.2 q.2)) =
        some (ρ', gd) := hU
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hU'
      obtain ⟨⟨ρ₁, g₁⟩, h₁, ⟨ρ₂, g₂⟩, h₂, h₃⟩ := hU'
      cases h₃
      obtain ⟨_, hv⟩ := Option.isSome_iff_exists.1 (ih h.1 h₁)
      rw [seqL_eval, hv]
      exact elemLands_sound h.2 hX h₂
    | decl U x r ih =>
      simp only [updLands, Bool.and_eq_true] at h
      have hU' : (U.toLS ρ).bind (fun p => (r.toL ρ).map fun b =>
        (p.1.push (some b.1), seqL p.2 b.2)) =
        some (ρ', gd) := hU
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hU'
      obtain ⟨⟨ρ₁, g₁⟩, h₁, ⟨b, g₂⟩, h₂, h₃⟩ := hU'
      cases h₃
      obtain ⟨_, hv⟩ := Option.isSome_iff_exists.1 (ih h.1 h₁)
      rw [seqL_eval, hv]
      exact rhsLands_sound h.2 hX h₂
    | pop U e ih | drop U e ih =>
      obtain ⟨⟨ρ₁, g₁⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 (show (U.toLS ρ).map _ = _ from hU)
      cases h₂
      exact ih h h₁
  have := (Upd.toLS_sound hA hF U hU).1
  rw [this] at key
  cases hq : U.applyV τ with
  | none => rw [hq] at key; cases key
  | some => rfl

end Sound

end Solidity.Automation.Certificate
