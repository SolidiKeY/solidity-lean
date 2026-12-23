import Solidity.Calculus.DecideTyped

/-!
# Reading a tracked memory

The reduction's reads (`memReadN`, `memIReadN`) hold in every state, so each
write they walk past leaves the guard that the memory returns, and forming
it reads the whole memory again.  The state a certificate tracks stands for
a memory that did return (`AgreesV.mem`), so the walk down it owes nothing:
`readU` and `ireadU` are those reads without the guards, equal to the read
wherever the memory returns, and `none` where the walk does not end.  What
they return is kept only where it has no variable (`LTm.noVar`): it is then
fresh past every binder, whatever its memory.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Semantics

variable {C : Contract}

/-! ## Terms with no variable -/

/-- `noVar` by `match`, its compiled form. -/
def noVarM : {s : Srt} → LTm C s → Bool
  | _, .var _ => false
  | _, .app0 _ | _, .err => true
  | _, .app1 _ x | _, .obsW x | _, .obsL x | _, .obsH x => noVarM x
  | _, .app2 _ x y | _, .index _ x y | _, .seq x y | _, .orElse x y => noVarM x && noVarM y
  | _, .app3 _ x y z => noVarM x && noVarM y && noVarM z
  | _, .kite a b t e => noVarM a && noVarM b && noVarM t && noVarM e

/-- Whether a term of the reduction reads no quantified variable. -/
@[implemented_by noVarM]
def noVar {s : Srt} (t : LTm C s) : Bool :=
  @LTm.rec C (fun _ _ => Bool) (fun _ => false) (fun _ => true) (fun _ _ h => h)
    (fun _ _ _ h h' => h && h') (fun _ _ _ _ h h' h'' => h && h' && h'')
    (fun _ _ _ h h' => h && h') (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ h h' => h && h') (fun _ _ h h' => h && h')
    (fun _ _ _ _ h h' h'' h''' => h && h' && h'' && h''') true s t

theorem noVar_eq_noVarM {s : Srt} (t : LTm C s) : noVar t = noVarM t := by
  induction t with
  | var | app0 | err => rfl
  | app1 _ _ ih | obsW _ ih | obsL _ ih | obsH _ ih => exact ih
  | app2 _ _ _ ih ih' | index _ _ _ ih ih' | seq _ _ ih ih' | orElse _ _ ih ih' =>
    simp only [noVarM, ← ih, ← ih']; rfl
  | app3 _ _ _ _ ih ih' ih'' => simp only [noVarM, ← ih, ← ih', ← ih'']; rfl
  | kite _ _ _ _ ih ih' ih'' ih''' => simp only [noVarM, ← ih, ← ih', ← ih'', ← ih''']; rfl

theorem noVar_eval {s : Srt} (t : LTm C s) (h : noVar t = true) (g : State C []) (ν ν' : AEnv) :
    t.eval g ν = t.eval g ν' := by
  rw [noVar_eq_noVarM] at h
  induction t with
  | var => cases h
  | app0 | err => rfl
  | app1 o x ih => rw [LTm.eval_app1, LTm.eval_app1, ih h]
  | obsW x ih | obsL x ih | obsH x ih =>
    exact congrArg (fun r => Option.bind r _) (ih h)
  | app2 o x y ih ih' =>
    simp only [noVarM, Bool.and_eq_true] at h
    rw [LTm.eval_app2, LTm.eval_app2, ih h.1, ih' h.2]
  | index it x y ih ih' =>
    simp only [noVarM, Bool.and_eq_true] at h
    rw [LTm.eval_index, LTm.eval_index, ih h.1, ih' h.2]
  | seq x y ih ih' =>
    simp only [noVarM, Bool.and_eq_true] at h
    rw [LTm.eval_seq, LTm.eval_seq, ih h.1, ih' h.2]
  | orElse x y ih ih' =>
    simp only [noVarM, Bool.and_eq_true] at h
    show Option.or (LTm.eval g ν x) (LTm.eval g ν y) = Option.or (LTm.eval g ν' x) (LTm.eval g ν' y)
    rw [ih h.1, ih' h.2]
  | app3 o x y z ih ih' ih'' =>
    simp only [noVarM, Bool.and_eq_true] at h
    rw [LTm.eval_app3, LTm.eval_app3, ih h.1.1, ih' h.1.2, ih'' h.2]
  | kite a b t e ih ih' ih'' ih''' =>
    simp only [noVarM, Bool.and_eq_true] at h
    rw [LTm.eval_kite, LTm.eval_kite, ih h.1.1.1, ih' h.1.1.2, ih'' h.1.2, ih''' h.2]

theorem noVar_fresh {s : Srt} {t : LTm C s} (h : noVar t = true) (n : Nat) : Fresh n t :=
  fun g _ _ _ _ _ => noVar_eval t h g _ _

/-! ## The reads -/

/-- `memReadN` down a memory that returns. -/
def readU (n : Nat) : {P : PrimTy} → LTm C .mem → LTm C (.addr (.prim P)) →
    Option (LTm C (.val P)) :=
  Nat.rec (motive := fun _ => {P : PrimTy} → LTm C .mem → LTm C (.addr (.prim P)) →
      Option (LTm C (.val P)))
    (fun _ _ => none)
    (fun _ ih {P} X b =>
      match X.memView with
      | .write m a v =>
        if a.hoistA.2.beqR b then
          match v.mvArg? with
          | some ⟨_, x⟩ => x.castTo?
          | none => none
        else if a.apart? b then ih m b
        else none
      | .addM m R _ =>
        if b.boundedIn m then ih m b
        else if (LTm.freshPath? m R b).bind (Ty.ref R).memberTy == some (.prim P) then
          some (.lit (PrimTy.dflt P))
        else none
      | .copySt m _ S =>
        if b.boundedIn m then ih m b
        else
          match copyFieldRd? m S (b.unstripAddr m) with
          | some y => some y
          | none =>
            match copyNewArrayRd? m S (b.unstripAddr m) with
            | some y => some y
            | none => copyPathRd? X m S b
      | .other => none) n

/-- `memIReadN` down a memory that returns. -/
def ireadU (n : Nat) : {R : RefTy} → LTm C .mem → LTm C (.addr (.ref R)) →
    Option (LTm C (.ident R)) :=
  Nat.rec (motive := fun _ => {R : RefTy} → LTm C .mem → LTm C (.addr (.ref R)) →
      Option (LTm C (.ident R)))
    (fun _ _ => none)
    (fun _ ih {_} X b =>
      match X.memView with
      | .write m a v =>
        if a.hoistA.2.beqR b then
          match v.mvArg? with
          | some ⟨_, x⟩ => x.castTo?
          | none => none
        else if a.apart? b then ih m b
        else none
      | .addM m _ _ => if b.boundedIn m then ih m b else none
      | .copySt m _ _ => if b.boundedIn m then ih m b else none
      | .other => none) n

section Sound

variable {g : State C []} {ν : AEnv}

theorem copySt_some {U : Ty} {hU : U.mapFree = true} {m : LTm C .mem} {S : LTm C (.sv U)}
    {μ' : Grown g.H (fun _ => Unit)}
    (h : ((LTm.app2 (.copySt hU) m S).eval g ν : Option (Grown g.H (fun _ => Unit))) = some μ') :
    ((m.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true) ∧
      ((S.eval g ν : Option (SVal U)).isSome = true) := by
  rw [LTm.eval_app2, Op2.eval_eq_evalM] at h
  cases hm : (m.eval g ν : Option (Grown g.H (fun _ => Unit))) with
  | none => rw [hm] at h; cases h
  | some μ =>
    cases hS : (S.eval g ν : Option (SVal U)) with
    | none => rw [hm, hS] at h; cases h
    | some s => exact ⟨rfl, rfl⟩

theorem addM_some {R : RefTy} {hR : (Ty.ref R).mapFree = true} {m : LTm C .mem}
    {μ' : Grown g.H (fun _ => Unit)}
    (h : ((LTm.app1 (.addM R hR) m).eval g ν : Option (Grown g.H (fun _ => Unit))) = some μ') :
    (m.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true := by
  rw [LTm.eval_app1, Op1.eval_eq_evalM] at h
  cases hm : (m.eval g ν : Option (Grown g.H (fun _ => Unit))) with
  | none => rw [hm] at h; cases h
  | some μ => rfl

theorem eval_seq_of_some {s' s : Srt} {d : LTm C s'} {a : LTm C s}
    (h : (d.eval g ν).isSome = true) : (LTm.seq d a).eval g ν = a.eval g ν := by
  rw [LTm.eval_seq]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx]; rfl

theorem readU_eval (n : Nat) : ∀ {P : PrimTy} (X : LTm C .mem) (b : LTm C (.addr (.prim P)))
    {y : LTm C (.val P)}, readU n X b = some y →
    (X.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true →
    (y.eval g ν : Option P.Denote) = (LTm.app2 .read X b).eval g ν := by
  induction n with
  | zero => intro P X b y h; cases h
  | succ n ih =>
    intro P X b y h hX
    obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.1 hX
    simp only [readU] at h
    split at h
    · rename_i m T a v hV
      obtain rfl := LTm.memView_write hV
      obtain ⟨μ₀, _, _, hm, -⟩ := LTm.write_some hμ
      split at h
      · rename_i hab
        cases LTm.sigma_eq_of_beqR hab
        split at h
        · rename_i u x hv
          cases LTm.castTo?_eq h
          cases v with
          | app1 o z =>
            cases o <;> simp only [LTm.mvArg?, Op1.mvArg, Option.some.injEq] at hv
            obtain ⟨-, h⟩ := Sigma.mk.inj hv
            cases h
            exact (eval_seq_of_some hX).symm.trans (LTm.read_write_hoist m _ y).symm
          | _ => simp only [LTm.mvArg?, reduceCtorEq] at hv
        · cases h
      · split at h
        · rename_i hap
          rw [LTm.read_write_apart' m a v b hap, eval_seq_of_some hX]
          exact ih m b h (by rw [hm]; rfl)
        · cases h
    · rename_i m R hR hV
      obtain rfl := LTm.memView_addM hV
      split at h
      · rename_i hb
        rw [LTm.read_addM_old m R hR b hb]
        exact ih m b h (addM_some hμ)
      · split at h
        · rename_i hf
          cases h
          rw [LTm.read_addM_fresh m R hR b (beq_iff_eq.1 hf), eval_seq_of_some (addM_some hμ)]
        · cases h
    · rename_i m U hU S hV
      obtain rfl := LTm.memView_copySt hV
      split at h
      · rename_i hb
        rw [LTm.read_copySt_old m hU S b hb, eval_seq_of_some (copySt_some hμ).2]
        exact ih m b h (copySt_some hμ).1
      · split at h
        · rename_i y' hy
          cases h
          rw [← eval_seq_of_some (a := y) hX, ← LTm.read_unstrip]
          exact (copyFieldRd?_eval hy).symm
        · split at h
          · rename_i y' hy
            cases h
            rw [← eval_seq_of_some (a := y) hX, ← LTm.read_unstrip]
            exact (copyNewArrayRd?_eval g ν hy).symm
          · rw [← eval_seq_of_some (a := y) hX]
            exact (copyPathRd?_eval h).symm
    · cases h

theorem ireadU_eval (n : Nat) : ∀ {R : RefTy} (X : LTm C .mem) (b : LTm C (.addr (.ref R)))
    {y : LTm C (.ident R)}, ireadU n X b = some y →
    (X.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true →
    (y.eval g ν : Option Nat) = (LTm.app2 .iread X b).eval g ν := by
  induction n with
  | zero => intro R X b y h; cases h
  | succ n ih =>
    intro R X b y h hX
    obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.1 hX
    simp only [ireadU] at h
    split at h
    · rename_i m T a v hV
      obtain rfl := LTm.memView_write hV
      obtain ⟨μ₀, _, _, hm, -⟩ := LTm.write_some hμ
      split at h
      · rename_i hab
        cases LTm.sigma_eq_of_beqR hab
        split at h
        · rename_i u x hv
          cases LTm.castTo?_eq h
          cases v with
          | app1 o z =>
            cases o <;> simp only [LTm.mvArg?, Op1.mvArg, Option.some.injEq] at hv
            obtain ⟨-, h⟩ := Sigma.mk.inj hv
            cases h
            exact (eval_seq_of_some hX).symm.trans (LTm.iread_write_hoist m _ y).symm
          | _ => simp only [LTm.mvArg?, reduceCtorEq] at hv
        · cases h
      · split at h
        · rename_i hap
          rw [LTm.iread_write_apart' m a v b hap, eval_seq_of_some hX]
          exact ih m b h (by rw [hm]; rfl)
        · cases h
    · rename_i m R' hR hV
      obtain rfl := LTm.memView_addM hV
      split at h
      · rename_i hb
        rw [LTm.iread_addM_old m R' hR b hb]
        exact ih m b h (addM_some hμ)
      · cases h
    · rename_i m U hU S hV
      obtain rfl := LTm.memView_copySt hV
      split at h
      · rename_i hb
        rw [LTm.iread_copySt_old m hU S b hb, eval_seq_of_some (copySt_some hμ).2]
        exact ih m b h (copySt_some hμ).1
      · cases h
    · cases h

end Sound

/-! ## A local bound to a read of the memory -/

/-- `memory`'s read by `o` at `y`, down the tracked memory `X`: the value
read, where the walk down ends in a term with no variable. -/
def readOp {Γ : Ctx} (X : LTm C .mem) {a b s : Srt} (o : Op2 C a b s) (x : Tm C Γ a)
    (y : LTm C b) : Option (LTm C s) :=
  match o, x, y with
  | .read, .app0 .memory, y =>
    bif y.hoistA.1.isEmpty then (readU memFuel X y.hoistA.2).filter noVar else none
  | .iread, .app0 .memory, y =>
    bif y.hoistA.1.isEmpty then (ireadU memFuel X y.hoistA.2).filter noVar else none
  | .mlen, .app0 .memory, y =>
    bif y.peel.1.isEmpty then some (lenAtN memFuel X y.peel.2) |>.filter noVar else none
  | _, _, _ => none

/-- A term that is a read of the memory, read down the tracked one. -/
def readTm {Γ : Ctx} (ρ : SymS C Γ) {s : Srt} (t : Tm C Γ s) : Option (LTm C s) :=
  match t with
  | .app2 o x y => match y.toL ρ with
    | some y => readOp ρ.mem o x y
    | none => none
  | _ => none

/-- A right-hand side that is a read of the memory. -/
def readRhs {Γ : Ctx} (ρ : SymS C Γ) {t : LTy} (r : Rhs C Γ t) : Option (LTm C t.bs) :=
  match r with
  | .val t => readTm ρ t
  | .mref t => readTm ρ t
  | _ => none

section Sound

variable {g : State C []} {ν : AEnv} {Γ : Ctx}

theorem readOp_sound {ρ : SymS C Γ} {a b s : Srt} {o : Op2 C a b s} {x : Tm C Γ a} {x' : LTm C a}
    (hx : x.toL ρ = some x') {y : LTm C b} {v : LTm C s} (h : readOp ρ.mem o x y = some v) :
    noVar v = true ∧ ((ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true →
      v.eval g ν = (LTm.app2 o x' y).eval g ν) := by
  unfold readOp at h
  split at h
  · cases hx
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i he
      rw [Option.filter_eq_some_iff] at h
      refine ⟨h.2, fun hX => ?_⟩
      rw [readU_eval _ _ _ h.1 hX]
      refine Eq.trans ?_ (LTm.app2_hoistA .read rfl _ _).symm
      rw [List.isEmpty_iff.1 he]
      rfl
    · cases h
  · cases hx
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i he
      rw [Option.filter_eq_some_iff] at h
      refine ⟨h.2, fun hX => ?_⟩
      rw [ireadU_eval _ _ _ h.1 hX]
      refine Eq.trans ?_ (LTm.app2_hoistA .iread rfl _ _).symm
      rw [List.isEmpty_iff.1 he]
      rfl
    · cases h
  · cases hx
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i he
      rw [Option.filter_eq_some_iff] at h
      obtain ⟨h, hv⟩ := h
      cases h
      refine ⟨hv, fun hX => ?_⟩
      obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.1 hX
      rw [lenAtN_eval _ _ _ μ hμ]
      refine Eq.trans ?_ (LTm.app2_peel .mlen rfl _ _).symm
      rw [List.isEmpty_iff.1 he]
      rfl
    · cases h
  · cases h

/-- **A read down the tracked memory is the reduction's**, where that memory
returns. -/
theorem readTm_sound {ρ : SymS C Γ} {s : Srt} {t : Tm C Γ s} {v : LTm C s}
    (h : readTm ρ t = some v) : noVar v = true ∧ ∃ w, t.toL ρ = some w ∧
      ((ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true →
        v.eval g ν = w.eval g ν) := by
  unfold readTm at h
  split at h
  · rename_i a b o x y
    split at h
    · rename_i y' hy
      have hx : ∃ x', x.toL ρ = some x' ∧ o.toL ρ x' y' = some (foldRead2 o x' y') := by
        unfold readOp at h
        split at h <;> first | exact ⟨_, rfl, rfl⟩ | cases h
      obtain ⟨x', hx, ho⟩ := hx
      obtain ⟨hv, he⟩ := readOp_sound (g := g) (ν := ν) hx h
      refine ⟨hv, foldRead2 o x' y', ?_, fun hX => (he hX).trans (foldRead2_eval g ν o x' y').symm⟩
      show (x.toL ρ).bind (fun x' => (y.toL ρ).bind (o.toL ρ x')) = _
      rw [hx, hy]
      exact ho
    · cases h
  · cases h

end Sound

/-- The state past an update that binds one local to such a read; `none` for
any other update. -/
def readUpd {Γ Δ : Ctx} (ρ : SymS C Γ) (U : Upd C Γ Δ) : Option (SymS C Δ) :=
  match U with
  | .snoc .nil (.local i r) => match readRhs ρ r with
    | some v => some ⟨ρ.loc.set i (some v), ρ.stor, ρ.mem, ρ.bal, ρ.next, ρ.netW⟩
    | none => none
  | _ => none

/-- A right-hand side's binding, read down the tracked memory. -/
theorem readRhs_sound {Γ : Ctx} {ρ : SymS C Γ} {t : LTy} {r : Rhs C Γ t} {v : LTm C t.bs}
    (h : readRhs ρ r = some v) : noVar v = true ∧ ∃ w gd, r.toL ρ = some (w, gd) ∧
      ∀ (g : State C []) (ν : AEnv),
        (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true →
          v.eval g ν = w.eval g ν := by
  unfold readRhs at h
  split at h
  · rename_i t
    obtain ⟨hv, w, hw, -⟩ := readTm_sound (g := (State.init C)) (ν := AEnv.dflt) h
    refine ⟨hv, w, _, by show (t.toL ρ).map _ = _; rw [hw]; rfl, fun g ν hX => ?_⟩
    obtain ⟨-, w', hw', he⟩ := readTm_sound (g := g) (ν := ν) h
    rw [hw] at hw'; cases hw'; exact he hX
  · rename_i t
    obtain ⟨hv, w, hw, -⟩ := readTm_sound (g := (State.init C)) (ν := AEnv.dflt) h
    refine ⟨hv, w, _, by show (t.toL ρ).map _ = _; rw [hw]; rfl, fun g ν hX => ?_⟩
    obtain ⟨-, w', hw', he⟩ := readTm_sound (g := g) (ν := ν) h
    rw [hw] at hw'; cases hw'; exact he hX
  · cases h

theorem set_set : {Γ : Ctx} → {t : LTy} → (i : Idx Γ t) → (w w' : Option (LTm C t.bs)) →
    (e : BEnv C Γ) → BEnv.set i w (BEnv.set i w' e) = BEnv.set i w e
  | _, _, .here, _, _, _ => rfl
  | _, _, .there i, w, w', e => congrArg (Prod.mk e.1) (set_set i w w' e.2)

/-- **Such an update leaves a state as good as the reduction's**: what the
one stands for, the other does. -/
theorem readUpd_sound {Γ Δ : Ctx} {ρ : SymS C Γ} {U : Upd C Γ Δ} {ρ₂ : SymS C Δ}
    (h : readUpd ρ U = some ρ₂) : ∃ ρ₁ gd, U.toLS ρ = some (ρ₁, gd) ∧
      ∀ (g : State C []) (ν : AEnv) (τ : State C Δ), Agrees g ν ρ₁ τ → ρ₁.Fresh →
        Agrees g ν ρ₂ τ ∧ ρ₂.Fresh := by
  unfold readUpd at h
  split at h
  · rename_i t i r
    split at h
    · rename_i v hr
      cases h
      obtain ⟨hv, w, gd, hw, he⟩ := readRhs_sound hr
      have hU : (Upd.snoc .nil (.local i r)).toLS ρ = some
          (⟨ρ.loc.set i (some w), ρ.stor, ρ.mem, ρ.bal, ρ.next, ρ.netW⟩, seqL .tt gd) := by
        show ((r.toL ρ).map _).map _ = _
        rw [hw]; rfl
      refine ⟨_, _, hU, fun g ν τ hA hF => ?_⟩
      have hX : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))).isSome = true := by
        have := hA.mem
        cases hm : (ρ.mem.eval g ν : Option (Grown g.H (fun _ => Unit))) with
        | some => rfl
        | none => rw [show LTm.eval g ν _ = _ from hm] at this; cases this
      have hget : ∀ {u : LTy} (j : Idx _ u) (b : LTm C u.bs),
          (ρ.loc.set i (some v)).get j = some b → ∃ b', (ρ.loc.set i (some w)).get j = some b' ∧
            b.eval g ν = b'.eval g ν := by
        intro u j b hj
        by_cases e : i.toNat = j.toNat
        · obtain rfl := Idx.ty_eq_of_toNat e
          obtain rfl := Idx.toNat_inj i j e
          rw [BEnv.get_set_same] at hj
          cases hj
          exact ⟨w, BEnv.get_set_same .., he g ν hX⟩
        · rw [BEnv.get_set_ne i j e] at hj
          exact ⟨b, by rw [BEnv.get_set_ne i j e]; exact hj, rfl⟩
      refine ⟨⟨hA.stor, hA.mem, hA.tx, hA.bal, fun j b hj => ?_, hA.net, hA.netRd,
        fun j b hj => ?_⟩, ⟨hF.stor, hF.mem, ?_, hF.bal, hF.net⟩⟩
      · obtain ⟨b', hb', hev⟩ := hget j b hj
        exact hev.trans (hA.loc j b' hb')
      · obtain ⟨b', hb', -⟩ := hget j b hj
        exact hA.netLoc j b' hb'
      · have := BEnv.Fresh.set i (w := some v) (n := ρ.next)
          (fun b hb => by cases hb; exact noVar_fresh hv _) hF.loc
        rwa [set_set] at this
    · cases h
  · cases h

end Solidity.Automation.Certificate
