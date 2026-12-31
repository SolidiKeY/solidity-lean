import Solidity.Calculus.Graft
import Solidity.Calculus.UpdateRules
import Solidity.Calculus.SpecPredicates.Lemmas
import Solidity.Calculus.RewritePast.Apply
import Solidity.Calculus.Symex
import Solidity.Calculus.Closers

/-!
# Reads past writes at symbolic keys

A read `find(save(s, p, v), q)` is the read of `s` where `p` and `q` part at
some step, whether or not the mapping keys before it are equal (`parts`): with
`SegT.diverges` a symbolic key ends the comparison, so `proposals[x].eta` and
`proposals[y].voteEnd` are not told apart.  `readPast` takes a read past the
last writes of a storage, `plainTm` the storage reads of a term, and `substT`
reads a term before an update.  Each has its denotation theorem, that of
`substT` for terms that are values.
-/

namespace Solidity.Examples.Stress.GovernorTimelock.Flatten
open Solidity.SpecPred Solidity
variable {C : Contract} {Γ : Ctx} {p : PrimTy}

/-- An update moved under a quantified value, its declarations too
(`Upd.liftG?` refuses them): a declared local is put below the value again. -/
def liftD : {Δ : Ctx} → Upd C Γ Δ → Option (Upd C (.val p :: Γ) (.val p :: Δ))
  | _, .nil => some .nil
  | _, .snoc U e => do pure (.snoc (← liftD U) (← e.lift?))
  | _, .pop U h => (liftD U).map (.drop · (.keep (Thin.ofExt h)))
  | _, .drop U h => (liftD U).map (.drop · (.keep h))
  | _, .decl U x r => do
    let U' ← liftD U
    let r' ← r.substH (Upd.dropTop (C := C) Γ (.val p)).held true none
    pure (.drop ((U'.decl x r').decl x (.val (.pvV .here))) (.keep (.keep (.drop .refl))))

theorem globT_liftD (σ : State C Γ) (v : p.Denote) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    {U' : Upd C (.val p :: Γ) (.val p :: Δ)} → liftD U = some U' →
      U'.globT (σ.push (t := .val p) v) = U.globT σ
  | _, .nil, _, h => by cases h; rfl
  | _, .snoc U e, _, h => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    show (U'.globT (σ.push (t := .val p) v)).bind (e'.globT (σ.push (t := .val p) v)) =
      (U.globT σ).bind (e.globT σ)
    rw [globT_liftD σ v U hU]
    cases U.globT σ with
    | none => rfl
    | some G => exact UpdElem.globT_lift? σ v e he G
  | _, .pop U _, _, hh | _, .drop U _, _, hh => by
    obtain ⟨U', hU, rfl⟩ := Option.map_eq_some_iff.1 hh
    exact globT_liftD σ v U hU
  | _, .decl U x r, _, h => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    show ((U'.globT (σ.push (t := .val p) v)).bind fun g =>
        (r'.eval (σ.push (t := .val p) v)).bind fun _ => some g).bind (fun g => some g) =
      (U.globT σ).bind fun g => (r.eval σ).bind fun _ => some g
    rw [globT_liftD σ v U hU, Rhs.eval_dropTop σ v r hr]
    cases U.globT σ <;> cases r.eval σ <;> rfl

theorem held_liftD_here (σ : State C Γ) (v : p.Denote) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    {U' : Upd C (.val p :: Γ) (.val p :: Δ)} → liftD U = some U' →
      Held.OKV (σ.push (t := .val p) v) (LTy.VDen.ofT (H := σ.H) (.val p) v) (U'.held .here)
  | _, .nil, _, h => by cases h; rfl
  | _, .snoc U e, _, h => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have ih := held_liftD_here σ v U hU
    cases e with
    | «local» i r =>
      obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.1 he
      show Held.OKV _ _ (Subst.set (Upd.held U') i.there r' .here)
      unfold Subst.set
      rw [dif_neg (show ¬ (i.there.toNat = (Idx.here : Idx (.val p :: _) (.val p)).toNat) by
        simp only [Idx.toNat]; omega)]
      exact ih
    | storage x | «memory» x =>
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 he
      exact ih
    | selfBalance _ _ | net _ _ _ | pay _ _ | netMt _ _ | setBalance _ => cases he
  | _, .pop U _, _, hh | _, .drop U _, _, hh => by
    obtain ⟨U', hU, rfl⟩ := Option.map_eq_some_iff.1 hh
    exact held_liftD_here σ v U hU
  | _, .decl U x r, _, h => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rfl

theorem held_liftD_there (σ : State C Γ) (v : p.Denote) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    {U' : Upd C (.val p :: Γ) (.val p :: Δ)} → liftD U = some U' →
      ∀ {u : LTy} (i : Idx Δ u) (w : u.VDen C), Held.OKV σ w (U.held i) →
        Held.OKV (σ.push (t := .val p) v) w (U'.held i.there)
  | _, .nil, _, h, _, i, w, hw => by cases h; exact hw
  | _, .snoc U e, _, h, u, i, w, hw => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    cases e with
    | «local» k r =>
      obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 he
      show Held.OKV _ w (Subst.set (Upd.held U') k.there r' i.there)
      have hw : Held.OKV σ w (Subst.set (Upd.held U) k r i) := hw
      unfold Subst.set at hw ⊢
      by_cases hki : k.toNat = i.toNat
      · obtain rfl := Idx.ty_eq_of_toNat hki
        obtain rfl := Idx.toNat_inj k i hki
        rw [dif_pos rfl] at hw ⊢
        show r'.eval (σ.push (t := .val p) v) = some w
        rw [Rhs.eval_dropTop σ v r hr]
        exact hw
      · rw [dif_neg hki] at hw
        rw [dif_neg (show ¬ (k.there.toNat = i.there.toNat) by simp only [Idx.toNat]; omega)]
        exact held_liftD_there σ v U hU i w hw
    | storage x | «memory» x =>
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 he
      exact held_liftD_there σ v U hU i w hw
    | selfBalance _ _ | net _ _ _ | pay _ _ | netMt _ _ | setBalance _ => cases he
  | _, .pop U e, _, hh, u, i, w, hw => by
    obtain ⟨U', hU, rfl⟩ := Option.map_eq_some_iff.1 hh
    show Held.OKV _ w (U'.held (i.wk (Thin.ofExt e)).there)
    rw [Idx.wk_ofExt]
    exact held_liftD_there σ v U hU (i.ext e) w hw
  | _, .drop U e, _, hh, u, i, w, hw => by
    obtain ⟨U', hU, rfl⟩ := Option.map_eq_some_iff.1 hh
    exact held_liftD_there σ v U hU (i.wk e) w hw
  | _, .decl U x r, _, h, u, i, w, hw => by
    simp only [liftD] at h
    obtain ⟨U', hU, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r', hr, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    cases i with
    | here =>
      show r'.eval (σ.push (t := .val p) v) = some w
      rw [Rhs.eval_dropTop σ v r hr]
      exact hw
    | there j => exact held_liftD_there σ v U hU j w hw

/-- The moved update lands on the state the update lands on, the value on top. -/
theorem lands_liftD {Δ : Ctx} {U : Upd C Γ Δ} {U' : Upd C (.val p :: Γ) (.val p :: Δ)}
    (hU : liftD U = some U') {σ : State C Γ} {g : GlobT C σ.H} {σ' : State C Δ}
    (hL : U.Lands σ g σ') (v : p.Denote) :
    U'.Lands (σ.push (t := .val p) v) g (σ'.push (t := .val p) v) := by
  refine ⟨(globT_liftD σ v U hU).trans hL.1, hL.2.1, fun i => ?_⟩
  rw [Held.OK_iff_OKV]
  cases i with
  | here => exact held_liftD_here σ v U hU
  | there j => exact held_liftD_there σ v U hU j _ ((Held.OK_iff_OKV _ _ _ _).1 (hL.2.2 j))

/-- Symbols the Theory reads by their arguments' denotations alone. -/
def byDenote {a b s : Srt} : Op2 C a b s → Bool
  | .read | .mlen | .copyMem | .hash _ | .anon _ => false
  | _ => true

/-- `SegT.diverges` going on past a symbolic key: two paths part at a later
step whether or not the keys are equal. -/
def segsPart : List SegT → List SegT → Bool
  | x :: a, y :: b => x.apart y == some true || segsPart a b
  | _, _ => false

theorem segsPart_sound : (a b : List SegT) → (p q : List Semantics.Selector) → segsPart a b = true →
    SegT.matches a p = true → SegT.matches b q = true → Theory.diverges p q = true
  | x :: a, y :: b, s :: p, t :: q, hd, ha, hb => by
    simp only [SegT.matches, Bool.and_eq_true] at ha hb
    simp only [segsPart, Bool.or_eq_true, beq_iff_eq] at hd
    simp only [Theory.diverges]
    split
    · rename_i hst
      rcases hd with hd | hd
      · exact absurd hst ((SegT.apart_sound hd ha.1 hb.1).1 rfl)
      · exact segsPart_sound a b p q hd ha.2 hb.2
    · rfl
  | [], _, _, _, hd, _, _ | _ :: _, [], _, _, hd, _, _ => nomatch hd
  | _ :: _, _ :: _, [], _, _, ha, _ => nomatch ha
  | _ :: _, _ :: _, _ :: _, [], _, _, hb => nomatch hb

/-- The two paths leave each other, at equal keys or not. -/
def parts {T U : Ty} (p : Tm C Γ (.path T)) (q : Tm C Γ (.path U)) : Bool :=
  match p.shape?, q.shape? with
  | some a, some b => segsPart a b
  | _, _ => false

/-- `findOnSaveFrame` with the sharper check. -/
theorem findOnSave_parts {s : Tm C Γ .st} {T : Ty} {P : PrimTy} {p : Tm C Γ (.path T)}
    {q : Tm C Γ (.path (.prim P))} {v : Tm C Γ (.sv T)} (h : parts p q = true) (σ : State C Γ) :
    (Tm.app2 .find (.app3 .save s p v) q).denote σ = (Tm.app2 .find s q).denote σ := by
  have hn : ObsLoc.strip? (p.denote σ) (q.denote σ) = none := by
    unfold parts at h
    split at h
    · rename_i a b ha hb
      have e := SLoc.strip?_none_of_diverges
        (segsPart_sound a b _ _ h (p.shape?_matches σ ha) (q.shape?_matches σ hb)) (.nil : Path (.prim P) (.prim P))
      rwa [ObsLoc.app_nil] at e
    · cases h
  show some (((s.denote σ).copyTo (p.denote σ) (v.denote σ)).word (q.denote σ)) =
    some ((s.denote σ).word (q.denote σ))
  rw [Obs.copyTo, Obs.save_word_frame _ _ hn]

/-- A check, by its form, that a term has a value in every state. -/
def valued {P : PrimTy} : Tm C Γ (.val P) → Bool
  | .pvV _ | .app0 (.lit _) | .app0 (.env _) | .app2 .find _ _ => true
  | _ => false

theorem valued_denote {P : PrimTy} {t : Tm C Γ (.val P)} (h : valued t = true) (σ : State C Γ) :
    ∃ v, t.denote σ = some v := by
  unfold valued at h
  split at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, Solidity.CloseS.denote_lit ..⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases h

/-- What a word written at `q` reads as, where it is a valued term. -/
def writtenW {P : PrimTy} : Tm C Γ (.sv (.prim P)) → Option (Tm C Γ (.val P))
  | .app1 .sval t => if valued t then some t else none
  | _ => none

/-- The writes that part from `q` removed, `s'` the storage below already trimmed. -/
def trimStep {P : PrimTy} (q : Tm C Γ (.path (.prim P))) {a b c k : Srt} :
    Op3 C a b c k → Tm C Γ a → Tm C Γ b → Tm C Γ c → Tm C Γ a → Tm C Γ k
  | .save (T := T), s, p, v, s' =>
    if parts p q then s' else if T = .prim P then .app3 .save s' p v else .app3 .save s p v
  | o, s, p, v, _ => .app3 o s p v

/-- A storage without its last writes that part from `q`, down to the first
operation that is no save, or a save of no word that does not part. -/
def trim {P : PrimTy} (q : Tm C Γ (.path (.prim P))) : {k : Srt} → Tm C Γ k → Tm C Γ k
  | _, .app3 o s p v => trimStep q o s p v (trim q s)
  | _, t => t

/-- The word a storage's last write put at `q`. -/
def lastStep {P : PrimTy} (q : Tm C Γ (.path (.prim P))) {a b c k : Srt} :
    Op3 C a b c k → Tm C Γ b → Tm C Γ c → Option (Tm C Γ (.val P))
  | .save (T := T), p, v =>
    if h : T = .prim P then if p.sameSegs q then writtenW (h ▸ v) else none else none
  | _, _, _ => none

/-- `lastStep` at a storage's top write. -/
def lastAt {P : PrimTy} (q : Tm C Γ (.path (.prim P))) {k : Srt} : Tm C Γ k →
    Option (Tm C Γ (.val P))
  | .app3 o _ p v => lastStep q o p v
  | _ => none

/-- `find(s, q)` past the writes of `s` (`findOnSaveFrame`, `findOnSave`). -/
def readPast {P : PrimTy} (s : Tm C Γ .st) (q : Tm C Γ (.path (.prim P))) : Tm C Γ (.val P) :=
  (lastAt q (trim q s)).getD (.app2 .find (trim q s) q)

theorem writtenW_denote {P : PrimTy} {v : Tm C Γ (.sv (.prim P))} {t : Tm C Γ (.val P)}
    (h : writtenW v = some t) (σ : State C Γ) (o : Obs (SLoc C)) (p : SLoc C (.prim P)) :
    t.denote σ = some ((o.copyTo p (v.denote σ)).word p) := by
  unfold writtenW at h
  split at h
  · split at h
    · rename_i hv
      cases h
      obtain ⟨w, hw⟩ := valued_denote hv σ
      rw [Obs.copyTo_word_same]
      show _ = some ((t.denote σ).getD (PrimTy.dflt P))
      rw [hw]; rfl
    · cases h
  · cases h

theorem trim_denote {P : PrimTy} (q : Tm C Γ (.path (.prim P))) (σ : State C Γ) :
    {k : Srt} → (s : Tm C Γ k) → (hk : k = .st) →
    (Tm.app2 .find (hk ▸ trim q s) q).denote σ = (Tm.app2 .find (hk ▸ s) q).denote σ
  | _, .app3 o s p v, hk => by
    have ih := @trim_denote P q σ _ s
    unfold trim
    cases o with
    | save =>
      have ih := ih rfl
      simp only [trimStep]
      split
      · rename_i hd
        exact ih.trans (findOnSave_parts (v := v) hd σ).symm
      · split
        · rename_i hT
          cases hT
          refine congrArg some ?_
          have ih : ((trim q s).denote σ).word (q.denote σ) = (s.denote σ).word (q.denote σ) :=
            Option.some.inj ih
          show (((trim q s).denote σ).copyTo (p.denote σ) (v.denote σ)).word (q.denote σ) =
            ((s.denote σ).copyTo (p.denote σ) (v.denote σ)).word (q.denote σ)
          rw [CloseS.copyTo_word_ite, CloseS.copyTo_word_ite, ih]
        · rfl
    | _ => rfl
  | _, .app0 _, _ | _, .app1 _ _, _ | _, .app2 _ _ _, _ | _, .pvV _, _ | _, .pvP _, _
  | _, .pvS _, _ | _, .pvI _, _ | _, .netOf _ _, _ | _, .pvZ _, _ => rfl

theorem lastAt_denote {P : PrimTy} (q : Tm C Γ (.path (.prim P))) (σ : State C Γ) {k : Srt}
    (s : Tm C Γ k) (hk : k = .st) {t : Tm C Γ (.val P)} (h : lastAt q s = some t) :
    t.denote σ = (Tm.app2 .find (hk ▸ s) q).denote σ := by
  unfold lastAt at h
  split at h
  · rename_i o s p v
    cases o with
    | save =>
      simp only [lastStep] at h
      split at h
      · rename_i hT
        cases hT
        split at h
        · rename_i hs
          refine (writtenW_denote (v := v) h σ (s.denote σ) (p.denote σ)).trans ?_
          exact congrArg (fun r => some (((s.denote σ).copyTo (p.denote σ) (v.denote σ)).word r))
            (Tm.sameSegs_denote σ hs)
        · cases h
      · cases h
    | _ => cases h
  · cases h

theorem readPast_denote {P : PrimTy} (s : Tm C Γ .st) (q : Tm C Γ (.path (.prim P)))
    (σ : State C Γ) : (readPast s q).denote σ = (Tm.app2 .find s q).denote σ := by
  refine Eq.trans ?_ (trim_denote q σ s rfl)
  unfold readPast
  cases h : lastAt q (trim q s) with
  | none => rfl
  | some t => exact lastAt_denote q σ _ rfl h

/-- One symbol rebuilt over its simplified arguments, a read taken past the
writes it leaves. -/
def plain2 {a b s : Srt} : Op2 C a b s → Tm C Γ a → Tm C Γ b → Tm C Γ s
  | .find, x, y => readPast x y
  | o, x, y => .app2 o x y

/-- `m[i]@S`, `m` a mapping, back to `m[i]`: a mapping's index reads no storage. -/
def plainAt {a b c s : Srt} : Op3 C a b c s → Tm C Γ a → Tm C Γ b → Tm C Γ c → Tm C Γ s
  | .atIn .map, _, y, z => .app2 (.at .map) y z
  | o, x, y, z => .app3 o x y z

theorem plainAt_denote (σ : State C Γ) {a b c s : Srt} (o : Op3 C a b c s) (x : Tm C Γ a)
    (y : Tm C Γ b) (z : Tm C Γ c) :
    (plainAt o x y z).denote σ = (Tm.app3 o x y z).denote σ := by
  cases o with
  | atIn it =>
    cases it with
    | map => rfl
    | arr a => cases a <;> rfl
  | _ => rfl

theorem plain2_denote (σ : State C Γ) {a b s : Srt} (o : Op2 C a b s) (x : Tm C Γ a)
    (y : Tm C Γ b) : (plain2 o x y).denote σ = (Tm.app2 o x y).denote σ := by
  cases o with
  | find => exact readPast_denote x y σ
  | _ => rfl

/-- Checks of mapping keys erased (`m[i]@S` is `m[i]`) and reads taken past
the writes they leave, but not in what a memory read, `anon` or `netOf` is of. -/
def plainTm : {k : Srt} → Tm C Γ k → Tm C Γ k
  | _, .app1 o x => .app1 o (plainTm x)
  | _, .app2 o x y => if byDenote o then plain2 o (plainTm x) (plainTm y) else .app2 o x y
  | _, .app3 o x y z => plainAt o (plainTm x) (plainTm y) (plainTm z)
  | _, t => t

/-- `plainTm` keeps the value. -/
theorem plainTm_denote (σ : State C Γ) : {k : Srt} → (t : Tm C Γ k) →
    (plainTm t).denote σ = t.denote σ
  | _, .app1 o x => congrArg (o.denote σ.glob) (plainTm_denote σ x)
  | _, .app2 o x y => by
    have hx := plainTm_denote σ x
    have hy := plainTm_denote σ y
    unfold plainTm
    split
    · rename_i h
      refine (plain2_denote σ o _ _).trans ?_
      cases o <;> first
        | exact absurd h Bool.false_ne_true
        | (simp only [Tm.denote, Op2.denote, hx, hy])
    · rfl
  | _, .app3 o x y z => by
    have hx := plainTm_denote σ x
    have hy := plainTm_denote σ y
    have hz := plainTm_denote σ z
    refine (plainAt_denote σ o _ _ _).trans ?_
    simp only [Tm.denote, hx, hy, hz]
  | _, .pvV _ | _, .pvP _ | _, .pvS _ | _, .pvI _ | _, .netOf _ _ | _, .app0 _ | _, .pvZ _ => rfl

/-- A term read before an update of the locals and the storage, or of the locals
and then the memory; `none` for any other. -/
def substT {Γ Δ : Ctx} (U : Upd C Γ Δ) {k : Srt} (t : Tm C Δ k) : Option (Tm C Γ k) :=
  match stOf U with
  | some (.app0 .storage) => (Tm.substP U.held none none t).map plainTm
  | some S => (Tm.substP U.held (some S) none t).map plainTm
  | none => match U.memLast? with
    | some M => (Tm.substP U.held none (some M) t).map plainTm
    | none => none

theorem stOf_ok {Γ Δ : Ctx} {U : Upd C Γ Δ} {σ : State C Γ} {g : GlobT C σ.H} {σ' : State C Δ}
    (hL : U.Lands σ g σ') {S : Tm C Γ .st} (hS : stOf U = some S) :
    σ.glob.SameRest σ'.glob ∧ StOK σ σ' (some S) ∧ MemOK σ σ' (none : Option (Tm C Γ .mem)) := by
  obtain ⟨st, hst, hg⟩ := glob_of_stOf σ U hS hL.1
  have h := hL.2.1.trans hg
  refine ⟨by rw [h]; exact ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · show S.eval σ = some σ'.storage
    rw [hst]; exact congrArg some (congrArg State.storage h).symm
  · show Srt.forget .mem σ'.glob.memT = _
    rw [h]; rfl

theorem substT_denote {Γ Δ : Ctx} {U : Upd C Γ Δ} {σ : State C Γ} {g : GlobT C σ.H}
    {σ' : State C Δ} (hL : U.Lands σ g σ') {q : PrimTy} {t : Tm C Δ (.val q)}
    {t' : Tm C Γ (.val q)} (h : substT U t = some t') : t'.denote σ = t.denote σ' := by
  unfold substT at h
  split at h
  · rename_i hS
    obtain ⟨hr, hs, hm⟩ := stOf_ok hL hS
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (plainTm_denote σ u).trans
      (Tm.substP_denote hL hr (stS := none) (Option.some.inj hs).symm hm t hu)
  · rename_i S _ hS
    obtain ⟨hr, hs, hm⟩ := stOf_ok hL hS
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (plainTm_denote σ u).trans (Tm.substP_denote hL hr hs hm t hu)
  · split at h
    · rename_i M hM
      obtain ⟨hr, hs, hm⟩ := MemOK.of_memLast hM hL
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (plainTm_denote σ u).trans (Tm.substP_denote hL hr hs hm t hu)
    · cases h

end Solidity.Examples.Stress.GovernorTimelock.Flatten
