import Solidity.Site.Playground.GoalProof.Transport.Eval
import Solidity.Calculus.CallbackHolds

/-! # Terms read alike in a contract with other functions

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-contract-transport`).
`tm_eval`, `tm_denote`, `tm_exhB`: a mapped term evaluates, denotes and runs out
of gas in the mapped state as the original does, its value carried over (a
storage reference rebuilt, a storage's observations read at rebuilt places). -/

namespace Solidity.Site.Playground.GoalProof.Transport

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ : Ctx} {H : HTy}

/-! ## Values of sorts -/

/-- A value of a sort, carried over. -/
def vden : (s : Srt) → s.Den C H → s.Den (withFuns C fs) H
  | .path _, r => sref fs r
  | .val _, v | .st, v | .sv _, v | .ident _, v | .addr _, v | .mem, v | .mv _, v | .sts _, v
  | .spath _ _, v | .kint, v => v

def sloc {T : Ty} : SLoc C T → SLoc (withFuns C fs) T
  | .ref r => .ref (sref fs r)
  | .dangling U p => .dangling U p

def unloc {T : Ty} : SLoc (withFuns C fs) T → SLoc C T
  | .ref r => .ref ⟨r.root, r.hroot, r.path⟩
  | .dangling U p => .dangling U p

/-- A storage's observations, read at carried places. -/
def tsto (o : TSto C) : TSto (withFuns C fs) :=
  ⟨fun l => o.word (unloc fs l), fun l => o.len (unloc fs l), fun l => o.has (unloc fs l)⟩

/-- A denotation, carried over. -/
def tden : (s : Srt) → s.TDen C → s.TDen (withFuns C fs)
  | .path _, l => sloc fs l
  | .st, o => tsto fs o
  | .val _, v | .sv _, v | .ident _, v | .addr _, v | .mem, v | .mv _, v | .sts _, v
  | .spath _ _, v | .kint, v => v

theorem unloc_sloc {T : Ty} (l : SLoc C T) : unloc fs (sloc fs l) = l := by cases l <;> rfl

theorem unloc_app {T U : Ty} (l : SLoc (withFuns C fs) T) (p : Path T U) :
    unloc fs (ObsLoc.app l p) = ObsLoc.app (unloc fs l) p := by cases l <;> rfl

theorem sloc_app {T U : Ty} (l : SLoc C T) (p : Path T U) :
    ObsLoc.app (sloc fs l) p = sloc fs (ObsLoc.app l p) := by cases l <;> rfl

theorem strip_sloc {T U : Ty} (l : SLoc C T) (l' : SLoc (withFuns C fs) U) :
    ObsLoc.strip? (sloc fs l) l' = ObsLoc.strip? l (unloc fs l') := by
  cases l <;> cases l' <;> rfl

theorem tsto_find {T : Ty} (o : TSto C) (l : SLoc C T) :
    (tsto fs o).find (sloc fs l) = o.find l := by
  simp only [Obs.find, tsto, unloc_app, unloc_sloc]

theorem tsto_save {T : Ty} (o : TSto C) (l : SLoc C T) (v : TVal T) :
    (tsto fs o).save (sloc fs l) v = tsto fs (o.save l v) := by
  simp only [Obs.save, tsto, strip_sloc]

theorem tsto_word {P : PrimTy} (o : TSto C) (l : SLoc C (.prim P)) :
    (tsto fs o).word (sloc fs l) = o.word l := by simp only [tsto, unloc_sloc]

theorem tsto_len {E : Ty} (o : TSto C) (l : SLoc C (.ref (.array E))) :
    (tsto fs o).len (sloc fs l) = o.len l := by simp only [tsto, unloc_sloc]

theorem tsto_obs (st : Storage C) :
    Storage.obs (C := withFuns C fs) st = tsto fs st.obs := by
  apply Obs.ext <;> intro _ q <;> cases q <;> rfl

theorem tsto_select {s r : Name} (o : TSto C) (h : C.rootType r = some (.ref (.struct s))) :
    Obs.select (C := withFuns C fs) (tsto fs o) h = o.select h := by
  apply Obs.ext <;> intro _ q <;> cases q <;> rfl

theorem tsto_shadowed {T : Ty} (o : TSto C) (r : SRef C T) :
    (sref fs r).Shadowed (tsto fs o) ↔ r.Shadowed o := by
  constructor
  · rintro ⟨E, a, i, rest, hk, hl, hr⟩
    exact ⟨E, ⟨a.root, a.hroot, a.path⟩, i, rest, hk, hl,
      congrArg (fun r : SRef (withFuns C fs) T => (⟨r.root, r.hroot, r.path⟩ : SRef C T)) hr⟩
  · rintro ⟨E, a, i, rest, hk, hl, rfl⟩
    exact ⟨E, sref fs a, i, rest, hk, hl, rfl⟩

theorem tsto_cleanTails (o : TSto C) : TSto.CleanTails (tsto fs o) ↔ TSto.CleanTails o :=
  ⟨fun h => ⟨fun r hr => h.1 (sref fs r) ((tsto_shadowed fs o r).2 hr),
      fun r hr => h.2 (sref fs r) ((tsto_shadowed fs o r).2 hr)⟩,
    fun h => ⟨fun r hr => h.1 ⟨r.root, r.hroot, r.path⟩ ((tsto_shadowed fs o _).1 hr),
      fun r hr => h.2 ⟨r.root, r.hroot, r.path⟩ ((tsto_shadowed fs o _).1 hr)⟩⟩

/-! ## Symbols -/

theorem map_idO {α : Type} (x : Option α) : x = Option.map (fun v => v) x := by cases x <;> rfl

theorem nextT_sref {E : Ty} (st : Storage C) (r : SRef C (.ref (.array E))) :
    Storage.nextT (C := withFuns C fs) st (sref fs r) = (st.nextT r).map (sref fs) := by
  unfold Storage.nextT
  rw [show Storage.find (C := withFuns C fs) st (sref fs r) = Storage.find (C := C) st r from rfl]
  cases st.find r <;> rfl

theorem atT_sref {R : RefTy} {k : PrimTy} {V : Ty} (st : Storage C) (it : IndexTy R k V)
    (r : SRef C (.ref R)) (i : k.Denote) :
    Storage.atT (C := withFuns C fs) st it (sref fs r) i = (st.atT it r i).map (sref fs) := by
  unfold Storage.atT
  rw [show Storage.checkIndex (C := withFuns C fs) st (sref fs r) it i =
    Storage.checkIndex (C := C) st r it i from rfl]
  cases st.checkIndex r it i <;> rfl

section Ops

variable (g : State C [])

theorem op0_eval {s : Srt} (o : Op0 C s) :
    (op0 fs o).eval (state fs g) = (o.eval g).map (vden fs s) := by cases o <;> rfl

theorem op1_eval {a s : Srt} (o : Op1 C a s) (x : Option (a.Den C g.H)) :
    (op1 fs o).eval (state fs g) (x.map (vden fs a)) = (o.eval g x).map (vden fs s) := by
  rw [Op1.eval_eq_evalM, Op1.eval_eq_evalM]
  cases o <;> cases x <;> first | rfl | exact map_idO _ | exact nextT_sref fs _ _

theorem op2_eval {a b s : Srt} (o : Op2 C a b s) (x : Option (a.Den C g.H))
    (y : Option (b.Den C g.H)) :
    (op2 fs o).eval (state fs g) (x.map (vden fs a)) (y.map (vden fs b)) =
      (o.eval g x y).map (vden fs s) := by
  rw [Op2.eval_eq_evalM, Op2.eval_eq_evalM]
  cases o <;> cases x <;> cases y <;> first
    | rfl
    | exact map_idO _
    | exact atT_sref fs _ _ _ _
    | exact nextT_sref fs _ _

theorem op3_eval {a b c s : Srt} (o : Op3 C a b c s) (x : Option (a.Den C g.H))
    (y : Option (b.Den C g.H)) (z : Option (c.Den C g.H)) :
    (op3 fs o).eval (state fs g) (x.map (vden fs a)) (y.map (vden fs b)) (z.map (vden fs c)) =
      (o.eval g x y z).map (vden fs s) := by
  rw [Op3.eval_eq_evalM, Op3.eval_eq_evalM]
  cases o <;> cases x <;> cases y <;> cases z <;> first
    | rfl
    | exact map_idO _
    | exact atT_sref fs _ _ _ _

theorem op0_denote {s : Srt} (o : Op0 C s) :
    (op0 fs o).denote (state fs g) = tden fs s (o.denote g) := by
  cases o <;> first | rfl | exact tsto_obs fs _

theorem op1_denote {a s : Srt} (o : Op1 C a s) (d : a.TDen C) :
    (op1 fs o).denote (state fs g) (tden fs a d) = tden fs s (o.denote g d) := by
  cases o with
  | field h => exact sloc_app fs d _
  | next =>
    show ObsLoc.app (sloc fs d) (.at (uintOfNat ((Storage.obs (C := withFuns C fs) g.storage).len
      (sloc fs d))) .nil) = _
    rw [tsto_obs, tsto_len, sloc_app]; rfl
  | select r h => exact tsto_select fs d h
  | cleanTail =>
    show (open Classical in if TSto.CleanTails (tsto fs d) then some true else none) =
      (open Classical in if TSto.CleanTails d then some true else none)
    by_cases h : TSto.CleanTails d
    · rw [if_pos h, if_pos ((tsto_cleanTails fs d).2 h)]
    · rw [if_neg h, if_neg (mt (tsto_cleanTails fs d).1 h)]
  | _ => rfl

theorem op2_denote {a b s : Srt} (o : Op2 C a b s) (x : Option (a.Den C g.H))
    (y : Option (b.Den C g.H)) (d : a.TDen C) (e : b.TDen C) :
    (op2 fs o).denote (state fs g) (x.map (vden fs a)) (y.map (vden fs b)) (tden fs a d)
      (tden fs b e) = tden fs s (o.denote g x y d e) := by
  cases o with
  | find => exact congrArg some (tsto_word fs d e)
  | len => exact congrArg lenW (tsto_len fs d e)
  | read => exact (op2_eval fs g .read x y).trans (map_idO _).symm
  | mlen => exact (op2_eval fs g .mlen x y).trans (map_idO _).symm
  | hash k => exact (op2_eval fs g (.hash k) x y).trans (map_idO _).symm
  | «at» it => exact sloc_app fs d _
  | nextIn =>
    show ObsLoc.app (sloc fs e) (.at (uintOfNat ((tsto fs d).len (sloc fs e))) .nil) = _
    rw [tsto_len, sloc_app]; rfl
  | delAt | pushSlot | pop | shrink | extend =>
    simp only [op2, Op2.denote, tden, Obs.delAt, Obs.extend, Obs.pop, tsto_find, tsto_save]
  | sfind => exact tsto_find fs d e
  | copyMem =>
    have h := (op2_eval fs g .copyMem x y).trans (map_idO _).symm
    simp only [op2] at h
    simp only [op2, Op2.denote, h]
    cases Op2.eval g .copyMem x y <;> rfl
  | anon L => cases x <;> cases y <;> exact tsto_obs fs _
  | _ => rfl

theorem op3_denote {a b c s : Srt} (o : Op3 C a b c s) (d : a.TDen C) (e : b.TDen C)
    (f : c.TDen C) :
    (op3 fs o).denote (tden fs a d) (tden fs b e) (tden fs c f) = tden fs s (o.denote d e f) := by
  cases o with
  | save | push =>
    simp only [op3, Op3.denote, tden, Obs.copyTo, Obs.push, tsto_find, tsto_save]
  | atIn it => exact sloc_app fs e _
  | _ => rfl

theorem op2_exhB {a b s : Srt} (o : Op2 C a b s) (x : Option (a.Den C H))
    (y : Option (b.Den C H)) :
    (op2 fs o).exhB (x.map (vden fs a)) (y.map (vden fs b)) = o.exhB x y := by
  cases o <;> cases x <;> cases y <;> rfl

theorem op3_exhB {a b c s : Srt} (o : Op3 C a b c s) (x : Option (a.Den C H))
    (y : Option (b.Den C H)) (z : Option (c.Den C H)) :
    (op3 fs o).exhB (x.map (vden fs a)) (y.map (vden fs b)) (z.map (vden fs c)) =
      o.exhB x y z := by
  cases o <;> cases x <;> cases y <;> cases z <;> rfl

end Ops

/-! ## Terms -/

section Terms

variable (σ : State C Γ)

theorem tm_eval : {s : Srt} → (t : Tm C Γ s) →
    (tm fs t).eval (state fs σ) = (t.eval σ).map (vden fs s)
  | _, .pvV i => congrArg some (get_env fs i σ.env)
  | _, .pvP i => get_env fs i σ.env
  | _, .pvS i => congrArg some (get_env fs i σ.env)
  | _, .pvZ i => congrArg some (get_env fs i σ.env)
  | _, .pvI i => (congrArg (Option.map (HRef.id (H := σ.H))) (get_env fs i σ.env)).trans
      (map_idO _)
  | _, .netOf i a => by
    show ((tm fs a).eval (state fs σ)).bind (Tm.netOfT (TEnv.get i (env fs σ.env))) =
      Option.map _ ((a.eval σ).bind (Tm.netOfT (TEnv.get i σ.env)))
    rw [tm_eval a, get_env]
    exact (congrArg (Option.bind · _) (map_idO (a.eval σ)).symm).trans (map_idO _)
  | _, .app0 o => op0_eval fs σ.glob o
  | _, .app1 o x => (congrArg _ (tm_eval x)).trans (op1_eval fs σ.glob o _)
  | _, .app2 o x y => (congr (congrArg _ (tm_eval x)) (tm_eval y)).trans
      (op2_eval fs σ.glob o _ _)
  | _, .app3 o x y z => (congr (congr (congrArg _ (tm_eval x)) (tm_eval y)) (tm_eval z)).trans
      (op3_eval fs σ.glob o _ _ _)

theorem tm_denote : {s : Srt} → (t : Tm C Γ s) →
    (tm fs t).denote (state fs σ) = tden fs s (t.denote σ)
  | _, .pvV i => congrArg some (get_env fs i σ.env)
  | _, .pvP i => by
    simp only [tm, Tm.denote, state, get_env, den]
    cases (TEnv.get i σ.env : Option (SRef C _)) <;> rfl
  | _, .pvS i => (congrArg (Storage.obs (C := withFuns C fs)) (get_env fs i σ.env)).trans
      (tsto_obs fs (TEnv.get i σ.env : Storage C))
  | _, .pvZ i => congrArg some (get_env fs i σ.env)
  | _, .pvI _ => rfl
  | _, .netOf i a => by
    simp only [tm, Tm.denote, tm_denote a]
    simp only [state, get_env, den, tden]
  | _, .app0 o => op0_denote fs σ.glob o
  | _, .app1 o x => (congrArg _ (tm_denote x)).trans (op1_denote fs σ.glob o _)
  | _, .app2 o x y => by
    simp only [tm, Tm.denote, tm_denote x, tm_denote y, tm_eval]
    exact op2_denote fs σ.glob o _ _ _ _
  | _, .app3 o x y z => by
    simp only [tm, Tm.denote, tm_denote x, tm_denote y, tm_denote z]
    exact op3_denote fs o _ _ _

theorem tm_exhB : {s : Srt} → (t : Tm C Γ s) → (tm fs t).exhB (state fs σ) = t.exhB σ
  | _, .netOf i a => by
    have h := tm_eval fs σ (.netOf i a)
    simp only [tm] at h
    simp only [tm, Tm.exhB, tm_exhB a, h, Option.isNone_map]
  | _, .app1 o x => by
    have h := tm_eval fs σ (.app1 o x)
    simp only [tm] at h
    simp only [tm, Tm.exhB, tm_exhB x, h, Option.isNone_map]
  | _, .app2 o x y => by
    have h := tm_eval fs σ (.app2 o x y)
    simp only [tm] at h
    simp only [tm, Tm.exhB, tm_exhB x, tm_exhB y, h, tm_eval, Option.isNone_map,
      Option.isSome_map]
    exact congrArg (· || _) (op2_exhB fs o _ _)
  | _, .app3 o x y z => by
    have h := tm_eval fs σ (.app3 o x y z)
    simp only [tm] at h
    simp only [tm, Tm.exhB, tm_exhB x, tm_exhB y, tm_exhB z, h, tm_eval, Option.isNone_map,
      Option.isSome_map]
    exact congrArg (· || _) (op3_exhB fs o _ _ _)
  | _, .pvV _ | _, .pvP _ | _, .pvS _ | _, .pvZ _ | _, .pvI _ | _, .app0 _ => rfl

end Terms

end Solidity.Site.Playground.GoalProof.Transport
