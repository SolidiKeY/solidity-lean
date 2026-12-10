import Solidity.Calculus.Sound

namespace Solidity
namespace PortedStorage

open Solidity (Modality)

variable {C : Contract} {Γ : Ctx}

abbrev fpv (k : Nat) : Var := .fresh "pv" k

inductive Find (C : Contract) (Γ : Ctx) : Type where
  | assignValue {p : PrimTy} (v : Idx Γ (.val p)) (sp : Loc C Γ (.prim p)) (e : Val C Γ p)
  | popRef {E : Ty} (b : SPath C Γ (.array E))
  | callPopRef {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
      (body : Prog C ([.alias (.array E)] ++ ps) Γf)
  | callFieldRead {ps Γf : Ctx} {s : Name} {T : Ty} (lhs : SHole C Γ T) (f : Name)
      (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.struct s)] ++ ps) Γf)
      (fld : Name) (h : C.fieldType s fld = some T)
  | callIndexRead {ps Γf : Ctx} {R : RefTy} {q : PrimTy} {V : Ty} (lhs : SHole C Γ V)
      (it : IndexTy R q V) (f : Name) (args : Args C Γ ps) (r : Var)
      (body : Prog C ([.alias R] ++ ps) Γf) (ie : Val C Γ q)
  | callPush {ps Γf : Ctx} {R : RefTy} (lsv : Idx Γ (.alias R)) (f : Name) (args : Args C Γ ps)
      (r : Var) (body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf)
      (hd : (Ty.ref R).defaultOkS = true)

def assignValueProg (k : Nat) {p : PrimTy} (v : Idx Γ (.val p)) (sp : Loc C Γ (.prim p))
    (e : Val C Γ p) : Prog C Γ (.val p :: Γ) :=
  .cons (.declLocal p (fpv k) (some e))
    (.cons (.assign sp.up (.val (.simple (.local .here))))
      (.cons (.assignLocal v.there (.simple (.local .here))) .nil))

def popRefProg (k : Nat) {E : Ty} (b : SPath C Γ (.array E)) : Prog C Γ (.alias (.array E) :: Γ) :=
  .cons (.declStorage (.array E) (fsp k) (some (.path b))) .nil

def callPopRefProg (k : Nat) {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias (.array E)] ++ ps) Γf) :
    Prog C Γ (.alias (.array E) :: .alias (.array E) :: Γ) :=
  .cons (.call f args (.storage _ r) body) (popRefProg k (.alias .here))

def callFieldReadProg (k : Nat) {ps Γf : Ctx} {s : Name} {T : Ty} (lhs : SHole C Γ T) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.struct s)] ++ ps) Γf)
    (fld : Name) (h : C.fieldType s fld = some T) :
    Prog C Γ (.alias (.struct s) :: .alias (.struct s) :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage (.struct s) (fsp k) (some (.path (.alias .here))))
      (.cons (lhs.up.up.fill (.loc (.field (.alias .here) fld h))) .nil))

def callIndexReadProg (k : Nat) {ps Γf : Ctx} {R : RefTy} {q : PrimTy} {V : Ty}
    (lhs : SHole C Γ V) (it : IndexTy R q V) (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias R] ++ ps) Γf) (ie : Val C Γ q) :
    Prog C Γ (.alias R :: .alias R :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage R (fsp k) (some (.path (.alias .here))))
      (.cons (lhs.up.up.fill (.loc (.index it (.alias .here) ie.up.up))) .nil))

def callPushProg (k : Nat) {ps Γf : Ctx} {R : RefTy} (lsv : Idx Γ (.alias R)) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf)
    (hd : (Ty.ref R).defaultOkS = true) :
    Prog C Γ (.alias (.array (.ref R)) :: .alias (.array (.ref R)) :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage (.array (.ref R)) (fsp k) (some (.path (.alias .here))))
      (.cons (.rebind lsv.there.there (.push (.alias .here) hd)) .nil))

def Find.stmt (k : Nat) : Find C Γ → Stmt C Γ Γ
  | .assignValue v sp e => .block (assignValueProg k v sp e)
  | .popRef b => .block (popRefProg k b)
  | .callPopRef f args r body => .block (callPopRefProg k f args r body)
  | .callFieldRead lhs f args r body fld h => .block (callFieldReadProg k lhs f args r body fld h)
  | .callIndexRead lhs it f args r body ie => .block (callIndexReadProg k lhs it f args r body ie)
  | .callPush lsv f args r body hd => .block (callPushProg k lsv f args r body hd)

def popRefUnfoldProg (k : Nat) {E : Ty} (nsp : SPath C Γ (.array E)) :
    Prog C Γ (.alias (.array E) :: Γ) :=
  .cons (.declStorage (.array E) (fsp k) (some (.path nsp)))
    (.cons ((Find.popRef (.alias .here)).stmt (k + 1)) .nil)

def callPopRefUnfoldProg (k : Nat) {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias (.array E)] ++ ps) Γf) :
    Prog C Γ (.alias (.array E) :: .alias (.array E) :: Γ) :=
  .cons (.call f args (.storage _ r) body) (popRefUnfoldProg k (.alias .here))

/-- Whether a path is a storage pointer (`lsv`), which may be unset. -/
def isAlias {T : Ty} : SPath C Γ T → Bool
  | .alias _ => true
  | .loc _ => false

inductive Rule (C : Contract) (k : Nat) : Modality → {Γ : Ctx} → Find C Γ → Premise C Γ Γ → Prop where
  | storageCopyAssignmentValue {m : Modality} {Γ : Ctx} {p : PrimTy} {v : Idx Γ (.val p)}
      {sp : Loc C Γ (.prim p)} {e : Val C Γ p} :
      Rule C k m (.assignValue v sp e) (.unfold (assignValueProg k v sp e) (.push .refl))
  | storagePopReferenceDiscard {m : Modality} {Γ : Ctx} {E : Ty} {sp : SPath C Γ (.array E)}
      (hs : sp.isSimple = true) (hm : m = .diamond → isAlias sp = false) :
      Rule C k m (.popRef sp) (.unfold .nil .refl)
  | storagePopReference_unfold_leftFstReceiver {m : Modality} {Γ : Ctx} {E : Ty}
      {nsp : SPath C Γ (.array E)} (hs : nsp.isSimple = false) :
      Rule C k m (.popRef nsp) (.unfold (popRefUnfoldProg k nsp) (.push .refl))
  | storagePopReference_unfold_leftCallReceiver {m : Modality} {Γ ps Γf : Ctx} {E : Ty} {f : Name}
      {args : Args C Γ ps} {r : Var} {body : Prog C ([.alias (.array E)] ++ ps) Γf} :
      Rule C k m (.callPopRef f args r body)
        (.unfold (callPopRefUnfoldProg k f args r body) (.push (.push .refl)))
  | storageFieldRead_unfold_rightCallReceiver {m : Modality} {Γ ps Γf : Ctx} {s : Name} {T : Ty}
      {lhs : SHole C Γ T} {f : Name} {args : Args C Γ ps} {r : Var}
      {body : Prog C ([.alias (.struct s)] ++ ps) Γf} {fld : Name}
      {h : C.fieldType s fld = some T} :
      Rule C k m (.callFieldRead lhs f args r body fld h)
        (.unfold (callFieldReadProg k lhs f args r body fld h) (.push (.push .refl)))
  | storageIndexRead_unfold_rightCallReceiver {m : Modality} {Γ ps Γf : Ctx} {R : RefTy}
      {q : PrimTy} {V : Ty} {lhs : SHole C Γ V} {it : IndexTy R q V} {f : Name}
      {args : Args C Γ ps} {r : Var} {body : Prog C ([.alias R] ++ ps) Γf} {ie : Val C Γ q} :
      Rule C k m (.callIndexRead lhs it f args r body ie)
        (.unfold (callIndexReadProg k lhs it f args r body ie) (.push (.push .refl)))
  | storageLocalRootPush_unfold_leftCallReceiver {m : Modality} {Γ ps Γf : Ctx} {R : RefTy}
      {lsv : Idx Γ (.alias R)} {f : Name} {args : Args C Γ ps} {r : Var}
      {body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf}
      {hd : (Ty.ref R).defaultOkS = true} :
      Rule C k m (.callPush lsv f args r body hd)
        (.unfold (callPushProg k lsv f args r body hd) (.push (.push .refl)))

/-- A discarded member of a set pointer runs as nothing. -/
theorem runSt_popRef_alias (k : Nat) {E : Ty} (σ : State C Γ) (q : SRef C (.array E)) :
    Stmt.runSt (σ.push (t := .alias (.array E)) (some q))
      ((Find.popRef (.alias .here)).stmt k) = .ok (σ.push (t := .alias (.array E)) (some q)) := by
  simp only [Find.stmt, Stmt.runSt_block, popRefProg, Prog.runSt_single, Stmt.runSt_declStorage]
  rfl

theorem Rule.sound {k : Nat} {m : Modality} {F : Find C Γ} {p : Premise C Γ Γ}
    (h : Rule C k m F p) (σ : State C Γ) : Premise.Sound m (F.stmt k) p σ := by
  cases h with
  | storageCopyAssignmentValue =>
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block]
    exact congrArg (fun h => (Prog.runSt σ _).map (State.drop h)) (Subsingleton.elim _ _)
  | storageFieldRead_unfold_rightCallReceiver =>
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block]
    exact congrArg (fun h => (Prog.runSt σ _).map (State.drop h)) (Subsingleton.elim _ _)
  | storageIndexRead_unfold_rightCallReceiver =>
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block]
    exact congrArg (fun h => (Prog.runSt σ _).map (State.drop h)) (Subsingleton.elim _ _)
  | storageLocalRootPush_unfold_leftCallReceiver =>
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block]
    exact congrArg (fun h => (Prog.runSt σ _).map (State.drop h)) (Subsingleton.elim _ _)
  | storagePopReferenceDiscard hs hm =>
    rename_i E sp
    have hrun : Stmt.runSt σ ((Find.popRef sp).stmt k) = (sp.resolveT σ).map fun _ => σ := by
      simp only [Find.stmt, Stmt.runSt_block, popRefProg, Prog.runSt_single,
        Stmt.runSt_declStorage]
      cases sp.resolveT σ <;> rfl
    cases hr : sp.resolveT σ with
    | ok q =>
      have hq : Premise.Runs m ((Find.popRef sp).stmt k) (.unfold .nil .refl) σ :=
        Premise.sound_unfoldSim σ (by rw [hrun, hr]; exact TRes.Sim.refl _)
      intro _ _
      exact hq.sound
    | error e =>
      intro _ _ ω κ φ _
      rw [holds_modal_iff, runSt_cons_frames, hrun, hr]
      cases sp with
      | loc l =>
        cases l with
        | root r h => cases hr
        | field b f h => cases hs
        | index it b i => cases hs
      | «alias» i =>
        simp only [SPath.resolveT] at hr
        split at hr
        · cases hr
        · cases hr
          cases m with
          | diamond => cases hm rfl
          | box => exact ⟨trivial, nofun⟩
  | storagePopReference_unfold_leftFstReceiver hs =>
    rename_i E nsp
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block, popRefUnfoldProg, popRefProg, Prog.runSt_single]
    rw [Prog.runSt_cons, Stmt.runSt_declStorage]
    cases SPath.resolveT σ nsp with
    | error e => rfl
    | ok q =>
      show ((Prog.runSt _ (.cons _ .nil))).map _ = _
      rw [Prog.runSt_single]
      exact congrArg _ (runSt_popRef_alias (k + 1) σ q)
  | storagePopReference_unfold_leftCallReceiver =>
    rename_i ps Γf E f args r body
    refine (Premise.sound_unfold σ ?_).sound
    simp only [Find.stmt, Stmt.runSt_block, callPopRefUnfoldProg, callPopRefProg,
      popRefUnfoldProg, popRefProg]
    rw [Prog.runSt_cons, Prog.runSt_cons]
    cases Stmt.runSt σ (.call f args (.storage (.array E) r) body) with
    | error e => rfl
    | ok τ =>
      show (Prog.runSt τ _).map _ = (Prog.runSt τ _).map _
      rw [Prog.runSt_cons, Prog.runSt_single, Stmt.runSt_declStorage]
      cases SPath.resolveT τ (.alias .here) with
      | error e => rfl
      | ok q =>
        show ((Prog.runSt _ (.cons _ .nil))).map _ = _
        rw [Prog.runSt_single]
        exact congrArg _ (runSt_popRef_alias (k + 1) τ q)

end PortedStorage
end Solidity

/-- info: 'Solidity.PortedStorage.Rule.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.PortedStorage.Rule.sound
