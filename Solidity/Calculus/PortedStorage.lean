import Solidity.Calculus.Sound
import Solidity.Calculus.RuleSyntax

/-!
# Seven storage taclets the elaborator answers, as rules

solkey's `storageCopyAssignmentValue`, `storagePopReferenceDiscard`,
`storagePopReference_unfold_leftFstReceiver`,
`storagePopReference_unfold_leftCallReceiver`,
`storageFieldRead_unfold_rightCallReceiver`,
`storageIndexRead_unfold_rightCallReceiver` and
`storageLocalRootPush_unfold_leftCallReceiver` rewrite statements `Stmt` does
not have: an assignment used as a value, a member named and not called, a
call inside a read or a push bound to a pointer.  The elaborator lowers them
before a `Stmt` exists (`hoist`, the importer's `discardedK`).

`Find` is those statement forms, intrinsically typed.  A form *is* the block
of what the elaborator emits for it (`Find.stmt`; `Examples/Calculus/PortedStorage.lean`
checks the agreement with `sol{ … }` by `rfl`), so no semantics is added: its
run is that block's typed run.  `StorageTaclet` is the seven taclets over the forms,
each line solkey's (`dl[StorageTaclet C k]{ ⟨[ s; ]⟩ ⇝ p }`, read by this module's
reader, printed by `PortedStorage/Print.lean`), and `StorageTaclet.sound` is their
soundness in every typed state (`Premise.Sound`, as `Stmt.sound`'s).

Five rules' `\replacewith` is the lowered block itself, so they are
`blockEmpty`'s step read at the form.  The three `pop;` rules are not: the
discard drops the pointer's declaration, and the two unfoldings leave a
`sp.pop;` behind the capture.

**Deviation** (`storagePopReferenceDiscard`): through a storage pointer the
rule is the box's only.  The lowered declaration reads the pointer, and an
unset pointer reverts here (decision 17'), which the diamond does not accept
and `⟨[ ]⟩` does; a state variable's member has both modalities
(`Examples/Calculus/PortedStorage.lean`, `discard_unset_refuted`).
-/

namespace Solidity
namespace PortedStorage

open Solidity (Modality)

variable {C : Contract} {Γ : Ctx}

/-- The statement forms the seven taclets find, which `Stmt` does not have.
Each leaves its context as it found it. -/
inductive Find (C : Contract) (Γ : Ctx) : Type where
  /-- `v = (sp = e);` -/
  | assignValue {p : PrimTy} (v : Idx Γ (.val p)) (sp : Loc C Γ (.prim p)) (e : Val C Γ p)
  /-- `b.pop;`: the member named, not called. -/
  | popRef {E : Ty} (b : SPath C Γ (.array E))
  /-- `f(args).pop;` -/
  | callPopRef {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
      (body : Prog C ([.alias (.array E)] ++ ps) Γf)
  /-- `lhs = f(args).fld;` -/
  | callFieldRead {ps Γf : Ctx} {s : Name} {T : Ty} (lhs : SHole C Γ T) (f : Name)
      (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.struct s)] ++ ps) Γf)
      (fld : Name) (h : C.fieldType s fld = some T)
  /-- `lhs = f(args)[ie];` -/
  | callIndexRead {ps Γf : Ctx} {R : RefTy} {q : PrimTy} {V : Ty} (lhs : SHole C Γ V)
      (it : IndexTy R q V) (f : Name) (args : Args C Γ ps) (r : Var)
      (body : Prog C ([.alias R] ++ ps) Γf) (ie : Val C Γ q)
  /-- `lsv = f(args).push();` -/
  | callPush {ps Γf : Ctx} {R : RefTy} (lsv : Idx Γ (.alias R)) (f : Name) (args : Args C Γ ps)
      (r : Var) (body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf)
      (hd : (Ty.ref R).defaultOkS = true)

/-- `T se = e; sp = se; v = se;`: what `v = (sp = e);` elaborates to. -/
def assignValueProg (k : Nat) {p : PrimTy} (v : Idx Γ (.val p)) (sp : Loc C Γ (.prim p))
    (e : Val C Γ p) : Prog C Γ (.val p :: Γ) :=
  .cons (.declLocal p (fse k) (some e))
    (.cons (.assign sp.up (.val (.simple (.local .here))))
      (.cons (.assignLocal v.there (.simple (.local .here))) .nil))

/-- `T[] storage sp = b;`: what the importer reads `b.pop;` as. -/
def popRefProg (k : Nat) {E : Ty} (b : SPath C Γ (.array E)) : Prog C Γ (.alias (.array E) :: Γ) :=
  .cons (.declStorage (.array E) (fsp k) (some (.path b))) .nil

/-- `T[] storage sp = f(args);`: the call, then its pointer bound. -/
def callPopRefProg (k : Nat) {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias (.array E)] ++ ps) Γf) :
    Prog C Γ (.alias (.array E) :: .alias (.array E) :: Γ) :=
  .cons (.call f args (.storage _ r) body) (popRefProg k (.alias .here))

/-- `T storage sp = f(args); lhs = sp.fld;` -/
def callFieldReadProg (k : Nat) {ps Γf : Ctx} {s : Name} {T : Ty} (lhs : SHole C Γ T) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.struct s)] ++ ps) Γf)
    (fld : Name) (h : C.fieldType s fld = some T) :
    Prog C Γ (.alias (.struct s) :: .alias (.struct s) :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage (.struct s) (fsp k) (some (.path (.alias .here))))
      (.cons (lhs.up.up.fill (.loc (.field (.alias .here) fld h))) .nil))

/-- `T storage sp = f(args); lhs = sp[ie];`, the index read after the call. -/
def callIndexReadProg (k : Nat) {ps Γf : Ctx} {R : RefTy} {q : PrimTy} {V : Ty}
    (lhs : SHole C Γ V) (it : IndexTy R q V) (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias R] ++ ps) Γf) (ie : Val C Γ q) :
    Prog C Γ (.alias R :: .alias R :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage R (fsp k) (some (.path (.alias .here))))
      (.cons (lhs.up.up.fill (.loc (.index it (.alias .here) ie.up.up))) .nil))

/-- `T[] storage sp = f(args); lsv = sp.push();` -/
def callPushProg (k : Nat) {ps Γf : Ctx} {R : RefTy} (lsv : Idx Γ (.alias R)) (f : Name)
    (args : Args C Γ ps) (r : Var) (body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf)
    (hd : (Ty.ref R).defaultOkS = true) :
    Prog C Γ (.alias (.array (.ref R)) :: .alias (.array (.ref R)) :: Γ) :=
  .cons (.call f args (.storage _ r) body)
    (.cons (.declStorage (.array (.ref R)) (fsp k) (some (.path (.alias .here))))
      (.cons (.rebind lsv.there.there (.push (.alias .here) hd)) .nil))

/-- **A form as a statement**: the block of what the elaborator emits for it,
its fresh locals ending with it. -/
def Find.stmt (k : Nat) : Find C Γ → Stmt C Γ Γ
  | .assignValue v sp e => .block (assignValueProg k v sp e)
  | .popRef b => .block (popRefProg k b)
  | .callPopRef f args r body => .block (callPopRefProg k f args r body)
  | .callFieldRead lhs f args r body fld h => .block (callFieldReadProg k lhs f args r body fld h)
  | .callIndexRead lhs it f args r body ie => .block (callIndexReadProg k lhs it f args r body ie)
  | .callPush lsv f args r body hd => .block (callPushProg k lsv f args r body hd)

/-- `T[] storage sp = nsp; sp.pop;`, the second a form again. -/
def popRefUnfoldProg (k : Nat) {E : Ty} (nsp : SPath C Γ (.array E)) :
    Prog C Γ (.alias (.array E) :: Γ) :=
  .cons (.declStorage (.array E) (fsp k) (some (.path nsp)))
    (.cons ((Find.popRef (.alias .here)).stmt (k + 1)) .nil)

/-- `T[] storage sp = f(args); sp.pop;` -/
def callPopRefUnfoldProg (k : Nat) {ps Γf : Ctx} {E : Ty} (f : Name) (args : Args C Γ ps) (r : Var)
    (body : Prog C ([.alias (.array E)] ++ ps) Γf) :
    Prog C Γ (.alias (.array E) :: .alias (.array E) :: Γ) :=
  .cons (.call f args (.storage _ r) body) (popRefUnfoldProg k (.alias .here))

/-- Whether a path is a storage pointer (`lsv`), which may be unset. -/
def isAlias {T : Ty} : SPath C Γ T → Bool
  | .alias _ => true
  | .loc _ => false

/-! ## Reading the seven lines -/

section Reader
open Lean

/-- A piece of rule text without its spaces. -/
def squeeze (s : Syntax) : String :=
  String.mk ((s.reprint.getD "").toList.filter fun c => !c.isWhitespace)

set_option hygiene false in
/-- The seven solkey lines, each read as its rule over a `Find` form.  The
reader knows these lines and no other: any other text is left to the taclet
reader (`RuleSyntax.schemaTacletCore`). -/
scoped macro_rules
  | `(dl[ $J:term ]{ ⟨[ $s:sol_stmt; ]⟩ ⇝ $p:dl_premise }) => do
    match squeeze s, squeeze p with
    | "v=(sp=e)", "⟨[pvTypepv=e;sp=pv;v=pv;]⟩" =>
      `(∀ {m : Modality} {Γ : Ctx} {pvType : PrimTy} {v : Idx Γ (.val pvType)}
          {sp : Loc C Γ (.prim pvType)} {e : Val C Γ pvType},
          $J m (Find.assignValue v sp e) (.unfold (assignValueProg k v sp e) (.push .refl)))
    | "sp.pop", "⟨[]⟩" =>
      `(∀ {m : Modality} {Γ : Ctx} {E : Ty} {sp : SPath C Γ (.array E)}
          (_ : sp.isSimple = true) (_ : m = .diamond → isAlias sp = false),
          $J m (Find.popRef sp) (.unfold .nil .refl))
    | "nsp.pop", "⟨[aliasTypestoragesp=nsp;sp.pop;]⟩" =>
      `(∀ {m : Modality} {Γ : Ctx} {E : Ty} {nsp : SPath C Γ (.array E)}
          (_ : nsp.isSimple = false),
          $J m (Find.popRef nsp) (.unfold (popRefUnfoldProg k nsp) (.push .refl)))
    | "fc.pop", "⟨[aliasTypestoragesp=fc;sp.pop;]⟩" =>
      `(∀ {m : Modality} {Γ ps Γf : Ctx} {E : Ty} {f : Name} {args : Args C Γ ps} {r : Var}
          {body : Prog C ([.alias (.array E)] ++ ps) Γf},
          $J m (Find.callPopRef f args r body)
            (.unfold (callPopRefUnfoldProg k f args r body) (.push (.push .refl))))
    | "lhs=fc.fld", "⟨[aliasTypestoragesp=fc;lhs=sp.fld;]⟩" =>
      `(∀ {m : Modality} {Γ ps Γf : Ctx} {s : Name} {T : Ty} {lhs : SHole C Γ T} {f : Name}
          {args : Args C Γ ps} {r : Var} {body : Prog C ([.alias (.struct s)] ++ ps) Γf}
          {fld : Name} {h : C.fieldType s fld = some T},
          $J m (Find.callFieldRead lhs f args r body fld h)
            (.unfold (callFieldReadProg k lhs f args r body fld h) (.push (.push .refl))))
    | "lhs=fc[ie]", "⟨[aliasTypestoragesp=fc;lhs=sp[ie];]⟩" =>
      `(∀ {m : Modality} {Γ ps Γf : Ctx} {R : RefTy} {q : PrimTy} {V : Ty} {lhs : SHole C Γ V}
          {it : IndexTy R q V} {f : Name} {args : Args C Γ ps} {r : Var}
          {body : Prog C ([.alias R] ++ ps) Γf} {ie : Val C Γ q},
          $J m (Find.callIndexRead lhs it f args r body ie)
            (.unfold (callIndexReadProg k lhs it f args r body ie) (.push (.push .refl))))
    | "lsv=fc.push()", "⟨[aliasTypestoragesp=fc;lsv=sp.push();]⟩" =>
      `(∀ {m : Modality} {Γ ps Γf : Ctx} {R : RefTy} {lsv : Idx Γ (.alias R)} {f : Name}
          {args : Args C Γ ps} {r : Var}
          {body : Prog C ([.alias (.array (.ref R))] ++ ps) Γf}
          {hd : (Ty.ref R).defaultOkS = true},
          $J m (Find.callPush lsv f args r body hd)
            (.unfold (callPushProg k lsv f args r body hd) (.push (.push .refl))))
    | _, _ => Macro.throwUnsupported

end Reader

/-- **The seven taclets**, each solkey's line.  `storagePopReferenceDiscard`'s
side conditions: `sp` simple (solkey's), and under the diamond not a pointer
(the module's deviation). -/
inductive StorageTaclet (C : Contract) (k : Nat) : Modality → {Γ : Ctx} → Find C Γ → Premise C Γ Γ → Prop where
  | storageCopyAssignmentValue :
      dl[StorageTaclet C k]{ ⟨[ v = (sp = e); ]⟩ ⇝ ⟨[ pvType pv = e; sp = pv; v = pv; ]⟩ }
  | storagePopReferenceDiscard :
      dl[StorageTaclet C k]{ ⟨[ sp.pop; ]⟩ ⇝ ⟨[ ]⟩ }
  | storagePopReference_unfold_leftFstReceiver :
      dl[StorageTaclet C k]{ ⟨[ nsp.pop; ]⟩ ⇝ ⟨[ aliasType storage sp = nsp; sp.pop; ]⟩ }
  | storagePopReference_unfold_leftCallReceiver :
      dl[StorageTaclet C k]{ ⟨[ fc.pop; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; sp.pop; ]⟩ }
  | storageFieldRead_unfold_rightCallReceiver :
      dl[StorageTaclet C k]{ ⟨[ lhs = fc.fld; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lhs = sp.fld; ]⟩ }
  | storageIndexRead_unfold_rightCallReceiver :
      dl[StorageTaclet C k]{ ⟨[ lhs = fc[ie]; ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lhs = sp[ie]; ]⟩ }
  | storageLocalRootPush_unfold_leftCallReceiver :
      dl[StorageTaclet C k]{ ⟨[ lsv = fc.push(); ]⟩ ⇝ ⟨[ aliasType storage sp = fc; lsv = sp.push(); ]⟩ }

/-- `sp.pop;` at a set pointer `sp` runs as nothing. -/
theorem runSt_popRef_alias (k : Nat) {E : Ty} (σ : State C Γ) (q : SRef C (.array E)) :
    Stmt.runSt (σ.push (t := .alias (.array E)) (some q))
      ((Find.popRef (.alias .here)).stmt k) = .ok (σ.push (t := .alias (.array E)) (some q)) := by
  simp only [Find.stmt, Stmt.runSt_block, popRefProg, Prog.runSt_single, Stmt.runSt_declStorage]
  rfl

/-- **The seven rules are sound** in every typed state: what the premise says
of the rest of the program holds of the form's run, e.g. `⟨[ v = (total = 1); ω ]⟩ φ`
from `⟨[ uint se = 1; total = se; v = se; ω ]⟩ φ`. -/
theorem StorageTaclet.sound {k : Nat} {m : Modality} {F : Find C Γ} {p : Premise C Γ Γ}
    (h : StorageTaclet C k m F p) (σ : State C Γ) : Premise.Sound m (F.stmt k) p σ := by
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

/-- **A rule's premise, valid, gives the form's modality**: `⊨ [ v = (total = 1); ] φ`
from `⊨ [ uint se = 1; total = se; v = se; ] φ`. -/
theorem StorageTaclet.valid {k : Nat} {m : Modality} {F : Find C []} {p : Premise C [] []}
    (h : StorageTaclet C k m F p) {Γ₁ Γ₀ : Ctx} {ω : Prog C [] Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (hp : Fml.Valid (p.fml m ω κ φ)) : Fml.Valid (.modal m (.cons (F.stmt k) ω) κ φ) :=
  fun σ => h.sound σ ω κ φ (hp σ)

/-- `StorageTaclet.valid` under a value local the form reads: `⊨ ∀ uint v; [ v = (total = 1); ] φ`
from `⊨ ∀ uint v; [ uint se = 1; total = se; v = se; ] φ`. -/
theorem StorageTaclet.valid_all {k : Nat} {m : Modality} {q : PrimTy} {F : Find C [.val q]}
    {p : Premise C [.val q] [.val q]} (h : StorageTaclet C k m F p) (x : Var) {Γ₁ Γ₀ : Ctx}
    {ω : Prog C [.val q] Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (hp : Fml.Valid (.all x q (p.fml m ω κ φ))) :
    Fml.Valid (.all x q (.modal m (.cons (F.stmt k) ω) κ φ)) :=
  fun σ v => h.sound _ ω κ φ (hp σ v)

/-- `StorageTaclet.valid` under a hidden binder the form reads, a storage pointer's:
`⊨ [ p = peopleRef().push(); ] φ` for every `p`. -/
theorem StorageTaclet.valid_bind {k : Nat} {m : Modality} {t : LTy} {F : Find C [t]}
    {p : Premise C [t] [t]} (h : StorageTaclet C k m F p) (x : Var) {Γ₁ Γ₀ : Ctx}
    {ω : Prog C [t] Γ₁} {κ : Frames C Γ₁ Γ₀} {φ : Fml C Γ₀}
    (hp : Fml.Valid (.bind m x t (p.fml m ω κ φ))) :
    Fml.Valid (.bind m x t (.modal m (.cons (F.stmt k) ω) κ φ)) :=
  fun σ v => h.sound _ ω κ φ (hp σ v)

end PortedStorage
end Solidity

/-- info: 'Solidity.PortedStorage.StorageTaclet.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.PortedStorage.StorageTaclet.sound

/-- info: 'Solidity.PortedStorage.StorageTaclet.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.PortedStorage.StorageTaclet.valid

/-- info: 'Solidity.PortedStorage.StorageTaclet.valid_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.PortedStorage.StorageTaclet.valid_all

/-- info: 'Solidity.PortedStorage.StorageTaclet.valid_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.PortedStorage.StorageTaclet.valid_bind
