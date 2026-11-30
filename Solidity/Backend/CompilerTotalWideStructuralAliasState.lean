import Solidity.Backend.CompilerTotalWideStructuralCoreProgramSyntax
import Solidity.Evm.Compile

/-! Exact correspondence between source alias knowledge and compiler fragments.
All identities hold for arbitrary lists; no length or live-entry premise is added. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

/-- Encoding the three independent source lifetime states. -/
def AliasLife.toFlag : AliasLife → Evm.Fl
  | .stable => .ok | .indexed => .fragile | .unreadable => .dead

def AliasLife.ofFlag : Evm.Fl → AliasLife
  | .ok => .stable | .fragile => .indexed | .dead => .unreadable

@[simp] theorem AliasLife.ofFlag_toFlag (a : AliasLife) : ofFlag a.toFlag = a := by cases a <;> rfl
@[simp] theorem AliasLife.toFlag_ofFlag (f : Evm.Fl) : (ofFlag f).toFlag = f := by cases f <;> rfl

def AliasEnv.toFrag (Γ : Ctx) (K : AliasEnv) : Evm.Frag Γ := ⟨K.map AliasLife.toFlag⟩
def AliasEnv.ofFrag {Γ : Ctx} (F : Evm.Frag Γ) : AliasEnv := F.fl.map AliasLife.ofFlag

@[simp] theorem AliasEnv.ofFrag_toFrag (Γ : Ctx) (K : AliasEnv) : ofFrag (toFrag Γ K) = K := by
  simp only [ofFrag, toFrag, List.map_map, Function.comp_def, AliasLife.ofFlag_toFlag, List.map_id']

@[simp] theorem AliasEnv.toFrag_ofFrag {Γ : Ctx} (F : Evm.Frag Γ) : toFrag Γ (ofFrag F) = F := by
  cases F
  simp only [ofFrag, toFrag, List.map_map, Function.comp_def, AliasLife.toFlag_ofFlag, List.map_id']

@[simp] theorem AliasEnv.toFrag_initial (Γ : Ctx) : toFrag Γ (initial Γ) = Evm.Frag.init Γ := by
  simp only [toFrag, initial, Evm.Frag.init, List.map_map, Function.comp_def, AliasLife.toFlag]

/-- Missing entries translate to the matching unreadable/dead defaults. -/
theorem AliasEnv.toFrag_get {Γ : Ctx} {t : LTy} (K : AliasEnv) (i : Idx Γ t) :
    (toFrag Γ K).get i = (K.at i).toFlag := by
  simp only [toFrag, Evm.Frag.get, AliasEnv.at, List.getD_eq_getElem?_getD, List.getElem?_map]
  exact Option.getD_map AliasLife.toFlag .unreadable K[i.toNat]?

@[simp] theorem AliasEnv.toFrag_push (Γ : Ctx) (K : AliasEnv) (t : LTy) (a : AliasLife) :
    toFrag (t :: Γ) (a :: K) = (toFrag Γ K).push t a.toFlag := rfl

/-- Out-of-range updates are preserved as well as in-range updates. -/
theorem AliasEnv.toFrag_set {Γ : Ctx} {t : LTy} (K : AliasEnv) (i : Idx Γ t) (a : AliasLife) :
    toFrag Γ (K.set i a) = (toFrag Γ K).set i a.toFlag := by
  simp only [toFrag, set, Evm.Frag.set, List.map_set]

theorem AliasEnv.toFrag_restrict (Γ Δ : Ctx) (K : AliasEnv) :
    toFrag Γ (restrict Γ Δ K) = (toFrag Δ K).restrict Γ := by
  simp only [toFrag, restrict, Evm.Frag.restrict, List.map_drop]

theorem AliasEnv.toFrag_after (Γ : Ctx) (K : AliasEnv) (shrinks : Bool) :
    toFrag Γ (K.after shrinks) = if shrinks then (toFrag Γ K).dropFragile else toFrag Γ K := by
  cases shrinks with
  | false => rfl
  | true =>
    simp only [after, toFrag, Evm.Frag.dropFragile, List.map_map, if_true]
    congr 2
    funext a
    cases a <;> rfl

theorem AliasEnv.toFrag_meet (Γ : Ctx) (K L : AliasEnv) :
    toFrag Γ (K.meet L) = (toFrag Γ K).meet (toFrag Γ L) := by
  simp only [toFrag, meet, Evm.Frag.meet, List.map_zipWith, List.zipWith_map]
  congr 2
  funext a b
  cases a <;> cases b <;> rfl

/-- The source free-path rule agrees with the executable three-state read test. -/
theorem aliasReadable_iff (free : Bool) (a : AliasLife) :
    AliasReadable free a ↔ (a.toFlag == .ok || (!free && a.toFlag == .fragile)) = true := by
  cases free <;> cases a <;> constructor
  all_goals first
    | exact fun _ => rfl
    | exact fun _ => .stable _
    | exact fun _ => .indexed
    | intro h; cases h

end Solidity.Backend.CompilerTotalWide.Structural
