import Solidity.Backend.CompilerTotalWideStructuralCoverage
import Solidity.Examples.Goals.TotalWide
import Solidity.Backend.CompilerTotalWideStructural
import Solidity.Backend.Passes.Controls
import Solidity.Backend.Passes.LoopCallControls
import Solidity.Backend.Passes.CoreBoundary
import Solidity.Backend.Passes.MemoryCallScopeBoundary
import Solidity.Backend.CompilerTotalWideStructuralCalls
import Solidity.Backend.CompilerTotalWideStructuralCallsBase
import Solidity.Backend.CompilerTotalWideStructuralMemoryLoopScopes
import Solidity.Backend.CompilerTotalWideStructuralCopyConstruction
import Solidity.Backend.CompilerTotalWideStructuralMemoryLoops
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopy
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyDefaultDecl
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyWrites
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyDeletes
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyInitialization
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyCompound
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyStorage
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyAliasRebind
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyAliasDecl
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyNewArray
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyRootAllocation
import Solidity.Backend.CompilerTotalWideStructuralConstruction
import Solidity.Backend.CompilerTotalWideStructuralFixed
import Solidity.Backend.CompilerTotalWideStructuralConstructionRebind
import Solidity.Backend.CompilerTotalWideStructuralReferenceArrays
import Solidity.Backend.CompilerTotalWideStructuralObjects
import Solidity.Backend.CompilerTotalWideStructuralMemory
import Solidity.Backend.CompilerTotalWideStructuralMemoryAliasRebind
import Solidity.Backend.CompilerTotalWideStructuralMemoryDefaultDecl
import Solidity.Backend.CompilerTotalWideStructuralMemoryDeletes
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyFields
import Solidity.Backend.CompilerTotalWideStructuralMemoryAllocationField
import Solidity.Backend.CompilerTotalWideStructuralMemoryUpdates
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideStructuralCoreTotal
import Solidity.Backend.CompilerTotalWideStructuralMemoryScalars
import Solidity.Backend.CompilerTotalWideStructuralCore
import Solidity.Backend.CompilerTotalWideStructuralMemoryCaptures
import Solidity.Backend.CompilerTotalWideStructuralCoreConverse
import Solidity.Backend.CompilerTotalWideStructuralLeaves
import Solidity.Backend.CompilerTotalWideStructuralAliasState
import Solidity.Backend.CompilerTotalWideStructuralCoreSelectors
import Solidity.Backend.CompilerTotalWideStructuralCoreProgramSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax
import Solidity.Backend.CompilerTotalWideStructuralReferenceArraySyntax
import Solidity.Backend.CompilerTotalWideStructuralObjectSyntax
import Solidity.Backend.CompilerTotalWideStructuralLoopSyntax
import Solidity.Backend.CompilerTotalWideStructuralConstructionSyntax
import Solidity.Backend.CompilerTotalWideStructuralCopyConstructionSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopySyntax
import Solidity.Backend.CompilerTotalWideStructuralCallsSyntax

/-! Source-domain boundary checks for the structural-totality development.
These check independent grammar membership, operand boundaries and exact public acceptance.
The distinct frozen theorem is proved; the original goal and its pin are unchanged. -/
/-- info: proved Solidity.Goals.compilerStructuralTotalWide ← Solidity.Backend.compiler_structural_total_wide plan ac-accepted-coverage -/
#guard_msgs in
#roadmap_goal Solidity.Goals.compilerStructuralTotalWide

namespace Solidity.Examples.Goals.StructuralTotalWide
open Solidity.Backend.CompilerTotalWide.Structural

variable {C : Contract} {Γ : Ctx} {R : RefTy}

-- Stable aliases permit either mode; indexed aliases permit only ordinary reads.
example (free : Bool) : CorePathSyntax (C := C) (Γ := [.alias R]) [.stable] free
    (.alias .here) := .alias .here (.stable free)
example : CorePathSyntax (C := C) (Γ := [.alias R]) [.indexed] false
    (.alias .here) := .alias .here .indexed
example : ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [.indexed] true (.alias .here) :=
  fun | .alias _ h => nomatch h
example (free : Bool) :
    ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [.unreadable] free (.alias .here) :=
  fun | .alias _ h => nomatch h
example (free : Bool) : ¬ CorePathSyntax (C := C) (Γ := [.alias R]) [] free (.alias .here) :=
  fun | .alias _ h => nomatch h

-- Alias knowledge must not suppress scalar locals or their arithmetic.
example (i : Idx Γ (.val .uint)) : CoreValSyntax (C := C) []
    (.binop .add rfl rfl (.simple (.local i)) (.simple (.local i))) :=
  .binop .add rfl rfl (.simple (.local i)) (.simple (.local i))
example (K : AliasEnv) : ¬ CoreValSyntax (C := C) (Γ := Γ) K
    (.simple (.env .selfBalance rfl)) :=
  fun | .simple (.env _ _ h) => h rfl
example (K : AliasEnv) (l : MLoc C Γ (.prim .uint)) :
    ¬ CoreValSyntax K (.readMem l) := fun h => nomatch h
example (K : AliasEnv) (v : Val C Γ .uint) :
    ¬ CoreValSyntax K (.modular .addmod v v v) := fun h => nomatch h
example (K : AliasEnv) (k : HashKind) (b : MPath C Γ (.ref R)) :
    ¬ CoreValSyntax K (.hash k b rfl) := fun h => nomatch h

-- Array indexing is never a free path, even with a stable base alias.
example (K : AliasEnv) (b : SPath C Γ (.array .uint)) (i : Val C Γ .uint) :
    ¬ CoreLocSyntax K true (.index (.arr .dyn) b i) := fun h => nomatch h
example (K : AliasEnv) (n : Nat) (tooLarge : Evm.W ≤ n)
    (b : SPath C Γ (.ref (.fixed .uint n))) (i : Val C Γ .uint) :
    ¬ CoreLocSyntax K false (.index (.arr .fixed) b i) :=
  fun | .fixed fits _ _ => Nat.not_lt_of_ge tooLarge fits
example (K : AliasEnv) (b : SPath C Γ (.mapping .bool .uint)) (i : Val C Γ .bool) :
    ¬ CoreLocSyntax K false (.index .map b i) := fun h => nomatch h

-- Free mapping paths may still have index expressions that read indexed storage.
example (b : SPath C Γ (.mapping .uint .uint)) (a : SPath C Γ (.array .uint))
    (i : Val C Γ .uint) (K : AliasEnv) (hb : CorePathSyntax K true b)
    (ha : CorePathSyntax K false a) (hi : CoreValSyntax K i) :
    CoreLocSyntax K true (.index .map b (.read (.index (.arr .dyn) a i))) :=
  .map hb (.read (.dyn ha hi))

-- Compound targets retain scalar locals, but exclude memory targets.
example (i : Idx Γ (.val .uint)) : CoreTargetSyntax (C := C) [] (.local i) := .local i
example (K : AliasEnv) (b : MPath C Γ (.array .uint)) (i : Simple C Γ .uint) :
    ¬ CoreTargetSyntax K (.mindex .dyn b i) := fun h => nomatch h
example (K : AliasEnv) (x : Var) : CoreArgsSyntax (C := C) (Γ := Γ) K
    (.snoc .nil .bool x (.simple (.bool true))) :=
  .snoc .bool x .nil (.simple (.bool true))
example (K : AliasEnv) (x : Var) (b : SPath C Γ (.ref R)) :
    ¬ CoreArgsSyntax K (.snocStorage .nil R x b) := fun h => nomatch h

-- Binding classification preserves the free-path priority, not just readability.
example : CoreBindingSyntax (C := C) (Γ := [.alias R]) [.stable] (.alias .here) .stable :=
  .stable (.alias .here (.stable true))
example : CoreBindingSyntax (C := C) (Γ := [.alias R]) [.indexed] (.alias .here) .indexed :=
  .indexed (.alias .here .indexed) (fun | .alias _ h => nomatch h)
example : ¬ CoreBindingSyntax (C := C) (Γ := [.alias R]) [.stable] (.alias .here) .indexed :=
  fun | .indexed _ h => h (.alias .here (.stable true))
example (K : AliasEnv) (q : SPath C Γ (.ref R)) :
    ¬ CoreBindingSyntax K q .unreadable := fun h => nomatch h

-- Push/copy boundaries are independent of runtime storage capacity.
example (K : AliasEnv) (p : PrimTy) : CorePushSyntax (C := C) (Γ := Γ) K
    (T := .prim p) none := .empty p
example (K : AliasEnv) : ¬ CorePushSyntax (C := C) (Γ := Γ) K
    (T := .ref R) none := fun h => nomatch h
example (K : AliasEnv) (v : Val C Γ .bool) (hv : CoreValSyntax K v) :
    CorePushSyntax K (some (.val v)) := .value (.val hv)
example (K : AliasEnv) (q : SPath C Γ (.ref (.fixed .uint 1)))
    (hq : CorePathSyntax K false q) : CoreSourceSyntax K (.copy q rfl) := by
  apply CoreSourceSyntax.copy rfl rfl ?_ hq
  change ∀ o ∈ [0], o < Evm.W
  intro o ho
  have h : o = 0 := List.mem_singleton.mp ho
  subst o
  exact Evm.W_pos
example (K : AliasEnv) (q : SPath C Γ (.array .uint)) :
    ¬ CoreSourceSyntax K (.copy q rfl) := fun | .copy _ hs _ _ => nomatch hs
example (K : AliasEnv) (q : MPath C Γ (.ref R)) :
    ¬ CoreSourceSyntax K (.copyMem q) := fun h => nomatch h

example : CoreReturnSyntax (Γ := Γ) .none := .none
example (p : PrimTy) (r : Var) (dst : Option (Idx Γ (.val p))) :
    CoreReturnSyntax (.val p r dst) := .val p r dst
example (r : Var) : ¬ CoreReturnSyntax (Γ := Γ) (.storage R r) := fun h => nomatch h

-- A pop reads the old alias knowledge, then invalidates indexed aliases.
example : CoreStmtSyntax (C := C) (Γ := [.alias (.array .uint)]) [.indexed]
    (.pop (.alias .here)) [.unreadable] ⟨0, false, true⟩ :=
  .pop (.alias .here .indexed)
example : CoreStmtSyntax (C := C) (Γ := [.alias (.array .uint)]) [.stable]
    (.pop (.alias .here)) [.stable] ⟨0, false, true⟩ :=
  .pop (.alias .here (.stable false))

-- Both branch effects count, even under a literal condition; knowledge is met.
example : CoreStmtSyntax (C := C) (Γ := [.alias (.array .uint)]) [.indexed]
    (.ite (.simple (.bool true)) .nil (.cons (.pop (.alias .here)) .nil))
    [.unreadable] ⟨0, false, true⟩ :=
  .ite (.simple (.bool true)) (.nil [.indexed])
    (.cons (CoreStmtSyntax.pop (C := C) (Γ := [.alias (.array .uint)]) (K := [.indexed]) (.alias .here .indexed)) (.nil [.unreadable]))

-- Block-local declarations are removed, without constraining arbitrary input-list shape.
example (K : AliasEnv) (x : Var) : CoreStmtSyntax (C := C) (Γ := []) K
    (.block (.cons (.declStorage R x none) .nil)) K .zero :=
  .block (.cons (.unset R x) (.nil _))
example (K : AliasEnv) (f : Name) : CoreStmtSyntax (C := C) (Γ := Γ) K
    (.call f .nil .none .nil) K .zero := .call f .nil .none (.nil [])
example (K : AliasEnv) (ann : LoopAnn C Γ) : CoreStmtSyntax K
    (.loop ann (.simple (.bool true)) .nil) K .zero :=
  .loop ann (.simple (.bool true)) (.nil K) (by simp [AliasEnv.restrict])

-- No arbitrary zero-effect witness can hide a transfer in a loop body.
example (K L : AliasEnv) (r a : Val C Γ .uint) (e : CoreEffects)
    (h : CoreProgSyntax K (.cons (.transfer r a) .nil) L e) : e.pays = true := by
  cases h with
  | cons hs hp => cases hs; cases hp; rfl
example (K L : AliasEnv) (e : CoreEffects) :
    ¬ CoreStmtSyntax (C := C) (Γ := Γ) K .assumeFalse L e := fun h => nomatch h

-- Rebinding an alias updates its position and keeps the other entries unchanged.
example : CoreStmtSyntax (C := C) (Γ := [.alias R, .alias R]) [.unreadable, .stable]
    (.rebind .here (.path (.alias (.there .here)))) [.stable, .stable] .zero :=
  .rebind .here (.stable (.alias (.there .here) (.stable true)))

-- Finite memory permits recursive primitive-array indices and value operators.
example (K : AliasEnv) : FiniteMemoryValSyntax (C := C)
    (Γ := [.mem (.array .uint), .val .uint]) K
    (.readMem (.index .dyn (.var .here rfl)
      (.readMem (.index .dyn (.var .here rfl) (.simple (.local (.there .here))))))) :=
  .readArray (.local .here rfl)
    (.readArray (.local .here rfl) (.core (.simple (.local (.there .here)))))
example (K : AliasEnv) (n : Nat) (b : MPath C Γ (.ref (.fixed .uint n))) (i : Val C Γ .uint) :
    ¬ FiniteMemoryValSyntax K (.readMem (.index .fixed b i)) :=
  fun | .core h => nomatch h
example (K : AliasEnv) (b : MPath C Γ (.array (.ref R))) :
    ¬ FiniteMemoryValSyntax K (.mlen b rfl) := fun | .core h => nomatch h
example (K : AliasEnv) (v : Val C Γ .uint) :
    ¬ FiniteMemoryValSyntax K (.modular .addmod v v v) := fun | .core h => nomatch h

-- Extending memory values does not extend expressions inside storage indices.
example (K : AliasEnv) (s : SPath C Γ (.array .uint))
    (b : MPath C Γ (.array .uint)) (i : Val C Γ .uint) :
    ¬ FiniteMemoryValSyntax K (.read (.index (.arr .dyn) s (.readMem (.index .dyn b i)))) :=
  fun | .core (.read (.dyn _ h)) => nomatch h

-- Ordinary memory targets permit struct-field pointer paths; captures do not.
example {s f : Name} (hm : (Ty.ref (.struct s)).mapFree = true)
    (hf : C.fieldType s f = some (.array .uint)) : FiniteMemoryTargetSyntax
    (Γ := [.mem (.struct s), .val .uint])
    (.mindex .dyn (.loc (.field (.var .here hm) f hf)) (.local (.there .here))) :=
  .array (.field (.var .here hm) hf (.local .here hm)) (.local (.there .here))
example {s f : Name} (b : MPath C Γ (.ref (.struct s)))
    (hf : C.fieldType s f = some (.array .uint)) (i : Simple C Γ .uint) :
    ¬ FiniteMemoryCaptureSyntax (.mindex .dyn (.loc (.field b f hf)) i) := fun h => nomatch h
example : FiniteMemoryCaptureSyntax (C := C) (Γ := [.mem (.array .uint), .val .uint])
    (.mindex .dyn (.var .here rfl) (.local (.there .here))) :=
  .array .here rfl (.local (.there .here))
example (r : Name) (hr : C.rootType r = some .uint) :
    ¬ FiniteMemoryTargetSyntax (Γ := Γ) (.root r hr) := fun h => nomatch h
example (i : Idx Γ (.val .uint)) : FiniteMemoryCaptureSyntax (C := C) (.local i) := .local i

-- Finite defaults admit nested source structs, but not even empty fixed arrays.
example : FiniteDefaultSyntax (.ref (.struct "Account")) :=
  .struct "Account" (.cons "balance" (.prim .uint)
    (.cons "token" (.struct "Token" (.cons "value" (.prim .uint) .nil)) .nil))
example (T : Ty) (n : Nat) : ¬ FiniteDefaultSyntax (.ref (.fixed T n)) := fun h => nomatch h
example : ¬ FiniteDefaultSyntax (.array (.ref R)) := fun h => nomatch h

-- Allocating defaults require a positive base; alias declarations do not.
example (K : AliasEnv) (x : Var) : FiniteMemoryStmtSyntax (C := C) (Γ := [.mem (.array .uint)])
    0 K (.declMem (.array .uint) x (some (.alias (.var .here rfl))) rfl rfl) (.stable :: K) :=
  .declMem _ _ _ _ _ (.explicit (.alias (.local .here rfl)))
example (K : AliasEnv) (x : Var) : FiniteMemoryStmtSyntax (C := C) (Γ := []) 1 K
    (.block (.cons (.declMem (.array .uint) x none rfl rfl) .nil)) K :=
  .block (.cons (.declMem _ _ _ _ _ (.array .uint (by decide))) (.nil _))
example : ¬ FiniteMemoryInitSyntax (C := C) (Γ := Γ) 0 (R := .array .uint) none :=
  fun | .array _ h => Nat.not_lt_zero _ h

-- Memory deletion preserves indexed storage aliases, unlike core storage deletion.
example : FiniteMemoryStmtSyntax (C := C) (Γ := [.mem (.array .uint), .alias (.array .uint)])
    1 [.stable, .indexed] (.deleteMem (.var .here rfl) rfl) [.stable, .indexed] :=
  .deleteMem rfl (.array (by decide) (.local .here rfl))
example (b : Nat) (K L : AliasEnv) (c : Val C Γ .bool) :
    ¬ FiniteMemoryStmtSyntax b K (.assert c) L := fun h => nomatch h
example (b : Nat) (K L : AliasEnv) (q : SPath C Γ (.array .uint)) :
    ¬ FiniteMemoryStmtSyntax b K (.pop q) L := fun h => nomatch h

-- This branch supports a memory RHS written into scalar storage.
example (b : Nat) (K : AliasEnv) (r : Name) (hr : C.rootType r = some .uint) :
    FiniteMemoryStmtSyntax (Γ := [.mem (.array .uint), .val .uint]) b K
    (.assign (.root r hr) (.val (.readMem (.index .dyn (.var .here rfl)
      (.simple (.local (.there .here))))))) K :=
  .storageWrite (.root false r hr)
    (.readArray (.local .here rfl) (.core (.simple (.local (.there .here)))))

-- Object pointers admit fixed indexing; reference-array pointers exclude it.
example (K : AliasEnv) (n : Nat) (hm : (Ty.ref (.fixed (.ref R) n)).mapFree = true) :
    ObjectPointerSyntax (C := C) (Γ := [.mem (.fixed (.ref R) n), .val .uint]) K
    (.loc (.index .fixed (.var .here hm) (.simple (.local (.there .here))))) :=
  .index .fixed (.local .here hm) (.simple (.local (.there .here)))
example (K : AliasEnv) (n : Nat) (q : MPath C Γ (.ref (.fixed (.ref R) n))) (i : Val C Γ .uint) :
    ¬ ReferencePointerSyntax K (.loc (.index .fixed q i)) := fun h => nomatch h
example (K : AliasEnv) : ReferencePointerSyntax (C := C)
    (Γ := [.mem (.array (.array .uint)), .val .uint]) K
    (.loc (.index .dyn (.var .here rfl) (.simple (.local (.there .here))))) :=
  .index (.local .here rfl) (.simple (.local (.there .here)))

-- Objects read fixed primitive arrays, but read indices cannot themselves read memory.
example (K : AliasEnv) (n : Nat) : ObjectValSyntax (C := C)
    (Γ := [.mem (.fixed .uint n), .val .uint]) K
    (.readMem (.index .fixed (.var .here rfl) (.simple (.local (.there .here))))) :=
  .read .fixed (.local .here rfl) (.simple (.local (.there .here)))
example (K : AliasEnv) (q : MPath C Γ (.array .uint)) (i : Val C Γ .uint) :
    ¬ ObjectValSyntax K (.readMem (.index .dyn q (.readMem (.index .dyn q i)))) :=
  fun | .core h => nomatch h | .read _ _ h => nomatch h

-- Reference-array writes preserve knowledge and do not admit scalar declarations.
example (K : AliasEnv) : ReferenceArrayProgSyntax (C := C) (Γ := [.mem (.array .uint), .val .uint]) K
    (.cons (.assignMem (.index .dyn (.var .here rfl) (.simple (.local (.there .here))))
      (.val (.simple (.local (.there .here))))) .nil) K :=
  .cons (.primitive (.local .here rfl) (.simple (.local (.there .here)))
    (.simple (.local (.there .here)))) (.nil K)
example (K L : AliasEnv) (x : Var) :
    ¬ ReferenceArrayStmtSyntax (C := C) (Γ := Γ) K (.declLocal .bool x (some (.simple (.bool true)))) L :=
  fun h => nomatch h
example (K : AliasEnv) (x : Var) : ObjectProgSyntax (C := C) (Γ := Γ) K
    (.cons (.declLocal .bool x (some (.simple (.bool true)))) .nil) (.stable :: K) :=
  .cons (.declare x (.core (.simple (.bool true)))) (.nil _)
example (K L : AliasEnv) (x : Var) :
    ¬ ObjectStmtSyntax (C := C) (Γ := Γ) K (.declLocal .bool x none) L := fun h => nomatch h
example (K L : AliasEnv) (P : Prog C Γ Γ) :
    ¬ ObjectStmtSyntax K (.block P) L := fun h => nomatch h
example (K L : AliasEnv) (P : Prog C Γ Γ) :
    ¬ ReferenceArrayStmtSyntax K (.block P) L := fun h => nomatch h

-- Memory loops may allocate scoped locals; no extra runtime-capacity premise is imposed.
example (K : AliasEnv) (ann : LoopAnn C []) (x : Var) : MemoryLoopStmtSyntax 1 K
    (.loop ann (.simple (.bool true)) (.cons (.declMem (.array .uint) x none rfl rfl) .nil)) K :=
  .loop ann (.core (.simple (.bool true)))
    (.cons (.declMem _ _ _ _ _ (.array .uint (by decide))) (.nil _)) rfl
example (b : Nat) (K : AliasEnv) : MemoryLoopProgSyntax (C := C) (Γ := Γ) b K
    (.cons .revert .nil) K := .cons (.finite (.revert K)) (.nil K)

-- Scoped loops admit surrounding blocks and conditionals; the basic family does not.
example (ann : LoopAnn C []) : MemoryLoopScopeStmtSyntax 0 []
    (.block (.cons (.loop ann (.simple (.bool true)) .nil) .nil)) [] :=
  .block (.cons (.base (.loop ann (.core (.simple (.bool true))) (.nil []) rfl)) (.nil []))
example (ann : LoopAnn C []) : MemoryLoopScopeStmtSyntax 0 []
    (.ite (.simple (.bool true)) (.cons (.loop ann (.simple (.bool true)) .nil) .nil) .nil) [] :=
  .ite (.core (.simple (.bool true)))
    (.cons (.base (.loop ann (.core (.simple (.bool true))) (.nil []) rfl)) (.nil [])) (.nil [])
example (b : Nat) (K L : AliasEnv) (ann : LoopAnn C Γ) : ¬ MemoryLoopStmtSyntax b K
    (.block (.cons (.loop ann (.simple (.bool true)) .nil) .nil)) L := by
  intro h
  cases h with
  | finite h => cases h with
    | block hp => cases hp with
      | cons hs _ => nomatch hs

-- Even the scoped family keeps loop bodies finite: no nested loop is admitted.
example (b : Nat) (K L : AliasEnv) (ann : LoopAnn C Γ) : ¬ MemoryLoopScopeStmtSyntax b K
    (.loop ann (.simple (.bool true)) (.cons (.loop ann (.simple (.bool true)) .nil) .nil)) L := by
  intro h
  cases h with
  | base h => cases h with
    | finite h => nomatch h
    | loop _ _ hp _ => cases hp with
      | cons hs _ => nomatch hs

-- Construction defaults differ from finite defaults: fixed primitives are supported.
example (n : Nat) : ConstructionDefaultSyntax (.fixed .uint n) := .fixedPrimitive .uint n
example : ConstructionDefaultSyntax (.struct "Token") := .struct "Token" (.cons "value" .uint .nil)
example (n : Nat) : ¬ ConstructionDefaultSyntax (.fixed (.ref (.struct "Account")) n) := by
  intro h
  cases h with
  | fixedReference _ h => cases h with
    | struct _ h => cases h with
      | cons _ _ h => cases h

-- Literal zero bypasses unsupported element defaults; an arbitrary local does not.
example : ConstructionNewSyntax (C := C) (Γ := Γ) (E := .ref (.struct "Account")) (.lit 0 rfl) :=
  .empty _
example (i : Idx Γ (.val .uint)) :
    ¬ ConstructionNewSyntax (C := C) (E := .ref (.struct "Account")) (.local i) := by
  intro h
  cases h with
  | reference _ _ h => cases h with
    | struct _ h => cases h with
      | cons _ _ h => cases h
example (i : Idx Γ (.val .uint)) :
    ConstructionNewSyntax (C := C) (E := .array (.ref (.struct "Account"))) (.local i) :=
  .nested _ (.local i)

-- Nonallocating object clauses remain available at base zero; defaults allocate.
example (K : AliasEnv) (x : Var) : ConstructionProgSyntax (C := C) (Γ := Γ) 0 K
    (.cons (.declLocal .bool x (some (.simple (.bool true)))) .nil) (.stable :: K) :=
  .cons (.object (.declare x (.core (.simple (.bool true))))) (.nil _)
example (K : AliasEnv) (x : Var) : ConstructionProgSyntax (C := C) (Γ := Γ) 1 K
    (.cons (.declMem (.fixed .uint 0) x none rfl rfl) .nil) (.stable :: K) :=
  .cons (.defaultRef _ x rfl rfl (by decide) (.fixedPrimitive .uint 0)) (.nil _)
example (b : Nat) (K L : AliasEnv) (P : Prog C Γ Γ) :
    ¬ ConstructionStmtSyntax b K (.block P) L := fun | .object h => nomatch h

-- Dynamic copies invalidate indexed aliases even though the source statement does not shrink.
example {p : PrimTy} {dst : Loc C Γ (.array (.prim p))}
    {src : MPath C Γ (.array (.prim p))} (hl : CoreLocSyntax [.indexed] false dst)
    (hp : MemoryPointerSyntax src) :
    FixedMemoryStmtSyntax [.indexed] (.assignFromMem dst src) [.unreadable] := .array hl hp
example (K : AliasEnv) {n : Nat} {dst : Loc C Γ (.ref (.fixed .uint n))}
    {src : MPath C Γ (.ref (.fixed .uint n))} (hl : CoreLocSyntax K false dst)
    (hp : MemoryPointerSyntax src) (hn : n < Evm.W) :
    FixedMemoryStmtSyntax K (.assign dst (.copyMem src)) K := .copy hl hp hn
example (K L : AliasEnv) (dst : Loc C Γ (.ref (.fixed .uint Evm.W)))
    (src : MPath C Γ (.ref (.fixed .uint Evm.W))) :
    ¬ FixedMemoryStmtSyntax K (.assignFromMem dst src) L := by
  intro h
  cases h with
  | fixed _ _ h => exact (Nat.lt_irrefl _ h)
example (K L : AliasEnv) (i : Idx Γ (.val .bool)) :
    ¬ FixedMemoryStmtSyntax (C := C) K (.assignLocal i (.simple (.bool true))) L := fun h => nomatch h

-- The union accepts construction and checks in sequence, including at base zero.
example (K : AliasEnv) (i : Idx Γ (.val .bool)) : CopyConstructionProgSyntax (C := C) 0 K
    (.cons (.assignLocal i (.simple (.bool true))) (.cons (.require (.simple (.bool true))) .nil)) K :=
  .cons (.construction (.object (.assign i (.core (.simple (.bool true))))))
    (.cons (.fixed (.require (.core (.simple (.bool true))))) (.nil _))
-- Moving the same construction leaf inside a block is outside this family's language.
example (b : Nat) (K L : AliasEnv) (i : Idx Γ (.val .bool)) :
    ¬ CopyConstructionStmtSyntax (C := C) b K
      (.block (.cons (.assignLocal i (.simple (.bool true))) .nil)) L := by
  intro h
  cases h with
  | construction h => cases h with | object h => nomatch h
  | fixed h => cases h with | block h => cases h with | cons h _ => nomatch h

-- Storage-copy defaults retain the older primitive-field boundary.
example : MemoryCopyInitSyntax (C := C) (Γ := Γ) 1
    (none : Option (MRhs C Γ (.struct "Token"))) :=
  .struct "Token" (by decide) (.cons "value" .uint .nil)
example (b : Nat) : ¬ MemoryCopyInitSyntax (C := C) (Γ := Γ) b
    (none : Option (MRhs C Γ (.struct "Account"))) := by
  intro h
  cases h with | struct _ _ h => cases h with | cons _ _ h => cases h
example (b : Nat) (K L : AliasEnv) {s : Name} {q : MPath C Γ (.struct s)}
    (f : Name) (hf : C.fieldType s f = some (.array .uint)) (n : Simple C Γ .uint) :
    ¬ MemoryCopyStmtSyntax b K (.assignNew (.mem (.field q f hf)) n rfl) L := fun h => nomatch h
example (b : Nat) (K : AliasEnv) {p : PrimTy} {dst : Loc C Γ (.array (.prim p))}
    {src : MPath C Γ (.array (.prim p))} (hl : CoreLocSyntax K false dst)
    (hp : MemoryPointerSyntax src) : MemoryCopyProgSyntax b K
    (.cons (.assignFromMem dst src) (.cons (.require (.simple (.bool true))) .nil)) (K.after true) :=
  .cons (.arrayCopy hl hp) (.cons (.require (.core (.simple (.bool true)))) (.nil _))

-- A direct empty call is admitted from source expansion at its exact height, even at base zero.
example : MemoryCallsProgSyntax (C := C) (Γ := []) 0 []
    (.cons (.call "empty" .nil .none (.nil : Prog C [] [])) .nil) [] := by
  refine ⟨?_, rfl⟩
  exact .cons 0 (.none 0 "empty" .nil .nil
    (.zero (.cons (.block (.cons (.block (.nil [])) (.nil []))) (.nil [])))) (.nil 0 [])
example (b n : Nat) (K L : AliasEnv) (ann : LoopAnn C Γ) {Δ : Ctx} (body : Prog C Γ Δ) :
    ¬ MemoryCallsStmtSyntax b (n + 1) K (.loop ann (.simple (.bool true)) body) L :=
  fun | .finite _ h => nomatch h
example (b : Nat) (K L : AliasEnv) : ¬ MemoryCallsAtDepthSyntax (C := C) (Γ := []) b 0 K
    (.cons (.call "empty" .nil .none (.nil : Prog C [] [])) .nil) L := by
  intro h
  cases h with | zero h => cases h with | cons h _ => nomatch h

-- Executable leaf boundaries: unsupported environment reads and indexed pointers refuse.
example : Evm.simpleIn (.env .selfBalance rfl : Simple C Γ .uint) ≠ true := by
  intro h
  have hs := (simpleSyntax_iff _).mpr h
  cases hs with | env _ _ hk => exact hk rfl
example (b : Nat) {s : Name} (i : Idx Γ (.mem (.struct s)))
    (hm : (Ty.ref (.struct s)).mapFree = true) (f : Name)
    (hf : C.fieldType s f = some (.ref R)) :
    ∃ out, Evm.Memory.compilePtr b (.loc (.field (.var i hm) f hf)) = some out :=
  (memoryPointerSyntax_iff b _).mp (.field _ hf (.local i hm))
example (b : Nat) (q : MPath C Γ (.array (.ref R))) (i : Val C Γ .uint) :
    Evm.Memory.compilePtr b (.loc (.index .dyn q i)) = none := by
  cases hc : Evm.Memory.compilePtr b (.loc (.index .dyn q i)) with
  | none => rfl
  | some out =>
    have hs := (memoryPointerSyntax_iff b _).mpr ⟨out, hc⟩
    nomatch hs

-- These malformed-length cases distinguish exact list correspondence from a length invariant.
example : AliasEnv.ofFrag (Evm.Frag.init [.val .uint, .alias (.array .uint)]) =
    [.stable, .stable] := by
  rw [← AliasEnv.toFrag_initial]
  exact AliasEnv.ofFrag_toFrag _ _
example : (AliasEnv.toFrag [] (AliasEnv.ofFrag
    (⟨[.dead, .fragile, .ok]⟩ : Evm.Frag []))).fl = [.dead, .fragile, .ok] :=
  congrArg Evm.Frag.fl (AliasEnv.toFrag_ofFrag _)
example : (AliasEnv.toFrag [.val .uint] []).get .here = .dead :=
  AliasEnv.toFrag_get [] .here
example : ((AliasEnv.toFrag [.val .uint] []).set .here .fragile).fl = [] :=
  congrArg Evm.Frag.fl (AliasEnv.toFrag_set [] (.here : Idx [.val .uint] (.val .uint)) .indexed).symm
example : ((AliasEnv.toFrag [.val .uint] [.stable, .indexed, .unreadable]).restrict []).fl =
    [.fragile, .dead] := by
  rw [← AliasEnv.toFrag_restrict]
  rfl
example : ((AliasEnv.toFrag [] [.indexed, .stable]).meet (AliasEnv.toFrag [] [.indexed])).fl =
    [.fragile] := by
  rw [← AliasEnv.toFrag_meet]
  rfl
example : ((AliasEnv.toFrag [] [.indexed, .stable, .unreadable]).dropFragile).fl =
    [.dead, .ok, .dead] :=
  congrArg Evm.Frag.fl (AliasEnv.toFrag_after [] [.indexed, .stable, .unreadable] true).symm
example : Evm.spathIn (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.indexed]) true
    (.alias .here) ≠ true := by
  intro h
  have hr : AliasReadable true .indexed := (aliasReadable_iff true .indexed).mpr (by
    simpa only [Evm.spathIn, AliasEnv.toFrag_get, AliasEnv.at, Idx.toNat, List.getD_cons_zero] using h)
  nomatch hr

-- Core recognition composes alias paths, array indices and typed values.
example : Evm.spathIn (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.stable]) false
    (.loc (.index (.arr .dyn) (.alias .here) (.simple (.lit 0 rfl)))) = true :=
  (corePathSyntax_iff false _).mp
    (.loc (.dyn (.alias .here (.stable false)) (.simple (.lit 0 rfl))))
example (K : AliasEnv) (q : SPath C Γ (.array .uint)) (i : Val C Γ .uint) :
    Evm.locIn (AliasEnv.toFrag Γ K) true (.index (.arr .dyn) q i) ≠ true := by
  intro h
  have hs := (coreLocSyntax_iff true _).mpr h
  nomatch hs
example (K : AliasEnv) (q : SPath C Γ (.mapping .int .uint)) (i : Val C Γ .int) :
    Evm.locIn (AliasEnv.toFrag Γ K) false (.index .map q i) ≠ true := by
  intro h
  have hs := (coreLocSyntax_iff false _).mpr h
  nomatch hs
example : Evm.valIn (C := C) (AliasEnv.toFrag [.alias (.mapping .uint .uint)] [.stable])
    (.binop .add rfl rfl (.read (.index .map (.alias .here) (.simple (.lit 0 rfl))))
      (.simple (.lit 1 rfl))) = true :=
  (coreValSyntax_iff _).mp (.binop .add rfl rfl
    (.read (.map (.alias .here (.stable false)) (.simple (.lit 0 rfl)))) (.simple (.lit 1 rfl)))

-- Compound targets and scalar argument lists preserve core operand boundaries.
example : Evm.opLocIn (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.stable])
    (.index (.arr .dyn) (.alias .here) (.lit 0 rfl)) = true :=
  (coreTargetSyntax_iff _).mp
    (.index (.dyn (.alias .here (.stable false)) (.simple (.lit 0 rfl))))
example (K : AliasEnv) (q : SPath C Γ (.mapping .int .uint)) (i : Simple C Γ .int) :
    Evm.opLocIn (AliasEnv.toFrag Γ K) (.index .map q i) ≠ true := by
  intro h
  have hs := (coreTargetSyntax_iff _).mpr h
  cases hs with | index h => nomatch h
example : Evm.argsIn (C := C) (AliasEnv.toFrag [] [])
    (.snoc (.snoc .nil .uint (.user "x") (.simple (.lit 1 rfl))) .bool (.user "y") (.simple (.bool true))) = true :=
  (coreArgsSyntax_iff _).mp
    (.snoc _ _ (.snoc _ _ .nil (.simple (.lit 1 rfl))) (.simple (.bool true)))
example (K : AliasEnv) : Evm.argsIn (C := C) (AliasEnv.toFrag Γ K)
    (.snoc .nil .uint (.user "x") (.simple (.env .selfBalance rfl))) ≠ true := by
  intro h
  have hs := (coreArgsSyntax_iff _).mpr h
  cases hs with | snoc _ _ _ hv => cases hv with | simple hv =>
    cases hv with | env _ _ hn => exact hn rfl

-- Binding tests distinguish free-path priority, indexed paths and missing knowledge.
example : Evm.bindFl (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.stable])
    (.alias .here) = some .ok :=
  (coreBindingSyntax_iff _ .stable).mp (.stable (.alias .here (.stable true)))
example : Evm.bindFl (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.indexed])
    (.alias .here) = some .fragile := by
  apply (coreBindingSyntax_iff _ .indexed).mp
  refine .indexed (.alias .here .indexed) ?_
  intro h
  cases h with | alias _ hr => nomatch hr
example : Evm.bindFl (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [])
    (.alias .here) ≠ some .ok := by
  intro h
  have hs := (coreBindingSyntax_iff _ .stable).mpr h
  cases hs with | stable hp => cases hp with | alias _ hr => nomatch hr

-- A scalar return preserves even a malformed-length knowledge list exactly.
example : Evm.CallRetIn (AliasEnv.toFrag [] [.indexed, .unreadable])
    (.val .uint (.user "r") none) = some (AliasEnv.toFrag [] [.indexed, .unreadable]) :=
  (coreReturnSyntax_iff _ _).mpr ⟨.val _ _ _, rfl⟩
example : Evm.CallRetIn (AliasEnv.toFrag [] [.indexed, .unreadable])
    (.val .uint (.user "r") none) ≠ some (AliasEnv.toFrag [] []) := by
  intro h
  have he := ((coreReturnSyntax_iff _ _).mp h).2
  cases he

-- Assignment and push selectors retain source restrictions and receiver checks.
example (K : AliasEnv) (q : SPath C Γ (.array .uint)) (l : Loc C Γ (.array .uint)) :
    Evm.assignIn (AliasEnv.toFrag Γ K) (.copy q rfl) l ≠ true := by
  intro h
  have hs := ((coreAssignSyntax_iff _ _).mpr h).2
  cases hs with | copy _ hs _ _ => cases hs
example : Evm.pushIn (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.indexed])
    none (.alias .here) = true :=
  (corePushSyntax_iff _ _).mp ⟨.alias .here .indexed, .empty .uint⟩
example : Evm.pushIn (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [])
    (some (.val (.simple (.lit 1 rfl)))) (.alias .here) ≠ true := by
  intro h
  have hs := ((corePushSyntax_iff _ _).mpr h).1
  cases hs with | alias _ hr => nomatch hr
example (K : AliasEnv) (q : SPath C Γ (.array (.array .uint))) :
    Evm.pushIn (AliasEnv.toFrag Γ K) none q ≠ true := by
  intro h
  have hs := ((corePushSyntax_iff _ _).mpr h).2
  nomatch hs

-- Stateful recognition preserves exact knowledge, including unbounded list lengths.
example (K : AliasEnv) (ann : LoopAnn C Γ) :
    Evm.inFrag (AliasEnv.toFrag Γ K)
      (.loop ann (.simple (.bool true)) (.nil : Prog C Γ Γ)) = some (AliasEnv.toFrag Γ K) :=
  (CoreStmtSyntax.loop ann (.simple (.bool true)) (.nil K)
    (by simp only [AliasEnv.restrict, Nat.sub_self, List.drop_zero])).accepts
example : Evm.inFragP (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [.indexed])
    (.cons (.push (.alias .here) none rfl) (.cons (.pop (.alias .here)) .nil)) =
      some (AliasEnv.toFrag [.alias (.array .uint)] [.unreadable]) :=
  (CoreProgSyntax.cons (Γ := [.alias (.array .uint)]) (K := [.indexed]) (.push rfl (.alias .here .indexed) (.empty .uint))
    (.cons (.pop (.alias .here .indexed)) (.nil _))).accepts
example (r : Name) (hr : C.rootType r = some (.array .uint)) :
    Evm.inFrag (AliasEnv.toFrag [] [.indexed, .stable])
      (.call "shrink" .nil .none (.cons (.pop (.loc (.root r hr))) (.nil : Prog C [] []))) =
      some (AliasEnv.toFrag [] [.unreadable, .stable]) :=
  (CoreStmtSyntax.call "shrink" .nil .none
    (.cons (.pop (.loc (.root false r hr))) (.nil _))).accepts
example (r : Name) (hr : C.rootType r = some (.array .uint)) :
    Evm.Prog.pushes (.cons (.push (.loc (.root r hr)) none rfl)
      (.cons (.pop (.loc (.root r hr))) (.nil : Prog C [] []))) = 1 ∧
    Evm.Prog.shrinks (.cons (.push (.loc (.root r hr)) none rfl)
      (.cons (.pop (.loc (.root r hr))) (.nil : Prog C [] []))) = true := by
  have hs := (CoreProgSyntax.cons (Γ := []) (K := []) (.push rfl (.loc (.root false r hr)) (.empty .uint))
    (.cons (.pop (.loc (.root false r hr))) (.nil _))).effects
  exact ⟨hs.1.symm, hs.2.2.symm⟩

-- Converse controls reject invalid knowledge and nonquiet loops, regardless of output.
example (F : Evm.Frag [.alias (.array .uint)]) :
    Evm.inFrag (C := C) (AliasEnv.toFrag [.alias (.array .uint)] [])
      (.pop (.alias .here)) ≠ some F := by
  intro h
  obtain ⟨e, hs⟩ := coreStmtSyntax_of [] _ F h
  generalize AliasEnv.ofFrag F = L at hs
  cases hs with | pop hp => cases hp with | alias _ hr => nomatch hr
example (ann : LoopAnn C [.alias (.array .uint)]) (F : Evm.Frag [.alias (.array .uint)]) :
    Evm.inFrag (AliasEnv.toFrag [.alias (.array .uint)] [.stable])
      (.loop ann (.simple (.bool true)) (.cons (.pop (.alias .here)) .nil)) ≠ some F := by
  intro h
  obtain ⟨e, hs⟩ := coreStmtSyntax_of [.stable] _ F h
  generalize AliasEnv.ofFrag F = L at hs
  cases hs with | loop _ _ hb _ =>
    have he := hb.effects.2.2
    cases he
example (K L : AliasEnv) (i : Idx Γ (.val .uint)) :
    (∃ e, CoreStmtSyntax (C := C) K (.assignLocal i (.simple (.lit 1 rfl))) L e) ↔ L = K := by
  rw [coreStmtSyntax_iff]
  constructor
  · intro h
    have he := congrArg AliasEnv.ofFrag (Option.some.inj h)
    simpa only [AliasEnv.ofFrag_toFrag] using he.symm
  · rintro rfl; rfl
example (K L : AliasEnv) :
    (∃ e, CoreProgSyntax (C := C) (Γ := Γ) K (.cons .revert .nil) L e) ↔ L = K := by
  rw [coreProgSyntax_iff]
  constructor
  · intro h
    have he := congrArg AliasEnv.ofFrag (Option.some.inj h)
    simpa only [AliasEnv.ofFrag_toFrag] using he.symm
  · rintro rfl; rfl

-- A concrete pushing core program gets candidate/public acceptance and separate exact bounds.
example (b : Nat) (r : Name) (hr : C.rootType r = some (.array .uint)) :
    let P : Prog C [] [] := .cons (.push (.loc (.root r hr)) none rfl) .nil
    ∃ candidate result, Goals.AcceptedCoverage.candidate .core b P = some candidate ∧
      Evm.Compiler.compile b (Evm.Frag.init []) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  exact (core_total C [] [] b _).2
    ⟨[], _, .cons (.push rfl (.loc (.root false r hr)) (.empty .uint)) (.nil [])⟩
example (b : Nat) : ¬ ∃ r, Goals.AcceptedCoverage.candidate .core b
    (.cons .assumeFalse (.nil : Prog C Γ Γ)) = some r := by
  intro h
  obtain ⟨L, e, hs⟩ := (core_domain_iff b _).mpr h
  cases hs with | cons hs _ => nomatch hs
-- Original-fragment inclusion retains the original no-static-refusal conclusion.
example (b L frame : Nat) (hL : L ≤ Evm.Lmax) :
    Goals.StructuralCoverage.BranchDomain .core b (.cons .revert (.nil : Prog C Γ Γ)) ∧
      ∃ r, Evm.Compiler.compile (C := C) b (Evm.Frag.init Γ) (.cons .revert .nil) = some r ∧
        Backend.Passes.WholeProgram.staticRefused r L frame = false := by
  obtain ⟨hd, ht⟩ := progOk_preserved
    (P := .cons .revert (.nil : Prog C Γ Γ)) (.cons .revert .nil) b
  exact ⟨hd, ht L frame hL⟩

-- Memory recursion admits a memory-valued index even at base zero.
example (K : AliasEnv) : ∃ out, Evm.Memory.compileVal 0
    (AliasEnv.toFrag [.mem (.array .uint), .val .uint] K)
    (.readMem (.index .dyn (.var .here rfl)
      (.readMem (.index .dyn (.var .here rfl) (.simple (.local (.there .here)))))) :
        Val C [.mem (.array .uint), .val .uint] .uint) = some out := by
  exact (FiniteMemoryValSyntax.readArray (.local .here rfl)
    (.readArray (.local .here rfl) (.core (.simple (.local (.there .here)))))).accepts 0
-- Fixed-array reads belong to another family, even with otherwise supported operands.
example (b : Nat) (K : AliasEnv) {n : Nat} (q : MPath C Γ (.ref (.fixed .uint n)))
    (i : Val C Γ .uint) : ¬ ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K)
      (.readMem (.index .fixed q i)) = some out := by
  intro h
  have hs := (finiteMemoryValSyntax_iff b _).mpr h
  cases hs with | core hc => nomatch hc
example (b : Nat) (K : AliasEnv) : ¬ ∃ out,
    Evm.Memory.compileVal b (AliasEnv.toFrag Γ K)
      (.simple (.env .selfBalance rfl) : Val C Γ .uint) = some out := by
  intro h
  have hs := (finiteMemoryValSyntax_iff b _).mpr h
  cases hs with | core hc => cases hc with | simple hc =>
    cases hc with | env _ _ hn => exact hn rfl

-- Ordinary increments accept struct-field array pointers at base zero.
example (K : AliasEnv) (op : IncDec) {s f : Name}
    (hm : (Ty.ref (.struct s)).mapFree = true)
    (hf : C.fieldType s f = some (.array .uint)) : ∃ out,
    Evm.Memory.compileBump 0 (AliasEnv.toFrag [.mem (.struct s), .val .uint] K) op rfl
      (.mindex .dyn (.loc (.field (.var .here hm) f hf)) (.local (.there .here))) = some out :=
  (FiniteMemoryTargetSyntax.array (.field (.var .here hm) hf (.local .here hm))
    (.local (.there .here))).accepts 0 op rfl
example (K : AliasEnv) (b : Nat) (op : IncDec) (r : Name)
    (hr : C.rootType r = some .uint) : ¬ ∃ out,
    Evm.Memory.compileBump b (AliasEnv.toFrag Γ K) op rfl (.root r hr) = some out := by
  intro h
  have hs := (finiteMemoryTargetSyntax_iff (.root r hr) b op rfl).mpr h
  nomatch hs
example (K : AliasEnv) (b : Nat) (op : IncDec) : ¬ ∃ out,
    Evm.Memory.compileBump (C := C) b (AliasEnv.toFrag [.mem (.array .uint)] K) op rfl
      (.mindex .dyn (.var .here rfl) (.env .selfBalance rfl)) = some out := by
  intro h
  have hs := (finiteMemoryTargetSyntax_iff _ b op rfl).mpr h
  cases hs with | array _ hi => cases hi with | env _ _ hn => exact hn rfl

-- Capture into the index local remains admitted at base zero, preserving all alias knowledge.
example (K : AliasEnv) (op : IncDec) : ∃ out,
    Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag [.val .uint, .mem (.array .uint)] K)
      (.assignIncDec .here op rfl (.mindex .dyn (.var (.there .here) rfl) (.local .here)) rfl) = some out ∧
      out.frag = AliasEnv.toFrag [.val .uint, .mem (.array .uint)] K :=
  (finiteMemoryCaptureSyntax_iff _ 0 .here op rfl rfl).mp
    (.array (.there .here) rfl (.local .here))
example (K : AliasEnv) (b n : Nat) (op : IncDec) : ¬ ∃ out,
    Evm.Memory.compileStmt (C := C) b (AliasEnv.toFrag [.val .uint, .mem (.fixed .uint n)] K)
      (.assignIncDec .here op rfl (.mindex .fixed (.var (.there .here) rfl) (.local .here)) rfl) = some out := by
  rintro ⟨out, ho⟩
  have hs := memoryCaptureSyntax_of _ b .here op rfl rfl out ho
  nomatch hs
example (K : AliasEnv) (b : Nat) (op : IncDec) : ¬ ∃ out,
    Evm.Memory.compileStmt (C := C) b (AliasEnv.toFrag [.val .uint, .mem (.array .uint)] K)
      (.assignIncDec .here op rfl
        (.mindex .dyn (.var (.there .here) rfl) (.env .selfBalance rfl)) rfl) = some out := by
  rintro ⟨out, ho⟩
  have hs := memoryCaptureSyntax_of _ b .here op rfl rfl out ho
  cases hs with | array _ _ hi => cases hi with | env _ _ hn => exact hn rfl

-- A real push program is publicly accepted without assuming numeric resources;
-- its selected compilation retains the exact conditional refusal boundary.
example (b : Nat) (r : Name) (hr : C.rootType r = some (.array .uint)) :
    ∃ result, Evm.Compiler.compile b (Evm.Frag.init [])
      (.cons (.push (.loc (.root r hr)) none rfl) (.nil : Prog C [] [])) = some result ∧
      ∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame := by
  obtain ⟨_, result, _, hc, _, hf⟩ :=
    (core_total C [] [] b _).2
      ⟨_, _, CoreProgSyntax.cons (.push rfl (.loc (.root false r hr)) (.empty .uint)) (.nil _)⟩
  exact ⟨result, hc, hf⟩

-- The original empty program retains its boundary result at Lmax and frame zero.
example (b : Nat) :
    ∃ result, Evm.Compiler.compile b (Evm.Frag.init []) (.nil : Prog C [] []) = some result ∧
      Backend.Passes.WholeProgram.staticRefused result Evm.Lmax 0 = false :=
  (progOk_total_preserved (C := C) (P := .nil) .nil b).2 Evm.Lmax 0 (Nat.le_refl _)

-- Finite-memory values retain both specialized local reads and nested field pointers.
example (b : Nat) (K : AliasEnv) (src : Idx Γ (.mem (.array (.prim .uint))))
    (hm : (Ty.ref (.array (.prim .uint))).mapFree = true) :
    ∃ out, Evm.Memory.compileVal (C := C) b (AliasEnv.toFrag Γ K)
      (.binop .add rfl rfl
        (.readMem (.index .dyn (.var src hm) (.simple (.lit 0 rfl))))
        (.mlen (.var src hm) rfl)) = some out :=
  (finiteMemoryValSyntax_iff b _).mp
    (.binop .add rfl rfl (.readArray (.local src hm) (.core (.simple (.lit 0 rfl))))
      (.length rfl (.local src hm)))

example (b : Nat) (K : AliasEnv) {s : Name} (parent : MPath C Γ (.ref (.struct s)))
    (hp : MemoryPointerSyntax parent) (f : Name)
    (hf : C.fieldType s f = some (.array (.prim .uint))) :
    ∃ out, Evm.Memory.compileVal (C := C) b (AliasEnv.toFrag Γ K)
      (.ternary (.simple (.bool true))
        (.readMem (.index .dyn (.loc (.field parent f hf)) (.simple (.lit 0 rfl))))
        (.unop .bnot rfl rfl (.mlen (.loc (.field parent f hf)) rfl))) = some out :=
  (finiteMemoryValSyntax_iff b _).mp
    (.ternary (.core (.simple (.bool true)))
      (.readArray (.field parent hf hp) (.core (.simple (.lit 0 rfl))))
      (.unop .bnot rfl rfl (.length rfl (.field parent hf hp))))

-- Converse witnesses preserve actual refusals, rather than enlarging the value grammar.
example (b : Nat) (K : AliasEnv) (v : Val C Γ .uint) :
    ¬ ∃ out, Evm.Memory.compileVal (C := C) b (AliasEnv.toFrag Γ K)
      (.modular .addmod v v v) = some out := by
  intro h
  have hs := (finiteMemoryValSyntax_iff b _).mpr h
  cases hs with | core hc => nomatch hc

example (b : Nat) (K : AliasEnv) {s : Name}
    (q : MPath C Γ (.array (.ref (.struct s)))) (i : Val C Γ .uint) (f : Name)
    (hf : C.fieldType s f = some (.prim .uint)) :
    ¬ ∃ out, Evm.Memory.compileVal (C := C) b (AliasEnv.toFrag Γ K)
      (.readMem (.field (.loc (.index .dyn q i)) f hf)) = some out := by
  intro h
  have hs := (finiteMemoryValSyntax_iff b _).mpr h
  cases hs with
  | core hc => nomatch hc
  | field _ _ hp => nomatch hp

-- Scalar statement recognition preserves full alias lists, even at base zero.
example (K : AliasEnv) (dst : Idx Γ (.val .uint)) (src : Idx Γ (.mem (.array .uint))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.assignLocal dst (.mlen (.var src rfl) rfl)) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryAssignLocalSyntax_iff 0 dst _).mp
    (.assignLocal dst (.length rfl (.local src rfl)))

example (K : AliasEnv) (p : PrimTy) (x : Var) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.declLocal p x none) = some out ∧
      out.frag = AliasEnv.toFrag (.val p :: Γ) (.stable :: K) :=
  (finiteMemoryDeclLocalSyntax_iff 0 p x none).mp
    (.declLocal p x none (by intro v hv; cases hv))

example (K : AliasEnv) (src : Idx Γ (.mem (.array .uint))) (x : Var) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.declLocal .uint x (some (.mlen (.var src rfl) rfl))) = some out ∧
      out.frag = AliasEnv.toFrag (.val .uint :: Γ) (.stable :: K) :=
  (finiteMemoryDeclLocalSyntax_iff 0 .uint x _).mp
    (.declLocal .uint x _ (by intro v hv; cases hv; exact .length rfl (.local src rfl)))

-- Primitive storage writes may read memory; this is compiler admission, not execution success.
example (K : AliasEnv) (src : Idx Γ (.mem (.array .uint))) (r : Name)
    (hr : C.rootType r = some .uint) :
    ∃ out, Evm.Memory.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assign (.root r hr) (.val (.mlen (.var src rfl) rfl))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryStorageWriteSyntax_iff 0 _ _).mp
    (.storageWrite (.root false r hr) (.length rfl (.local src rfl)))

example (K : AliasEnv) (src : Idx Γ (.mem (.array .bool))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.require (.readMem (.index .dyn (.var src rfl) (.simple (.lit 0 rfl))))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryRequireSyntax_iff 0 _).mp
    (.require (.readArray (.local src rfl) (.core (.simple (.lit 0 rfl)))))

-- Successful revert recognition cannot manufacture different output alias knowledge.
example (b : Nat) (K L : AliasEnv) (hne : L ≠ K) :
    ¬ ∃ out, Evm.Memory.compileStmt (C := C) b (AliasEnv.toFrag Γ K) .revert = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (finiteMemoryRevertSyntax_iff b).mpr h
  cases hs
  exact hne rfl

-- Statement-level updates preserve every alias entry, without a positive-base premise.
example (K : AliasEnv) (dst : Idx Γ (.val .uint)) (op : IncDec) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.incDec op rfl (.local dst)) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryIncDecSyntax_iff 0 op rfl (.local dst)).mp (.incDec op rfl (.local dst))

example (K : AliasEnv) (dst src : Idx Γ (.val .uint)) (op : IncDec) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.assignIncDec dst op rfl (.local src) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryAssignIncDecSyntax_iff 0 dst op rfl (.local src) rfl).mp
    (.assignIncDec dst op rfl rfl (.local src))

example (K : AliasEnv) (src : Idx Γ (.mem (.array .uint))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.opAssign .add rfl rfl (.mindex .dyn (.var src rfl) (.lit 0 rfl))
        (.mlen (.var src rfl) rfl)) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryOpAssignSyntax_iff 0 .add rfl rfl _ _).mp
    (.opAssign .add rfl rfl (.array (.local src rfl) (.lit 0 rfl))
      (.length rfl (.local src rfl)))

-- Primitive storage writes are supported, but storage compound targets are excluded.
example (b : Nat) (K L : AliasEnv) (r : Name) (hr : C.rootType r = some .uint)
    (v : Val C Γ .uint) :
    ¬ ∃ out, Evm.Memory.compileStmt b (AliasEnv.toFrag Γ K)
      (.opAssign .add rfl rfl (.root r hr) v) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (finiteMemoryOpAssignSyntax_iff b .add rfl rfl (.root r hr) v).mpr h
  cases hs with | opAssign _ _ _ ht _ => nomatch ht

-- Allocation admission retains its positive-base guard, independently of runtime capacity.
example (K : AliasEnv) {s : Name} (src : Idx Γ (.mem (.struct s))) (hm)
    (f : Name) (hf : C.fieldType s f = some (.array .uint)) :
    ∃ out, Evm.Memory.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.assignNew (.mem (.field (.var src hm) f hf)) (.lit 0 rfl) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryNewArrayFieldSyntax_iff 1 (.var src hm) f hf (.lit 0 rfl) rfl).mp
    (.newArrayField f hf rfl (by decide) (.local src hm) (.lit 0 rfl))

example (K L : AliasEnv) {s : Name} (q : MPath C Γ (.ref (.struct s)))
    (f : Name) (hf : C.fieldType s f = some (.array .uint)) (n : Simple C Γ .uint) :
    ¬ ∃ out, Evm.Memory.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignNew (.mem (.field q f hf)) n rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (finiteMemoryNewArrayFieldSyntax_iff 0 q f hf n rfl).mpr h
  cases hs with | newArrayField _ _ _ hb _ _ => exact Nat.not_lt_zero _ hb

example (F : Evm.Frag Γ) {s : Name} (root f : Name)
    (hr : C.rootType root = some (.ref (.struct s)))
    (hf : C.fieldType s f = some .uint) (hfit : Evm.offset s f < Evm.W) :
    ∃ out, Evm.Memory.compileCopyLoads 0 F root hr [(f, .uint)] = some out :=
  (finiteCopyFieldsSyntax_iff 0 F root hr _).mp (.cons f .uint hf hfit .nil)

example (b : Nat) (F : Evm.Frag Γ) {s : Name} (root f : Name) (R : RefTy)
    (hr : C.rootType root = some (.ref (.struct s))) :
    ¬ ∃ out, Evm.Memory.compileCopyLoads b F root hr [(f, .ref R)] = some out := by
  intro h
  have hs := (finiteCopyFieldsSyntax_iff b F root hr _).mpr h
  nomatch hs

-- Finite defaults have syntax inhabitants before any compiler result is selected.
private theorem boxDefaultSyntax : FiniteDefaultSyntax (.ref (.struct "Box{items:uint[]}")) :=
  .struct _ (by
    change FiniteDefaultFieldsSyntax [("items", .array .uint)]
    exact .cons "items" (.array .uint) .nil)

example : ∃ out, Evm.Memory.defaultCode? (.struct "Box{items:uint[]}") = some out :=
  (finiteDefaultCode_iff _).mp boxDefaultSyntax

example (p : PrimTy) (n : Nat) :
    ¬ ∃ out, Evm.Memory.defaultCode? (.fixed (.prim p) n) = some out := by
  intro h
  have hs := (finiteDefaultCode_iff _).mpr h
  nomatch hs

example (R : RefTy) : ¬ ∃ out, Evm.Memory.defaultCode? (.array (.ref R)) = some out := by
  intro h
  have hs := (finiteDefaultCode_iff _).mpr h
  nomatch hs

-- Writes are valid at base zero; nested reference fields use pointer grammar.
example (K : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.assignMem (.index .dyn (.var dst rfl) (.simple (.lit 0 rfl)))
        (.val (.simple (.lit 1 rfl)))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryWriteSyntax_iff 0 _ _).mp
    (.write (.array (.local dst rfl) (.core (.simple (.lit 0 rfl))) (.core (.simple (.lit 1 rfl)))))

example (K : AliasEnv) {s t : Name} (dst : Idx Γ (.mem (.struct s))) (hm)
    (child f : Name) (hc : C.fieldType s child = some (.ref (.struct t)))
    (hf : C.fieldType t f = some .uint) :
    ∃ out, Evm.Memory.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignMem (.field (.loc (.field (.var dst hm) child hc)) f hf)
        (.val (.simple (.lit 1 rfl)))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryWriteSyntax_iff 0 _ _).mp
    (.write (.field f hf (.field _ hc (.local dst hm)) (.core (.simple (.lit 1 rfl)))))

example (K : AliasEnv) {s : Name} (dst : Idx Γ (.mem (.struct s))) (hm)
    (src : Idx Γ (.mem (.array .uint))) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) :
    ∃ out, Evm.Memory.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignMem (.field (.var dst hm) f hf) (.ref (.var src rfl))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryWriteSyntax_iff 0 _ _).mp
    (.write (.reference f hf (.local dst hm) (.local src rfl)))

example (K : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.index .dyn (.var dst rfl) (.simple (.lit 0 rfl)))) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryDeleteSyntax_iff 0 _ rfl).mp
    (.deleteMem rfl (.element (.local dst rfl) (.core (.simple (.lit 0 rfl)))))

example (K L : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) :
    ¬ ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.deleteMem (.var dst rfl) rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (finiteMemoryDeleteSyntax_iff 0 (.var dst rfl) rfl).mpr h
  cases hs with | deleteMem _ hq =>
    cases hq with | array hb _ => exact Nat.not_lt_zero _ hb

example (K : AliasEnv) (dst : Idx Γ (.mem (.struct "Box{items:uint[]}"))) :
    ∃ out, Evm.Memory.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.deleteMem (.var dst rfl) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryDeleteSyntax_iff 1 _ rfl).mp
    (.deleteMem rfl (.struct (by decide) boxDefaultSyntax (.local dst rfl)))

-- Default declarations extend, rather than merely preserve, alias knowledge.
example (K : AliasEnv) (x : Var) :
    ∃ out, Evm.Memory.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.struct "Box{items:uint[]}") x none rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.struct "Box{items:uint[]}") :: Γ) (.stable :: K) :=
  (finiteMemoryDefaultDeclSyntax_iff 1 _ x rfl rfl).mp
    (.declMem _ x none rfl rfl (.struct _ (by decide) boxDefaultSyntax))

example (K L : AliasEnv) (p : PrimTy) (x : Var) :
    ¬ ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.declMem (.array (.prim p)) x none rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) L := by
  intro h
  have hs := (finiteMemoryDefaultDeclSyntax_iff 0 _ x rfl rfl).mpr h
  cases hs with | declMem _ _ _ _ _ hi =>
    cases hi with | array _ hb => exact Nat.not_lt_zero _ hb

example (K : AliasEnv) {s : Name} (dst : Idx Γ (.mem (.struct s))) (hm)
    (f : Name) (hf : C.fieldType s f = some (.ref (.struct "Box{items:uint[]}"))) :
    ∃ out, Evm.Memory.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.field (.var dst hm) f hf)) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryDeleteSyntax_iff 1 _ rfl).mp
    (.deleteMem rfl (.struct (by decide) boxDefaultSyntax (.field _ hf (.local dst hm))))

example (K : AliasEnv) (p : PrimTy) (x : Var) :
    ∃ out, Evm.Memory.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.array (.prim p)) x none rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) (.stable :: K) :=
  (finiteMemoryDefaultDeclSyntax_iff 1 _ x rfl rfl).mp
    (.declMem _ x none rfl rfl (.array p (by decide)))

example : ∃ out, Evm.Memory.defaultCode? (.struct "Outer{child:Box{items:uint[]}}") = some out :=
  (finiteDefaultCode_iff _).mp (.struct _ (by
    change FiniteDefaultFieldsSyntax [("child", .ref (.struct "Box{items:uint[]}"))]
    exact .cons "child" boxDefaultSyntax .nil))

example (K : AliasEnv) {s : Name} (dst : Idx Γ (.mem (.struct s))) (hm)
    (f : Name) (hf : C.fieldType s f = some (.array .uint)) :
    ∃ out, Evm.Memory.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.field (.var dst hm) f hf)) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryDeleteSyntax_iff 1 _ rfl).mp
    (.deleteMem rfl (.array (by decide) (.field _ hf (.local dst hm))))

example (K : AliasEnv) {s : Name} (dst : Idx Γ (.mem (.array .uint)))
    (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) :
    ∃ out, Evm.Memory.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.alias (.loc (.field (.var src hm) f hf)))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (finiteMemoryAliasRebindSyntax_iff 0 dst _).mp
    (.rebindMem dst (.alias (.field _ hf (.local src hm))))

-- Composition consumes independent syntax and checks the selected public resource boundary.
example (x : Var) : ∃ r, Evm.Compiler.compile 1 (Evm.Frag.init Γ)
    (.cons (.declMem (.array .uint) x (some (.newArr (.lit 0 rfl) rfl)) rfl rfl)
      (.cons (.block (.cons (.ite (.simple (.bool true)) (.cons .revert .nil) .nil) .nil))
        (.nil : Prog C _ _))) = some r ∧ ∀ L frame,
    Backend.Passes.WholeProgram.staticRefused r L frame = false ↔ Goals.AcceptedCoverage.Fits r L frame := by
  obtain ⟨_, result, _, hr, _, hfit⟩ := (memory_total C Γ _ 1 _).2
    ⟨_, .cons (.declMem _ x _ rfl rfl (.explicit (.newArray .uint rfl (by decide) (.lit 0 rfl))))
      (.cons (.block (.cons
        (.ite (.core (.simple (.bool true))) (.cons (.revert _) (.nil _)) (.nil _))
        (.nil _))) (.nil _))⟩
  exact ⟨result, hr, hfit⟩

example (K : AliasEnv) (dst : Idx Γ (.mem (.struct "S{x:uint}"))) (root : Name)
    (hr : C.rootType root = some (.ref (.struct "S{x:uint}")))
    (hf : C.fieldType "S{x:uint}" "x" = some .uint) :
    ∃ out, Evm.Memory.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.copy (.loc (.root root hr)) rfl)) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  apply (finiteMemoryRebindSyntax_iff 1 dst _).mp
  refine .rebindMem dst (.copyStruct root hr rfl (by decide) ?_)
  change FiniteCopyFieldsSyntax C "S{x:uint}" [("x", .uint)]
  exact .cons "x" .uint hf (by decide) .nil

example (K L : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) :
    ¬ ∃ out, Evm.Memory.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.newArr (.lit 0 rfl) rfl)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (finiteMemoryRebindSyntax_iff 0 dst _).mpr h
  cases hs with | rebindMem _ hr =>
    cases hr with | newArray _ _ hb _ => exact Nat.not_lt_zero _ hb

-- Dynamic reference paths admit base zero without assuming successful bounds checks.
example {R : RefTy} (dst : Idx Γ (.mem R)) (src : Idx Γ (.mem (.array (.ref R)))) (hm) :
    ∃ r, Evm.Compiler.compile 0 (Evm.Frag.init Γ)
      (.cons (.rebindMem dst (.alias (.loc (.index .dyn (.var src hm)
        (.simple (.lit 0 rfl)))))) (.nil : Prog C Γ Γ)) = some r ∧ ∀ L frame,
      Backend.Passes.WholeProgram.staticRefused r L frame = false ↔ Goals.AcceptedCoverage.Fits r L frame := by
  obtain ⟨_, r, _, hr, _, hfit⟩ := (referenceArrays_total C Γ Γ 0 _).2
    ⟨_, .cons (.rebind dst (.index (.local src hm) (.simple (.lit 0 rfl))) ) (.nil _)⟩
  exact ⟨r, hr, hfit⟩

-- Fixed-array object reads compose through declaration's stable alias extension.
example {n : Nat} (src : Idx Γ (.mem (.fixed .uint n))) (hm) (x : Var) :
    ∃ r, Evm.Compiler.compile 0 (Evm.Frag.init Γ)
      (.cons (.declLocal .uint x (some (.readMem (.index .fixed (.var src hm)
        (.simple (.lit 0 rfl))))))
        (.cons (.assignLocal .here (.simple (.lit 1 rfl))) (.nil : Prog C _ _))) = some r ∧ ∀ L frame,
      Backend.Passes.WholeProgram.staticRefused r L frame = false ↔ Goals.AcceptedCoverage.Fits r L frame := by
  obtain ⟨_, r, _, hr, _, hfit⟩ := (objects_total C Γ _ 0 _).2
    ⟨_, .cons (.declare x (.read .fixed (.local src hm) (.simple (.lit 0 rfl))))
      (.cons (.assign .here (.core (.simple (.lit 1 rfl)))) (.nil _))⟩
  exact ⟨r, hr, hfit⟩

-- Reference-element writes exercise the distinct two-pointer branch.
example (b : Nat) (K : AliasEnv) {R : RefTy} (src : Idx Γ (.mem R)) (hs)
    (dst : Idx Γ (.mem (.array (.ref R)))) (hd) :
    ∃ out, Evm.Memory.ReferenceArrays.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assignMem (.index .dyn (.var dst hd) (.simple (.lit 0 rfl))) (.ref (.var src hs))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (ReferenceArrayStmtSyntax.reference (.local dst hd) (.local src hs) (.simple (.lit 0 rfl))).accepts

-- Object writes additionally admit reference elements in the fixed layout.
example (b : Nat) (K : AliasEnv) {R : RefTy} {n : Nat} (src : Idx Γ (.mem R)) (hs)
    (dst : Idx Γ (.mem (.fixed (.ref R) n))) (hd) :
    ∃ out, Evm.Memory.Objects.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assignMem (.index .fixed (.var dst hd) (.simple (.lit 0 rfl))) (.ref (.var src hs))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (ObjectStmtSyntax.write .fixed (.local dst hd) (.ref (.local src hs)) (.simple (.lit 0 rfl))).accepts

-- Reference-array statements have no local-assignment fallback.
example (b : Nat) (K : AliasEnv) (dst : Idx Γ (.val .uint)) :
    ¬ ∃ out, Evm.Memory.ReferenceArrays.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assignLocal dst (.simple (.lit 0 rfl))) = some out := by
  rintro ⟨out, _⟩
  have hs := referenceArrayStmtSyntax_of_cert out.cert
  cases hs

-- Object indexing retains core values: a memory-length index is not admitted.
example (b : Nat) (K : AliasEnv) {R : RefTy} (src : Idx Γ (.mem (.array (.ref R)))) (hm)
    (idx : Idx Γ (.mem (.array .uint))) (hi) :
    ¬ ∃ out, Evm.Memory.Objects.compilePtr (C := C) b (AliasEnv.toFrag Γ K)
      (.loc (.index .dyn (.var src hm) (.mlen (.var idx hi) rfl))) = some out := by
  rintro ⟨out, _⟩
  have hs := objectPointerSyntax_of_cert out.cert
  cases hs with | index a hp hv => cases hv

-- Construction's literal-zero allocation bypasses unsupported element defaults.
example (K : AliasEnv) (x : Var) : ∃ out,
    Evm.Memory.Construction.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.array (.ref (.struct "Box{items:uint[]}"))) x
        (some (.newArr (.lit 0 rfl) rfl)) rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.ref (.struct "Box{items:uint[]}"))) :: Γ)
        (.stable :: K) :=
  (constructionNewDecl_iff 1 _ x _ rfl rfl).mp ⟨by decide, .empty _⟩

-- A nonzero length must use the actual default selector's restricted struct grammar.
example (K : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.Construction.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.array (.ref (.struct "Box{items:uint[]}"))) x
        (some (.newArr (.lit 1 rfl) rfl)) rfl rfl) = some out := by
  rintro ⟨out, he⟩
  have hs := (constructionNewDecl_of 1 _ x _ rfl rfl out he).2
  rcases (constructionNewReference_iff _ _).mp hs with ⟨_, hz | hd⟩
  · cases hz
  · cases hd with | struct _ hf =>
      change PrimitiveFieldsSyntax [("items", .array .uint)] at hf
      cases hf

-- A zero-length fixed reference default still checks its child default grammar.
example : ¬ ∃ out, Evm.Memory.ReferenceDefaults.compileDefault
    (.fixed (.ref (.struct "Box{items:uint[]}")) 0) rfl = some out := by
  intro he
  have hd := (constructionDefaultSyntax_iff _ rfl).mpr he
  cases hd with | fixedReference _ hs =>
    cases hs with | struct _ hf =>
      change PrimitiveFieldsSyntax [("items", .array .uint)] at hf
      cases hf

-- Default declarations retain the positive allocation base guard.
example (K : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.Construction.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.declMem (.array .uint) x none rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array .uint) :: Γ) (.stable :: K) := by
  intro he
  exact Nat.not_lt_zero _ ((constructionDefaultDecl_iff 0 _ x rfl rfl).mpr he).1

example (K : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) : ∃ out,
    Evm.Memory.Construction.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.newArr (.lit 1 rfl) rfl)) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (constructionRebind_iff 1 .uint dst _ rfl).mp ⟨by decide, .primitive .uint (.lit 1 rfl)⟩

-- Object aliasing and allocation compose in the construction family.
example (src : Idx Γ (.mem (.array .uint))) (hm) (x y : Var) :
    ∃ r, Evm.Compiler.compile 1 (Evm.Frag.init Γ)
      (.cons (.declMem (.array .uint) x (some (.alias (.var src hm))) rfl hm)
        (.cons (.declMem (.array .uint) y (some (.newArr (.lit 1 rfl) rfl)) rfl rfl)
          (.nil : Prog C _ _))) = some r ∧ ∀ L frame,
      Backend.Passes.WholeProgram.staticRefused r L frame = false ↔ Goals.AcceptedCoverage.Fits r L frame := by
  obtain ⟨_, r, _, hr, _, hfit⟩ := (construction_total C Γ _ 1 _).2
    ⟨_, .cons (.object (.alias _ x hm (.local src hm)))
      (.cons (.declareArray .uint y rfl rfl (by decide) (.primitive .uint (.lit 1 rfl))) (.nil _))⟩
  exact ⟨r, hr, hfit⟩

-- Construction admits its straight-line grammar, not arbitrary core scopes.
example (b : Nat) (K : AliasEnv) : ¬ ∃ out,
    Evm.Memory.Construction.compileStmt b (AliasEnv.toFrag Γ K)
      (.block (.nil : Prog C Γ Γ)) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert with | old hc => cases hc

-- A dynamic destination invalidates every indexed alias, even at base zero.
example (K : AliasEnv) (src : Idx Γ (.mem (.array .uint))) (hm) (root : Name)
    (hr : C.rootType root = some (.array .uint)) : ∃ out,
    Evm.Memory.Fixed.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignFromMem (.root root hr) (.var src hm)) = some out ∧
      out.frag = AliasEnv.toFrag Γ (K.after true) :=
  (FixedMemoryStmtSyntax.array (.root false root hr) (.local src hm)).accepts

example : AliasEnv.after [AliasLife.indexed, .stable, .unreadable] true =
    [.unreadable, .stable, .unreadable] := rfl

-- Fixed-copy scopes compose and expose the selected public resource boundary.
example (src : Idx Γ (.mem (.array .uint))) (hm) (root : Name)
    (hr : C.rootType root = some (.array .uint)) : ∃ r,
    Evm.Compiler.compile 0 (Evm.Frag.init Γ)
      (.cons (.block (.cons (.assignFromMem (.root root hr) (.var src hm)) .nil))
        (.cons (.require (.simple (.bool true))) (.nil : Prog C Γ Γ))) = some r ∧ ∀ L frame,
      Backend.Passes.WholeProgram.staticRefused r L frame = false ↔ Goals.AcceptedCoverage.Fits r L frame := by
  obtain ⟨_, r, _, hc, _, hfit⟩ := (fixedMemory_total C Γ Γ 0 _).2
    ⟨_, .cons (.block (.cons (.array (.root false root hr) (.local src hm)) (.nil _)))
      (.cons (.require (.core (.simple (.bool true)))) (.nil _))⟩
  exact ⟨r, hc, hfit⟩

-- Padding retains the destination-size guard independently of resource limits.
example (b n k : Nat) (K : AliasEnv) (dst : Loc C Γ (.ref (.fixed .uint k)))
    (src : MPath C Γ (.ref (.fixed .uint n))) (hfit : n ≤ k) (hk : Evm.W ≤ k) :
    ¬ ∃ out, Evm.Memory.Fixed.compileStmt b (AliasEnv.toFrag Γ K)
      (.assign dst (.fixedCopyMem src (.fixed k hfit))) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert with | pad F dst src pointer hp hl hfit hbound => exact (Nat.not_lt_of_ge hk) hbound

-- Reference-element fixed arrays remain outside the primitive fixed-copy language.
example (b n : Nat) (K : AliasEnv) (R : RefTy)
    (dst : Loc C Γ (.ref (.fixed (.ref R) n))) (src : MPath C Γ (.ref (.fixed (.ref R) n))) :
    ¬ ∃ out, Evm.Memory.Fixed.compileStmt b (AliasEnv.toFrag Γ K) (.assignFromMem dst src) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert

-- Fixed destinations preserve an arbitrary alias list, including indexed entries.
example (b n : Nat) (K : AliasEnv) (src : Idx Γ (.mem (.fixed .uint n))) (hm)
    (root : Name) (hr : C.rootType root = some (.ref (.fixed .uint n))) (hn : n < Evm.W) : ∃ out,
    Evm.Memory.Fixed.compileStmt b (AliasEnv.toFrag Γ K)
      (.assignFromMem (.root root hr) (.var src hm)) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (FixedMemoryStmtSyntax.fixed (.root false root hr) (.local src hm) hn).accepts

example (b : Nat) (K : AliasEnv) (dst : Loc C Γ (.ref (.fixed .uint Evm.W)))
    (src : MPath C Γ (.ref (.fixed .uint Evm.W))) : ¬ ∃ out,
    Evm.Memory.Fixed.compileStmt b (AliasEnv.toFrag Γ K) (.assignFromMem dst src) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert with | copy F dst src pointer hp hl hn => exact Nat.lt_irrefl _ hn

-- A scope cannot smuggle an allocating declaration into the fixed-copy family.
example (b : Nat) (K : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.Fixed.compileStmt b (AliasEnv.toFrag Γ K)
      (.block (.cons (.declMem (.array .uint) x none rfl rfl) (.nil : Prog C _ _))) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert with | block body code hp =>
    cases hp with | cons hs _ => cases hs

-- Dynamic copy followed by a scoped conditional retains exact mixed-list invalidation.
example (src : Idx Γ (.mem (.array .uint))) (hm) (root : Name)
    (hr : C.rootType root = some (.array .uint)) : ∃ out,
    Evm.Memory.Fixed.compileProg 0 (AliasEnv.toFrag Γ [.indexed, .stable, .unreadable])
      (.cons (.assignFromMem (.root root hr) (.var src hm))
        (.cons (.block (.cons (.ite (.simple (.bool true)) (.cons .revert .nil) .nil) .nil))
          (.nil : Prog C Γ Γ))) = some out ∧
      out.frag = AliasEnv.toFrag Γ [.unreadable, .stable, .unreadable] := by
  have hs : FixedMemoryProgSyntax [.indexed, .stable, .unreadable] _ _ :=
    .cons (.array (.root false root hr) (.local src hm))
      (.cons (.block (.cons (.ite (.core (.simple (.bool true))) (.cons (.revert _) (.nil _)) (.nil _))
        (.nil _))) (.nil _))
  obtain ⟨out, ho, hf⟩ := hs.accepts (b := 0)
  refine ⟨out, ho, ?_⟩
  simpa only [AliasEnv.after, AliasEnv.restrict, AliasEnv.meet, Nat.sub_self, List.drop_zero,
    List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, ↓reduceIte] using hf

-- Storage-copy leaves expose both representation directions to later composition.
example (b : Nat) (K : AliasEnv) (i : Idx Γ (.val .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assignLocal i (.simple (.lit 1 rfl))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyAssignLocalSyntax_iff b i _).mp (.assignLocal i (.core (.simple (.lit 1 rfl))))

example (b : Nat) (K : AliasEnv) (x : Var) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K) (.declLocal .uint x none) = some out ∧
      out.frag = AliasEnv.toFrag (.val .uint :: Γ) (.stable :: K) :=
  (memoryCopyDeclLocalSyntax_iff b .uint x none).mp (.declLocal _ _ _ (by intro e h; cases h))

example (b : Nat) (K : AliasEnv) (root : Name) (hr : C.rootType root = some .uint) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assign (.root root hr) (.val (.simple (.lit 1 rfl)))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyStorageWriteSyntax_iff b _ _).mp (.storageWrite (.root false root hr) (.core (.simple (.lit 1 rfl))))

example (b : Nat) (K : AliasEnv) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.require (.simple (.bool true))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyRequireSyntax_iff b _).mp (.require (.core (.simple (.bool true))))

example (b : Nat) (K : AliasEnv) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K) .revert = some out ∧
      out.frag = AliasEnv.toFrag Γ K := (memoryCopyRevertSyntax_iff b).mp (.revert K)

example (b : Nat) (K : AliasEnv) (R : RefTy) (dst src : Idx Γ (.mem R)) (hm) (x : Var) :
    (∃ out, Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.alias (.var src hm))) = some out ∧ out.frag = AliasEnv.toFrag Γ K) ∧
    (∃ out, Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.declMem R x (some (.alias (.var src hm))) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) (.stable :: K)) :=
  ⟨(memoryCopyAliasRebindSyntax_iff b dst _).mp (.rebindMem dst (.alias (.local src hm))),
    (memoryCopyAliasDeclSyntax_iff b R x _ hm).mp (.declMem R x _ rfl hm (.explicit (.alias (.local src hm))))⟩

example (K : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) (x : Var) :
    (∃ out, Evm.Memory.StorageCopy.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.newArr (.lit 1 rfl) rfl)) = some out ∧ out.frag = AliasEnv.toFrag Γ K) ∧
    (∃ out, Evm.Memory.StorageCopy.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.array .uint) x (some (.newArr (.lit 1 rfl) rfl)) rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array .uint) :: Γ) (.stable :: K)) :=
  ⟨(memoryCopyNewArrayRebindSyntax_iff 1 .uint dst _ rfl).mp (.rebindMem dst (.newArray .uint rfl (by decide) (.lit 1 rfl))),
    (memoryCopyNewArrayDeclSyntax_iff 1 .uint x _ rfl).mp (.declMem _ x _ rfl rfl (.explicit (.newArray .uint rfl (by decide) (.lit 1 rfl))))⟩

example (K : AliasEnv) (s root : Name) (hr : C.rootType root = some (.ref (.struct s)))
    (hm) (dst : Idx Γ (.mem (.struct s))) (x : Var) (hf : FiniteCopyFieldsSyntax C s (Semantics.structDef s)) :
    (∃ out, Evm.Memory.StorageCopy.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.copy (.loc (.root root hr)) hm)) = some out ∧ out.frag = AliasEnv.toFrag Γ K) ∧
    (∃ out, Evm.Memory.StorageCopy.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.declMem (.struct s) x (some (.copy (.loc (.root root hr)) hm)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.struct s) :: Γ) (.stable :: K)) :=
  ⟨(memoryCopyCopyRebindSyntax_iff 1 s dst root hr hm).mp (.rebindMem dst (.copyStruct root hr hm (by decide) hf)),
    (memoryCopyCopyDeclSyntax_iff 1 s x root hr hm).mp (.declMem _ x _ rfl hm (.explicit (.copyStruct root hr hm (by decide) hf)))⟩

-- Array copies work at zero base and invalidate indexed aliases exactly.
example (src : Idx Γ (.mem (.array .uint))) (hm) (root : Name)
    (hr : C.rootType root = some (.array .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ [.indexed, .stable])
      (.assignFromMem (.root root hr) (.var src hm)) = some out ∧
      out.frag = AliasEnv.toFrag Γ [.unreadable, .stable] :=
  (memoryCopyArraySyntax_iff 0 _ _).mp (.arrayCopy (.root false root hr) (.local src hm))

example (b : Nat) (K L : AliasEnv) (s : Name) (dst : Loc C Γ (.struct s)) (src : MPath C Γ (.struct s))
    (h : ∃ out, Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.assignFromMem dst src) = some out ∧ out.frag = AliasEnv.toFrag Γ L) :
    MemoryCopyStmtSyntax b K (.assignFromMem dst src) L := (memoryCopyStructSyntax_iff b dst src).mpr h

-- Allocation cannot be admitted at zero base by an unrestricted certificate.
example (K L : AliasEnv) (dst : Idx Γ (.mem (.array .uint))) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.rebindMem dst (.newArr (.lit 1 rfl) rfl)) = some out ∧ out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (memoryCopyNewArrayRebindSyntax_iff 0 .uint dst (.lit 1 rfl) rfl).mpr h
  cases hs with | rebindMem _ hr => cases hr with | newArray _ _ hb _ => exact Nat.lt_irrefl _ hb

-- Nested field aliases are supported at zero base; no allocation is involved.
example (K : AliasEnv) (s : Name) (R : RefTy) (src : Idx Γ (.mem (.struct s))) (hm)
    (f : Name) (hf : C.fieldType s f = some (.ref R)) (hR) (x : Var) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.declMem R x (some (.alias (.loc (.field (.var src hm) f hf)))) rfl hR) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) (.stable :: K) :=
  (memoryCopyAliasDeclSyntax_iff 0 R x _ hR).mp
    (.declMem R x _ rfl hR (.explicit (.alias (.field _ hf (.local src hm)))))

-- A supported struct copy preserves even indexed entries, unlike array copying.
example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (root : Name)
    (hr : C.rootType root = some (.ref (.struct s))) (hf : PrimitiveFieldsSyntax (Semantics.structDef s))
    (hs : Evm.static (.ref (.struct s)) = true) (hn : (Semantics.structDef s).length < Evm.W) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignFromMem (.root root hr) (.var src hm)) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyStructSyntax_iff 0 _ _).mp (.structCopy (.root false root hr) (.local src hm) hf hs hn)

example (b : Nat) (K : AliasEnv) (x : Var) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.declLocal .bool x (some (.simple (.bool true)))) = some out ∧
      out.frag = AliasEnv.toFrag (.val .bool :: Γ) (.stable :: K) :=
  (memoryCopyDeclLocalSyntax_iff b .bool x _).mp
    (.declLocal _ _ _ (by intro e h; cases h; exact .core (.simple (.bool true))))

-- Storage-copy defaults admit primitive fields but refuse reference-bearing structs.
example (K : AliasEnv) (x : Var) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.struct "Box{value:uint}") x none rfl rfl) = some out ∧
      out.frag = AliasEnv.toFrag _ (.stable :: K) :=
  (memoryCopyDefaultDeclSyntax_iff 1 _ x rfl rfl).mp
    (.declMem _ x _ rfl rfl (.struct _ (by decide) (.cons "value" .uint .nil)))

example (b : Nat) (K L : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.declMem (.struct "Box{items:uint[]}") x none rfl rfl) = some out ∧ out.frag = AliasEnv.toFrag _ L := by
  intro h
  have hs := (memoryCopyDeclSyntax_iff b _ x none rfl rfl).mpr h
  cases hs with | declMem _ _ _ _ _ hi =>
    cases hi with | struct _ _ hf =>
      change PrimitiveFieldsSyntax [("items", .array .uint)] at hf
      cases hf

-- Generic initialization dispatch still supplies the primitive-array inhabitant.
example (K : AliasEnv) (x : Var) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) 1 (AliasEnv.toFrag Γ K)
      (.declMem (.array .uint) x none rfl rfl) = some out ∧ out.frag = AliasEnv.toFrag _ (.stable :: K) :=
  (memoryCopyDeclSyntax_iff 1 _ x none rfl rfl).mp (.declMem _ x none rfl rfl (.array .uint (by decide)))

example (b : Nat) (K L : AliasEnv) (R : RefTy) (dst : Idx Γ (.mem R)) (r : MRhs C Γ R)
    (h : ∃ out, Evm.Memory.StorageCopy.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst r) = some out ∧
      out.frag = AliasEnv.toFrag Γ L) : MemoryCopyStmtSyntax b K (.rebindMem dst r) L :=
  (memoryCopyRebindSyntax_iff b dst r).mpr h

-- Reference-field writes preserve all alias knowledge and require no positive base.
example (K : AliasEnv) (s : Name) (R : RefTy) (dst : Idx Γ (.mem (.struct s))) (hd)
    (src : Idx Γ (.mem R)) (hm) (f : Name) (hf : C.fieldType s f = some (.ref R)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.assignMem (.field (.var dst hd) f hf) (.ref (.var src hm))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyWriteSyntax_iff 0 _ _).mp (.write (.reference f hf (.local dst hd) (.local src hm)))

-- Primitive nested-field deletion succeeds at zero base; allocating deletion does not.
example (K : AliasEnv) (s t : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f g : Name)
    (hf : C.fieldType s f = some (.ref (.struct t))) (hg : C.fieldType t g = some .uint) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.field (.loc (.field (.var src hm) f hf)) g hg)) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyDeleteSyntax_iff 0 _ rfl).mp (.deleteMem rfl (.field g hg (.field _ hf (.local src hm))))

example (K L : AliasEnv) (src : Idx Γ (.mem (.array .uint))) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.deleteMem (.var src rfl) rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (memoryCopyDeleteSyntax_iff 0 (MPath.var src rfl) rfl).mpr h
  cases hs with | deleteMem _ hd => cases hd with | array hb _ => exact Nat.lt_irrefl _ hb

example (b : Nat) (K L : AliasEnv) (src : Idx Γ (.mem (.struct "Box{items:uint[]}"))) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.deleteMem (.var src rfl) rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (memoryCopyDeleteSyntax_iff b (MPath.var src rfl) rfl).mpr h
  cases hs with | deleteMem _ hd =>
    cases hd with | struct _ hf _ =>
      change PrimitiveFieldsSyntax [("items", .array .uint)] at hf
      cases hf

-- A nested-array element uses the supported pointer and value grammar for deletion.
example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.index .dyn (.loc (.field (.var src hm) f hf)) (.simple (.lit 0 rfl)))) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyDeleteSyntax_iff 0 _ rfl).mp
    (.deleteMem rfl (.element (.field _ hf (.local src hm)) (.core (.simple (.lit 0 rfl)))))

-- Compound assignment to nested pointers is supported without broad update certificates.
example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.opAssign .add rfl rfl (.mindex .dyn (.loc (.field (.var src hm) f hf)) (.lit 0 rfl))
        (.simple (.lit 1 rfl))) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyOpAssignSyntax_iff 0 .add rfl rfl _ _).mp
    (.opAssign .add rfl rfl (.array (.field _ hf (.local src hm)) (.lit 0 rfl)) (.core (.simple (.lit 1 rfl))))

example (b : Nat) (K L : AliasEnv) (i : Idx Γ (.val .uint)) (v : Val C Γ .uint)
    (h : ∃ out, Evm.Memory.StorageCopy.compileStmt b (AliasEnv.toFrag Γ K)
      (.opAssign .add rfl rfl (.local i) v) = some out ∧ out.frag = AliasEnv.toFrag Γ L) :
    FiniteMemoryValSyntax K v := by
  have hs := (memoryCopyOpAssignSyntax_iff b .add rfl rfl (.local i) v).mpr h
  cases hs with | opAssign _ _ _ _ hv => exact hv

-- Declaring a reference-element dynamic array remains outside memoryCopy initialization.
example (b : Nat) (K L : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.declMem (.array (.array .uint)) x none rfl rfl) = some out ∧ out.frag = AliasEnv.toFrag _ L := by
  intro h
  have hs := (memoryCopyDeclSyntax_iff b _ x none rfl rfl).mpr h
  cases hs with | declMem _ _ _ _ _ hi => cases hi

-- Allocating field deletion succeeds at positive base with the exact reference grammar.
example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.field (.var src hm) f hf)) rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyDeleteSyntax_iff 1 _ rfl).mp (.deleteMem rfl (.array (by decide) (.field _ hf (.local src hm))))

example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.ref (.struct "Box{value:uint}"))) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 1 (AliasEnv.toFrag Γ K)
      (.deleteMem (.loc (.field (.var src hm) f hf)) rfl) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (memoryCopyDeleteSyntax_iff 1 _ rfl).mp
    (.deleteMem rfl (.struct (by decide) (.cons "value" .uint .nil) (.field _ hf (.local src hm))))

-- Nested pointer increments compile at zero base with unchanged aliases.
example (K : AliasEnv) (s : Name) (src : Idx Γ (.mem (.struct s))) (hm) (f : Name)
    (hf : C.fieldType s f = some (.array .uint)) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.incDec .preInc rfl (.mindex .dyn (.loc (.field (.var src hm) f hf)) (.lit 0 rfl))) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (MemoryCopyStmtSyntax.incDec .preInc rfl (.array (.field _ hf (.local src hm)) (.lit 0 rfl))).accepts

example (b n : Nat) (K L : AliasEnv) (src : Idx Γ (.mem (.fixed .uint n))) (hm) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.incDec .preInc rfl (.mindex .fixed (.var src hm) (.lit 0 rfl))) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  intro h
  have hs := (memoryCopyIncDecSyntax_iff b .preInc rfl _).mpr h
  cases hs with | incDec _ _ ht => cases ht

example (K : AliasEnv) (dst : Idx Γ (.val .uint)) (src : Idx Γ (.mem (.array .uint))) (hm) : ∃ out,
    Evm.Memory.StorageCopy.compileStmt (C := C) 0 (AliasEnv.toFrag Γ K)
      (.assignIncDec dst .postInc rfl (.mindex .dyn (.var src hm) (.lit 0 rfl)) rfl) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (MemoryCopyStmtSyntax.assignIncDec dst .postInc rfl rfl (.array src hm (.lit 0 rfl))).accepts

-- Allocation, storage copy, scope restriction and branching compose in this language.
example (x : Var) (root : Name) (hr : C.rootType root = some (.array .uint)) :
    let P : Prog C Γ Γ := .cons (.block (.cons (.declMem (.array .uint) x none rfl rfl)
      (.cons (.assignFromMem (.root root hr) (.var .here rfl)) .nil)))
      (.cons (.ite (.simple (.bool true)) (.cons .revert .nil) .nil) .nil)
    ∃ candidate result, Goals.AcceptedCoverage.candidate .memoryCopy 1 P = some candidate ∧
      Evm.Compiler.compile 1 (Evm.Frag.init Γ) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  dsimp only
  apply (memoryCopy_total C Γ Γ 1 _).2
  exact ⟨_, .cons (.block (.cons (.declMem _ x none rfl rfl (.array .uint (by decide)))
    (.cons (.arrayCopy (.root false root hr) (.local .here rfl)) (.nil _))))
    (.cons (.ite (.core (.simple (.bool true))) (.cons (.revert _) (.nil _)) (.nil _)) (.nil _))⟩

-- A selected storage-copy candidate reconstructs an independent compositional input.
example (b : Nat) (P : Prog C Γ Γ) (r) (h : Goals.AcceptedCoverage.candidate .memoryCopy b P = some r) :
    ∃ L, MemoryCopyProgSyntax b (AliasEnv.initial Γ) P L := (memoryCopy_domain_iff b P).mpr ⟨r, h⟩

-- A scope cannot mix finite-memory assignNew into the storage-copy language.
example (b : Nat) (K : AliasEnv) (R : RefTy) (l : NewLhs C Γ R) (n : Simple C Γ .uint) (hn) : ¬ ∃ out,
    Evm.Memory.StorageCopy.compileStmt b (AliasEnv.toFrag Γ K)
      (.block (.cons (.assignNew l n hn) (.nil : Prog C Γ Γ))) = some out := by
  rintro ⟨⟨F, code, cert⟩, _⟩
  cases cert with | block _ _ hp => cases hp with | cons hs _ => cases hs

-- Construction followed by copying is admitted sequentially with both resource boundaries.
example (x : Var) (root : Name) (hr : C.rootType root = some (.array .uint)) :
    let P : Prog C Γ (.mem (.array .uint) :: Γ) := .cons (.declMem (.array .uint) x none rfl rfl)
      (.cons (.assignFromMem (.root root hr) (.var .here rfl)) .nil)
    ∃ candidate result, Goals.AcceptedCoverage.candidate .copyConstruction 1 P = some candidate ∧
      Evm.Compiler.compile 1 (Evm.Frag.init Γ) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  dsimp only
  apply (copyConstruction_total C Γ _ 1 _).2
  exact ⟨_, .cons (.construction (.emptyArray .uint x rfl rfl (by decide)))
    (.cons (.fixed (.array (.root false root hr) (.local .here rfl))) (.nil _))⟩

-- Copy invalidation retains the whole list after allocation, including unreadable aliases.
example (x : Var) (root : Name) (hr : C.rootType root = some (.array .uint)) : ∃ out,
    Evm.Memory.CopyConstruction.compileProg 1 (AliasEnv.toFrag Γ [.indexed, .stable])
      (.cons (.declMem (.array .uint) x none rfl rfl)
        (.cons (.assignFromMem (.root root hr) (.var .here rfl)) .nil)) = some out ∧
      out.frag = AliasEnv.toFrag _ [.stable, .unreadable, .stable] :=
  (CopyConstructionProgSyntax.cons (.construction (.emptyArray .uint x rfl rfl (by decide)))
    (.cons (.fixed (.array (.root false root hr) (.local .here rfl))) (.nil _))).accepts

-- A block uses only fixed-copy scope grammar, not the outer sequential union.
example (b : Nat) (K : AliasEnv) (x : Var) : ¬ ∃ out,
    Evm.Memory.CopyConstruction.compileStmt (C := C) b (AliasEnv.toFrag Γ K)
      (.block (.cons (.declMem (.array .uint) x none rfl rfl) .nil)) = some out := by
  rintro ⟨out, ho⟩
  have hs := copyConstructionStmtSyntax_of out ho
  obtain ⟨L, hs⟩ : ∃ L, CopyConstructionStmtSyntax b K _ L := ⟨_, hs⟩
  cases hs with
  | construction hs => cases hs with | object hs => cases hs
  | fixed hs => cases hs with | block hp => cases hp with | cons hs _ => cases hs

example (b : Nat) (P : Prog C Γ Γ) (r) (h : Goals.AcceptedCoverage.candidate .copyConstruction b P = some r) :
    ∃ L, CopyConstructionProgSyntax b (AliasEnv.initial Γ) P L := (copyConstruction_domain_iff b P).mpr ⟨r, h⟩

-- An allocating loop body is admitted structurally; execution resources remain conditional.
example (ann : LoopAnn C []) (x : Var) :
    let P : Prog C [] [] := .cons (.loop ann (.simple (.bool true))
      (.cons (.declMem (.array .uint) x none rfl rfl) .nil)) .nil
    ∃ candidate result, Goals.AcceptedCoverage.candidate .memoryLoops 1 P = some candidate ∧
      Evm.Compiler.compile 1 (Evm.Frag.init []) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  dsimp only
  apply (memoryLoops_total C [] [] 1 _).2
  exact ⟨_, .cons (.loop ann (.core (.simple (.bool true)))
    (.cons (.declMem _ x none rfl rfl (.array .uint (by decide))) (.nil _)) rfl) (.nil _)⟩

example (K : AliasEnv) (ann : LoopAnn C Γ) : ∃ out,
    Evm.Memory.Loops.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.loop ann (.simple (.bool false)) .nil) = some out ∧ out.frag = AliasEnv.toFrag Γ K :=
  (MemoryLoopStmtSyntax.loop ann (.core (.simple (.bool false))) (.nil _)
    (by simp only [AliasEnv.restrict, Nat.sub_self, List.drop_zero])).accepts

-- Unscoped loops do not admit nested loop bodies or loops hidden inside blocks.
example (b : Nat) (K L : AliasEnv) (ann : LoopAnn C Γ) : ¬ ∃ out,
    Evm.Memory.Loops.compileStmt b (AliasEnv.toFrag Γ K)
      (.loop ann (.simple (.bool true)) (.cons (.loop ann (.simple (.bool false)) .nil) .nil)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  rintro ⟨out, ho, _⟩
  have hs := memoryLoopStmtSyntax_of _ K out ho
  obtain ⟨L', hs⟩ : ∃ L', MemoryLoopStmtSyntax _ K _ L' := ⟨_, hs⟩
  cases hs with
  | finite hs => cases hs
  | loop _ _ hb _ => cases hb with | cons hs _ => cases hs

example (b : Nat) (K : AliasEnv) (ann : LoopAnn C Γ) : ¬ ∃ out,
    Evm.Memory.Loops.compileStmt b (AliasEnv.toFrag Γ K)
      (.block (.cons (.loop ann (.simple (.bool false)) .nil) .nil)) = some out := by
  rintro ⟨out, ho⟩
  have hs := memoryLoopStmtSyntax_of _ K out ho
  obtain ⟨L', hs⟩ : ∃ L', MemoryLoopStmtSyntax _ K _ L' := ⟨_, hs⟩
  cases hs with | finite hs => cases hs with | block hp => cases hp with | cons hs _ => cases hs

example (b : Nat) (P : Prog C Γ Γ) (r) (h : Goals.AcceptedCoverage.candidate .memoryLoops b P = some r) :
    ∃ L, MemoryLoopProgSyntax b (AliasEnv.initial Γ) P L := (memoryLoops_domain_iff b P).mpr ⟨r, h⟩

-- Allocation inside the finite loop body still requires a positive allocation base.
example (K : AliasEnv) (ann : LoopAnn C Γ) (x : Var) : ¬ ∃ out,
    Evm.Memory.Loops.compileStmt 0 (AliasEnv.toFrag Γ K)
      (.loop ann (.simple (.bool false)) (.cons (.declMem (.array .uint) x none rfl rfl) .nil)) = some out := by
  rintro ⟨out, ho⟩
  have hs := memoryLoopStmtSyntax_of _ K out ho
  obtain ⟨L', hs⟩ : ∃ L', MemoryLoopStmtSyntax _ K _ L' := ⟨_, hs⟩
  cases hs with
  | finite hs => cases hs
  | loop _ _ hb _ => cases hb with | cons hs _ =>
    cases hs with | declMem _ _ _ _ _ hi => cases hi with | array _ hb => exact Nat.lt_irrefl _ hb

-- Scoped loops accept loops inside blocks while preserving both conditional resource bounds.
example (ann : LoopAnn C []) :
    let P : Prog C [] [] := .cons (.block (.cons
      (.loop ann (.simple (.bool false)) .nil) .nil)) .nil
    ∃ candidate result, Goals.AcceptedCoverage.candidate .memoryLoopScopes 0 P = some candidate ∧
      Evm.Compiler.compile 0 (Evm.Frag.init []) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  dsimp only
  apply (memoryLoopScopes_total C [] [] 0 _).2
  exact ⟨_, .cons (.block (.cons (.base (.loop ann (.core (.simple (.bool false)))
    (.nil _) rfl)) (.nil _))) (.nil _)⟩

-- The overlapping finite representation also compiles through the scoped selector.
example (b : Nat) (K : AliasEnv) : ∃ out,
    Evm.Memory.LoopScopes.compileStmt b (.block (.nil : Prog C Γ Γ))
      (AliasEnv.toFrag Γ K) = some out ∧ out.frag = AliasEnv.toFrag Γ K := by
  have h := MemoryLoopScopeStmtSyntax.accepts (b := b) _ _ _
    (.base (.finite (.block (.nil K))) : MemoryLoopScopeStmtSyntax b K
      (.block (.nil : Prog C Γ Γ)) (AliasEnv.restrict Γ Γ K))
  simpa only [AliasEnv.restrict, Nat.sub_self, List.drop_zero] using h

-- Scope recursion does not broaden finite loop bodies to nested loops.
example (b : Nat) (K : AliasEnv) (ann : LoopAnn C Γ) : ¬ ∃ out,
    Evm.Memory.LoopScopes.compileStmt b
      (.loop ann (.simple (.bool true)) (.cons (.loop ann (.simple (.bool false)) .nil) .nil))
      (AliasEnv.toFrag Γ K) = some out := by
  rintro ⟨out, ho⟩
  have hs := memoryLoopScopeStmtSyntax_of _ K out ho
  obtain ⟨L, hs⟩ : ∃ L, MemoryLoopScopeStmtSyntax _ K _ L := ⟨_, hs⟩
  cases hs with | base hs => cases hs with
    | finite hs => cases hs
    | loop _ _ hb _ => cases hb with | cons hs _ => cases hs

example (b : Nat) (P : Prog C Γ Γ) (r)
    (h : Goals.AcceptedCoverage.candidate .memoryLoopScopes b P = some r) :
    ∃ L, MemoryLoopScopeProgSyntax b (AliasEnv.initial Γ) P L :=
  (memoryLoopScopes_domain_iff b P).mpr ⟨r, h⟩

-- Conditional overlap retains mixed aliases in both independently written representations.
example (b : Nat) : ∃ out,
    Evm.Memory.LoopScopes.compileStmt b
      (.ite (.simple (.bool true)) (.nil : Prog C Γ Γ) .nil)
      (AliasEnv.toFrag Γ [.indexed, .stable]) = some out := by
  obtain ⟨out, ho, _⟩ := MemoryLoopScopeStmtSyntax.accepts (b := b) _ _ _
    (.base (.finite (.ite (.core (.simple (.bool true))) (.nil _) (.nil _))) :
      MemoryLoopScopeStmtSyntax b [.indexed, .stable]
        (.ite (.simple (.bool true)) (.nil : Prog C Γ Γ) .nil) _)
  exact ⟨out, ho⟩

example (b : Nat) (ann : LoopAnn C Γ) : ∃ out,
    Evm.Memory.LoopScopes.compileStmt b
      (.ite (.simple (.bool true)) (.cons (.loop ann (.simple (.bool false)) .nil) .nil) .nil)
      (AliasEnv.toFrag Γ [.indexed, .stable]) = some out := by
  obtain ⟨out, ho, _⟩ := MemoryLoopScopeStmtSyntax.accepts (b := b) _ _ _
    (.ite (.core (.simple (.bool true)))
      (.cons (.base (.loop ann (.core (.simple (.bool false))) (.nil _)
        (by simp only [AliasEnv.restrict, Nat.sub_self, List.drop_zero]))) (.nil _)) (.nil _) :
      MemoryLoopScopeStmtSyntax b [.indexed, .stable] _ _)
  exact ⟨out, ho⟩

-- Calls depth zero preserves the exact arbitrary alias list in both directions.
example (b : Nat) (K : AliasEnv) : ∃ out,
    Evm.Memory.Calls.compile b (AliasEnv.toFrag Γ K) (.nil : Prog C Γ Γ) = some out ∧
      out.frag = AliasEnv.toFrag Γ K :=
  (calls_compile_zero_iff rfl).mp (.zero (.nil K))

-- A real none-return call goes through one expansion level.
example (b : Nat) (f : Name) : ∃ out,
    Evm.Memory.Calls.compile b (Evm.Frag.init Γ)
      (.cons (.call f .nil .none (.nil : Prog C [] [])) .nil) = some out := by
  rw [calls_compile_eq]
  change ∃ out, callsAtHeight b 1 _ _ = some out
  rw [callsAtHeight_succ, callsProgramUsing_cons, callsStatementUsing_call, callsExpandCall_none]
  exact ⟨_, rfl⟩

-- Supported expansion consumes one level for arbitrary bodies, without a cap.
example {ps Γf : Ctx} (f : Name) (args : Args C Γ ps) (body : Prog C ps Γf) :
    sourceCallHeight (Evm.Memory.Calls.expandNone args body) <
      sourceStatementCallHeight (.call f args .none body) := by
  rw [sourceCallHeight_expandNone]
  exact Nat.lt_succ_self _

example {ps Γf : Ctx} (f : Name) (args : Args C Γ ps) (p : PrimTy) (r : Var)
    (res : Option (Idx Γ (.val p))) (body : Prog C (.val p :: ps) Γf) :
    sourceCallHeight (Evm.Memory.Calls.expandVal args p r res body) <
      sourceStatementCallHeight (.call f args (.val p r res) body) := by
  rw [sourceCallHeight_expandVal]
  exact Nat.lt_succ_self _

example {ps Γf : Ctx} (f : Name) (args : Args C Γ ps) (R : RefTy) (r : Var)
    (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true)
    (body : Prog C (.mem R :: ps) Γf) :
    sourceCallHeight (Evm.Memory.Calls.expandMem args R r hd hm body) <
      sourceStatementCallHeight (.call f args (.mem R r hd hm) body) := by
  rw [sourceCallHeight_expandMem]
  exact Nat.lt_succ_self _

-- Unsupported storage and multiple returns remain refused by the actual selector.
example (b : Nat) (f : Name) (R : RefTy) (r : Var) :
    Evm.Memory.Calls.compile b (Evm.Frag.init Γ)
      (.cons (.call f .nil (.storage R r) (.nil : Prog C [.alias R] [.alias R])) .nil) = none := rfl

example (b : Nat) (f : Name) :
    Evm.Memory.Calls.compile b (Evm.Frag.init Γ)
      (.cons (.call f .nil (.rets .nil) (.nil : Prog C [] [])) .nil) = none := rfl

-- Both primitive return destinations use the actual supported expansion.
example (b : Nat) (f : Name) (r : Var) (res : Option (Idx Γ (.val .uint))) : ∃ out,
    Evm.Memory.Calls.compile b (Evm.Frag.init Γ)
      (.cons (.call f .nil (.val .uint r res) (.nil : Prog C [.val .uint] [.val .uint])) .nil) = some out := by
  rw [calls_compile_eq]
  change ∃ out, callsAtHeight b 1 _ _ = some out
  rw [callsAtHeight_succ, callsProgramUsing_cons, callsStatementUsing_call, callsExpandCall_val]
  cases res <;> exact ⟨_, rfl⟩

-- At depth zero the existing finite-memory certificate enforces the push guard.
example (b : Nat) (P : Prog C Γ Γ) (out)
    (hh : sourceCallHeight P = 0) (ho : Evm.Memory.Calls.compile b (Evm.Frag.init Γ) P = some out) :
    Evm.Prog.pushes P = 0 := by
  rw [calls_compile_eq, hh] at ho
  exact calls_zero_pushes_zero ho

-- Refusal persists at every positive expansion depth, not just public sample height.
example (b n : Nat) (f : Name) (R : RefTy) (r : Var) :
    callsAtHeight b (n + 1) (Evm.Frag.init Γ)
      (.cons (.call f .nil (.storage R r) (.nil : Prog C [.alias R] [.alias R])) .nil) = none := by
  rw [callsAtHeight_succ, callsProgramUsing_cons, callsStatementUsing_call, callsExpandCall_storage]
  rfl

example (b n : Nat) (f : Name) :
    callsAtHeight b (n + 1) (Evm.Frag.init Γ)
      (.cons (.call f .nil (.rets .nil) (.nil : Prog C [] [])) .nil) = none := by
  rw [callsAtHeight_succ, callsProgramUsing_cons, callsStatementUsing_call, callsExpandCall_rets]
  rfl

example (f : Name) (r : Var) : ∃ out,
    Evm.Memory.Calls.compile 1 (Evm.Frag.init Γ)
      (.cons (.call f .nil (.mem (.array .uint) r rfl rfl)
        (.nil : Prog C [.mem (.array .uint)] [.mem (.array .uint)])) .nil) = some out := by
  rw [calls_compile_eq]
  change ∃ out, callsAtHeight 1 1 _ _ = some out
  rw [callsAtHeight_succ, callsProgramUsing_cons, callsStatementUsing_call, callsExpandCall_mem]
  exact ⟨_, rfl⟩

-- Intercepted scopes recursively use the actual successor-depth selector.
example (b n : Nat) : ∃ out,
    callsStatementUsing (C := C) b (callsExpandCall b (callsAtHeight b n))
      (Evm.Frag.init Γ) (.block .nil) = some out := by
  rw [callsStatementUsing_block, callsProgramUsing_nil]
  exact ⟨_, rfl⟩

example (b n : Nat) : ∃ out,
    callsStatementUsing (C := C) b (callsExpandCall b (callsAtHeight b n))
      (Evm.Frag.init Γ) (.ite (.simple (.bool true)) .nil .nil) = some out := by
  rw [callsStatementUsing_ite]
  simp only [callsProgramUsing_nil]
  exact ⟨_, rfl⟩

-- A genuine source-grammar inhabitant, not syntax reconstructed from compilation.
private theorem emptyNoneCall (b : Nat) (K : AliasEnv) (f : Name) :
    MemoryCallsStmtSyntax b 1 K (.call f (.nil : Args C Γ []) .none (.nil : Prog C [] [])) K := by
  apply MemoryCallsStmtSyntax.none 0 f .nil .nil
  apply MemoryCallsAtDepthSyntax.zero
  have hnil : FiniteMemoryProgSyntax b K (.nil : Prog C Γ Γ) K := .nil K
  simpa only [AliasEnv.restrict, Nat.sub_self, List.drop_zero] using
    (FiniteMemoryProgSyntax.cons (.block (.cons (.block hnil) (.nil _))) (.nil _))

example (b : Nat) (f : Name) :
    let P : Prog C Γ Γ := .cons (.call f .nil .none (.nil : Prog C [] [])) .nil
    ∃ candidate result, Goals.AcceptedCoverage.candidate .memoryCalls b P = some candidate ∧
      Evm.Compiler.compile b (Evm.Frag.init Γ) P = some result ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused candidate L frame = false ↔
        Goals.AcceptedCoverage.Fits candidate L frame) ∧
      (∀ L frame, Backend.Passes.WholeProgram.staticRefused result L frame = false ↔
        Goals.AcceptedCoverage.Fits result L frame) := by
  dsimp only
  apply (memoryCalls_total C Γ Γ b _).2
  exact ⟨_, .cons 0 (emptyNoneCall b _ f) (.nil 0 _), rfl⟩

-- Exact depth equivalence preserves unreadable and indexed entries beyond the frame.
example (b : Nat) (f : Name) : ∃ out,
    callsAtHeight b 1 (AliasEnv.toFrag Γ [.unreadable, .indexed, .stable])
      (.cons (.call f .nil .none (.nil : Prog C [] [])) .nil) = some out ∧
      out.frag = AliasEnv.toFrag Γ [.unreadable, .indexed, .stable] :=
  (memoryCallsAtDepthSyntax_iff).mp (.cons 0 (emptyNoneCall b _ f) (.nil 0 _))

example (b n : Nat) (K : AliasEnv) (P : Prog C Γ Γ) (out)
    (h : callsAtHeight b n (AliasEnv.toFrag Γ K) P = some out) :
    MemoryCallsAtDepthSyntax b n K P (AliasEnv.ofFrag out.frag) :=
  memoryCallsAtDepthSyntax_of P K out h

example (b : Nat) (P : Prog C Γ Γ) (r)
    (h : Goals.AcceptedCoverage.candidate .memoryCalls b P = some r) :
    ∃ L, MemoryCallsProgSyntax b (AliasEnv.initial Γ) P L :=
  (memoryCalls_domain_iff b P).mpr ⟨r, h⟩

-- Memory-return restriction drops private-frame aliases and pushes a stable pointer.
example (f : Name) (r : Var) : ∃ out,
    callsAtHeight 1 1 (AliasEnv.toFrag Γ [.indexed, .unreadable])
      (.cons (.call f .nil (.mem (.array .uint) r rfl rfl)
        (.nil : Prog C [.mem (.array .uint)] [.mem (.array .uint)])) .nil) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array .uint) :: Γ) [.stable, .indexed, .unreadable] := by
  apply MemoryCallsAtDepthSyntax.accepts
  apply MemoryCallsAtDepthSyntax.cons 0
  · apply MemoryCallsStmtSyntax.mem 0 f .nil (.array .uint) r rfl rfl .nil
    apply MemoryCallsAtDepthSyntax.zero
    have hb : FiniteMemoryProgSyntax 1 (.stable :: [.indexed, .unreadable])
        (.nil : Prog C (.mem (.array .uint) :: Γ) _) (.stable :: [.indexed, .unreadable]) := .nil _
    simpa only [AliasEnv.restrict, Nat.sub_self, List.drop_zero] using
      (FiniteMemoryProgSyntax.cons (.declMem _ r none rfl rfl (.array .uint (by decide)))
        (.cons (.block hb) (.nil _)))
  · simpa only [AliasEnv.restrict, List.nil_append, List.length_cons, Nat.add_sub_cancel_left,
      List.drop_succ_cons, List.drop_zero] using
      (MemoryCallsAtDepthSyntax.nil (C := C) (Γ := .mem (.array .uint) :: Γ) (b := 1)
        0 [.stable, .indexed, .unreadable])

-- Two nested source calls consume two levels; the inhabitant is built compositionally.
example (b : Nat) (K : AliasEnv) (f g : Name) : ∃ out,
    callsAtHeight b 2 (AliasEnv.toFrag Γ K)
      (.cons (.call f .nil .none (.cons (.call g .nil .none (.nil : Prog C [] [])) .nil)) .nil) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  apply MemoryCallsAtDepthSyntax.accepts
  apply MemoryCallsAtDepthSyntax.cons 1
  · apply MemoryCallsStmtSyntax.none 1 f .nil _
    have inner : MemoryCallsAtDepthSyntax b 1 K
        (.cons (.call g .nil .none (.nil : Prog C [] [])) (.nil : Prog C Γ Γ)) K :=
      .cons 0 (emptyNoneCall b K g) (.nil 0 K)
    simpa only [AliasEnv.restrict, Nat.sub_self, List.drop_zero] using
      (MemoryCallsAtDepthSyntax.cons 0 (.block 0 (.cons 0 (.block 0 inner) (.nil 0 _))) (.nil 0 _))
  · exact .nil 1 _

-- A memory-return default allocation still refuses base zero.
example (f : Name) (r : Var) :
    Goals.AcceptedCoverage.candidate .memoryCalls 0
      (.cons (.call f (.nil : Args C Γ []) (.mem (.array .uint) r rfl rfl)
        (.nil : Prog C [.mem (.array .uint)] [.mem (.array .uint)])) .nil) = none := rfl

example : Goals.compilerStructuralTotalWide := Backend.compiler_structural_total_wide

-- No source-height cutoff excludes an inhabitant available at another depth.
example (b n : Nat) (K L : AliasEnv) (P : Prog C Γ Γ)
    (hs : MemoryCallsAtDepthSyntax b n K P L) (free : Evm.Prog.pushes P = 0) :
    MemoryCallsProgSyntax b K P L := Iff.mpr memoryCallsProgSyntax_iff_anyDepth ⟨⟨n, hs⟩, free⟩

example (b n m : Nat) (K L : AliasEnv) (P : Prog C Γ Γ)
    (hs : MemoryCallsAtDepthSyntax b n K P L) (bound : sourceCallHeight P ≤ m) :
    MemoryCallsAtDepthSyntax b m K P L := hs.retarget m bound

-- The original populated mixed fixtures remain outside the structural union.
example : ¬ Goals.StructuralCoverage.Domain 0 Backend.Passes.Controls.mixed := by
  intro hs
  obtain ⟨out, ho⟩ := (structural_acceptance_iff _ _).mp hs
  have refused := Backend.Passes.Controls.whole_program_refused
  rw [ho] at refused
  cases refused

example : ¬ Goals.StructuralCoverage.Domain 1
    (Backend.Passes.LoopScopeControls.prepare.join
      (Backend.Passes.LoopScopeControls.wrapped.join Backend.Passes.LoopCallControls.call)) := by
  intro hs
  obtain ⟨out, ho⟩ := (structural_acceptance_iff _ _).mp hs
  rw [Backend.Passes.LoopCallControls.whole_recognizer_refused] at ho
  cases ho

namespace Composition
open Evm Evm.Compiler Backend.Passes

-- Core to populated memory: exact receiver input and arbitrary saved operand tails.
example : Controls.memoryCompiled.Input 1 4 Controls.Fixture.base Controls.Fixture.σ Controls.Fixture.machine :=
  Controls.memory_input

example (tail : List Word) : ∃ m',
    Controls.mixed.run Controls.Fixture.σ = .ok Controls.sourceOutput ∧
    run Controls.stagedCode {Controls.Fixture.machine with stack := tail} = .ok m' 0 ∧
    m'.stack = tail ∧ Controls.memoryCompiled.Rep 1 4 Controls.Fixture.base
      Controls.Fixture.σ {Controls.Fixture.machine with stack := tail} Controls.sourceOutput.st m' :=
  Controls.mixed_success_tail tail

-- Populated memory to core retains both ordinary and selected-map boundary links.
example {b L frame : Nat} {Δ Ξ : Ctx} {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ}
    (left : Compilation b F P) {G : Frag Ξ} (cert : inFragP left.frag Q = some G)
    {base nextBase : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (bound : (L + Evm.Prog.pushes P) + Evm.Prog.pushes Q ≤ Lmax) :
    BoundaryLink left (.core G cert) L frame base nextBase σ m := compilation_core_link left cert bound

example {b L frame : Nat} {Δ Ξ : Ctx} {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ}
    (left : Compilation b F P) {G : Frag Ξ} (cert : inFragP left.frag Q = some G)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (bound : (L + Evm.Prog.pushes P) + Evm.Prog.pushes Q ≤ Lmax) :
    MappedBoundaryLink left (.core G cert) L frame base σ m := compilation_core_mapped_link left cert bound

-- The actual loop-to-call fixture passes the rebound alias and expanded resources.
open LoopCallControls LoopScopeControls LoopScopeTrace MemoryCallControls in
example {mb nb : Nat → Fin W}
    (ha : MappedOutput (.memory preparation) 1 128 base initial machine prepared.st preparedTarget mb)
    (hb : MappedOutput LoopScopeControls.checked 1 128 mb prepared.st preparedTarget loopOut.st loopTarget nb) :
    checkedCall.Input 1 128 nb loopOut.st loopTarget := receiving ha hb

-- Both receiving directions preserve actual call need, cost, map and source push guard.
example {b L frame : Nat} {Δ : Ctx} {F : Frag Γ} {P : Prog C Γ Δ}
    (body : Memory.Calls.Program b F P) (free : Evm.Prog.pushes P = 0)
    (state : State C Γ) (base : Nat → Fin W) (machine : Machine) :
    (Compilation.memoryCalls (MemoryCallScopeBoundary.compiled body)
      (MemoryCallScopeBoundary.scope_free free)).Input L frame base state machine ↔
      (Compilation.memoryCalls body free).Input L frame base state machine :=
  ⟨MemoryCallScopeBoundary.input_back body free, MemoryCallScopeBoundary.input body free⟩

end Composition

-- Ratchet names are extracted from concrete independently admitted statements.
-- Retain every original constructor; labels alone cannot satisfy this check.
elab "#structural_coverage" : command => Lean.Elab.Command.liftTermElabM do
  let .inductInfo info ← Lean.getConstInfo ``Solidity.Stmt
    | throwError "Stmt must remain inductive"
  unless info.ctors.length == 36 do
    throwError "Stmt constructor denominator changed: review structural coverage"
  let mut covered : List Lean.Name := []
  for name in Coverage.witnessNames do
    let witness := Lean.mkConst name
    let statement ← Lean.Meta.mkAppM ``Coverage.Witness.statement #[witness]
    let source ← Lean.Meta.withTransparency .all (Lean.Meta.whnf statement)
    let ctor := source.getAppFn.constName!
    unless info.ctors.contains ctor do
      throwError "coverage witness does not reduce to a statement constructor: {name}"
    let proof ← Lean.Meta.mkAppM ``Coverage.Witness.accepted #[witness]
    discard <| Lean.Meta.inferType proof
    covered := ctor :: covered
  unless covered.eraseDups.length ≥ 25 do
    throwError "structural constructor coverage fell below 25 of 36"
  for name in Goals.acceptedWideConstructors do
    unless covered.contains name do
      throwError "original constructor lost its independent inhabitant: {name}"

#structural_coverage

end Solidity.Examples.Goals.StructuralTotalWide
