import Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceAssignment

/-! Assignment controls use explicit child equations, as required of the parent.
These are inference controls, not captureExpr or freshCapture composition proofs.
-/
namespace Solidity.Examples.Lowering.Total.CaptureReferenceAssignment

open Source (Syn STy Typed LVal)
open Correctness.Lowering.Total.Decode
open Correctness.Lowering.Total.Decode.CaptureReferenceAssignment SuccessfulExpr

variable {Γ : Source.Ctx} {n : Nat} {a b : Syn .expr}

/-- `storageBytes = memoryBytes` copies when the destination is not a local. -/
example {l : LVal Γ a (.bytes .storage)} {d : Typed Γ b (.bytes .memory)}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) (hn : Γ.namesLocal a = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) =
      some ⟨.bytes .storage, .assignCopy l d rfl hn⟩ :=
  inferN_assignCopy hl hr rfl rfl hn

/-- `storageAlias = memoryBytes` refuses copying into a named alias. -/
example {l : LVal Γ a (.bytes .storage)} {d : Typed Γ b (.bytes .memory)}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) (hn : Γ.namesLocal a = true) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  inferN_copy_local_refused hl hr rfl rfl hn

/-- `memoryBytes = storageBytes` converts and retains the memory destination type. -/
example {l : LVal Γ a (.bytes .memory)} {d : Typed Γ b (.bytes .storage)}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) =
      some ⟨.bytes .memory, .assign l d rfl rfl⟩ :=
  inferN_assign hl hr rfl rfl

/-- `bytes = bool` has neither implicit conversion nor a copy route. -/
example {l : LVal Γ a (.bytes .storage)} {d : Typed Γ b .bool}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  inferN_copy_unavailable hl hr rfl rfl

private abbrev mapTy : STy := .mapping .bool .bool

/-- `mappingPlace = mappingAlias` refuses an implicit assignment to a nonlocal. -/
example {l : LVal Γ a mapTy} {d : Typed Γ b mapTy}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) (hn : Γ.namesLocal a = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none := by
  apply inferN_assign_refused hl hr rfl
  simp [Source.Ctx.assignRefused, Source.Ctx.assignsMapping, Source.Env.hasMapping,
    STy.mapsWith, hn]

/-- `mappingAlias = mappingAlias` keeps the legal named-local implicit branch. -/
example {l : LVal Γ a mapTy} {d : Typed Γ b mapTy}
    (hl : LVal.inferN n Γ a = some ⟨_, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨_, d⟩) (hn : Γ.namesLocal a = true) :
    ∃ hm, Typed.inferN (n + 1) Γ (.assign .assign a b) =
      some ⟨mapTy, .assign l d rfl hm⟩ := by
  have hm : Γ.assignRefused mapTy a = false := by simp [Source.Ctx.assignRefused, hn]
  exact ⟨hm, inferN_assign hl hr rfl hm⟩

/-- A retained alias keeps arbitrary rows in its binding; its Syntax type erasure
only forgets rows. This control does not assert Source/capture correspondence. -/
example (R : RefTy) (rows : List (String × Nat)) :
    LocalTy.shape (.alias R rows) = rows ∧
      LocalTy.toLTy (.alias R rows) = .alias R := ⟨rfl, rfl⟩

/-- Memory reference rows are likewise left to the parent's retained contract. -/
example (R : RefTy) (rows : List (String × Nat)) :
    LocalTy.shape (.mem R rows) = rows ∧
      LocalTy.toLTy (.mem R rows) = .mem R := ⟨rfl, rfl⟩

private def localCtx (τ σ : STy) : Source.Ctx :=
  { env := ⟨[]⟩, scope := none,
    locals := [("dst", τ), ("src", σ), ("dst", .bool)] }

private def dest (τ σ : STy) : LVal (localCtx τ σ) (.ident "dst") τ := .loc rfl rfl
private def source (τ σ : STy) : Typed (localCtx τ σ) (.ident "src") σ := .loc rfl rfl

/-- `dst = src`: an actual storage alias assignment respects the nearest shadow. -/
example : Typed.inferN 2 (localCtx (.bytes .storage) (.bytes .storage))
    (.assign .assign (.ident "dst") (.ident "src")) =
      some ⟨.bytes .storage, .assign (dest _ _) (source _ _) rfl rfl⟩ :=
  inferN_assign (n := 1) rfl rfl rfl rfl

/-- `dst = src`: an actual memory destination accepts a storage reference. -/
example : Typed.inferN 2 (localCtx (.bytes .memory) (.bytes .storage))
    (.assign .assign (.ident "dst") (.ident "src")) =
      some ⟨.bytes .memory, .assign (dest _ _) (source _ _) rfl rfl⟩ :=
  inferN_assign (n := 1) rfl rfl rfl rfl

/-- `dst = src`: actual named storage-local copy refusal with both children inferred. -/
example : Typed.inferN 2 (localCtx (.bytes .storage) (.bytes .memory))
    (.assign .assign (.ident "dst") (.ident "src")) = none :=
  inferN_copy_local_refused (l := dest _ _) (d := source _ _) (n := 1)
    rfl rfl rfl rfl rfl

private def slot : Syn .expr := .index (.ident "dst") (.some (.lit (.bool true)))
private def slotDest (τ σ : STy) : LVal (localCtx (.mapping .bool τ) σ) slot τ :=
  .indexMapping (.loc rfl rfl) (.bool true) rfl

/-- `dst = src`: actual incompatible children have no conversion or copy route. -/
example : Typed.inferN 2 (localCtx (.bytes .storage) .bool)
    (.assign .assign (.ident "dst") (.ident "src")) = none :=
  inferN_copy_unavailable (l := dest _ _) (d := source _ _) (n := 1)
    rfl rfl rfl rfl

/-- `dst[true] = src`: a mapping-selected storage place accepts a memory copy. -/
example : Typed.inferN 3 (localCtx (.mapping .bool (.bytes .storage)) (.bytes .memory))
    (.assign .assign slot (.ident "src")) =
      some ⟨.bytes .storage, .assignCopy (slotDest _ _) (source _ _) rfl rfl⟩ :=
  inferN_assignCopy (n := 2) rfl rfl rfl rfl rfl

/-- `dst = src`: a named mapping alias admits the implicit branch. -/
example : Typed.inferN 2 (localCtx mapTy mapTy)
    (.assign .assign (.ident "dst") (.ident "src")) =
      some ⟨mapTy, .assign (dest _ _) (source _ _) rfl rfl⟩ :=
  inferN_assign (n := 1) rfl rfl rfl rfl

/-- `dst[true] = src`: mapping-valued nonlocal assignment refuses after conversion. -/
example : Typed.inferN 3 (localCtx (.mapping .bool mapTy) mapTy)
    (.assign .assign slot (.ident "src")) = none :=
  inferN_assign_refused (l := slotDest _ _) (d := source _ _) (n := 2)
    rfl rfl rfl rfl

/-- `dst = src` cannot infer either child at zero recursive fuel. -/
example : Typed.inferN 1 (localCtx (.bytes .storage) (.bytes .storage))
    (.assign .assign (.ident "dst") (.ident "src")) = none :=
  inferN_lval_none (n := 0) rfl

/-- `dst = missing` retains source-child failure after a valid destination. -/
example : Typed.inferN 2 (localCtx (.bytes .storage) (.bytes .storage))
    (.assign .assign (.ident "dst") (.ident "missing")) = none :=
  inferN_rhs_none (l := dest _ _) (n := 1) rfl rfl

/-- With failed conversion but available copying, refusal is exactly local naming. -/
example {τ σ : STy} {l : LVal Γ a τ} {d : Typed Γ b σ}
    (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = false) (hc : σ.copiesTo τ = true) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none ↔ Γ.namesLocal a = true := by
  rw [inferN_none_iff hl hr]
  simp [hi, hc]

end Solidity.Examples.Lowering.Total.CaptureReferenceAssignment
