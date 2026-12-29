import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UDVT

/-! Controls for first memory selection, retained calldata, and the synthesis bypass. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.MemoryLookup
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def pre : ECtx := [("pad", .val .bool 256 [])]
private def rows : List (String × Nat) := [("[]", 8), ("[]", 16), ("unused", 7)]
private def suffix : ECtx := [("xs", .mem (.array .bool) []), ("xs", .val .bool 256 [])]
private def locals : ECtx := pre ++ ("xs", .mem (.array .uint) rows) :: suffix
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def source (loc : DataLoc) : List (String × STy) :=
  [("pad", .bool), ("xs", .array loc u8 none),
    ("xs", .array .memory .bool none), ("xs", .bool)]

/-- `pad` does not shadow the queried `xs`, even under parsed-name comparison. -/
private theorem miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName "xs" := by
  intro entry member
  have eq : entry = ("pad", LocalTy.val .bool 256 []) := List.mem_singleton.mp member
  subst entry
  decide

/-- The selected `uint8` element has its actual producer witness at either admitted location. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))

/-- All bindings, including the shadowed memory and scalar duplicates, retain their own types. -/
private theorem context (loc : DataLoc) (admitted : loc = .memory ∨ loc = .calldata) :
    RetainedContext locals (source loc) := by
  refine .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
    (.cons _ (.memory C S loc admitted (.array (leaf loc)) (by decide))
      (.cons _ ?_ (.cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) .nil)))
  exact .memory C S .memory (.inl rfl)
    (.array (.existing (.atom .boolean .boolean
      (scalar_atom_elab C .boolean .boolean rfl)))) (by decide)

/-- Behind `bool pad`, the first `xs` synthesizes as uint-array memory, not either duplicate. -/
theorem nonhead_synthesis : ∃ mp, synth C locals.toNCtx (.name "xs") =
    .ok (.mpath (.ref (.array .uint)) mp) :=
  (memory_prefix_children C S (source .memory) pre suffix "xs" (.array .uint) rows
    miss (context .memory (.inl rfl)) rfl).1

/-- The first `uint8[] xs` retains its rows and the supplied memo despite both later `xs` bindings. -/
theorem shadowing_capture (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "xs") sc (locals, next) memo =
      .ok ((([], .name "xs"), (locals, next)), memo) :=
  (capture_memory_prefix C S (source .memory) pre suffix "xs" (.array .uint) rows
    miss (context .memory (.inl rfl)) rfl sc next memo).1

/-- The actual Source child comes from the retained calldata witness, not the erased memory slot. -/
theorem calldata_child : ∃ d, Typed.infer (S.at (source .calldata)) (.ident "xs") =
    some ⟨.array .calldata u8 none, d⟩ := by
  obtain ⟨τ, _, selected, d, inferred⟩ :=
    (memory_prefix_children C S (source .calldata) pre suffix "xs" (.array .uint) rows
      miss (context .calldata (.inr rfl)) rfl).2
  have eq : STy.array .calldata u8 none = τ := Option.some.inj selected
  cases eq
  exact ⟨d, inferred⟩

/-- Successful capture preserves the full calldata correspondence and arbitrary memo. -/
theorem calldata_capture (sc : ElabScope) (next : Nat) (memo : CallMemo)
    {out locals1 next1 memo1}
    (run : captureExpr C (.name "xs") sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    out = ([], .name "xs") ∧ locals1 = locals ∧ next1 = next ∧ memo1 = memo ∧
      RetainedContext locals1 (source .calldata) := by
  have h := capture_memory_prefix_success C S (source .calldata) pre suffix "xs"
    (.array .uint) rows miss (context .calldata (.inr rfl)) run
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private def maps : ECtx := pre ++ ("mv01", .mem (.mapping .uint .uint) rows) :: []
private theorem miss_map (x : String) (different : Var.ofName "pad" ≠ Var.ofName x) :
    ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x := by
  intro entry member
  have eq : entry = ("pad", LocalTy.val .bool 256 []) := List.mem_singleton.mp member
  subst entry
  exact different

/-- Ordinary `mv01` in the mutable-name scope reaches the mapping refusal. -/
theorem reached_synthesis_refusal (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "mv01") { funs := [], mutableFreshNames := ["mv01"] }
      (maps, next) memo = .error "mv01 is a memory local of a type that holds a mapping" := by
  simp only [maps]
  rw [capture_memory_prefix_mapping C pre [] "mv01" (.mapping .uint .uint) rows
    (miss_map _ (by decide)) rfl]
  rfl

private def canonicalMaps : ECtx := pre ++ ("mv1", .mem (.mapping .uint .uint) rows) :: []

/-- A mapping-bearing canonical name passes through when its guard is clear. -/
theorem fresh_passthrough (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "mv1") { funs := [] } (canonicalMaps, next) memo =
      .ok ((([], .name "mv1"), (canonicalMaps, next)), memo) := by
  simp only [canonicalMaps]
  rw [capture_memory_prefix_mapping C pre [] "mv1" (.mapping .uint .uint) rows
    (miss_map _ (by decide)) rfl]
  rfl

/-- The padded name reaches mapping refusal without any guard. -/
example (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "mv01") { funs := [] } (maps, next) memo =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  simp only [maps]
  rw [capture_memory_prefix_mapping C pre [] "mv01" (.mapping .uint .uint) rows
    (miss_map _ (by decide)) rfl]
  rfl

/-- The retained context derives the Source identifier for the distinct ordinary spelling. -/
theorem passthrough_correspondence (L : List (String × STy))
    (retained : RetainedContext maps L) (_next : Nat) (_memo : CallMemo) :
    RetainedContext maps L ∧ ∃ τ, RetainedBinding (.mem (.mapping .uint .uint) rows) τ ∧
      Semantics.lookupBy "mv01" L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident "mv01") = some ⟨τ, d⟩ :=
  ⟨retained, retained.infer_lookup S "mv01" rfl⟩

/-- The actual canonical passthrough preserves its context and derives the Source child. -/
example (L : List (String × STy)) (retained : RetainedContext canonicalMaps L)
    (next : Nat) (memo : CallMemo) :
    RetainedContext canonicalMaps L ∧ ∃ τ, RetainedBinding (.mem (.mapping .uint .uint) rows) τ ∧
      Semantics.lookupBy "mv1" L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident "mv1") = some ⟨τ, d⟩ :=
  (capture_memory_prefix_success C S L pre [] "mv1" (.mapping .uint .uint)
    rows (miss_map _ (by decide)) retained (fresh_passthrough next memo)).2.2.2.2
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.MemoryLookup
