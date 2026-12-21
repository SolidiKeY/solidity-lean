import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NominalErasure

/-! Actual capture runs over contract, interface and UDVT values that share the address
carrier: positives at depth, in function components and nested references, plus refusals. -/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NominalErasure
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source

private def C : Contract := { vars := [] }
private def K : Decl := ⟨.contract, "K", none, true, .contract false "K" .none .nil .nil⟩
private def I : Decl := ⟨.interface, "I", none, true, .interface "I" .nil .nil⟩
private def W : Decl := ⟨.udvt, "W", none, true, .udvt "W" .address⟩
private def V : Decl := ⟨.udvt, "V", none, true, .udvt "V" .address⟩
private def S : Source.Ctx := { env := ⟨[K, I, W, V]⟩, scope := none, locals := [] }
private def kTy : STy := .contract ⟨none, "K"⟩
private def iTy : STy := .contract ⟨none, "I"⟩
private def wTy : STy := .udvt ⟨none, "W"⟩
private def vTy : STy := .udvt ⟨none, "V"⟩
private def kSyn : Syn .typeName := .userType ⟨"K", []⟩
private def iSyn : Syn .typeName := .userType ⟨"I", []⟩
private def wSyn : Syn .typeName := .userType ⟨"W", []⟩
private def vSyn : Syn .typeName := .userType ⟨"V", []⟩

/-! Four nominal types and `address` itself share one raw spelling, model type and rows. -/
private theorem wK (loc : DataLoc) :
    ErasedWitness C S loc (.named "address") .uint addressRows kSyn kTy :=
  .contract ⟨"K", []⟩ K rfl (Or.inl rfl) rfl
private theorem wI (loc : DataLoc) :
    ErasedWitness C S loc (.named "address") .uint addressRows iSyn iTy :=
  .contract ⟨"I", []⟩ I rfl (Or.inr rfl) rfl
private theorem wW (loc : DataLoc) :
    ErasedWitness C S loc (.named "address") .uint addressRows wSyn wTy :=
  .udvt ⟨"W", []⟩ "W" none true rfl .address .address rfl
private theorem wV (loc : DataLoc) :
    ErasedWitness C S loc (.named "address") .uint addressRows vSyn vTy :=
  .udvt ⟨"V", []⟩ "V" none true rfl .address .address rfl
private theorem wA (loc : DataLoc) :
    ErasedWitness C S loc (.named "address") .uint addressRows (.elem .address) (.address false) :=
  .existing (.atom .address .address rfl)

/-! `bool pad; T a; U se1 = a;`: a non-head name whose rows carry an extra retained row. -/
private def rows : List (String × Nat) := [("#address", 20), ("kept", 7)]
private def ec : ECtx := [("pad", .val .bool 256 []), ("a", .val .uint 256 rows)]
private def source (σ : STy) : List (String × STy) := [("pad", .bool), ("a", σ)]
private def after : ECtx := ("se1", .val .uint 256 (scalarShape C ec (.name "a"))) :: ec

private theorem deep_run : captureExpr C (.name "a") { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local (.there .here)))))], .name "se1"), (after, 2)), {}) := by
  have selected : synth C ec.toNCtx (.name "a") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [show Var.ofName "a" = .user "a" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?]
  rfl

private def decl (stx : Syn .typeName) (x : String) : Syn .simple :=
  .declVar (.varDecl stx none "se1") (.some (.ident x))

/-- The run fixes no Source reading: each supplied reading and target is judged by Source. -/
private theorem deep {raw stx τ} (σ : STy)
    (target : ErasedWitness C S .memory raw .uint addressRows stx τ)
    (input : RetainedBinding (.val .uint 256 rows) σ) :
    DeclOutcome S (source σ) stx "se1" (.ident "a") σ τ ∧
    (σ.implicit S.isBase S.mapFree τ = true → RetainedContext after (("se1", τ) :: source σ)) ∧
    ∃ d, Typed.infer (S.at (("se1", τ) :: source σ)) (.ident "se1") = some ⟨τ, d⟩ := by
  have context : RetainedContext ec (source σ) :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) (.cons _ input .nil)
  obtain ⟨σ1, lookup, _, _, _, result⟩ := capture_erased_name C S ec (source σ) context
    "a" .uint 256 rows rfl rfl target deep_run
  cases (Option.some.inj lookup : σ = σ1)
  rcases result with ⟨bad, _⟩ | ⟨_, _, _, _, declared, read, extend⟩
  · cases bad
  · exact ⟨declared, fun ok => extend ok rfl (by decide), read⟩

private theorem via {raw stx τ} (w : ErasedWitness C S .memory raw .uint addressRows stx τ) :
    RetainedBinding (.val .uint 256 rows) τ := .scalar C S w (by decide)

/-- `K se1 = a`, `I se1 = a` and `W se1 = a` keep the exact nominal type. -/
example : (∃ sd, StmtD.inferSimple S (k := .body) (source kTy) (decl kSyn "a") =
    some ⟨("se1", kTy) :: source kTy, sd⟩) ∧ RetainedContext after (("se1", kTy) :: source kTy) :=
  have h := deep kTy (wK _) (via (wK _)); ⟨h.1.accepted rfl, h.2.1 rfl⟩
example : (∃ sd, StmtD.inferSimple S (k := .body) (source iTy) (decl iSyn "a") =
    some ⟨("se1", iTy) :: source iTy, sd⟩) ∧ RetainedContext after (("se1", iTy) :: source iTy) :=
  have h := deep iTy (wI _) (via (wI _)); ⟨h.1.accepted rfl, h.2.1 rfl⟩
example : (∃ sd, StmtD.inferSimple S (k := .body) (source wTy) (decl wSyn "a") =
    some ⟨("se1", wTy) :: source wTy, sd⟩) ∧ RetainedContext after (("se1", wTy) :: source wTy) ∧
    ∃ d, Typed.infer (S.at (("se1", wTy) :: source wTy)) (.ident "se1") = some ⟨wTy, d⟩ :=
  have h := deep wTy (wW _) (via (wW _)); ⟨h.1.accepted rfl, h.2.1 rfl, h.2.2⟩

/-- The exact UDVT boundary, for every retained Source reading of the captured value. -/
example (σ : STy) (input : RetainedBinding (.val .uint 256 rows) σ) :
    (∃ sd, StmtD.inferSimple S (k := .body) (source σ) (decl wSyn "a") =
      some ⟨("se1", wTy) :: source σ, sd⟩) ↔ σ = wTy :=
  (deep σ (wW _) input).1.udvt_iff

/-- A `K` target accepts exactly the contract values `K` is a base of: no UDVT or address. -/
example (σ : STy) : σ.implicit S.isBase S.mapFree kTy = true ↔
    ∃ d0, σ = .contract d0 ∧ S.isBase d0 ⟨none, "K"⟩ = true :=
  contract_target_iff _ _ σ _

/-- `address(a)` on a `W` value: Source inference refuses to read through the UDVT. -/
example : Typed.infer (S.at [("a", wTy)])
    (.call (.elemType .address (by decide)) (.positional (.cons (.ident "a") .nil))) = none :=
  udvt_conversion_refused S [] "a" ⟨none, "W"⟩ .address (by decide)

/-- The expression-level theorem on an actual run, its child equations derived here. -/
example (T : Tables) (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    ∃ sd, StmtD.inferSimple S (k := .body) [("f", wTy)] (decl wSyn "f") =
      some ⟨[("se1", wTy), ("f", wTy)], sd⟩ := by
  obtain ⟨d, child⟩ := infer_capture S [] "f" wTy (Syn.ident "f").nodes.length
  have h := capture_erased_scalar C S [("f", wTy)] (T := T) (registry := R) (wW .memory)
    ⟨.name "f", child⟩ (synth_scalar_cons C "f" .uint 256 addressRows []) rfl
    (width_scalar_cons C "f" .uint 256 addressRows []) (scalar_rows_head_run .uint 256 addressRows)
  rcases h.2.2 with ⟨bad, _⟩ | ⟨x, output, _, _, declared, _⟩
  · cases bad
  · rw [show toString x = "se1" from RawExpr.name.inj output.symm] at declared
    exact declared.accepted rfl

/-! The same run and the same carrier: every cross-nominal declaration is refused. -/
example : StmtD.inferSimple S (k := .body) (source kTy) (decl iSyn "a") = none :=
  (deep kTy (wI _) (via (wK _))).1.refused rfl
example : StmtD.inferSimple S (k := .body) (source wTy) (decl kSyn "a") = none :=
  (deep wTy (wK _) (via (wW _))).1.refused rfl
example : StmtD.inferSimple S (k := .body) (source wTy) (decl vSyn "a") = none :=
  (deep wTy (wV _) (via (wW _))).1.refused rfl
example : StmtD.inferSimple S (k := .body) (source wTy) (decl (.elem .address) "a") = none :=
  (deep wTy (wA _) (via (wW _))).1.refused rfl
example : StmtD.inferSimple S (k := .body) (source (.address false)) (decl wSyn "a") = none :=
  (deep (.address false) (wW _) (via (wA _))).1.refused rfl

/-! `function(A, B[] memory) external returns (R)`: one erased signature for all `A`, `B`, `R`. -/
private abbrev key := Solidity.Correctness.Lowering.Total.FunctionTypeRefs.Entry.key
private def ss : List String :=
  [key ⟨.named "address", none⟩, key ⟨.array (.named "address"), some .memory⟩]
private def ts : List String := [key ⟨.named "address", none⟩]
private def sig : String := fnTyStr ss ts true
private def fnRows : List (String × Nat) := [("#" ++ sig, 0)]
private def fnSyn (a b r : Syn .typeName) : Syn .typeName :=
  .fnType (.cons (.param a none none) (.cons (.param (.array b .none) (some .memory) none) .nil))
    (some .external) none (.cons (.param r none none) .nil)
private def fnTy (α β ρ : STy) : STy := .fn true [α, .array .memory β none] [ρ] none
private def fnIn : ECtx := [("f", .val .uint 256 fnRows)]
private def fnAfter : ECtx := ("se1", .val .uint 256 (scalarShape C fnIn (.name "f"))) :: fnIn

/-- Component witnesses derive the Source function type and the producer row. -/
private theorem wF {a b r α β ρ}
    (wa : ErasedWitness C S .memory (.named "address") .uint addressRows a α)
    (wb : ErasedWitness C S .memory (.named "address") .uint addressRows b β)
    (wr : ErasedWitness C S .memory (.named "address") .uint addressRows r ρ) :
    ErasedWitness C S .memory (.named sig) .uint fnRows (fnSyn a b r) (fnTy α β ρ) :=
  ErasedComponents.function C (.cons none wa (.cons (some .memory) (.array wb) .nil))
    (.cons none wr .nil) (some .external) none rfl .memory

private theorem fn_aligned : RetainedRows .uint fnRows (("", 256) :: fnRows) :=
  .scalar_self .uint 256 fnRows (by decide)

private theorem fn_capture {stx τ} (σ : STy)
    (target : ErasedWitness C S .memory (.named sig) .uint fnRows stx τ)
    (input : RetainedBinding (.val .uint 256 fnRows) σ) :
    DeclOutcome S [("f", σ)] stx "se1" (.ident "f") σ τ ∧
    (σ.implicit S.isBase S.mapFree τ = true → RetainedContext fnAfter [("se1", τ), ("f", σ)]) := by
  obtain ⟨σ1, lookup, _, _, _, result⟩ := capture_erased_name C S fnIn [("f", σ)]
    (.cons _ input .nil) "f" .uint 256 fnRows rfl rfl target
    (scalar_rows_head_run .uint 256 fnRows)
  cases (Option.some.inj lookup : σ = σ1)
  rcases result with ⟨bad, _⟩ | ⟨_, _, _, _, declared, _, extend⟩
  · cases bad
  · exact ⟨declared, fun ok => extend ok rfl fn_aligned⟩

private theorem fn_via {stx τ} (w : ErasedWitness C S .memory (.named sig) .uint fnRows stx τ) :
    RetainedBinding (.val .uint 256 fnRows) τ := .scalar C S w fn_aligned

/-- `function(K, W[] memory) external returns (I) se1 = f` keeps all three identities. -/
example : (∃ sd, StmtD.inferSimple S (k := .body) [("f", fnTy kTy wTy iTy)]
      (decl (fnSyn kSyn wSyn iSyn) "f") =
        some ⟨[("se1", fnTy kTy wTy iTy), ("f", fnTy kTy wTy iTy)], sd⟩) ∧
    RetainedContext fnAfter [("se1", fnTy kTy wTy iTy), ("f", fnTy kTy wTy iTy)] :=
  have h := fn_capture _ (wF (wK _) (wW _) (wI _)) (fn_via (wF (wK _) (wW _) (wI _)))
  ⟨h.1.accepted rfl, h.2 rfl⟩

/-- One differing parameter or nested element refuses the same erased signature. -/
example : StmtD.inferSimple S (k := .body) [("f", fnTy kTy wTy iTy)]
    (decl (fnSyn iSyn wSyn iSyn) "f") = none :=
  (fn_capture _ (wF (wI _) (wW _) (wI _)) (fn_via (wF (wK _) (wW _) (wI _)))).1.refused rfl
example : StmtD.inferSimple S (k := .body) [("f", fnTy kTy wTy iTy)]
    (decl (fnSyn kSyn vSyn iSyn) "f") = none :=
  (fn_capture _ (wF (wK _) (wV _) (wI _)) (fn_via (wF (wK _) (wW _) (wI _)))).1.refused rfl
example : StmtD.inferSimple S (k := .body) [("f", fnTy kTy wTy iTy)]
    (decl (fnSyn (.elem .address) (.elem .address) (.elem .address)) "f") = none :=
  (fn_capture _ (wF (wA _) (wA _) (wA _)) (fn_via (wF (wK _) (wW _) (wI _)))).1.refused rfl

/-- An enum named like the signature takes the producer row instead of the marker. -/
example : elabTyW { C with enums := [(sig, ["A"])] } (.named sig) = .ok (.uint, enumRows) := by
  simpa [Semantics.lookupBy, sig] using
    Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function.function_producer
      { C with enums := [(sig, ["A"])] } ss ts true

/-! A kept `mapping(K => W[]) storage m` name; `mapping(I => V[])` shares its raw type and rows. -/
private def mapRows : List (String × Nat) :=
  addressRows.map (fun (k, n) => ("{}" ++ k, n)) ++
    (addressRows.map fun (k, n) => ("[]" ++ k, n)).map fun (k, n) => ("[]" ++ k, n)
private def mapTy (κ β : STy) : STy := .mapping κ (.array .storage β none)

private theorem wM {κ b β} (key : IdPath)
    (wk : ErasedWitness C S .memory (.named "address") .uint addressRows (.userType key) κ)
    (typed : S.env.keyTy S.scope (.path key) = some κ)
    (wb : ErasedWitness C S .storage (.named "address") .uint addressRows b β) :
    ErasedWitness C S .storage (.mapping (.named "address") (.array (.named "address")))
      (.mapping .uint (.array .uint)) mapRows (.mapping (.path key) none (.array b .none) none)
      (mapTy κ β) :=
  .mapping wk typed (.array wb)

example : RetainedContext [("m", .alias (.mapping .uint (.array .uint)) mapRows)]
      [("m", mapTy kTy wTy)] ∧
    (∃ d, Typed.infer (S.at [("m", mapTy kTy wTy)]) (.ident "m") = some ⟨mapTy kTy wTy, d⟩) ∧
    (mapTy kTy wTy).implicit S.isBase S.mapFree (mapTy iTy vTy) = false := by
  have input : RetainedContext [("m", .alias (.mapping .uint (.array .uint)) mapRows)]
      [("m", mapTy kTy wTy)] :=
    .cons _ (.storage C S (wM ⟨"K", []⟩ (wK _) rfl (wW _)) (RetainedRows.refl _ _)) .nil
  have h := capture_alias_head_correspondence C S [] "m" _ mapRows [] _ input
    { funs := [] } 1 {} _ _ _ _ (capture_alias_head C "m" _ mapRows [] { funs := [] } 1 {})
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
example : ErasedWitness C S .storage (.mapping (.named "address") (.array (.named "address")))
    (.mapping .uint (.array .uint)) mapRows
    (.mapping (.path ⟨"I", []⟩) none (.array vSyn .none) none) (mapTy iTy vTy) :=
  wM ⟨"I", []⟩ (wI _) rfl (wV _)

/-- `K k` cannot sit in a `uint8` slot: a slot retained at a contract type is a 256-bit `uint`
(`RetainedBinding.contract_exact`). -/
theorem contract_not_narrow (rows : List (String × Nat)) :
    ¬ RetainedBinding (.val .uint 8 rows) kTy := fun b => by
  cases b.contract_exact.2

/-- A `bool` slot of width 7 is no UDVT's: a boolean model keeps no width row, so its width is 256
(`RetainedBinding.udvt_exact`). -/
theorem udvt_bool_width (rows : List (String × Nat)) :
    ¬ RetainedBinding (.val .bool 7 rows) wTy := fun b => by
  obtain ⟨el, ws, model, width⟩ := b.udvt_exact
  generalize hm : Ty.prim PrimTy.bool = m at model
  cases model with
  | boolean => cases width
  | integer signed n v => cases signed <;> cases hm
  | _ => cases hm

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NominalErasure
