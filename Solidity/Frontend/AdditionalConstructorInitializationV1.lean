import Solidity.Calculus.TermWk
import Solidity.Calculus.Logic
import Solidity.Calculus.RefInputs
import Solidity.Calculus.Problem
import Solidity.Frontend.Problems

/-!
Typed components of the additional ERC20 initialization obligation approved in
H5711, and its fixed declaration API (`declareAdditionalConstructorInitializationV1`,
`solc_import_additional_constructor_v1`). Nothing overrides the ordinary skip:
the declaration reads the actual importer capture, checks the frozen source,
contract and declaration identity and the still-skipped ordinary row, and only
then declares the formula reconstructed through the additive V2 call route
(`reconstructCallV2`, U01-CTOR-SHAPE under R11): the v1 `reconstructCall` keeps
refusing the narrow string arguments whole. The producer still binds the compiler,
compilation and fixture identity outside Lean.
-/

namespace Solidity.Frontend.AdditionalConstructorInitializationV1

abbrev BytesRef : RefTy := .array (.prim .uint)
abbrev Inputs : Ctx := [.val .uint, .mem BytesRef, .mem BytesRef]
abbrev Ghosts : Ctx := .val .uint :: .old :: Inputs

/-- Intrinsic root checks; erased width/string metadata still needs capture validation. -/
structure Layout (C : Contract) : Prop where
  name : C.rootType "name" = some (.ref BytesRef)
  symbol : C.rootType "symbol" = some (.ref BytesRef)
  decimals : C.rootType "decimals" = some (.prim .uint)
  totalSupply : C.rootType "totalSupply" = some (.prim .uint)
  balanceOf : C.rootType "balanceOf" = some (.ref (.mapping .uint (.prim .uint)))
  allowance : C.rootType "allowance" =
    some (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))

variable {C : Contract}

/-- Copy both original memory inputs into ghost storage, never real storage. -/
def snapshot (layout : Layout C) : Tm C Inputs .st :=
  .app3 .save
    (.app3 .save (.app0 .mtSt) (.app0 (.root "name" layout.name))
      (.app2 .copyMem (.app0 .memory) (.pvI (.there (.there .here)))))
    (.app0 (.root "symbol" layout.symbol))
    (.app2 .copyMem (.app0 .memory) (.pvI (.there .here)))

private theorem writeRoot_total {T : Ty} (st : Storage C) (name : Name)
    (root : C.rootType name = some T) (value : SVal T) :
    ∃ result, st.write (SRef.ofRoot name root) value = some result := by
  unfold Storage.write
  split <;> exact ⟨_, rfl⟩

private theorem copyInput_eval {Γ : Ctx} (σ : State C Γ)
    (i : Idx Γ (.mem BytesRef)) (r : HRef σ.H BytesRef)
    (hr : TEnv.get i σ.env = some r) :
    (Tm.app2 .copyMem (.app0 .memory) (.pvI i)).eval σ =
      some (MVal.copyMToSt σ.heap (T := .ref BytesRef) r) := by
  simp only [Op0.eval, Op2.eval, Tm.eval, hr,
    Option.bind_eq_bind, Option.map_some, Option.bind_some, State.memT, State.glob,
    HRef.ofId?, r.get?, dite_true]

/-- The approved ghost snapshot returns for every initialized input pair,
including aliased strings; it needs no storage or decoder-range premise. -/
theorem snapshot_total (layout : Layout C) (σ : State C Inputs)
    (h : holds σ (Fml.refInputs C Inputs)) :
    ∃ st, (snapshot layout).eval σ = some st := by
  let U : Upd C Inputs Inputs :=
    (Upd.nil.snoc (.local (.there (.there .here))
      (.mref (.pvI (.there (.there .here)))))).snoc
        (.local (.there .here) (.mref (.pvI (.there .here))))
  change U.afterT .diamond σ (fun _ => True) at h
  have hexh : U.exh σ = false := Upd.exh_of_pushFree rfl
  have hglob : U.globT σ ≠ none := by
    intro hf
    simp only [Upd.afterT, hf, Modality.onHalt, hexh, Bool.false_eq_true,
      or_self] at h
  have hname : TEnv.get (.there (.there .here)) σ.env ≠ none := by
    intro hn
    apply hglob
    simp only [U, Upd.globT, UpdElem.globT, Rhs.eval, Tm.eval, hn,
      Option.map_none, Option.bind_none, Option.bind_some]
  have hsymbol : TEnv.get (.there .here) σ.env ≠ none := by
    intro hs
    apply hglob
    simp only [U, Upd.globT, UpdElem.globT, Rhs.eval, Tm.eval, hs,
      Option.map_none, Option.bind_none, Option.bind_some,
      Option.bind_eq_none_iff, implies_true]
  obtain ⟨name, hn⟩ := Option.ne_none_iff_exists'.mp hname
  obtain ⟨symbol, hs⟩ := Option.ne_none_iff_exists'.mp hsymbol
  have cn := copyInput_eval σ (.there (.there .here)) name hn
  have cs := copyInput_eval σ (.there .here) symbol hs
  obtain ⟨first, hf⟩ := writeRoot_total (Storage.init C) "name" layout.name
    (MVal.copyMToSt σ.heap (T := .ref BytesRef) name)
  obtain ⟨last, hl⟩ := writeRoot_total first "symbol" layout.symbol
    (MVal.copyMToSt σ.heap (T := .ref BytesRef) symbol)
  refine ⟨last, ?_⟩
  simp only [snapshot, Tm.eval_app3, cn, cs, Tm.eval_app0,
    Op0.eval, Op3.eval, Option.bind_eq_bind, Option.bind_some, hf, hl]

private theorem stripBytes : {n : Nat} → (v : SVec (.prim .uint) n) → v.strip = v
  | _, .nil => SVec.strip_nil
  | _, .cons v rest => by
    cases v; simp only [SVec.strip_cons, SVal.strip_prim, stripBytes rest]

/-- Copying an input byte array onto its default root preserves the whole copy. -/
theorem default_overlay_copy {H : HTy} (heap : Heap H) (r : HRef H BytesRef) :
    (SVal.dflt (.ref BytesRef)).overlay
      (MVal.copyMToSt heap (T := .ref BytesRef) r) =
    MVal.copyMToSt heap (T := .ref BytesRef) r := by
  rw [SVal.dflt_array]
  simp only [MVal.copyMToSt, MVal.copyBelow, MVal.copyAt, MVal.copyRefAt]
  rw [SVal.overlay_array]
  simp only [SVec.toList_nil, SList.toList_nil, List.drop_nil,
    List.map_nil, List.append_nil, SList.ofList, SVec.overlayOn_nil_left, stripBytes]

/-- Both complete input copies survive the sequential ghost writes, including aliasing. -/
theorem copied_roots_readback {H : HTy} (layout : Layout C)
    (heap : Heap H) (name symbol : HRef H BytesRef) :
    let a := MVal.copyMToSt heap (T := .ref BytesRef) name
    let b := MVal.copyMToSt heap (T := .ref BytesRef) symbol
    (do
      let first ← (Storage.init C).write (SRef.ofRoot "name" layout.name) a
      let last ← first.write (SRef.ofRoot "symbol" layout.symbol) b
      return (← last.find (SRef.ofRoot "name" layout.name),
              ← last.find (SRef.ofRoot "symbol" layout.symbol))) = some (a, b) := by
  dsimp only
  have hn : ("name" : Name) ≠ "symbol" := by decide
  have hs : ("symbol" : Name) ≠ "name" := by decide
  simp only [Storage.write, SVal.isPrim, Ty.isPrimitive, Bool.false_eq_true, if_false,
    Storage.find, Storage.init, SRef.ofRoot, SVal.find_nil, SFields.dflt_get,
    default_overlay_copy, Storage.save, SVal.save, Option.bind_eq_bind,
    Option.bind_some, SFields.get_set_same]
  rw [SFields.get_set_ne _ layout.name layout.symbol hn, SFields.dflt_get,
    default_overlay_copy, SFields.get_set_ne _ layout.symbol layout.name hs, SFields.get_set_same]
  rfl

/-- The actual snapshot expression preserves both complete input copies.
The input references may alias; the equalities identify their initialized values,
not extra storage, range or distinctness assumptions. -/
theorem snapshot_readback (layout : Layout C) (σ : State C Inputs)
    (name symbol : HRef σ.H BytesRef)
    (hn : TEnv.get (.there (.there .here)) σ.env = some name)
    (hs : TEnv.get (.there .here) σ.env = some symbol) :
    ((snapshot layout).eval σ >>= fun saved => do
      return (← saved.find (SRef.ofRoot "name" layout.name),
              ← saved.find (SRef.ofRoot "symbol" layout.symbol))) =
      some (MVal.copyMToSt σ.heap (T := .ref BytesRef) name,
            MVal.copyMToSt σ.heap (T := .ref BytesRef) symbol) := by
  have cn := copyInput_eval σ (.there (.there .here)) name hn
  have cs := copyInput_eval σ (.there .here) symbol hs
  simp only [snapshot, Tm.eval_app3, cn, cs, Tm.eval_app0,
    Op0.eval, Op3.eval, Option.bind_eq_bind, Option.bind_some]
  exact copied_roots_readback layout σ.heap name symbol

/-- Exact snapshot contents follow from the original initialized-reference domain.
No separate reference-initialization, storage, range or distinctness premise is
required; both complete copies are read from the same successfully saved state. -/
theorem snapshot_exact (layout : Layout C) (σ : State C Inputs)
    (h : holds σ (Fml.refInputs C Inputs)) :
    ∃ (name symbol : HRef σ.H BytesRef) (saved : Storage C),
      TEnv.get (.there (.there .here)) σ.env = some name ∧
      TEnv.get (.there .here) σ.env = some symbol ∧
      (snapshot layout).eval σ = some saved ∧
      saved.find (SRef.ofRoot "name" layout.name) =
        some (MVal.copyMToSt σ.heap (T := .ref BytesRef) name) ∧
      saved.find (SRef.ofRoot "symbol" layout.symbol) =
        some (MVal.copyMToSt σ.heap (T := .ref BytesRef) symbol) := by
  obtain ⟨saved, hv⟩ := snapshot_total layout σ h
  have hn : TEnv.get (.there (.there .here)) σ.env ≠ none := by
    intro hn
    simp [snapshot, Tm.eval, Op0.eval, Op2.eval, Op3.eval, hn] at hv
  have hs : TEnv.get (.there .here) σ.env ≠ none := by
    intro hs
    simp [snapshot, Tm.eval, Op0.eval, Op2.eval, Op3.eval, hs] at hv
  obtain ⟨name, hn⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨symbol, hs⟩ := Option.ne_none_iff_exists'.mp hs
  have hr := snapshot_readback layout σ name symbol hn hs
  simp only [hv, Option.bind_eq_bind, Option.bind_some] at hr
  refine ⟨name, symbol, saved, hn, hs, hv, ?_⟩
  cases ha : saved.find (SRef.ofRoot "name" layout.name) <;>
    cases hb : saved.find (SRef.ofRoot "symbol" layout.symbol) <;> simp_all

/-- Parallel right-hand sides read the original inputs, including decimals. -/
def ghostUpdate (layout : Layout C) : Upd C Inputs Ghosts :=
  .decl (.decl .nil (.fresh "u01InputStorage" 0) (.store (snapshot layout)))
    (.fresh "u01InputDecimals" 0) (.val (.pvV .here))

/-- Ghost capture preserves the original global state and decimals and stores
the exact evaluated snapshot. This is an update equation, not constructor admission. -/
theorem ghostUpdate_capture (layout : Layout C) (σ : State C Inputs)
    (saved : Storage C) (hs : (snapshot layout).eval σ = some saved) :
    ((ghostUpdate layout).applyV σ).map (fun p =>
      (p.1, p.2 (.val .uint) .here, p.2 .old (.there .here))) =
      some (σ.globG, TEnv.get .here σ.env, saved) := by
  simp only [ghostUpdate, Upd.applyV_eq_applyVM, Upd.applyVM, Rhs.eval,
    hs, Option.bind_some]
  rfl

private def readUInt {Γ : Ctx} (store : Tm C Γ .st)
    (path : Tm C Γ (.path (.prim .uint))) : Tm C Γ (.val .uint) :=
  .app2 .find store path

/-- Extensional byte equality: lengths and all elements below that length. -/
def byteContentsEqual {Γ : Ctx} (before : Tm C Γ .st)
    (root : Tm C Γ (.path (.ref BytesRef))) : Fml C Γ :=
  .and (.eq (.app2 .len (.app0 .storage) root) (.app2 .len before root))
    (.all (.fresh "u01ByteIndex" 0) .uint
      (.imp
        (.eq (.app2 (.binop .lt rfl) (.pvV .here)
          (.app2 .len (before.wk (.drop .refl)) (root.wk (.drop .refl))))
          (.app0 (.lit true)))
        (.eq
          (readUInt (.app0 .storage)
            (.app2 (.at (.arr .dyn)) (root.wk (.drop .refl)) (.pvV .here)))
          (readUInt (before.wk (.drop .refl))
            (.app2 (.at (.arr .dyn)) (root.wk (.drop .refl)) (.pvV .here))))))

/-- One conjunction; both mapping keys range over all uint256 values. -/
def postcondition {Γ : Ctx} (layout : Layout C)
    (decimals : Idx Γ (.val .uint)) (before : Idx Γ .old) : Fml C Γ :=
  .and (byteContentsEqual (.pvS before) (.app0 (.root "name" layout.name)))
  (.and (byteContentsEqual (.pvS before) (.app0 (.root "symbol" layout.symbol)))
  (.and (.eq (readUInt (.app0 .storage) (.app0 (.root "decimals" layout.decimals)))
             (.pvV decimals))
  (.and (.eq (readUInt (.app0 .storage) (.app0 (.root "totalSupply" layout.totalSupply)))
             (.app0 (.lit ⟨0, rfl⟩)))
  (.and
    (.all (.fresh "u01BalanceKey" 0) .uint
      (.eq (readUInt (.app0 .storage)
        (.app2 (.at .map) (.app0 (.root "balanceOf" layout.balanceOf)) (.pvV .here)))
        (.app0 (.lit ⟨0, rfl⟩))))
    (.all (.fresh "u01AllowanceOwner" 0) .uint
      (.all (.fresh "u01AllowanceSpender" 0) .uint
        (.eq (readUInt (.app0 .storage)
          (.app2 (.at .map)
            (.app2 (.at .map) (.app0 (.root "allowance" layout.allowance))
              (.pvV (.there .here))) (.pvV .here)))
          (.app0 (.lit ⟨0, rfl⟩)))))))))

/-- The approved execution suffix: snapshot, unchanged deployment update, then
one diamond execution with the combined postcondition. This is not a closed
constructor obligation: exact captured input binders and call precondition must
still surround it, and the producer must supply the unchanged imported call. -/
def execution {Γout : Ctx} (layout : Layout C)
    (P : Prog C Inputs Γout) : Fml C Inputs :=
  let weakened := P.wk (.drop (.drop .refl))
  let keepInput := Thin.ofExt weakened.2.2.ext
  .upd .diamond (ghostUpdate layout)
    (.upd .diamond (Problem.deployUpd C)
      (.modal .diamond weakened.2.2 .nil
        (postcondition layout (Idx.wk keepInput .here)
          (Idx.wk keepInput (.there .here)))))

/-- The frozen constructor's named input context, innermost first. The producer
must compare this with `ECtx.toNCtx` of the actual imported constructor, not the
ordinary skipped row (whose parameter types have not been elaborated). -/
def inputContext : NCtx :=
  [(Var.ofName "_decimals", .val .uint), (Var.ofName "_symbol", .mem BytesRef),
    (Var.ofName "_name", .mem BytesRef)]

/-- Fail closed before `Problem.callPre`, whose ordinary name-resolution fallback
is `tt`. These are domain checks only: source/compiler/fixture identity, actual
constructor identity and the ordinary skipped report still require admission. -/
def checkInputMetadata (f : SolcFun) (context : NCtx) : Except String Unit := do
  unless f.name == "constructor" &&
      f.sourceSignature == "constructor(string,string,uint8)" do
    throw "U01 constructor signature mismatch"
  unless f.tag == .skip && !f.payable do
    throw "U01 constructor tag or payable mismatch"
  unless f.params.map (·.1) == ["_name", "_symbol", "_decimals"] &&
      context == inputContext do
    throw "U01 constructor parameter context mismatch"
  unless f.paramRanges == [("_decimals", 0, 255)] &&
      f.elemRanges == [("_name", 0, 255, none), ("_symbol", 0, 255, none)] do
    throw "U01 constructor decoder ranges mismatch"

/-- Assemble the fixed closed recipe after checking its exact input metadata.
This component does not declare or admit an obligation: the fixed declaration
API must supply the actual imported call, capture and separately bound source
identity. It accepts no replacement precondition, formula or input domain. -/
def checkedFormula {Γout : Ctx} (layout : Layout C) (P : Prog C Inputs Γout)
    (f : SolcFun) (context : NCtx) : Except String (Fml C []) := do
  checkInputMetadata f context
  let ranges := f.paramRanges.map fun (x, b) => (Var.ofName x, b)
  let elems := f.elemRanges.map fun (x, b) => (Var.ofName x, b)
  let pre : Fml C Inputs := Problem.callPre C inputContext false ranges false elems true
  return .bind .diamond (Var.ofName "_name") (.mem BytesRef)
    (.bind .diamond (Var.ofName "_symbol") (.mem BytesRef)
      (.all (Var.ofName "_decimals") .uint
        (.imp (Fml.refInputs C Inputs) (.imp pre (execution layout P)))))

private def checkedRoot (C : Contract) (name : Name) (type : Ty) :
    Except String (PLift (C.rootType name = some type)) :=
  if h : C.rootType name = some type then .ok ⟨h⟩
  else .error s!"U01 constructor root type mismatch: {name}"

/-- Recover intrinsic layout proofs from the actual contract, with no guessed
root offsets. Erased source width/string metadata still needs capture admission. -/
def checkedLayout (C : Contract) : Except String (PLift (Layout C)) := do
  return ⟨⟨(← checkedRoot C "name" (.ref BytesRef)).down,
    (← checkedRoot C "symbol" (.ref BytesRef)).down,
    (← checkedRoot C "decimals" (.prim .uint)).down,
    (← checkedRoot C "totalSupply" (.prim .uint)).down,
    (← checkedRoot C "balanceOf" (.ref (.mapping .uint (.prim .uint)))).down,
    (← checkedRoot C "allowance" (.ref (.mapping .uint (.ref (.mapping .uint (.prim .uint)))))).down⟩⟩

private def reconstructCall (C : Contract) (f : SolcFun) : Except String (Blk C Inputs) := do
  let some d := C.ctor | throw "U01 imported constructor is missing"
  unless d.payable == f.payable do throw "U01 imported constructor payable mismatch"
  let Γ ← d.paramCtx
  checkInputMetadata f (ECtx.toNCtx Γ)
  if h : (ECtx.toNCtx Γ).ctx = Inputs then
    let raw : List RawStmt := [.call (.name "constructor")
      (f.params.map fun (x, _) => RawExpr.name x)]
    let block ← (elabProgAtS.go C 0 raw (Γ, RawStmt.maxIdxs raw + 1)
      (source := true)).mapError fun (i, message) =>
        s!"U01 constructor call statement {i}: {message}"
    return h ▸ block
  else throw "U01 imported constructor intrinsic context mismatch"

/-- Reconstruct the unchanged constructor call through the ordinary source
elaborator and preserve its actual output context. No caller-supplied program,
body, formula or precondition is accepted. This remains a component: the fixed
declaration command must obtain `C` from the existing imported constant and `f`
from its authenticated capture, validate their complete source/layout identity,
and retain the ordinary skipped report. No declaration or admission happens here. -/
def reconstructFormula (C : Contract) (f : SolcFun) : Except String (Fml C []) := do
  let layout ← checkedLayout C
  let ⟨_, program⟩ ← reconstructCall C f
  checkedFormula layout.down program f inputContext

/-- Additive V2 constructor call (U01-CTOR-SHAPE, standing rule R11): the
statement preprocessing of `elabStmtPWith` would classify the whole `_name`
reference with `narrowWholeUse?`, which reads reference positions from `C.funs`
and not from `C.ctor`. Here each reference argument must instead match its
constructor parameter's narrow shape (`shapeCheck` under `d.widths`), each other
argument keeps the `narrowWholeUse?` refusal, and every argument is a parameter
name (`narrowPure` leaves it unchanged); then the ordinary `hoistStmt` captures and
the existing `elabCtor`, with all its later shape, location, arity and top-level
checks, as `elabStmtPWith` continues. No existing body changes. -/
private def ctorCallV2 (d : FunDecl) (args : List RawExpr) : ElabM (SProg C) := do
  let Γ ← ctx
  unless d.params.length == args.length do throw "U01 constructor argument arity mismatch"
  for ((n, T), a) in d.params.zip args do
    unless a matches .name _ do throw "U01 constructor argument is not a parameter name"
    match T with
    | .ref _ => ElabM.lift (shapeCheck C Γ (shapeUnder d.widths n) a)
    | _ => if let some w := narrowWholeUse? C Γ a then
        throw s!"{w.toStr} has a narrow element, key or value used whole"
  let (P, s) ← hoistStmt (C := C) (.call (.name "constructor") args)
  let .call (.name "constructor") args := s | throw "U01 constructor call changed by hoisting"
  pure (P ++ (← elabCtor C args))

/-- `reconstructCall` through `ctorCallV2`: the same unchanged constructor call,
parameter context, metadata checks, initial fresh index and capture hoisting as `elabProgAtS.go`
(`source := true`) gives one statement. -/
def reconstructCallV2 (C : Contract) (f : SolcFun) : Except String (Blk C Inputs) := do
  let some d := C.ctor | throw "U01 imported constructor is missing"
  unless d.payable == f.payable do throw "U01 imported constructor payable mismatch"
  let Γ ← d.paramCtx
  checkInputMetadata f (ECtx.toNCtx Γ)
  let args := f.params.map fun (x, _) => RawExpr.name x
  let raw : List RawStmt := [.call (.name "constructor") args]
  let names := C.vars.map (·.1) ++ Γ.map (·.1) ++ RawStmt.namesList raw ++ RawStmt.declsList raw
  let k := names.foldl (fun k x => max k ((Var.ofName x).idx + 1)) (RawStmt.maxIdxs raw + 1)
  let (P, _) ← ((ctorCallV2 (C := C) d args).runFrom { funs := C.funs, mutableFreshNames := names }
    (Γ, k)).mapError (s!"U01 constructor call: {·}")
  let block ← SProg.chain (ECtx.toNCtx Γ).names (ECtx.toNCtx Γ).ctx P
  if h : (ECtx.toNCtx Γ).ctx = Inputs then return h ▸ block
  else throw "U01 imported constructor intrinsic context mismatch"

/-- `reconstructFormula` through `reconstructCallV2`; the same closed recipe. -/
def reconstructFormulaV2 (C : Contract) (f : SolcFun) : Except String (Fml C []) := do
  let layout ← checkedLayout C
  let ⟨_, program⟩ ← reconstructCallV2 C f
  checkedFormula layout.down program f inputContext

/-- The frozen selected input: `real-world/ERC20.sol`, contract `ERC20`. -/
def sourceSha256 : String := "4c4ec559d94bbe6bc02900964a074496f37e2c0b8f5bb49a4f632140658cba0c"

open Lean Elab Command Meta in
/-- The fixed H5711 declaration API. It reads the actual capture of the import
`N` (a plain import: no renaming, `testing` or `entrypoints`), checks the frozen
source digest the fixture header records and the contract name, checks the
caller's `sourceId` against the captured constructor and the ordinary row, which
must stay skipped and unexported, refuses a `declaration` under `N`, evaluates the imported
constant `N` and reconstructs the unchanged call (`reconstructFormulaV2`). Only
then it declares `declaration : Fml N []` (kernel-checked quotation) and
`declaration.fixtureSha256V1`, the SHA-256 of the captured fixture bytes, for the
producer's compiler/compilation/fixture binding. Any mismatch or refusal throws
and declares nothing; no ordinary row, report or problem table is touched. -/
def declareAdditionalConstructorInitializationV1 (N : Lean.Name) (sourceId : Int)
    (declaration : Lean.Name) : CommandElabM Unit := do
  let env ← getEnv
  let digestName := declaration ++ `fixtureSha256V1
  if N.isPrefixOf declaration then
    throwError "U01 constructor declaration must not be under the import namespace {N}"
  if env.contains declaration || env.contains digestName then
    throwError "U01 constructor declaration {declaration} already exists"
  let some capture ← importedNormalizationCaptureV1? N
    | throwError "U01 constructor requires the actual normalization capture of {N}"
  unless capture.context.ren.isEmpty && !capture.context.testing &&
      !capture.context.entrypoints do
    throwError "U01 constructor requires a plain ordinary import"
  unless capture.context.name == "ERC20" &&
      capture.context.provenance.sourceSha256 == sourceSha256 do
    throwError "U01 constructor frozen source identity mismatch"
  let some f := capture.result.1.ctor | throwError "U01 captured constructor is missing"
  unless 0 ≤ sourceId && f.sourceId == sourceId do
    throwError "U01 constructor source declaration mismatch"
  let some row := (← reportRows N).find? (·.name == "constructor")
    | throwError "U01 ordinary constructor row is missing"
  unless row.status == .skipped && row.tag == .skip && row.sourceId == sourceId do
    throwError "U01 ordinary constructor row is not the skipped original"
  if env.contains (N ++ `constructor) then
    throwError "U01 ordinary constructor must not be exported"
  let C ← liftTermElabM <| importedContract N
  let φ ← match reconstructFormulaV2 C f with
    | .ok φ => pure φ
    | .error e => throwError "U01 constructor reconstruction refused: {e}"
  let digest := Hashes.sha256Nat (capture.bytes.data.toList.map UInt8.toNat)
  liftCoreM do
    U01Telemetry.withKernel <| addDecl <| .defnDecl {
      name := declaration, levelParams := [], type := mkApp2 (mkConst ``Fml) (mkConst N) (ctxE []),
      value := Fml.quote (mkConst N) φ, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl {
      name := digestName, levelParams := [], type := mkConst ``Nat, value := toExpr digest,
      hints := .abbrev, safety := .safe }

/-- `solc_import_additional_constructor_v1 "f.ast.json" hash H as N source ID declaring D`:
request the capture, run the ordinary `solc_import` unchanged, refuse if it logged
an error or the fixture bytes changed, then `declareAdditionalConstructorInitializationV1 N ID D`. -/
syntax (name := solcImportAdditionalConstructorV1)
  "solc_import_additional_constructor_v1 " str " hash " num " as " ident
  " source " num " declaring " ident : command

open Lean Elab Command in
@[command_elab solcImportAdditionalConstructorV1]
def elabSolcImportAdditionalConstructorV1 : CommandElab := fun stx => do
  let path : TSyntax `str := ⟨stx[1]⟩
  let fixtureHash : TSyntax `num := ⟨stx[3]⟩
  let N : TSyntax `ident := ⟨stx[5]⟩
  let input := ((System.FilePath.mk (← getFileName)).parent.getD ".") / path.getString
  let before ← IO.FS.readBinFile input
  requestImportNormalizationV1 N.getId
  let errors := fun (log : MessageLog) => log.toList.countP (·.severity == .error)
  let before_errors := errors (← get).messages
  elabCommand (← `(solc_import $path hash $fixtureHash as $N))
  if errors (← get).messages != before_errors then
    throwError "U01 constructor ordinary import failed"
  let some capture ← importedNormalizationCaptureV1? N.getId
    | throwError "U01 constructor requires the actual normalization capture of {N.getId}"
  unless capture.bytes == before && before == (← IO.FS.readBinFile input) do
    throwError "U01 constructor fixture changed during import"
  declareAdditionalConstructorInitializationV1 N.getId stx[7].isNatLit?.get! stx[9].getId

end Solidity.Frontend.AdditionalConstructorInitializationV1
