import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr

/-! Intrinsic indexed-access assembly for `Solidity.Goals.lowerLoopsCorrect`.
The parent interface and Source semantics remain unchanged. Slots 0 and 1 retain
whole child annotations; all evaluation equations are equalities of stateful EM
computations, including errors, events, callbacks and library-calldata guards. -/
namespace Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Source Source.EM
variable {E : Source.Env}

/-- Assemble the existing intrinsic constructor with independently selected child modes. -/
def Expr.indexArray {Γ l τ σ len} (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : Expr E Γ τ :=
  ⟨.indexArray a.term i.term h, Mode.node checked (fun slot => if slot = 0 then a.mode else i.mode)⟩
/-- The base occurrence is exactly the supplied annotated child. -/
theorem Expr.indexArray_base {Γ l τ σ len} (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : (Expr.indexArray checked a i h).at [0] = some ⟨.array l τ len, a⟩ := rfl
/-- The index occurrence is exactly the supplied annotated child. -/
theorem Expr.indexArray_index {Γ l τ σ len} (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : (Expr.indexArray checked a i h).at [1] = some ⟨σ, i⟩ := rfl
/-- Preserve every descendant mode of both children, as well as the parent mode. -/
theorem Expr.indexArray_modes {Γ l τ σ len} (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) :
    (Expr.indexArray checked a i h).mode [] = checked ∧
    (Expr.indexArray checked a i h).mode.child 0 = a.mode ∧
    (Expr.indexArray checked a i h).mode.child 1 = i.mode := ⟨rfl, rfl, rfl⟩

/-- Assemble the existing intrinsic constructor with independently selected child modes. -/
def Expr.indexMapping {Γ τk τv} (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
     : Expr E Γ τv :=
  ⟨.indexMapping a.term i.term, Mode.node checked (fun slot => if slot = 0 then a.mode else i.mode)⟩
/-- The base occurrence is exactly the supplied annotated child. -/
theorem Expr.indexMapping_base {Γ τk τv} (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
     : (Expr.indexMapping checked a i).at [0] = some ⟨.mapping τk τv, a⟩ := rfl
/-- The index occurrence is exactly the supplied annotated child. -/
theorem Expr.indexMapping_index {Γ τk τv} (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
     : (Expr.indexMapping checked a i).at [1] = some ⟨τk, i⟩ := rfl
/-- Preserve every descendant mode of both children, as well as the parent mode. -/
theorem Expr.indexMapping_modes {Γ τk τv} (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
     :
    (Expr.indexMapping checked a i).mode [] = checked ∧
    (Expr.indexMapping checked a i).mode.child 0 = a.mode ∧
    (Expr.indexMapping checked a i).mode.child 1 = i.mode := ⟨rfl, rfl, rfl⟩

/-- Assemble the existing intrinsic constructor with independently selected child modes. -/
def Expr.indexBytes {Γ τ σ} (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : Expr E Γ (.fixedBytes 1 (by decide)) :=
  ⟨.indexBytes a.term i.term h, Mode.node checked (fun slot => if slot = 0 then a.mode else i.mode)⟩
/-- The base occurrence is exactly the supplied annotated child. -/
theorem Expr.indexBytes_base {Γ τ σ} (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : (Expr.indexBytes checked a i h).at [0] = some ⟨τ, a⟩ := rfl
/-- The index occurrence is exactly the supplied annotated child. -/
theorem Expr.indexBytes_index {Γ τ σ} (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) : (Expr.indexBytes checked a i h).at [1] = some ⟨σ, i⟩ := rfl
/-- Preserve every descendant mode of both children, as well as the parent mode. -/
theorem Expr.indexBytes_modes {Γ τ σ} (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) :
    (Expr.indexBytes checked a i h).mode [] = checked ∧
    (Expr.indexBytes checked a i h).mode.child 0 = a.mode ∧
    (Expr.indexBytes checked a i h).mode.child 1 = i.mode := ⟨rfl, rfl, rfl⟩

/-- Array access preserves location metadata, conversion, bounds and the complete effect chain. -/
theorem Expr.eval_indexArray {Γ l τ σ len} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ (.array l τ len)) (i : Expr E Γ σ)
    (h : σ.isIndex = true) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.indexArray checked a i h).eval G F (n + 1) p known =
      withLibraryCalldata known τ (do
        let av ← getV (← a.eval G F n p known)
        let k ← indexNat (← i.eval G F n p known)
        let loc ← indexLoc {F with checked := checked} av k
        return .val (← readLoc {F with checked := checked} loc)) := by
  simp only [Expr.eval, Expr.erase, Expr.indexArray, evalE, Mode.node_root,
    Mode.child_node, if_true, if_neg (by decide : ¬ (1 : Nat) = 0), evalE_checked]

/-- Mapping access keeps storage refusal and key conversion at the actual predecessor fuel. -/
theorem Expr.eval_indexMapping {Γ τk τv} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ (.mapping τk τv)) (i : Expr E Γ τk)
    (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.indexMapping checked a i).eval G F (n + 1) p known =
      withLibraryCalldata known τv (do
        match ← getV (← a.eval G F n p known) with
        | .storRef _ path =>
          let step ← keyStep {F with checked := checked} n (← i.eval G F n p known)
          return .val (← readLoc {F with checked := checked} (Source.Loc.stor (τ := τv) (path.go step)))
        | _ => halt (.stuck "mapping not in storage")) := by
  simp only [Expr.eval, Expr.erase, Expr.indexMapping, evalE, Mode.node_root,
    Mode.child_node, if_true, if_neg (by decide : ¬ (1 : Nat) = 0), evalE_checked]
  congr 1
  congr 1
  funext av
  congr 1
  funext v
  cases v <;> rfl

/-- No base-type restriction is added: every reference form and the refusal branch survive. -/
theorem Expr.eval_indexBytes {Γ τ σ} (G : Glob E) (F : Fr) (n : Nat)
    (checked : Bool) (a : Expr E Γ τ) (i : Expr E Γ σ)
    (h : σ.isIndex = true) (p : FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.indexBytes checked a i h).eval G F (n + 1) p known =
      withLibraryCalldata known (.fixedBytes 1 (by decide)) (do
        let av ← a.eval G F n p known
        let k ← indexNat (← i.eval G F n p known)
        match av with
        | .val (.fixedBytes bs _) =>
          match bs[k]? with
          | some b => return .val (Val.fixedBytes (n := 1) (h := by decide) [b] rfl)
          | none => lift (panic .index)
        | .val (.memRef _ addr) =>
          return .val (← readLoc {F with checked := checked} (Source.Loc.memByte addr k))
        | .val (.storRef _ path) =>
          if k < (← readLen {F with checked := checked} path) then
            return .val (← readAt {F with checked := checked} (path.go (.index k)) (.fixedBytes 1 (by decide)))
          else lift (panic .index)
        | .val (.cdRef _ off len) => return .val (← lift (cdByte {F with checked := checked} off len k))
        | _ => halt (.stuck "byte index")) := by
  simp only [Expr.eval, Expr.erase, Expr.indexBytes, evalE, Mode.node_root,
    Mode.child_node, if_true, if_neg (by decide : ¬ (1 : Nat) = 0), evalE_checked]
  congr 1
  congr 1
  funext av
  congr 1
  funext iv
  congr 1
  funext k
  cases av <;> try rfl
  case val v =>
    cases v <;> try rfl
    all_goals cases τ <;> rfl
end Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
