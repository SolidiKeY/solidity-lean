import Solidity.Source.Infer

/-! Exact external member-call catch equations for production inference.
Child successes use predecessor fuel and the production local contexts.
These equations make no lowering or external EVM correctness claim. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

variable {C : Ctx} {k : SCtx} {n : Nat} {L L₁ L₂ : List (String × STy)}

/-- Infer an external try-call with a plain catch, including its complete derivation. -/
theorem inferN_tryCall_plain {c : Syn .expr} {f : String}
    {args : Syn (.list .expr)} {rets : Syn (.list .param)}
    {okb cb : Syn (.list (.item k))}
    {dn : DeclName} {d : Decl} {ps rs σs tys : List STy}
    {dc : Typed (C.at L) c (.contract dn)} {da : TypedArgs (C.at L) args σs}
    {dok : ItemsD C ((tryLocals rets.paramNames rs).reverse ++ L) okb L₁}
    {dcb : ItemsD C (catchLocals Option.none L) cb L₂}
    (hc : Typed.infer (C.at L) c = some ⟨.contract dn, dc⟩)
    (ha : TypedArgs.infer (C.at L) args = some ⟨σs, da⟩)
    (ho : extOverloads C.env C.isBase C.mapFree dn f σs = [d])
    (hs : d.fnSig C.env = some (ps, rs))
    (hf : argsFit C.isBase C.mapFree σs ps = true)
    (ht : rets.tys C.env C.scope .memory = some tys)
    (hsame : (tys.isEmpty || STy.sameList tys rs) = true)
    (hok : ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb =
      some ⟨L₁, dok⟩)
    (hcb : ItemsD.inferN n C (catchLocals Option.none L) cb = some ⟨L₂, dcb⟩) :
    StmtD.inferN (n + 1) C L
      (.tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
        (.catchPlain (.block cb)) .nil) =
      some ⟨L, .tryCall dc da ho hs hf ht hsame dok (.plain cb) dcb⟩ := by
  simp only [StmtD.inferN, hc, ha]
  split
  · rename_i actual selected
    cases List.singleton_inj.mp (selected.symm.trans ho)
    split
    · rename_i pair signature
      cases Option.some.inj (signature.symm.trans hs)
      simp only [hf, dite_true]
      split
      · rename_i actualTys returnTypes
        cases Option.some.inj (returnTypes.symm.trans ht)
        simp [hsame, hok, hcb]
      · simp_all
    · simp_all
  · simp_all

/-- Infer an external try-call with a bytes catch, including its complete derivation. -/
theorem inferN_tryCall_bytes {c : Syn .expr} {f : String}
    {args : Syn (.list .expr)} {rets : Syn (.list .param)}
    {okb cb : Syn (.list (.item k))} {y : Option String}
    {dn : DeclName} {d : Decl} {ps rs σs tys : List STy}
    {dc : Typed (C.at L) c (.contract dn)} {da : TypedArgs (C.at L) args σs}
    {dok : ItemsD C ((tryLocals rets.paramNames rs).reverse ++ L) okb L₁}
    {dcb : ItemsD C (catchLocals (Option.some (y.getD "")) L) cb L₂}
    (hc : Typed.infer (C.at L) c = some ⟨.contract dn, dc⟩)
    (ha : TypedArgs.infer (C.at L) args = some ⟨σs, da⟩)
    (ho : extOverloads C.env C.isBase C.mapFree dn f σs = [d])
    (hs : d.fnSig C.env = some (ps, rs))
    (hf : argsFit C.isBase C.mapFree σs ps = true)
    (ht : rets.tys C.env C.scope .memory = some tys)
    (hsame : (tys.isEmpty || STy.sameList tys rs) = true)
    (hok : ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb =
      some ⟨L₁, dok⟩)
    (hcb : ItemsD.inferN n C (catchLocals (Option.some (y.getD "")) L) cb = some ⟨L₂, dcb⟩) :
    StmtD.inferN (n + 1) C L
      (.tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
        (.catchSig Option.none (.param (.elem .bytes) (Option.some .memory) y) .nil (.block cb)) .nil) =
      some ⟨L, .tryCall dc da ho hs hf ht hsame dok (.bytes y cb) dcb⟩ := by
  simp only [StmtD.inferN, hc, ha]
  split
  · rename_i actual selected
    cases List.singleton_inj.mp (selected.symm.trans ho)
    split
    · rename_i pair signature
      cases Option.some.inj (signature.symm.trans hs)
      simp only [hf, dite_true]
      split
      · rename_i actualTys returnTypes
        cases Option.some.inj (returnTypes.symm.trans ht)
        simp [hsame, hok, hcb]
      · simp_all
    · simp_all
  · simp_all

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
