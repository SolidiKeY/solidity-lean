import Solidity.Source.Infer

/-! The production library Error-catch route, with recursive results at predecessor
fuel. The two child output contexts are retained in the derivation; the enclosing
statement restores the original locals. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

variable {C : Ctx} {k : SCtx} {n : Nat} {L L₁ L₂ : List (String × STy)}

/-- Exact successful equation for the library member-call Error(string memory)
branch. Argument inference uses the production receiver transformation. -/
theorem inferN_libraryCatch
    {c : Syn .expr} {f : String} {args : Syn (.list .expr)}
    {rets : Syn (.list .param)} {okb cb : Syn (.list (.item k))}
    {name : Option String} {d : Decl} {ps rs sigmas tys : List STy}
    {da : TypedArgs (C.at L) ((C.at L).libraryArgs c args) sigmas}
    {success : ItemsD C ((tryLocals rets.paramNames rs).reverse ++ L) okb L₁}
    {failure : ItemsD C ((name.getD "", .string .memory) :: L) cb L₂}
    (ha : TypedArgs.infer (C.at L) ((C.at L).libraryArgs c args) = some ⟨sigmas, da⟩)
    (ho : (C.at L).libraryOverloads c f sigmas = [d])
    (hs : d.fnSig C.env = some (ps, rs))
    (hf : argsFit C.isBase C.mapFree sigmas ps = true)
    (hb : libraryBoundary ps rs = true)
    (ht : rets.tys C.env C.scope .memory = some tys)
    (same : (tys.isEmpty || STy.sameList tys rs) = true)
    (hok : ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb =
      some ⟨L₁, success⟩)
    (hcatch : ItemsD.inferN n C ((name.getD "", .string .memory) :: L) cb =
      some ⟨L₂, failure⟩) :
    StmtD.inferN (n + 1) C L
      (.tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
        (.catchSig (some "Error") (.param (.elem .string) (some .memory) name)
          .nil (.block cb)) .nil) =
      some ⟨L, .tryLibrary da ho hs hf hb ht same success failure⟩ := by
  change ((TypedArgs.infer (C.at L) ((C.at L).libraryArgs c args)).bind fun ⟨sigmas, da⟩ =>
    match ho : (C.at L).libraryOverloads c f sigmas with
    | [d] =>
      match hs : d.fnSig C.env with
      | some (ps, rs) =>
        if hf : argsFit C.isBase C.mapFree sigmas ps = true then
          if hb : libraryBoundary ps rs = true then
            match ht : rets.tys C.env C.scope .memory with
            | some tys =>
              if same : (tys.isEmpty || STy.sameList tys rs) = true then
                (ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb).bind fun ⟨_, success⟩ =>
                (ItemsD.inferN n C ((name.getD "", .string .memory) :: L) cb).map fun ⟨_, failure⟩ =>
                  ⟨L, .tryLibrary da ho hs hf hb ht same success failure⟩
              else none
            | none => none
          else none
        else none
      | none => none
    | _ => none : Option ((L' : List (String × STy)) × StmtD C L
      (.tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
        (.catchSig (some "Error") (.param (.elem .string) (some .memory) name)
          .nil (.block cb)) .nil) L')) = _
  rw [ha]
  dsimp only [Option.bind]
  split
  · rename_i picked hp
    have hd : picked = d := by
      rw [ho] at hp
      exact (List.cons.inj hp).1.symm
    subst picked
    split
    · rename_i inputs outputs hsig
      have heq : (ps, rs) = (inputs, outputs) := Option.some.inj (hs.symm.trans hsig)
      cases heq
      simp only [hf, hb, dite_true]
      split
      · rename_i inferred htypes
        have heq : tys = inferred := Option.some.inj (ht.symm.trans htypes)
        subst inferred
        simp only [same, dite_true, hok, hcatch, Option.map_some]
      · rename_i hnone
        exact Option.noConfusion (ht.symm.trans hnone)
    · rename_i hnone
      exact Option.noConfusion (hs.symm.trans hnone)
  · rename_i excluded
    exact False.elim (excluded d ho)

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
