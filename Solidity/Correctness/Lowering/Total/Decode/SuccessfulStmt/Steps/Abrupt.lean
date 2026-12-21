import Solidity.Source.Infer

/-! Exact non-try abrupt inference equations. These are local facts about the
production inference procedure, not a proof of `lowerLoopsCorrect`. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

variable {C : Ctx} {k : SCtx} {n : Nat} {L : List (String × STy)}

theorem inferN_emit {ev : String} {args : Syn (.list .expr)}
    {σs : List STy} {da : TypedArgs (C.at L) args σs} {d : Decl}
    (ha : TypedArgs.infer (C.at L) args = some ⟨σs, da⟩)
    (hf : ((C.at L).declsOf .event ev).filter
      (·.fitsParams C.env C.isBase C.mapFree σs) = [d]) :
    StmtD.inferN (n + 1) C (k := k) L (.emit (.ident ev) (.positional args)) =
      some ⟨L, .emit da hf⟩ := by
  simp only [StmtD.inferN, ha, Option.bind]
  split <;> simp_all
  rename_i d' h
  exact (List.cons.inj (h.symm.trans hf)).1

theorem inferN_revertError {er : String} {args : Syn (.list .expr)}
    {σs : List STy} {da : TypedArgs (C.at L) args σs} {d : Decl}
    (ha : TypedArgs.infer (C.at L) args = some ⟨σs, da⟩)
    (hf : ((C.at L).declsOf .error er).filter
      (·.fitsParams C.env C.isBase C.mapFree σs) = [d]) :
    StmtD.inferN (n + 1) C (k := k) L (.revert (.ident er) (.positional args)) =
      some ⟨L, .revertError da hf⟩ := by
  simp only [StmtD.inferN, ha, Option.bind]
  split <;> simp_all
  rename_i d' h
  exact (List.cons.inj (h.symm.trans hf)).1

theorem inferN_rethrow {fl : List String} {body : Syn (.list .yulStmt)}
    {d : String} {i : Nat}
    (hb : isRethrow body = true) (hv : rethrowVar? body = some d)
    (hr : (C.at L).resolve d = some (.loc i))
    (ht : (L.map Prod.snd)[i]? = some (.bytes .memory)) :
    StmtD.inferN (n + 1) C (k := k) L (.assembly false fl body) =
      some ⟨L, .rethrow hb hr ht hv⟩ := by
  simp only [StmtD.inferN, hb, ↓reduceDIte]
  split
  · rename_i d' hd
    have eq : d' = d := Option.some.inj (hd.symm.trans hv)
    subst d'
    split
    · rename_i i' hi
      have eq : i' = i := by simpa using hi.symm.trans hr
      subst i'
      split
      · rfl
      · rename_i h
        exact False.elim (h ht)
    · rename_i h
      exact False.elim (h i hr)
  · simp_all

/-- Head failure falls back to the whole expression, even if scalar inference fails. -/
theorem inferReturn_tupleHeadFailure {e : Syn .expr} {es : Syn (.list (.opt .expr))}
    (he : Typed.infer (C.at L) e = none) :
    StmtD.inferReturn C (k := k) L (.tuple (.some e) es) =
      StmtD.inferSingle C L (.tuple (.some e) es) := by
  simp only [StmtD.inferReturn, he, Option.orElse]

/-- Tail failure does not require successful head inference or scalar inference. -/
theorem inferReturn_tupleTailFailure {e : Syn .expr} {es : Syn (.list (.opt .expr))}
    (ht : TypedSlots.infer (C.at L) es = none) :
    StmtD.inferReturn C (k := k) L (.tuple (.some e) es) =
      StmtD.inferSingle C L (.tuple (.some e) es) := by
  simp only [StmtD.inferReturn]
  cases Typed.infer (C.at L) e <;> simp only [ht, Option.orElse]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
