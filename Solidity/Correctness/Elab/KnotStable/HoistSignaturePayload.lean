import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Correctness.Elab.KnotStable.HoistArithmeticConditional

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- A literal signature produces its numeric Keccak selector before shared marks.
The tuple payload then refuses before capture, tail effects or encoding. -/
theorem signaturePayloadTupleRefusal_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.call f (sig :: .tuple _ :: _)) => sc.funs.all (·.1 != f) = true ∧
          f = "abi.encodeWithSignature" ∧ sig.bytesLit?.isSome = true
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | call f args =>
      cases args with
      | nil => simp only [folded_to] at selected
      | cons sig payload =>
        cases payload with
        | nil => simp only [folded_to] at selected
        | cons a rest =>
          cases a with
          | tuple ts =>
            simp only [folded_to] at selected
            obtain ⟨builtin, rfl, literal⟩ := selected
            cases literal_value : sig.bytesLit? with
            | none => simp only [literal_value, Option.isSome_none, Bool.false_eq_true] at literal
            | some bs =>
              have original : RawExpr.call "abi.encodeWithSignature" (sig :: .tuple ts :: rest) = e := by
                rcases ElabHoist.foldConst_same_or_lit e
                    (.call "abi.encodeWithSignature" (sig :: .tuple ts :: rest)) folded_to with same | lit
                · exact same
                · cases lit
              subst e
              let n := Keccak.keccak256Nat bs / 2 ^ 224
              have numeral (K : ElabAgree.DecodeKnot C) :
                  (ElabAgree.callBodyRec C K).hoist (.num n) = pure ([], .num n) :=
                ElabAgree.Arithmetic.closed_num_eq C K n
              have refused (K : ElabAgree.DecodeKnot C) :
                  (ElabAgree.callBodyRec C K).hoist (.tuple ts) =
                    throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
                funext scope st memo
                rw [structural_entry]
                change hoistWith C (ElabAgree.callBodyRec C K) (.tuple ts) scope st memo = _
                unfold hoistWith
                rfl
              have args_refused (K : ElabAgree.DecodeKnot C) (tail : List RawExpr) :
                  (ElabAgree.callBodyRec C K).hoistArgs (.tuple ts :: tail) =
                    throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
                change hoistArgsWith C (ElabAgree.callBodyRec C K).hoist (.tuple ts :: tail) = _
                rw [hoistArgsWith, refused]
                rfl
              have inputs : ((encodeInputs (.tuple ts :: rest)).map fun (a : RawExpr) =>
                  if a.bytesLit?.isSome then .num 0 else a) = .tuple ts ::
                    ((encodeInputs rest).map fun (a : RawExpr) =>
                      if a.bytesLit?.isSome then .num 0 else a) := rfl
              funext st memo
              change knotF C _ (.hoist (.call "abi.encodeWithSignature" (sig :: .tuple ts :: rest))) sc st memo =
                knotF C _ (.hoist (.call "abi.encodeWithSignature" (sig :: .tuple ts :: rest))) sc st memo
              rw [selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inl rfl)) builtin,
                selector_entry_run _ _ _ _ _ _ (Or.inr (Or.inl rfl)) builtin]
              simp only [selectorPreparation, bind_assoc]
              apply bind_run sc st memo _ _ _ _ rfl
              intro Γ s m _
              have selection : encodeSelector? C Γ "abi.encodeWithSignature" (sig :: .tuple ts :: rest) =
                  .ok (some (.num n, .tuple ts :: rest)) := by
                change (match sig.bytesLit? with
                  | some bytes => Except.ok (some (RawExpr.num (Keccak.keccak256Nat bytes / 2 ^ 224), RawExpr.tuple ts :: rest))
                  | none => Except.ok (some (RawExpr.binop .shr (.call "keccak256" [sig]) (.num 224), RawExpr.tuple ts :: rest))) = _
                rw [literal_value]
              simp only [selection]
              change ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m =
                ((pure (some (RawExpr.num n, RawExpr.tuple ts :: rest)) >>= _) : ElabM (SProg C × RawExpr)) sc s m
              have receiver (K : ElabAgree.DecodeKnot C) :
                  selectorReceiver K "abi.encodeWithSignature" (sig :: .tuple ts :: rest) = pure [] := by
                cases rest <;> rfl
              simp only [pure_bind, receiver, stripEncodeSelector, numeral, bind_assoc]
              apply bind_run sc s m _ _ _ _ rfl
              intro marks s' m' _
              simp only [inputs]
              rw [args_refused, args_refused]
              exact ElabAgree.agree_throw_bind _ _ _ s' m'
          | _ => simp only [folded_to] at selected
    | _ => simp only [folded_to] at selected

end Solidity.ElabKnotLaws.Hoist
