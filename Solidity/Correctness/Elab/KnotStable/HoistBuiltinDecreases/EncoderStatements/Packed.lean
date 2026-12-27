import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements

/-!
# Packed encoding without a selector

`packed_covered` bounds the shape of the statements requested by the packed plan
used for `abi.encodePacked`, `string.concat` and `bytes.concat`. It assumes the
argument predicate and makes no claim about a potential.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open Semantics ElabControlProof HoistConditional
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings (stmts_hold)
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings.Walk
variable {C : Contract} {V : RawExpr → Prop} [FreshNames]

theorem packedBytes_shape {a : RawExpr} (h : V a) :
    Holds (Encoded V) (Packed.memBytes C a) fun _ => True := by
  unfold Packed.memBytes
  split
  · refine any fun Γ => ?_
    split
    · trivial
    · exact skip (any fun x => next (stmts_hold
        (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)
  · exact skip (any fun x => next (stmts_hold
      (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)

/-- The packed and string encoders request `Encoded` statements over their arguments. -/
theorem packed_covered (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (ha : ∀ a ∈ args, V a) :
    Holds (Encoded V) (Packed.encode C strs args marks none) fun _ => True := by
  unfold Packed.encode
  extract_lets toBytes toStmts kind P base parts len pad words start select
  refine skip ?_
  dsimp only [start]
  refine next (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (loop _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step V ha packedBytes_shape stmts_hold
  · have hlen (L : String) (lit) : Word V (len L lit) := by
      dsimp only [len]; split
      · exact .num _
      · exact .name _
    have hwords (L : String) : Word V (words L) := .mul (.num _) (.name _)
    clear_value len
    refine any fun r => any fun tot => any fun o => skip ?_
    have ho : Word V (.name (toString o)) := .name _
    have hw (p : RawExpr) (hp : Word V p) := word_encoded (toString r) hp
    refine next (P := fun s => AllEncoded V s.1) (loop _ _ (all_append (all_cons (.decl _ _
      (foldl_word (fun acc q h => ?_) _ _ (.num _))) (all_cons (.memory _ _
      (.newArr _ (.name _))) all_nil)) (all_cons (.decl _ _ (.num _)) all_nil)) ?_)
      fun _ h => next (stmts_hold h) fun _ _ => trivial
    · obtain ⟨k, _, L, lit, _⟩ := q
      dsimp only; split
      · exact h.add (hlen _ _)
      · exact h.add (hwords _)
      · exact h
      · exact h.addN _
    rintro ⟨k, x, L, lit, a⟩ hq s hs
    have va : Word V a := .input (hparts _ hq)
    dsimp only
    split
    · refine next (P := AllEncoded V) (lifted ?_) fun T hT => skip (skip (yield
        (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hlen _ _))) all_nil))))
      split
      · exact obs_pure (literal_encoded _ (ho.addN _) _)
      · exact obs_any fun j => obs_pure (copy_encoded _ _ _ _ (ho.addN _))
    · exact next (P := AllEncoded V) (lifted (elements_encoded _ _ (ho.addN _) va _))
        fun T hT => skip (skip (yield
          (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hwords _))) all_nil))))
    · rw [Std.Range.forIn_eq_forIn_range']
      exact next (loop (I := AllEncoded V) _ _ hs fun j _ S hS => next (P := AllEncoded V)
        (lifted (hw _ (ho.addN _) _ _ (.item _ va))) fun T hT =>
        skip (yield (all_append hS hT))) fun S hS => skip (skip (yield
          (all_append hS (all_cons (.assign ho (ho.addN _)) all_nil))))
    · exact skip (skip (yield (all_append (all_append hs (write_encoded _ _ _ (ho.addN _)))
        (all_cons (.assign ho (ho.addN _)) all_nil))))

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.packed_covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms packed_covered

end Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
