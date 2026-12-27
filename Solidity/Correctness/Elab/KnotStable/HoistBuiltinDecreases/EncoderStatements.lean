import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements.Generators
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCodings

/-!
# The statements the standard encoder requests

Every statement the standard encoder requests is `Encoded` over its hoisted arguments
and its selector, at the scope of the call (`standard_covered`). It serves `abi.encode`
and, with a selector, `abi.encodeWithSelector`, `abi.encodeWithSignature` and `abi.encodeCall`.
This proves no decrease and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open HoistConditional Semantics ElabControlProof HoistEncodeConditional HoistEncodeConditional.EncodingM
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings (statements_hold)
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings.Walk
variable {C : Contract} {V : RawExpr → Prop}

variable [FreshNames]

theorem bytes_shape {site : HoistEncodeConditional.Site} {a : RawExpr} (h : V a) :
    Holds (Encoded V) (EncodingM.bytes site a : EncodingM C (SProg C × String))
      fun _ => True := by
  have fresh : Holds (Encoded V) (do
      let x := toString (← EncodingM.lift (freshCapture "mv"))
      Pure.pure (← EncodingM.statements site [.declMemory (.named "bytes") x (some a)], x) :
        EncodingM C (SProg C × String)) fun _ => True :=
    any fun x => next (statements_hold (all_cons (.memory _ _ (.input h)) all_nil))
      fun _ _ => done trivial
  unfold EncodingM.bytes
  split
  · refine any fun Γ => ?_
    split
    · exact done trivial
    · exact skip fresh
  · exact skip fresh

/-- The nested encoder requests `Encoded` statements over its arguments and selector. -/
theorem nested_covered (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (ha : ∀ a ∈ args, V a) (hs : ∀ e, sel = some e → V e) :
    Holds (Encoded V) (EncodingM.nested args marks sel : EncodingM C _) fun _ => True := by
  unfold EncodingM.nested
  refine any fun Γ => ?_
  dsimp only
  split
  case isFalse => exact done trivial
  refine next (P := fun _ => True) (done trivial) fun _ _ => ?_
  refine next (P := fun s => ∀ m ∈ s.2, Word V m.2) (loop _ _ (fun _ h => nomatch h) ?_)
    fun s hms => ?_
  · rintro ⟨a, mark⟩ hm s hms
    have inp : Word V a := .input (ha a (List.of_mem_zip hm).1)
    have more (T : AbiTy) {v : RawExpr} (hv : Word V v) :
        ∀ m ∈ s.2 ++ [(T, v)], Word V m.2 := fun m h => by
      rcases List.mem_append.mp h with h | h
      · exact hms m h
      · cases List.mem_singleton.mp h; exact hv
    dsimp only
    split
    · exact skip (yield (more _ inp))
    split
    · exact next (bytes_shape (ha a (List.of_mem_zip hm).1)) fun _ _ =>
        skip (yield (more _ (.name _)))
    refine any fun Δ => ?_
    split
    · split
      · exact skip (yield (more _ inp))
      · exact any fun _ => yield hms
    · split
      · exact skip (yield (more _ inp))
      · exact any fun _ => yield hms
    · exact any fun _ => skip (yield (more _ inp))
    · exact any fun _ => yield hms
  · refine any fun r => any fun tot => any fun q =>
      next (lifted (encodedSize hms)) fun out ho => ?_
    have body {sel' : List RawStmt} (h : AllEncoded V sel') : Holds (Encoded V) (do
        let W ← EncodingM.lift (abiTupleWriteGen (toString r) s.2 q)
        let P ← EncodingM.statements .nestedBody (out.1 ++
          [.decl (.named "uint") tot (some (out.2.addN (if sel.isSome = true then 4 else 0))),
            .declMemory (.named "bytes") (toString r) (some (.newArr (.named "bytes") (.name tot))),
            .decl (.named "uint") q (some (.num (if sel.isSome = true then 4 else 0)))] ++
          sel' ++ W)
        Pure.pure (some (s.1 ++ P, RawExpr.name (toString r))) :
          EncodingM C (Option (SProg C × RawExpr))) fun _ => True :=
      next (lifted (encodedWrite hms _ _)) fun W hW => next (statements_hold
        (all_append (all_append (all_append ho.1 (all_cons (.decl _ _ (ho.2.addN _))
          (all_cons (.memory _ _ (.newArr _ (.name _))) (all_cons (.decl _ _ (.num _)) all_nil))))
          h) hW)) fun _ _ => done trivial
    split
    · exact skip (body all_nil)
    · rename_i e
      exact any fun w => skip (body (all_cons (.decl _ _ (.input (hs e rfl)))
        (bytes_encoded _ _ (.num _) (.name _))))

/-- One step of the encoders' preparation loop, shared by both encoders. -/
scoped macro "parts_step " V:ident ha:ident bytes:ident stmts:ident : tactic => `(tactic| (
    rintro ⟨a, mark⟩ hm s hs
    have va : $V a := $ha a (List.of_mem_zip hm).1
    have more (q : AbiKind × String × String × Option (List Nat) × RawExpr)
        (hq : q.2.2.2.2 = a) : ∀ m ∈ s.2 ++ [q], $V m.2.2.2.2 := fun m h => by
      rcases List.mem_append.mp h with h | h
      · exact hs m h
      · cases List.mem_singleton.mp h; exact hq ▸ va
    dsimp only
    split
    all_goals first | refine skip ?_ | refine any fun k => ?_
    all_goals
      split
      · exact next (P := fun _ => False) (lifted obs_throw) fun _ h => h.elim
      refine skip ?_
      split
      · exact skip (yield (more _ rfl))
      · exact next ($bytes va) fun _ _ => any fun L => next ($stmts
          (all_cons (.decl _ _ (.field _ (.name _))) all_nil)) fun _ _ =>
          skip (yield (more _ rfl))
      · exact any fun L => next ($stmts
          (all_cons (.decl _ _ (.field _ (.input va))) all_nil)) fun _ _ =>
          skip (yield (more _ rfl))
      · exact skip (yield (more _ rfl))
      · first
        | exact skip (yield (more _ rfl))
        | exact any fun _ => skip (yield (more _ rfl))
      · refine any fun Γ => ?_
        dsimp only
        split
        · exact skip (yield (more _ rfl))
        · exact any fun w => next ($stmts
            (all_cons (.word _ _ _ (.input va)) all_nil)) fun _ _ =>
            skip (yield (more _ rfl))))

/-- The standard encoder requests `Encoded` statements over its arguments and selector. -/
theorem standard_covered (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (ha : ∀ a ∈ args, V a) (hs : ∀ e, sel = some e → V e) :
    Holds (Encoded V) (EncodingM.standard strs args marks sel : EncodingM C _)
      fun _ => True := by
  unfold EncodingM.standard
  refine next (nested_covered args marks sel ha hs) fun r _ => ?_
  extract_lets P base parts len pad words finish start select
  suffices main : ∀ P selW, Holds (Encoded V) (start P selW) fun _ => True by
    dsimp only [select]
    clear_value start
    split
    · exact done trivial
    refine skip ?_
    split
    · exact skip (main _ _)
    · rename_i e
      split
      · exact skip (main _ _)
      · exact any fun w => next (statements_hold
          (all_cons (.decl _ _ (.input (hs e rfl))) all_nil)) fun _ _ => skip (main _ _)
  intro P selW
  dsimp only [start]
  refine next (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (loop _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step V ha bytes_shape statements_hold
  · have hlen (L : String) (lit) : Word V (len L lit) := by
      dsimp only [len]; split
      · exact .num _
      · exact .name _
    have hpad {e : RawExpr} (h : Word V e) : Word V (pad e) := by
      dsimp only [pad]; split
      · exact .num _
      · exact h.pad
    have hwords (L : String) : Word V (words L) := .mul (.num _) (.name _)
    clear_value len pad
    clear select start ha hs
    refine any fun r => any fun tot => any fun o => ?_
    have ho : Word V (.name (toString o)) := .name _
    have hw (p : RawExpr) (hp : Word V p) := word_encoded (toString r) hp
    have first (h : Nat) {total : RawExpr} (ht : Word V total) : AllEncoded V
        ([.decl (.named "uint") (toString tot) (some total), .declMemory (.named "bytes")
          (toString r) (some (.newArr (.named "bytes") (.name (toString tot))))] ++
          [.decl (.named "uint") (toString o) (some (.num (32 * h)))]) :=
      all_append (all_cons (.decl _ _ ht) (all_cons (.memory _ _ (.newArr _ (.name _))) all_nil))
        (all_cons (.decl _ _ (.num _)) all_nil)
    have sizes := first (s.2.map fun (k, _) => k.headWords).sum
      (foldl_word (V := V) (β := AbiKind × String × String × Option (List Nat) × RawExpr)
        (f := fun acc (k, _, L, lit, _) => match k with
          | .dyn => .binop .add acc ((pad (len L lit)).addN 32)
          | .arr _ => .binop .add acc ((words L).addN 32)
          | .tuple _ => acc
          | _ => acc) (fun acc q h => by
            obtain ⟨k, _, L, lit, _⟩ := q
            dsimp only; split
            · exact h.add ((hpad (hlen _ _)).addN _)
            · exact h.add ((hwords _).addN _)
            · exact h
            · exact h) s.2 (.num (base + 32 * (s.2.map fun (k, _) => k.headWords).sum)) (.num _))
    split
    all_goals
      refine skip ?_
      refine next (P := fun s => AllEncoded V s.1) (loop _ _
        (by first | exact all_append sizes (write_encoded _ _ _ (.num _)) | exact sizes) ?_)
        fun _ h => next (statements_hold h) fun _ _ => done trivial
      rintro ⟨k, x, L, lit, a⟩ hq s hs
      have va : Word V a := .input (hparts _ hq)
      dsimp only
      split
      · refine next (P := AllEncoded V) (lifted ?_) fun T hT => skip (skip (yield ?_))
        · split
          · exact obs_pure (literal_encoded _ (ho.addN _) _)
          · exact obs_any fun j => obs_pure (copy_encoded _ _ _ _ (ho.addN _))
        · refine all_append (all_append (all_append (all_append hs
            (bytes_encoded _ _ (.num _) (.name _))) ?_) hT)
            (all_cons (.assign ho (.add (ho.addN _) (hpad (hlen _ _)))) all_nil)
          split
          · exact litBytes_encoded _ _ _ (ho.addN _)
          · exact bytes_encoded _ _ (ho.addN _) (.name _)
      · refine next (P := AllEncoded V) (lifted (elements_encoded _ _ (ho.addN _) va _))
          fun T hT => skip (skip (yield ?_))
        exact all_append (all_append (all_append (all_append hs
          (bytes_encoded _ _ (.num _) (.name _))) (bytes_encoded _ _ (ho.addN _) (.name _))) hT)
          (all_cons (.assign ho (.add (ho.addN _) (hwords _))) all_nil)
      · rw [Std.Range.forIn_eq_forIn_range']
        exact next (loop (I := AllEncoded V) _ _ hs fun j _ S hS => next (P := AllEncoded V)
          (lifted (hw _ (.num _) _ _ (.item _ va))) fun T hT =>
          skip (yield (all_append hS hT))) fun S hS => skip (skip (yield hS))
      · exact next (loop (I := AllEncoded V) _ _ hs fun j _ S hS => next (P := AllEncoded V)
          (lifted (hw _ (.num _) _ _ (.field _ va))) fun T hT =>
          skip (yield (all_append hS hT))) fun S hS => skip (skip (yield hS))
      · exact skip (skip (yield (all_append hs (flatStatic_encoded _ _ _ _))))

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.standard_covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms standard_covered

end Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
