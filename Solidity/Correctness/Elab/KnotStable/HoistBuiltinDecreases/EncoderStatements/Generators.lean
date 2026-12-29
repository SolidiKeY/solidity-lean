import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax

/-!
# Statement shapes for flat and packed encoding helpers

`litBytes_encoded`, `write_encoded`, `flatStatic_encoded` and `copy_encoded` cover
the byte-writing helpers. `literal_encoded` covers the filtered literal writes.
`word_encoded` and `elements_encoded` cover a captured word and the array loop.
These are raw statement shapes over a predicate on inputs.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open Semantics ElabControlProof
variable {β : Type} {V : RawExpr → Prop}

theorem litBytes_encoded (r : String) {o : RawExpr} (w m : Nat) (h : Word V o) :
    AllEncoded V (abiLitBytes r o w m) := by
  intro s hs
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  exact .assign (.cell r (h.addN j)) (.num _)

theorem write_encoded (r : String) {o : RawExpr} (x : String) (m : Nat) (h : Word V o) :
    AllEncoded V (abiWrite r o x m) := by
  unfold abiWrite
  split
  · exact litBytes_encoded r _ _ h
  · exact bytes_encoded r _ h (.name _)

theorem flatStatic_encoded (r : String) (o : Nat) (k : AbiKind) (x : String) :
    AllEncoded V (abiStatic r o k x) := by
  unfold abiStatic abiEncodeStatic
  split
  · dsimp only; split <;> exact litBytes_encoded r _ _ (.num _)
  · split <;> exact bytes_encoded r _ (.num _) (.name _)

theorem copy_encoded (r x j L : String) {o : RawExpr} (h : Word V o) :
    AllEncoded V (abiCopy r x j L o) :=
  all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) (.name _))
    (all_cons (.assign (.cell _ (h.add (.name _))) (.cell _ (.name _)))
      (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil))) all_nil)

theorem foldl_word {f : RawExpr → β → RawExpr} (h : ∀ acc b, Word V acc → Word V (f acc b)) :
    ∀ (xs : List β) (acc : RawExpr), Word V acc → Word V (xs.foldl f acc) :=
  fun xs _ ha => List.foldlRecOn (motive := Word V) xs f ha fun acc hacc b _ => h acc b hacc

/-- A literal's bytes. -/
theorem literal_encoded (r : String) {p : RawExpr} (hp : Word V p) (bs : List Nat) :
    AllEncoded V (bs.zipIdx.filterMap fun (b, j) =>
      if b == 0 then none else some (.assign (.index (.name r) (p.addN j)) (.num b))) := by
  intro s hs
  obtain ⟨⟨b, j⟩, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  exact .assign (.cell _ (hp.addN j)) (.num _)

variable [FreshNames]

/-- Capturing and writing one word. -/
theorem word_encoded (r : String) {p : RawExpr} (hp : Word V p) (k : AbiKind) (e : RawExpr)
    (he : Word V e) : Obs (do
      let w := toString (← freshCapture "se")
      Pure.pure (.decl (.named "uint") w (some (k.word e)) ::
        abiEncodeStaticE r p k (.name w))) (AllEncoded V) :=
  obs_any fun _ => obs_pure (all_cons (.word _ _ _ he) (static_encoded _ _ _ hp))

/-- The loop over an array's elements. -/
theorem elements_encoded (r L : String) {p a : RawExpr} (hp : Word V p) (ha : Word V a)
    (k : AbiKind) : Obs (do
      let j := toString (← freshCapture "se")
      let body ← (do
        let w := toString (← freshCapture "se")
        Pure.pure (.decl (.named "uint") w (some (k.word (.index a (.name j)))) ::
          abiEncodeStaticE r (.binop .add p (.binop .mul (.num 32) (.name j))) k (.name w)))
      Pure.pure [.decl (.named "uint") j (some (.num 0)),
        .whileLoop {} (.binop .lt (.name j) (.name L))
          (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])]) (AllEncoded V) :=
  obs_any fun _ => obs_bind
    (word_encoded r (.add hp (.mul (.num _) (.name _))) _ _ (.row _ ha))
    fun _ hb => obs_pure (all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) (.name _))
      (all_append hb (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil))) all_nil))

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.elements_encoded' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elements_encoded

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.flatStatic_encoded' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flatStatic_encoded

end Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
