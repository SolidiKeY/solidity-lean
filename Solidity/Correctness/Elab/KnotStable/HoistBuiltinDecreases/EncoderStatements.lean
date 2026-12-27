import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCodings

/-!
# The statements the standard and packed encoders request

Every statement the standard encoder requests is `Encoded` over its hoisted arguments
and its selector, at the scope of the call (`standard_covered`). It serves `abi.encode`
and, with a selector, `abi.encodeWithSelector`, `abi.encodeWithSignature` and `abi.encodeCall`.
The packed plan for `abi.encodePacked`, `string.concat` and `bytes.concat` satisfies the
same shape constraint without a selector (`packed_covered`). This proves no decrease
and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
open HoistConditional Semantics ElabControlProof HoistEncodeConditional HoistEncodeConditional.EncodingM
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings (statements_hold stmts_hold)
open Solidity.ElabKnotLaws.RankClosed.EncoderCodings.Walk
variable {C : Contract} {β : Type} {V : RawExpr → Prop}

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

/-- One step of the encoders' preparation loop, shared by both encoders. -/
local macro "parts_step " V:ident ha:ident bytes:ident stmts:ident : tactic => `(tactic| (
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

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements.standard_covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms standard_covered

end Solidity.ElabAgree.HoistBuiltinDecreases.EncoderStatements
