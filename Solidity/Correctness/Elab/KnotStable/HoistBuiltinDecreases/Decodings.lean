import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.DecodedSyntax

/-!
# Decoding below the call

`abi.decode` and its internal call `#abiDecode` stay below the weighted rank of
their call, for every decoded type. Beside the structural bounds a potential owes
the public call its internal one (`DecodeRequest`) and the internal call its
statements (`DecodeGenerated`), both raw syntax. The order must be transitive and
the knot's hoisted outputs lie in `R` (`OutputsWithin`). This defines no `rankV3`
and proves no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabControlProof HoistConditional
variable {C : Contract} {α : Type} [WellFoundedRelation α]
  {R : RawExpr → RawExpr → Prop} {p : ElabV2.Call → ElabScope → α}

/-- The internal call the public decoder hoists. -/
inductive DecodeRequest : RawExpr → RawExpr → Prop
  | internal (b T : RawExpr) (n : Nat) :
      DecodeRequest (.call "abi.decode" [b, T]) (.call abiDecodeName [b, T, .num 0, .num n])

/-- The offset and length of a slice view, read in place. -/
inductive ViewPart (b : RawExpr) : RawExpr → Prop
  | offset {x : String} {o L : RawExpr} (h : b = .call sliceViewName [.name x, o, L]) :
      ViewPart b o
  | length {x : String} {o L : RawExpr} (h : b = .call sliceViewName [.name x, o, L]) :
      ViewPart b L

/-- The statements the internal decoder elaborates: its source captured in memory,
and those reading it. The call's four arguments keep it apart from a conversion, whose
name is an arbitrary contract's. -/
inductive DecodeGenerated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | source {b b' : RawExpr} (T : RawExpr) (i n : Nat) (x : String) (h : R b b') :
      DecodeGenerated R (.call abiDecodeName [b, T, .num i, .num n])
        (.declMemory (.named "bytes") x (some b'))
  | reader {b : RawExpr} {s : RawStmt} (T : RawExpr) (i n : Nat) (h : Decoded (ViewPart b) s) :
      DecodeGenerated R (.call abiDecodeName [b, T, .num i, .num n]) s

variable [FreshNames]

omit [FreshNames] in
/-- The check that the head lies in the data. -/
theorem enough_decoded {V : RawExpr → Prop} {d : ByteSrc} (hd : SourceWithin V d) (n : Nat) :
    Decoded V (match d.len with
      | .num l => if l < 32 * n then .revert else .require (.binop .ge d.len (.num (32 * n)))
      | _ => .require (.binop .ge d.len (.num (32 * n)))) := by
  have check : Decoded V (.require (.binop .ge d.len (.num (32 * n)))) :=
    .require (.arith rfl hd.len (.num _))
  split
  · split
    · exact .revert
    · exact check
  · exact check

omit [FreshNames] in
/-- A decoder's source is a name, or a view with its own offset and length. -/
theorem source_within {H : RawExpr → ElabM (SProg C × RawExpr)}
    {M : RawExpr → ElabM (SProg C × String)} {sc : ElabScope} {b : RawExpr} {d : ByteSrc}
    (h : AbiDecodeSource C sc H M b d) : SourceWithin (ViewPart b) d := by
  cases h with
  | view x o L h =>
    refine ⟨fun o' ho => ?_, .input (.length h)⟩
    dsimp only at ho
    split at ho <;> cases ho
    exact .input (.offset h)
  | memory => exact ⟨fun _ h => (by cases h), .field _ (.name _)⟩

/-- Every statement list of the internal decoder is `Decoded`. -/
theorem stmts_decoded {V : RawExpr → Prop} {sc : ElabScope} {Te : RawExpr} {d : ByteSrc}
    {i : Nat} {enough : RawStmt} {ss : List RawStmt} (hd : SourceWithin V d)
    (first : Decoded V enough) (h : AbiDecodeStmts C sc Te d i enough ss) : AllDecoded V ss := by
  have one : AllDecoded V [enough] := dec_cons first dec_nil
  have run {β : Type} {x : ElabM β} {Q : β → Prop} {v : β} (h : Obs x Q) (o : Out sc x v) : Q v :=
    have ⟨_, _, _, _, r⟩ := o; h _ _ _ _ _ _ r
  have below {T x} (v) (hv : Read V v) : Decoded V (.declMemory T x (some v)) := .memory T x hv
  have word {kk : AbiKind} {o : RawExpr} {put : RawExpr → RawStmt} {r : List RawStmt}
      (ho : Word V o) (hput : ∀ v, Read V v → Decoded V (put v))
      (h : AbiDecodeWord sc d kk o put r) : AllDecoded V r := by
    obtain ⟨w, reads, v, -, hr, rfl⟩ := h
    have := word_decoded hd ho hr
    exact dec_append this.1 (dec_cons (hput _ this.2) dec_nil)
  have pairs {β : Type} {P : β → List RawStmt → Prop} (hP : ∀ a r, P a r → AllDecoded V r) :
      ∀ {xs rs}, AbiDecodePairs P xs rs → AllDecoded V rs.flatten := by
    intro xs rs h
    induction h with
    | nil => exact dec_nil
    | cons h _ ih => exact dec_append (hP _ _ h) ih
  cases h with
  | enum ty w x ms reads v ht he hr =>
    have := word_decoded hd (.num _) hr
    exact dec_append (dec_append one this.1) (dec_cons (.require (.lt (.name _) (.num _)))
      (dec_cons (.decl _ _ (.cast _ _)) dec_nil))
  | value ty w x reads v ht he hk hr =>
    have := word_decoded hd (.num _) hr
    exact dec_append (dec_append one this.1) (dec_cons (.decl _ _ this.2) dec_nil)
  | nested t T x ss hg hk ht hb hdy hr =>
    exact dec_append one (run (read_within hd _ t (Nat.lt_succ_self _) _ _ _ _ _ (.num _) below) hr)
  | nestedDyn t T x at0 s1 ss off hg hk ht hb hdy hw hr =>
    have ho := run (offsetAt_decoded hd (.num _)) hw
    exact dec_append one (dec_append (dec_append ho.1 (dec_cons (.decl _ _ (.word ho.2)) dec_nil))
      (run (read_within hd _ t (Nat.lt_succ_self _) _ _ _ _ _ (.name _) below) hr))
  | struct st ty x reads hg hk ht hr =>
    refine dec_append (dec_cons first (dec_cons (.allocate _ _) dec_nil)) (pairs ?_ hr)
    exact fun a r h => word (.num _) (fun v hv => .assign (.field _ (.name _)) hv) h
  | fixed kk m ty x len reads hg hk ht hr =>
    refine dec_append (dec_cons first (dec_cons (.allocate _ _) dec_nil)) (pairs ?_ hr)
    exact fun a r h => word (.num _) (fun v hv => .assign (.cell _ (.num _)) hv) h
  | array kk ty x o L j body hg hk ht hr =>
    have start : Word V ((RawExpr.name o).addN 32) := (Word.name o).addN 32
    refine dec_append (dec_append (dec_append (dec_append (dec_append one
      (assemble_decoded hd _ _ (.num _))) (bounds_decoded hd (.name _) (.num _)))
      (assemble_decoded hd _ _ (.name _))) (seqBounds_decoded hd _ (.name _) start)) ?_
    exact dec_cons (.memory _ _ (.word (.newArr _ (.name _)))) (dec_cons
      (.decl _ _ (.word (.num _))) (dec_cons (.loop (.lt (.name _) (.name _)) (dec_append
        (word (.add start (.mul (.name _) (.num _)))
          (fun v hv => .assign (.cell _ (.name _)) hv) hr)
        (dec_cons (next_decoded _) dec_nil))) dec_nil))

/-- Materializing bytes agrees where its one declaration does. -/
theorem memBytes_agree {S S' : RawStmt → ElabM (SProg C)} {sc : ElabScope} (b : RawExpr)
    (h : ∀ x, Agree sc (S (.declMemory (.named "bytes") x (some b)))
      (S' (.declMemory (.named "bytes") x (some b)))) :
    Agree sc (abiMemBytesWith C S b) (abiMemBytesWith C S' b) := by
  unfold abiMemBytesWith
  have body (x) : Agree sc (elabStmtsPWith C S [.declMemory (.named "bytes") x (some b)])
      (elabStmtsPWith C S' [.declMemory (.named "bytes") x (some b)]) :=
    elabStmtsPWith_agree C _ _ sc _ fun s hs => by cases List.mem_singleton.mp hs; exact h x
  have fresh := agree_bind (agree_refl sc (freshCapture "mv")) fun x _ =>
    agree_bind (body (toString x)) fun P _ => agree_refl sc (pure (P, toString x))
  dsimp only
  split
  · refine agree_bind (agree_refl _ _) fun Γ _ => ?_
    split
    · exact agree_refl _ _
    · exact agree_bind (agree_refl _ _) fun _ _ => fresh
  · exact agree_bind (agree_refl _ _) fun _ _ => fresh

/-- Decoding a byte string agrees where its statements do. -/
theorem decodeBytes_agree {S S' : RawStmt → ElabM (SProg C)} {sc : ElabScope}
    {V : RawExpr → Prop} {d : ByteSrc} (hd : SourceWithin V d) (T : String) (h n : Nat)
    (same : ∀ s, Decoded V s → Agree sc (S s) (S' s)) :
    Agree sc (abiDecodeBytesWith C S T d h n) (abiDecodeBytesWith C S' T d h n) := by
  unfold abiDecodeBytesWith
  refine agree_bind (agree_refl _ _) fun o _ => agree_bind (agree_refl _ _) fun L _ =>
    agree_bind (agree_refl _ _) fun x _ => agree_bind (agree_refl _ _) fun j _ => ?_
  refine agree_bind (elabStmtsPWith_agree C _ _ sc _ fun s hs => same s ?_) fun _ _ =>
    agree_refl _ _
  have start : Word V ((RawExpr.name (toString o)).addN 32) := (Word.name _).addN 32
  refine dec_append (dec_append (dec_append (dec_append (dec_append
    (dec_cons (.require (.arith rfl hd.len (.num _))) dec_nil)
    (assemble_decoded hd _ _ (.num _))) (bounds_decoded hd (.name _) (.num _)))
    (assemble_decoded hd _ _ (.name _))) (bounds_decoded hd start (.name _)))
    (dec_cons (.memory _ _ (.word (.newArr _ (.name _)))) (dec_cons
      (.decl _ _ (.word (.num _))) (dec_cons (.loop (.lt (.name _) (.name _))
        (dec_cons (.assign (.cell _ (.name _))
          (.word (byte_word hd (.add start (.name _))))) (dec_cons (next_decoded _) dec_nil)))
        dec_nil))) s hs

/-- Every site either decoder reaches stays below its call. -/
theorem decoding_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 DecodeRequest (DecodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (decoder : f = "abi.decode" ∨ f = abiDecodeName)
    (site : DecodeSite)
    (reached : DecodeReached k (fun K => hoistDecode C K f args) sc st memo site) :
    LowerV2 C p (.call f args) sc site.entry site.scope := by
  refine reached_of_agree (LowerV2 C p (.call f args) sc) (fun K same => ?_) site reached
  suffices Agree sc (hoistDecode C k f args) (hoistDecode C K f args) from this st memo
  rcases decoder with rfl | rfl
  · by_cases shape : ∃ b T, args = [b, T]
    · obtain ⟨b, T, rfl⟩ := shape
      apply abiDecodeWith_public_agree
      intro _
      exact hoist_agreeV2 trans B out (E.request _ _ _ (.internal b T _)) same
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun _ b T h => shape ⟨b, T, h⟩) fun h => (h rfl).elim
  · by_cases shape : ∃ b T i n, args = [b, T, .num i, .num n]
    · obtain ⟨b, T, i, n, rfl⟩ := shape
      have stmt {s} (h : DecodeGenerated R (.call abiDecodeName [b, T, .num i, .num n]) s) :
          Agree sc (fun sc => k (.stmt s) sc) (fun sc => K (.stmt s) sc) :=
        fun st m => same _ _ (lowerV2_stmt (E.statement _ _ _ h)) st m
      refine abiDecodeWith_agree C _ _ _ _ _ _ _ _ sc _ b T i n ?_ ?_ ?_ ?_
      · exact fun _ _ => hoist_agreeV2 trans B out
          (B.request _ _ _ (.operand (List.mem_cons_self ..))) same
      · intro _ _ P b' run
        exact memBytes_agree b' fun x => stmt (.source _ _ _ x (out _ _ _ run))
      · intro _ d ss src _ hs
        exact elabStmtsPWith_agree C _ _ sc ss fun s h =>
          stmt (.reader _ _ _ (stmts_decoded (source_within src)
            (enough_decoded (source_within src) n) hs s h))
      · intro _ ty d _ _ src
        exact decodeBytes_agree (source_within src) ty _ n fun s h => stmt (.reader _ _ _ h)
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun h => absurd h (by decide)) fun _ b T i n h => shape ⟨b, T, i, n, h⟩

/-- **The decoder route of a generic call.** -/
theorem genericCall_decoding (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 DecodeRequest (DecodeGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != f) = true)
    (decoder : f = "abi.decode" ∨ f = abiDecodeName) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have below := decoding_below trans B E out f args sc st memo decoder
  unfold GenericCallBelow
  rw [if_pos builtin]
  have other : (f.startsWith "#bytesPrefix" || f == "erc7201") = false ∧
      HashKind.ofName? f = none ∧ isEncoder f = false ∧
      (f == "abi.decode" || f == abiDecodeName) = true := by
    rcases decoder with rfl | rfl <;>
      exact ⟨by decide, rfl, by decide,
        by decide⟩
  rw [other.1, if_neg Bool.false_ne_true, other.2.1]
  dsimp only
  rw [if_neg (by simpa only [isEncoder, Bool.or_assoc, Bool.not_eq_true] using other.2.2.1),
    if_pos other.2.2.2]
  exact below

end Solidity.ElabAgree.HoistBuiltinDecreases
