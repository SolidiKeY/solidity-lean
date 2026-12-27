import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.ReachedV2

/-!
# Decoding below the call, in any well-founded order

Every site that `hoistDecode` reaches for `abi.decode` or `#abiDecode` is strictly below
the call at `ElabV3.weightedRank C p` (`decode_below`), for an arbitrary knot, reader,
state and memo. Beside the structural bounds of `BuiltinBoundsV2` the potential owes:

* `DecodeRequest`: to `abi.decode(b, T)`, its one internal call;
* `DecodeGenerated`: to `#abiDecode(b, T, i, n)`, the memory copy of a hoisted `b`
  (`copy`), each statement of the block production writes at `T` (`block`), and each
  statement of the block for a byte string (`bytes`).

The blocks are the landed `AbiDecodeStmts` at the type `T`, and `bytesBlock`. They name no
knot, but admit more than one run emits: any memory name as the source, any fresh names, and
outputs of the pure generators (`abiReadGen`, `abiWordAt`, `freshCapture`) at any scope and
state. `DecodeInput.source` gives the landed form of a byte source, for arithmetic stated
over `AbiDecodeSource`.

The order must be transitive and the knot's hoisted outputs lie in `R` (`OutputsWithin`).
`height_bounds` shows that the bounds are consistent, at a potential that is zero on every
statement; which potential also serves the statement arm is not decided here. This defines
no `rankV3` and does not prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases.Decode
open Semantics
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- The internal call that the public decoder hoists. A tuple type refuses before it. -/
inductive DecodeRequest (C : Contract) : RawExpr → RawExpr → Prop
  | internal (b T : RawExpr) (single : (T matches .tuple _) = false) :
      DecodeRequest C (.call "abi.decode" [b, T])
        (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)])

/-- The byte sources read for the argument `b`: a slice view in place, otherwise a
memory name. -/
inductive DecodeInput (b : RawExpr) : ByteSrc → Prop
  | view (base : String) (o L : RawExpr) (h : b = .call sliceViewName [.name base, o, L]) :
      DecodeInput b (ByteSrc.mk base
        (match (generalizing := false) o with | .num 0 => none | o => some o) (some L))
  | memory (x : String) (h : AbiDecodeOrdinary b) : DecodeInput b (x : ByteSrc)

/-- The check that the `n` head words lie in the data. -/
def headCheck (d : ByteSrc) (n : Nat) : RawStmt :=
  match d.len with
  | .num l => if l < 32 * n then .revert else .require (.binop .ge d.len (.num (32 * n)))
  | _ => .require (.binop .ge d.len (.num (32 * n)))

/-- The block that decodes a byte string of type `T` whose offset is at byte `h`. -/
def bytesBlock (T : String) (d : ByteSrc) (h n : Nat) (o L x j : String) : List RawStmt :=
  let start : RawExpr := (RawExpr.name o).addN 32
  [.require (.binop .ge d.len (.num (32 * n)))] ++ abiAssemble d o (.num h) 32 ++
    abiBounds d (.name o) (.num 32) ++ abiAssemble d L (.name o) 32 ++
    abiBounds d start (.name L) ++ [
      .declMemory (.named T) x (some (.newArr (.named T) (.name L))),
      .decl (.named "uint") j (some (.num 0)),
      .whileLoop {} (.binop .lt (.name j) (.name L))
        [.assign (.index (.name x) (.name j)) (abiByte d (.binop .add start (.name j))),
         .assign (.name j) (.binop .add (.name j) (.num 1))]]

variable [FreshNames]

/-- The statements that the internal decoder elaborates. -/
inductive DecodeGenerated (C : Contract) (R : RawExpr → RawExpr → Prop) :
    RawExpr → RawStmt → Prop
  | copy {b b' : RawExpr} (T : RawExpr) (i n : Nat) (x : String) (ordinary : AbiDecodeOrdinary b)
      (h : R b b') : DecodeGenerated C R (.call abiDecodeName [b, T, .num i, .num n])
        (.declMemory (.named "bytes") x (some b'))
  | block {b T : RawExpr} {i n : Nat} {d : ByteSrc} {sc : ElabScope} {ss : List RawStmt}
      {s : RawStmt} (input : DecodeInput b d)
      (other : ∀ ty, T = .name ty → dynBytesTy ty = false)
      (h : AbiDecodeStmts C sc T d i (headCheck d n) ss) (hs : s ∈ ss) :
      DecodeGenerated C R (.call abiDecodeName [b, T, .num i, .num n]) s
  | bytes {b : RawExpr} {ty : String} {i n : Nat} {d : ByteSrc} {s : RawStmt}
      (o L x j : String) (input : DecodeInput b d) (dyn : dynBytesTy ty = true)
      (hs : s ∈ bytesBlock ty d (32 * i) n o L x j) :
      DecodeGenerated C R (.call abiDecodeName [b, .name ty, .num i, .num n]) s

omit [FreshNames] in
/-- A source of the landed congruence is an input. -/
theorem DecodeInput.of_source {sc : ElabScope} {H : RawExpr → ElabM (SProg C × RawExpr)}
    {M : RawExpr → ElabM (SProg C × String)} {b : RawExpr} {d : ByteSrc} :
    AbiDecodeSource C sc H M b d → DecodeInput b d
  | .view base o L h => .view base o L h
  | .memory _ _ _ x h _ _ => .memory x h

omit [FreshNames] in
/-- An input is a source of the landed congruence, at callbacks that return it. -/
theorem DecodeInput.source (C : Contract) (sc : ElabScope) {b : RawExpr} {d : ByteSrc} :
    DecodeInput b d → ∃ H M, AbiDecodeSource C sc H M b d
  | .view base o L h => ⟨fun _ => pure ([], b), fun _ => pure ([], ""), .view base o L h⟩
  | .memory x h => ⟨fun _ => pure ([], b), fun _ => pure ([], x),
      .memory [] [] b x h ⟨([], 0), {}, _, _, rfl⟩ ⟨([], 0), {}, _, _, rfl⟩⟩

/-- Two runs that copy a byte string into memory agree where its one declaration does. -/
theorem memBytes_agree {S S' : RawStmt → ElabM (SProg C)} {sc : ElabScope} (b : RawExpr)
    (h : ∀ x, Agree sc (S (.declMemory (.named "bytes") x (some b)))
      (S' (.declMemory (.named "bytes") x (some b)))) :
    Agree sc (abiMemBytesWith C S b) (abiMemBytesWith C S' b) := by
  have fresh := agree_bind (agree_refl sc (freshCapture "mv")) fun x _ =>
    agree_bind (elabStmtsPWith_agree C S S' sc
      [.declMemory (.named "bytes") (toString x) (some b)] fun s hs => by
        cases List.mem_singleton.mp hs; exact h _)
      fun P _ => agree_refl sc (pure (P, toString x))
  unfold abiMemBytesWith
  dsimp only
  split
  · refine agree_bind (agree_refl _ _) fun Γ _ => ?_
    split
    · exact agree_refl _ _
    · exact fresh
  · exact fresh

/-- Two runs that decode a byte string agree where the statements of its block do. -/
theorem decodeBytes_agree {S S' : RawStmt → ElabM (SProg C)} {sc : ElabScope}
    (T : String) (d : ByteSrc) (h n : Nat)
    (same : ∀ o L x j, ∀ s ∈ bytesBlock T d h n o L x j, Agree sc (S s) (S' s)) :
    Agree sc (abiDecodeBytesWith C S T d h n) (abiDecodeBytesWith C S' T d h n) := by
  unfold abiDecodeBytesWith
  exact agree_bind (agree_refl _ _) fun o _ => agree_bind (agree_refl _ _) fun L _ =>
    agree_bind (agree_refl _ _) fun x _ => agree_bind (agree_refl _ _) fun j _ =>
      agree_bind (elabStmtsPWith_agree C _ _ sc _
        (same (toString o) (toString L) (toString x) (toString j))) fun _ _ => agree_refl _ _

/-- **Every site either decoder reaches is strictly below its call**, malformed argument
lists included: they refuse before any callback. -/
theorem decode_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (D : BuiltinBoundsV2 (DecodeRequest C) (DecodeGenerated C R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (decoder : f = "abi.decode" ∨ f = abiDecodeName)
    (site : DecodeSite)
    (reached : DecodeReached k (fun K => hoistDecode C K f args) sc st memo site) :
    WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) := by
  refine reached_of_agree (LowerV2 C p (.call f args) sc) (fun K same => ?_) site reached
  suffices Agree sc (hoistDecode C k f args) (hoistDecode C K f args) from this st memo
  rcases decoder with rfl | rfl
  · by_cases shape : ∃ b T, args = [b, T]
    · obtain ⟨b, T, rfl⟩ := shape
      exact abiDecodeWith_public_agree C _ _ _ _ _ _ _ _ sc b T fun single =>
        hoist_agreeV2 trans B out (D.request _ _ _ (.internal b T single)) same
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun _ b T h => shape ⟨b, T, h⟩) fun h => (h rfl).elim
  · by_cases shape : ∃ b T i n, args = [b, T, .num i, .num n]
    · obtain ⟨b, T, i, n, rfl⟩ := shape
      have stmt {s} (h : DecodeGenerated C R (.call abiDecodeName [b, T, .num i, .num n]) s) :
          Agree sc (k (.stmt s)) (K (.stmt s)) :=
        same _ _ (lowerV2_stmt (D.statement _ _ _ h))
      refine abiDecodeWith_agree C _ _ _ _ _ _ _ _ sc _ b T i n ?_ ?_ ?_ ?_
      · exact fun _ _ => hoist_agreeV2 trans B out
          (B.request _ _ _ (.operand (List.mem_cons_self ..))) same
      · exact fun _ ordinary P b' run => memBytes_agree b' fun x =>
          stmt (.copy _ _ _ x ordinary (out _ _ _ run))
      · exact fun _ d ss src other hs => elabStmtsPWith_agree C _ _ sc ss fun s h =>
          stmt (.block (.of_source src) other hs h)
      · rintro _ ty d rfl dyn src
        exact decodeBytes_agree ty d _ n fun o L x j s h =>
          stmt (.bytes o L x j (.of_source src) dyn h)
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun h => absurd h (by decide)) fun _ b T i n h => shape ⟨b, T, i, n, h⟩

/-- The decoder's route in the form of `RankCompose.OpenRoutes.decode` and of the decode
branch of `HoistConditional.GenericCallBelow`. -/
theorem decode_route (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (D : BuiltinBoundsV2 (DecodeRequest C) (DecodeGenerated C R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) : ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C p (.call f args) sc site.entry site.scope :=
  fun f args sc st memo _ decoder => decode_below trans B D out f args sc st memo
    (by simpa only [Bool.or_eq_true, beq_iff_eq] using decoder)

/-- The premises are consistent for every contract and every `R`: expression height, and zero
on every other call, meets them. It pays for no statement's own requests. -/
theorem height_bounds (C : Contract) (R : RawExpr → RawExpr → Prop) :
    let p : Potential := fun | .hoist e, _ => ElabCallHeight.height e | _, _ => 0
    BuiltinBoundsV2 (MemberRequest C) (Generated R) p ∧
      BuiltinBoundsV2 (DecodeRequest C) (DecodeGenerated C R) p :=
  ⟨⟨fun _ _ _ h => request_height h.request, fun _ e _ _ => ElabCallHeight.height_pos e⟩,
    ⟨fun | _, _, _, .internal b T _ => ElabCallHeight.decode_request_lt C b T,
      fun _ e _ _ => ElabCallHeight.height_pos e⟩⟩

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.Decode.decode_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_below

end Solidity.ElabAgree.HoistBuiltinDecreases.Decode
