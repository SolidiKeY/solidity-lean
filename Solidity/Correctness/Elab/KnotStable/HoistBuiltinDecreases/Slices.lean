import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.ReachedV2

/-!
# Decreases at the slice and byte-index calls, in any well-founded order

`SliceEntryBelow` at `ElabV3.weightedRank C p` with the call's own rank as cutoff.
Beside the structural bounds a potential owes `SliceRequest`, the expressions these
calls hoist, and `SliceGenerated`, their statements. Both read a view through
`inlineSliceOpen`, a function of raw syntax: for `#sliceRaw` its statements come
from the opaque `sliceNode`, so the kernel knows nothing of their size. That a
potential descending into initializers meets the bounds is not proved here. The order
must be transitive and the hoisted outputs lie in `R` (`OutputsWithin`), a real premise:
these bounds and the structural ones conflict at an `R` admitting every output.
This defines no `rankV3` and proves no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics HoistConditional ElabControlProof
variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- An operand after its hoist and capture: an output, or the name holding it. -/
def Held (R : RawExpr → RawExpr → Prop) (a a' : RawExpr) : Prop := R a a' ∨ ∃ x, a' = .name x

/-- Expressions a slice or byte-index call hoists beside its operands. -/
inductive SliceRequest (R : RawExpr → RawExpr → Prop) : RawExpr → RawExpr → Prop
  | shifted {b b' i i' : RawExpr} (n : Nat) (hb : Held R b b') (hi : Held R i i') :
      SliceRequest R (.call "#bytesIndex" [b, i, .num n])
        (.binop .mod (.binop .shr b'
          (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) i'))) (.num 256))
  | offset (off len ix past : RawExpr) {xv : RawExpr}
      (h : (∃ n, xv = .num n) ∨ ∃ x, xv = .name x) :
      SliceRequest R (.call "#sliceIndex" [off, len, ix, past]) (sliceAdd off xv)
  | element {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt} (ix : RawExpr)
      (h : inlineSliceOpen t view = .ok (v, pre)) :
      SliceRequest R (.call "#sliceAt" [view, ix]) (.index (.name v.base)
        (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))
  | length {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
      (h : inlineSliceOpen t view = .ok (v, pre)) :
      SliceRequest R (.call "#sliceLength" [view]) v.len
  | decode {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
      (rest : List RawExpr) (h : inlineSliceOpen t view = .ok (v, pre)) :
      SliceRequest R (.call "#sliceDecode" (view :: rest))
        (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest))

/-- The statements copying one element: an assignment, or a row filled by a loop. -/
inductive ElementCopy (source target : RawExpr) : List RawStmt → Prop
  | word : ElementCopy source target [.assign target source]
  | row (T : RawTy) (row i : String) (n : Nat) : ElementCopy source target [
      .declMemory T row none, .decl (.named "uint") i (some (.num 0)),
      .whileLoop {} (.binop .lt (.name i) (.num n)) [
        .assign (.index (.name row) (.name i)) (.index source (.name i)),
        .assign (.name i) (.binop .add (.name i) (.num 1))],
      .assign target (.name row)]

/-- The calls that open a view first. -/
def opensView (f : String) : Bool :=
  f == "#sliceAt" || f == "#sliceLength" || f == "#sliceDecode" || f == "#sliceCopy"

/-- Statements elaborated by a slice call. -/
inductive SliceGenerated (R : RawExpr → RawExpr → Prop) : RawExpr → RawStmt → Prop
  | held {ix ix' : RawExpr} (off len past : RawExpr) (x : String) (h : R ix ix') :
      SliceGenerated R (.call "#sliceIndex" [off, len, ix, past])
        (.decl (.named "uint") x (some ix'))
  | prelude {f t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt}
      (rest : List RawExpr) (hf : opensView f = true)
      (h : inlineSliceOpen t view = .ok (v, pre)) (hs : s ∈ pre) :
      SliceGenerated R (.call f (view :: rest)) s
  | copy {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt} {s : RawStmt}
      (T : RawTy) (L j r : String) (h : inlineSliceOpen t view = .ok (v, pre))
      (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
        (.index (.name r) (.name j)) copy)
      (hs : s ∈ sliceCopyBody v T L j r copy) :
      SliceGenerated R (.call "#sliceCopy" [view]) s

variable [FreshNames]

/-- The element copier only produces `ElementCopy`. -/
theorem elementCopy_shape (E : Ty) (ws : List (String × Nat)) (source target : RawExpr) :
    Obs (sliceElementCopy E ws source target) (ElementCopy source target) := by
  unfold sliceElementCopy
  split
  · exact obs_pure .word
  · exact obs_any fun _ => obs_any fun _ => obs_pure (.row ..)
  · exact obs_throw

/-- An opened view is one `inlineSliceOpen` returned. -/
theorem open_shape (view : RawExpr) : Obs (sliceDecodeOpen view) fun out =>
    ∃ t, inlineSliceOpen t view = .ok out := by
  unfold sliceDecodeOpen
  refine obs_any fun x => ?_
  intro sc st m out st' m' run
  refine ⟨toString x, ?_⟩
  revert run
  dsimp only
  cases h : inlineSliceOpen (toString x) view with
  | error => intro run; cases run
  | ok => intro run; cases run; rfl

/-- And so is the one a prefix returns. -/
theorem prefix_shape (rc : ElabRec C) (view : RawExpr) :
    Obs (sliceDecodePrefix C rc view) fun out =>
      ∃ t pre, inlineSliceOpen t view = .ok (out.1, pre) :=
  obs_bind (open_shape view) fun _ ⟨t, h⟩ => obs_any fun _ => obs_pure ⟨t, _, h⟩

omit [FreshNames] in
theorem decodeStmt_mem {k : DecodeKnot C} {sc : ElabScope} {ss : List RawStmt}
    {st st' : ECtx × Nat} {m m' : CallMemo} {t : RawStmt}
    (h : DecodeStmtReached C k sc ss st m t st' m') : t ∈ ss := by
  induction ss generalizing st m with
  | nil => exact h.elim
  | cons s ss ih =>
    rcases h with ⟨rfl, -, -⟩ | ⟨_, _, _, -, h⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A captured output holds the operand. -/
theorem capture_held {a a' : RawExpr} (h : R a a') :
    Obs (captureExpr C a') fun out => Held R a out.2 := fun _ _ _ _ _ _ run => by
  rcases ElabCallArgsGood.captureExpr_shape C a' _ _ _ _ _ _ run with same | name
  · exact .inl (same ▸ h)
  · exact .inr name

/-- An index read directly is a number or a name. -/
theorem index_atom {k : DecodeKnot C} {sc : ElabScope} {a xv : RawExpr} {Γ : ECtx} {q : Nat}
    {m m' : CallMemo} {st' : ECtx × Nat} (h : HoistSlice.IndexHeld C k sc a Γ q m xv st' m') :
    (∃ n, xv = .num n) ∨ ∃ x, xv = .name x := by
  rcases h with ⟨direct, rfl, -, -⟩ | ⟨-, rfl, -⟩
  · unfold sliceIndexDirect at direct
    split at direct
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · cases direct
  · exact .inr ⟨_, rfl⟩

/-- **The slice and byte-index entries**, from the structural bounds and theirs. -/
theorem sliceEntry_below (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (E : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (selected : f ≠ "#array")
    (dedicated : Conversion.dedicated f args = true) :
    SliceEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have operand {f args a} (h : a ∈ args) :
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc) :=
    B.request _ _ _ (.operand h)
  have open_ {f view rest} (hf : opensView f = true) : SlicePreludeBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f (view :: rest))) sc) k view sc st memo :=
    fun _ _ _ run s _ _ h =>
      have ⟨_, ho⟩ := open_shape view _ _ _ _ _ _ run
      lowerV2_stmt (E.statement _ _ _ (.prelude rest hf ho (decodeStmt_mem h)))
  have resume {e view} {next : SliceView → RawExpr}
      (h : ∀ {t v pre}, inlineSliceOpen t view = .ok (v, pre) → SliceRequest R e (next v)) :
      SliceResumeBelow (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist e) sc)
        k view next sc st memo := fun _ _ _ run site h' =>
    have ⟨_, _, ho⟩ := prefix_shape _ view _ _ _ _ _ _ run
    hoist_reachedV2 trans B out (E.request _ _ _ (h ho)) _ _ site h'
  unfold SliceEntryBelow
  split
  · refine ⟨fun site h => hoist_reachedV2 trans B out (operand (by simp)) _ _ site h, ?_⟩
    intro bh st1 m1 hb bc st2 m2 cb
    refine ⟨fun site h => hoist_reachedV2 trans B out (operand (by simp)) _ _ site h, ?_⟩
    intro ih st3 m3 hi ic st4 m4 ci _ _ _ _ site h
    exact hoist_reachedV2 trans B out (E.request _ _ _ (.shifted _
      (capture_held (out _ _ _ ⟨_, _, _, _, hb⟩) _ _ _ _ _ _ cb)
      (capture_held (out _ _ _ ⟨_, _, _, _, hi⟩) _ _ _ _ _ _ ci))) _ _ site h
  · refine ⟨fun site h => hoist_reachedV2 trans B out (operand (by simp)) _ _ site h, ?_, ?_⟩
    · intro kh Γ q m1 run _
      exact lowerV2_stmt (E.statement _ _ _ (.held _ _ _ _ (out _ _ _ ⟨_, _, _, _, run⟩)))
    · intro kh Γ q m1 run xv st2 m2 held
      refine ⟨fun site h => hoist_reachedV2 trans B out (operand (by simp)) _ _ site h, ?_⟩
      intro _ _ _ _ _ _ _ _ site h
      exact hoist_reachedV2 trans B out (E.request _ _ _ (.offset _ _ _ _ (index_atom held)))
        _ _ site h
  · exact ⟨open_ rfl, resume (.element _)⟩
  · exact ⟨open_ rfl, resume .length⟩
  · exact ⟨open_ rfl, resume (.decode _)⟩
  · refine ⟨open_ rfl, ?_⟩
    intro o Γ q m1 run A path _ ws _ L j r copy st2 m2 hc T s st3 m3 h
    obtain ⟨_, _, ho⟩ := prefix_shape _ _ _ _ _ _ _ _ run
    exact lowerV2_stmt (E.statement _ _ _ (.copy T L j r ho
      (elementCopy_shape _ _ _ _ _ _ _ _ _ _ hc) (decodeStmt_mem h)))
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    unfold Conversion.dedicated at dedicated
    split at dedicated
    · exact h₁ _ _ _ rfl rfl
    · exact h₂ _ _ _ _ rfl rfl
    · exact h₃ _ _ rfl rfl
    · exact h₄ _ rfl rfl
    · exact h₅ _ _ rfl rfl
    · exact h₆ _ rfl rfl
    · exact selected rfl
    · cases dedicated

end Solidity.ElabAgree.HoistBuiltinDecreases
