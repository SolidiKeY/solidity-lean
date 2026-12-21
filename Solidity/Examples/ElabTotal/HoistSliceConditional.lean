import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.StmtClosureCongruence
import Solidity.Correctness.Elab.HoistSliceCopyCongruence

/-! Controls for conditional cut agreement of the Hoist slice family: observed
state and memo, exact fresh names, refusals before any callback, and the
failure when a reached decrease is removed. -/
namespace Solidity.Examples.ElabTotal.HoistSliceConditional
open Solidity Semantics ElabAgree ElabAgree.HoistSlice

private def C0 : Contract := { vars := [] }
private abbrev Knot0 := ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0)
private abbrev entry (K : Knot0) (e : RawExpr) := hoistWith C0 (callBodyRec C0 K) e

/-- A described view opens with no prelude; its length reads the call `fin()`. -/
private def view : RawExpr := .call "#sliceDesc" [.name "base", .num 0, .call "fin" []]

private def full : Knot0 := fun i => match i with
  | .hoist (.call "fin" []) => do
    modify fun (Γ, n) => (("kept", .val .uint) :: Γ, n + 7)
    modifyThe CallMemo fun m => {m with starts := ("length", 19) :: m.starts}
    pure ([], .num 5)
  | .hoist (.call "index" []) => pure ([], .binop .add (.num 1) (.num 2))
  | .hoist _ => throw "wrong hoist request"
  | .stmt (.decl (.named "uint") x (some (.binop .add (.num 1) (.num 2)))) => throw ("declared " ++ x)
  | .stmt _ => throw "wrong generated statement"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected call"
private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .stmt _ => 1
  | _ => 0

/- The length callback's context, counter (after the opening's fresh name) and
memo survive the cut. -/
#guard match entry (ElabV2.cut rank 1 full) (.call "#sliceLength" [view]) {funs := []} ([], 3) {} with
  | .ok ((_, ([("kept", .val .uint)], 11)), memo) => memo.starts == [("length", 19)]
  | _ => false

/- Removing the reached decrease changes the result. -/
#guard match entry (ElabV2.cut rank 0 full) (.call "#sliceLength" [view]) {funs := []} ([], 3) {} with
  | .error "" => true
  | _ => false

/- A held index is declared under the fresh name at the counter the index
hoist returned, and cutting that statement refuses; a literal index reaches no
declaration. -/
#guard match entry full (.call "#sliceIndex" [.num 0, .num 9, .call "index" [], .num 9])
    {funs := []} ([], 4) {} with
  | .error msg => msg == "declared " ++ toString (Var.fresh "se" 4)
  | _ => false
#guard match entry (ElabV2.cut rank 1 full) (.call "#sliceIndex" [.num 0, .num 9, .call "index" [], .num 9])
    {funs := []} ([], 4) {} with
  | .error "" => true
  | _ => false
#guard match entry (ElabV2.cut rank 1 full) (.call "#sliceIndex" [.num 0, .num 9, .num 2, .num 9])
    {funs := []} ([], 4) {} with
  | .ok ((_, (_, 4)), _) => true
  | _ => false

/- A copy whose base does not resolve to a calldata array keeps its own
refusal under an empty cut: the generated block is never reached. -/
#guard match entry (ElabV2.cut rank 0 full) (.call "#sliceCopy" [.call "#sliceDesc" [.name "base", .num 0, .num 1]])
    {funs := []} ([], 0) {} with
  | .error msg => msg != ""
  | _ => false

variable (C : Contract) [FreshNames]

/-- A view that does not open reaches no callback in any of the four opening
arms: every knot agrees with its cut at every measure and level, from every
state, with only empty premises. -/
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (a : α) (k : DecodeKnot C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (ix : RawExpr) (rest : List RawExpr) :
    ∀ e ∈ [RawExpr.call "#sliceLength" [.num 0], .call "#sliceAt" [.num 0, ix],
        .call "#sliceDecode" (.num 0 :: rest), .call "#sliceCopy" [.num 0]],
      hoistWith C (callBodyRec C k) e sc st memo =
        hoistWith C (callBodyRec C (ElabV2.cut μ a k)) e sc st memo := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(sliceLength_covered C k sc st memo (.num 0) _ (fun _ _ _ refused => nomatch refused)
      fun _ _ _ refused => nomatch refused).cut_run μ a,
    (sliceAt_covered C k sc st memo (.num 0) ix _ (fun _ _ _ refused => nomatch refused)
      fun _ _ _ refused => nomatch refused).cut_run μ a,
    (sliceDecode_covered C k sc st memo (.num 0) rest _ (fun _ _ _ refused => nomatch refused)
      fun _ _ _ refused => nomatch refused).cut_run μ a,
    (sliceCopy_covered C k sc st memo (.num 0) _ (fun _ _ _ refused => nomatch refused)
      fun _ _ _ _ refused => nomatch refused).cut_run μ a⟩

private def hoistsBelow (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .hoist _ => 0
  | _ => 1

/-- A subscript whose index hoist fails needs neither the declaration, the
length nor the addition to decrease: statements are not below this level. -/
example (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (off len ix past : RawExpr) (err : String)
    (failed : (callBodyRec C k).hoist ix sc st memo = .error err)
    (index_sites : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist ix) sc st memo site →
      ∃ e, site.entry = .hoist e) :
    hoistWith C (callBodyRec C k) (.call "#sliceIndex" [off, len, ix, past]) sc st memo =
      hoistWith C (callBodyRec C (ElabV2.cut hoistsBelow 1 k))
        (.call "#sliceIndex" [off, len, ix, past]) sc st memo :=
  Covered.cut_run hoistsBelow 1
    (sliceIndex_covered C k sc st memo off len ix past _
      (.hoist ix fun site reached => by
        obtain ⟨e, he⟩ := index_sites site reached
        rw [he]
        exact Nat.zero_lt_succ 0)
      (fun _ _ _ _ run => nomatch failed.symm.trans run)
      (fun _ _ _ _ run => nomatch failed.symm.trans run))

/-- A byte index whose base hoist fails needs no decrease for the index or
the shifted byte; only the base hoist's own reached sites are below the level. -/
example (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (b i : RawExpr) (n : Nat) (err : String)
    (failed : (callBodyRec C k).hoist b sc st memo = .error err)
    (base_sites : ∀ site, DecodeReached k (fun K => (callBodyRec C K).hoist b) sc st memo site →
      ∃ e, site.entry = .hoist e) :
    hoistWith C (callBodyRec C k) (.call "#bytesIndex" [b, i, .num n]) sc st memo =
      hoistWith C (callBodyRec C (ElabV2.cut hoistsBelow 1 k))
        (.call "#bytesIndex" [b, i, .num n]) sc st memo :=
  Covered.cut_run hoistsBelow 1
    (bytesIndex_covered C k sc st memo b i n _
      ((Covered.hoist b base_sites).mono fun site ⟨e, he⟩ => by rw [he]; exact Nat.zero_lt_succ 0)
      (fun _ _ _ run => nomatch failed.symm.trans run))

end Solidity.Examples.ElabTotal.HoistSliceConditional
