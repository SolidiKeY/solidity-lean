import Solidity.Syntax.Elab.UncheckedNegationProducerV2
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerNegation

/-! Actual repaired-helper computation, placement and runtime controls. These
reuse the retained cast transport, preserve both temporary slots, and include
the se01 regression. Public hook selection and receipt binding are separate. -/
namespace Solidity.Examples.ElabTotal.UncheckedNegationProducerV2
open Solidity.UncheckedNegationProducerV2

open Solidity.Lowering.V07

/-- Execute the actual repaired helper, place its returned statements, then run
that program. Runtime outcomes retain the whole state and both temporary slots. -/
def runProduced [FreshNames] (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo)
    (target : State C Γ.toNCtx.ctx) (fuel : Nat) :
    Except String (TRes ((Δ : Ctx) × Out C target.H Δ)) := do
  let ((program,_),_) ← placed C rc n d a sc Γ k memo
  pure ((program.2.runF fuel target).map fun out => ⟨program.1,out⟩)

/-- The actual helper and placement reuse the retained cast transport. Width
refusal is still executed; no caller-alias or destination-width premise is added. -/
theorem runProduced_named [FreshNames] (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (d a : String) (n m k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra))
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (hta : Γ.toNCtx.lookupTy (Var.ofName a) = some (.val .int))
    (hia : Γ.toNCtx.idx (Var.ofName a) (.val .int) = .ok ia)
    (htd : Γ.toNCtx.lookupTy (Var.ofName d) = some (.val .int))
    (hid : Γ.toNCtx.idx (Var.ofName d) (.val .int) = .ok id)
    (sc : ElabScope) (memo : CallMemo) (target : State C Γ.toNCtx.ctx)
    (fuel : Nat) (x : Int)
    (hx : (SignedWidthCasts.ty n valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty n valid).hi)
    (read : (Val.simple (.local ia)).evalT target =
      .ok (integerValue (SignedWidthCasts.ty n valid) x hx)) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::
      (toString (Var.fresh "se" j),.val .uint 256)::Γ
    let t := SignedWidthCasts.ty n valid
    let u := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let v := integerValue t (t.wrap (-x)) (t.wrap_mem (-x))
    runProduced C rc n d a sc Γ k memo target fuel = (do
      fitCheck C after .int m (.name y)
      pure (.ok ⟨.val .int::.val .uint::Γ.toNCtx.ctx,
        ⟨((target.setLocal id v).push (t := .val .uint) u).push (t := .val .int) v,
          List.prefix_refl _⟩⟩)) := by
  dsimp only
  rw [runProduced,placed_named_run C rc Γ d a n m k valid ra rd ha hd ia id hta hia htd hid sc memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1))))
  all_goals simp only [bind,Except.bind,pure,Except.pure]
  have transport := Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures_wrapped_run
    (.fresh "se" (start C Γ sc d a k)) (.fresh "se" (start C Γ sc d a k+1))
    id target n valid (.simple (.local ia)) x hx read fuel
  unfold Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures at transport
  rw [transport]
  rfl

/-- Execute the actual corrected raw-resolving helper and its placement. -/
def runRaw [FreshNames] (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String)
    (sc : ElabScope) (Γ : ECtx) (k : Nat) (memo : CallMemo)
    (target : State C Γ.toNCtx.ctx) (fuel : Nat) :
    Except String (TRes ((Δ : Ctx) × Out C target.H Δ)) := do
  let ((program,_),_) ← placedRaw C rc n d a sc Γ k memo
  pure ((program.2.runF fuel target).map fun out => ⟨program.1,out⟩)

/-- The actual helper and placement reuse the retained cast transport. Width
refusal is still executed; no caller-alias or destination-width premise is added. -/
theorem runRaw_named [FreshNames] (C : Contract) (rc : ElabRec C)
    (Γ : ECtx) (d a : String) (n m k : Nat)
    (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat))
    (ia id : Idx Γ.toNCtx.ctx (.val .int))
    (ha : rawFind Γ a = some ⟨.val .int n ra,ia⟩)
    (hd : rawFind Γ d = some ⟨.val .int m rd,id⟩)
    (sc : ElabScope) (memo : CallMemo) (target : State C Γ.toNCtx.ctx)
    (fuel : Nat) (x : Int)
    (hx : (SignedWidthCasts.ty n valid).lo ≤ x ∧ x ≤ (SignedWidthCasts.ty n valid).hi)
    (read : (Val.simple (.local ia)).evalT target =
      .ok (integerValue (SignedWidthCasts.ty n valid) x hx)) :
    let j := start C Γ sc d a k
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::
      (toString (Var.fresh "se" j),.val .uint 256)::Γ
    let t := SignedWidthCasts.ty n valid
    let u := integerValue .u256 (Source.IntTy.u256.wrap x) (Source.IntTy.u256.wrap_mem x)
    let v := integerValue t (t.wrap (-x)) (t.wrap_mem (-x))
    runRaw C rc n d a sc Γ k memo target fuel = (do
      fitCheck C after .int m (.name y)
      pure (.ok ⟨.val .int::.val .uint::Γ.toNCtx.ctx,
        ⟨((target.setLocal id v).push (t := .val .uint) u).push (t := .val .int) v,
          List.prefix_refl _⟩⟩)) := by
  dsimp only
  rw [runRaw,placedRaw_run C rc Γ d a n m k valid ra rd ia id ha hd sc memo]
  cases fitCheck C
    ((toString (Var.fresh "se" (start C Γ sc d a k + 1)),.val .int n)::
      (toString (Var.fresh "se" (start C Γ sc d a k)),.val .uint 256)::Γ)
    .int m (.name (toString (Var.fresh "se" (start C Γ sc d a k + 1))))
  all_goals simp only [bind,Except.bind,pure,Except.pure]
  have transport := Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures_wrapped_run
    (.fresh "se" (start C Γ sc d a k)) (.fresh "se" (start C Γ sc d a k+1))
    id target n valid (.simple (.local ia)) x hx read fuel
  unfold Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.captures at transport
  rw [transport]
  rfl

private def C : Contract := { vars := [] }
private def locals : ECtx := [("z", .val .int 256), ("se01", .val .int 256)]

/-- `unchecked { se01 = -se01; }`: allocation begins above its interpreted
index, so neither of the two cast captures can shadow the destination. -/
theorem collision_reservation : start C locals { funs := [] } "se01" "se01" 0 = 2 := by decide

/-- An already sufficient caller counter is preserved. -/
theorem high_counter : start C locals { funs := [] } "se01" "se01" 17 = 17 :=
  Nat.le_antisymm (by decide) (counter_le_start C locals { funs := [] } "se01" "se01" 17)

/-- The historical collision remains real; no caller interpretation changed. -/
theorem old_collision : Var.ofName "se01" = Var.ofName "se1" := rfl

/-- Both proposed capture identities avoid the collision's destination. -/
theorem selected_names :
    Var.fresh "se" 2 ≠ Var.ofName "se01" ∧
    Var.fresh "se" 3 ≠ Var.ofName "se01" := by decide

/-- The actual assignment helper refuses an implicit int16-to-int8 narrowing. -/
theorem width_refusal (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    ∃ e, elabStmt1With C rc (.assign (.name "d") (.name "r")) sc
      ([("d", .val .int 8), ("r", .val .int 16)], 7) memo = .error e := by
  rw [name_assignment_run C [("d", .val .int 8), ("r", .val .int 16)] "d" "r"
    .int .int .int 8 16 7 [] [] (by decide) (by decide) .here
    (by decide) (by rfl) rc sc memo]
  exact ⟨_, rfl⟩

private def regular : ECtx := [("z",.val .int 8),("a",.val .int 8)]
private def initial (x : Int) (hx : PrimTy.int.inRange x = true) :
    State C [.val .int,.val .int] :=
  ((State.init C).push (t := .val .int) ⟨x,hx⟩).push (t := .val .int) ⟨0,by decide⟩
private def finished (target : State C [.val .int,.val .int])
    (out : Idx [.val .int,.val .int] (.val .int))
    (u : PrimTy.uint.Denote) (v : PrimTy.int.Denote) : (Δ : Ctx) × Out C target.H Δ :=
  ⟨[.val .int,.val .uint,.val .int,.val .int],
    ⟨((target.setLocal out v).push (t := .val .uint) u).push (t := .val .int) v,
      List.prefix_refl _⟩⟩

/-- `unchecked { z = -a; }`, int8: actual repaired production, placement and
execution update z to -7 and retain both generated values. -/
theorem ordinary_state (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 8 "z" "a" {funs := []} regular 0 {} (initial 7 (by decide)) fuel =
      .ok (.ok (finished (initial 7 (by decide)) .here ⟨7,by decide⟩ ⟨-7,by decide⟩)) := by
  have result := runProduced_named C rc regular "z" "a" 8 8 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) .here
    (by decide) rfl (by decide) rfl {funs := []} {} (initial 7 (by decide)) fuel
    7 (by decide) rfl
  exact result

/-- `unchecked { z = -a; }`, int8 minimum: the actual helper wraps -(-128)
back to -128 and retains the unsigned word representation. -/
theorem minimum_state (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 8 "z" "a" {funs := []} regular 0 {} (initial (-128) (by decide)) fuel =
      .ok (.ok (finished (initial (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808,by decide⟩
        ⟨-128,by decide⟩)) := by
  have result := runProduced_named C rc regular "z" "a" 8 8 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) .here
    (by decide) rfl (by decide) rfl {funs := []} {} (initial (-128) (by decide)) fuel
    (-128) (by decide) rfl
  have u : Source.IntTy.u256.wrap (-128) = 115792089237316195423570985008687907853269984665640564039457584007913129639808 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (128) = -128 := by decide +kernel
  simpa only [u,v] using result

/-- `unchecked { a = -a; }`: the actual helper reads the old operand and
writes its existing slot, leaving z unchanged. -/
theorem self_alias_state (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 8 "a" "a" {funs := []} regular 0 {} (initial 7 (by decide)) fuel =
      .ok (.ok (finished (initial 7 (by decide)) (.there .here) ⟨7,by decide⟩ ⟨-7,by decide⟩)) := by
  have result := runProduced_named C rc regular "a" "a" 8 8 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) (.there .here)
    (by decide) rfl (by decide) rfl {funs := []} {} (initial 7 (by decide)) fuel
    7 (by decide) rfl
  have u : Source.IntTy.u256.wrap (7) = 7 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (-7) = -7 := by decide +kernel
  simpa only [u,v] using result

/-- `unchecked { se01 = -se01; }`: actual repaired production updates the
caller slot to -7; generated se2/se3 cannot redirect that write to se1. -/
theorem collision_state (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 256 "se01" "se01" {funs := []} locals 0 {} (initial 7 (by decide)) fuel =
      .ok (.ok (finished (initial 7 (by decide)) (.there .here) ⟨7,by decide⟩ ⟨-7,by decide⟩)) := by
  have result := runProduced_named C rc locals "se01" "se01" 256 256 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) (.there .here)
    (by decide) rfl (by decide) rfl {funs := []} {} (initial 7 (by decide)) fuel
    7 (by decide) rfl
  have u : Source.IntTy.u256.wrap (7) = 7 := by decide +kernel
  have v : (SignedWidthCasts.ty 256 (by decide)).wrap (-7) = -7 := by decide +kernel
  simpa only [u,v] using result

/-- An int8 operand assigned to int16 still negates at int8 width: its minimum
remains -128, rather than becoming +128 at the destination width. -/
theorem widening_minimum_state (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 8 "z" "a" {funs := []}
      [("z",.val .int 16),("a",.val .int 8)] 0 {} (initial (-128) (by decide)) fuel =
      .ok (.ok (finished (initial (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808,by decide⟩
        ⟨-128,by decide⟩)) := by
  have result := runProduced_named C rc [("z",.val .int 16),("a",.val .int 8)] "z" "a" 8 16 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) .here
    (by decide) rfl (by decide) rfl {funs := []} {} (initial (-128) (by decide)) fuel
    (-128) (by decide) rfl
  have u : Source.IntTy.u256.wrap (-128) = 115792089237316195423570985008687907853269984665640564039457584007913129639808 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (128) = -128 := by decide +kernel
  simpa only [u,v] using result

/-- The collision caller is selected using its actual operand width, even
though its parsed identity aliases the old producer's generated se1. -/
theorem collision_hook (fallback : RawStmt → ElabM (SProg C × RawStmt))
    (k : Nat) (memo : CallMemo) :
    hoistAt C fallback (.assign (.name "se01") (.unop .neg (.name "se01")))
      (.assign (.name "se01") (.call "int"
        [.binop .subW (.num 0) (.call "uint" [.name "se01"])]))
      {funs := [], unchecked := true} (locals,k) memo =
      hoistPrefix C 256 "se01" "se01" {funs := [], unchecked := true} (locals,k) memo := by
  exact hoistAt_generated C fallback {funs := [], unchecked := true} locals "se01" "se01" 256 k memo rfl (by decide)

/-- The selected prefix's primitive continuation emits the repaired computation
exactly once; it is not an independently constructed program. -/
theorem collision_completion (rc : ElabRec C) :
    produce C rc 256 "se01" "se01" = (do
      let (P,s) ← hoistPrefix C 256 "se01" "se01"
      let Q ← elabStmt1With C rc s
      pure (P++Q)) := produce_hoistPrefix C rc 256 "se01" "se01"

/-- Checked callers retain the original callback and all of its effects. -/
theorem checked_fallback (fallback : RawStmt → ElabM (SProg C × RawStmt))
    (normalized : RawStmt) (k : Nat) (memo : CallMemo) :
    hoistAt C fallback (.assign (.name "se01") (.unop .neg (.name "se01")))
      normalized {funs := [], unchecked := false} (locals,k) memo =
      fallback normalized {funs := [], unchecked := false} (locals,k) memo := by
  rw [hoistAt_run]
  rfl

/-- Installing the hook preserves the caller's final elaboration callback. -/
theorem preserved_continuation (rc : ElabRec C) (origin : RawStmt) :
    (withHook C rc origin).elabStmt1 = rc.elabStmt1 := withHook_final C rc origin

/-- A non-negating assignment retains the entire existing statement body,
including arbitrary callback effects and errors. -/
theorem ordinary_hook_fallback (rc : ElabRec C) :
    statementHook C rc (.assign (.name "z") (.num 1)) =
      elabStmtPWith C rc (.assign (.name "z") (.num 1)) := rfl

private def callerAliases : ECtx :=
  [("z",.val .int 256),("se1",.val .int 256),("se01",.val .int 256)]
private def aliasState : State C [.val .int,.val .int,.val .int] :=
  (((State.init C).push (t := .val .int) ⟨7,by decide⟩).push
    (t := .val .int) ⟨5,by decide⟩).push (t := .val .int) ⟨0,by decide⟩

/-- R1: Source resolves the original spelling to caller slot two. -/
theorem caller_alias_source (E : Source.Env) (scope : Option String) :
    E.resolve (callerAliases.map Prod.fst) scope "se01" = some (.loc 2) := rfl

/-- R1 regression, deliberately retaining the candidate's defect: the actual
helper writes -5 to caller slot one and leaves the se01 slot holding 7.
Fresh capture reservation alone does not repair original caller aliasing. -/
theorem caller_alias_candidate (rc : ElabRec C) (fuel : Nat) :
    runProduced C rc 256 "se01" "se01" {funs := []} callerAliases 0 {} aliasState fuel =
      .ok (.ok ⟨[.val .int,.val .uint,.val .int,.val .int,.val .int],
        ⟨((aliasState.setLocal (.there .here) ⟨-5,by decide⟩).push
          (t := .val .uint) ⟨5,by decide⟩).push (t := .val .int) ⟨-5,by decide⟩,
          List.prefix_refl _⟩⟩) := by
  have result := runProduced_named C rc callerAliases "se01" "se01" 256 256 0 (by decide)
    [] [] (by decide) (by decide) (.there .here) (.there .here)
    (by decide) rfl (by decide) rfl {funs := []} {} aliasState fuel 5 (by decide) rfl
  have u : Source.IntTy.u256.wrap (5) = 5 := by decide +kernel
  have v : (SignedWidthCasts.ty 256 (by decide)).wrap (-5) = -5 := by decide +kernel
  simpa only [u,v] using result

/-- Every existing raw binding supplies a typed physical index at Source's
position, even for shadowing, metadata or interpreted-name aliases. -/
theorem raw_binding_resolves [FreshNames] (Γ : ECtx) (a : String) (t : LocalTy)
    (found : Semantics.lookupBy a Γ = some t) :
    ∃ i, rawFind Γ a = some ⟨t,i⟩ ∧ some i.toNat = (Γ.map Prod.fst).idxOf? a := by
  obtain ⟨i,hi⟩ := rawFind_exists Γ a t found
  exact ⟨i,hi,by simpa only [hi,Option.map_some] using rawFind_position Γ a⟩

/-- R1 repair: the actual new helper reads 7 and writes -7 to the third caller
slot, preserving se1=5 and both capture slots, for arbitrary callback and fuel. -/
theorem caller_alias_repaired (rc : ElabRec C) (fuel : Nat) :
    runRaw C rc 256 "se01" "se01" {funs := []} callerAliases 0 {} aliasState fuel =
      .ok (.ok ⟨[.val .int,.val .uint,.val .int,.val .int,.val .int],
        ⟨((aliasState.setLocal (.there (.there .here)) ⟨-7,by decide⟩).push
          (t := .val .uint) ⟨7,by decide⟩).push (t := .val .int) ⟨-7,by decide⟩,
          List.prefix_refl _⟩⟩) := by
  have result := runRaw_named C rc callerAliases "se01" "se01" 256 256 0 (by decide)
    [] [] (.there (.there .here)) (.there (.there .here)) rfl rfl
    {funs := []} {} aliasState fuel 7 (by decide) rfl
  have u : Source.IntTy.u256.wrap (7) = 7 := by decide +kernel
  have v : (SignedWidthCasts.ty 256 (by decide)).wrap (-7) = -7 := by decide +kernel
  simpa only [u,v] using result

/-- `unchecked { z = -a; }`, int8: actual repaired production, placement and
execution update z to -7 and retain both generated values. -/
theorem raw_ordinary_state (rc : ElabRec C) (fuel : Nat) :
    runRaw C rc 8 "z" "a" {funs := []} regular 0 {} (initial 7 (by decide)) fuel =
      .ok (.ok (finished (initial 7 (by decide)) .here ⟨7,by decide⟩ ⟨-7,by decide⟩)) := by
  have result := runRaw_named C rc regular "z" "a" 8 8 0 (by decide)
    [] [] (.there .here) .here rfl rfl {funs := []} {} (initial 7 (by decide)) fuel
    7 (by decide) rfl
  exact result

/-- `unchecked { z = -a; }`, int8 minimum: the actual helper wraps -(-128)
back to -128 and retains the unsigned word representation. -/
theorem raw_minimum_state (rc : ElabRec C) (fuel : Nat) :
    runRaw C rc 8 "z" "a" {funs := []} regular 0 {} (initial (-128) (by decide)) fuel =
      .ok (.ok (finished (initial (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808,by decide⟩
        ⟨-128,by decide⟩)) := by
  have result := runRaw_named C rc regular "z" "a" 8 8 0 (by decide)
    [] [] (.there .here) .here rfl rfl {funs := []} {} (initial (-128) (by decide)) fuel
    (-128) (by decide) rfl
  have u : Source.IntTy.u256.wrap (-128) = 115792089237316195423570985008687907853269984665640564039457584007913129639808 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (128) = -128 := by decide +kernel
  simpa only [u,v] using result

/-- `unchecked { a = -a; }`: the actual helper reads the old operand and
writes its existing slot, leaving z unchanged. -/
theorem raw_self_alias_state (rc : ElabRec C) (fuel : Nat) :
    runRaw C rc 8 "a" "a" {funs := []} regular 0 {} (initial 7 (by decide)) fuel =
      .ok (.ok (finished (initial 7 (by decide)) (.there .here) ⟨7,by decide⟩ ⟨-7,by decide⟩)) := by
  have result := runRaw_named C rc regular "a" "a" 8 8 0 (by decide)
    [] [] (.there .here) (.there .here) rfl rfl {funs := []} {} (initial 7 (by decide)) fuel
    7 (by decide) rfl
  have u : Source.IntTy.u256.wrap (7) = 7 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (-7) = -7 := by decide +kernel
  simpa only [u,v] using result


/- The consumer-supplied Source regression is retained alongside the actual
raw-helper result, without claiming their complete simulation relation. -/
/-- An int8 operand assigned to int16 still negates at int8 width: its minimum
remains -128, rather than becoming +128 at the destination width. -/
theorem raw_widening_minimum_state (rc : ElabRec C) (fuel : Nat) :
    runRaw C rc 8 "z" "a" {funs := []}
      [("z",.val .int 16),("a",.val .int 8)] 0 {} (initial (-128) (by decide)) fuel =
      .ok (.ok (finished (initial (-128) (by decide)) .here
        ⟨115792089237316195423570985008687907853269984665640564039457584007913129639808,by decide⟩
        ⟨-128,by decide⟩)) := by
  have result := runRaw_named C rc [("z",.val .int 16),("a",.val .int 8)] "z" "a" 8 16 0 (by decide)
    [] [] (.there .here) .here rfl rfl {funs := []} {} (initial (-128) (by decide)) fuel
    (-128) (by decide) rfl
  have u : Source.IntTy.u256.wrap (-128) = 115792089237316195423570985008687907853269984665640564039457584007913129639808 := by decide +kernel
  have v : (SignedWidthCasts.ty 8 (by decide)).wrap (128) = -128 := by decide +kernel
  simpa only [u,v] using result

namespace SourceComparison
private def names : ECtx := [("z", .val .int 256), ("se1", .val .int 256), ("se01", .val .int 256)]
private def full := Solidity.Lowering.V07.SignedWidthCasts.ty 256 (by decide)
example : (Correctness.Lowering.Total.Decode.locals names).isSome = true := rfl
example : Semantics.lookupBy "se01" [("z",0), ("se1",1), ("se01",2)] = some (2 : Nat) := rfl
example : names.toNCtx.idx (Var.ofName "se01") (.val .int) = .ok (.there .here) := rfl
example : names.toNCtx.idx (Var.ofName "se1") (.val .int) = .ok (.there .here) := rfl
private def actualSourceTyping (Q : Source.Ctx) :=
  Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.sourceTyping Q
    [("z", .int full), ("se1", .int full), ("se01", .int full)]
    256 (by decide) "se01" "se01" 2 2 rfl rfl rfl rfl
#print axioms actualSourceTyping
private def sourceStart {E : Source.Env} (st : Source.St E) :
    Source.EMState E [.int full, .int full, .int full] :=
  (.cons (.int 0 (by decide)) (.cons (.int 5 (by decide))
    (.cons (.int 7 (by decide)) .nil)), st)

/-- The actual Source typing of se01 = -se01 writes only the third original
slot, for every sufficient fuel and arbitrary complete Source state/context. -/
theorem caller_alias_source_run (Q : Source.Ctx) (G : Source.Glob Q.env)
    (F : Source.Fr) (k nps : Nat) (ph : Option (Source.Ph Q.env))
    (st : Source.St Q.env) :
    (Source.execS G F (k + 8) nps ph (actualSourceTyping Q).toR
      (sourceStart st).1).run (.nil, st) =
      (.ok (.normal (.cons (.int 0 (by decide)) (.cons (.int 5 (by decide))
        (.cons (.int (-7) (by decide)) .nil)))), (.nil, st)) := by
  exact Correctness.Lowering.Sim.UncheckedV2.negation_source G F k nps ph
    (sourceStart st) 256 (by decide) (.there (.there .here)) (.there (.there .here))
    (.inl (Correctness.Lowering.Sim.UncheckedV2.ProducerNegation.integer_identity Q.env _))
    7 (by decide) rfl
#print axioms caller_alias_source_run
end SourceComparison

end Solidity.Examples.ElabTotal.UncheckedNegationProducerV2

#print axioms Solidity.Examples.ElabTotal.UncheckedNegationProducerV2.runProduced_named

#print axioms Solidity.Examples.ElabTotal.UncheckedNegationProducerV2.runRaw_named
#print axioms Solidity.Examples.ElabTotal.UncheckedNegationProducerV2.caller_alias_repaired
