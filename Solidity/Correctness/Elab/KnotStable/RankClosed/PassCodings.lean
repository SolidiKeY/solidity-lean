import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-!
# Preprocessing passes and counts of calls

A sum over all calls (`LoopCodings.calls`), which would be the natural count, is **not** kept, because
the passes copy subexpressions:

* `orderNamed_raises_sum`: `orderNamed` looks an argument up once per parameter, so a contract that
  repeats a parameter name makes a sum rise. This needs no premise.
* `fnPure_raises_sum`: `fnPure` writes the function value of `h.selector` twice. The witness
  `(abi.encode().length == 0 ? this.g : this.g).selector` is ordinary Solidity. It has one premise, that
  the opaque `canonFnTy` keeps the type `function()`; that is evaluated and not proved.

The correction leaves the set of counted names and changes how calls add up: `OutputCodings.count u e`
is the most that nested calls cost along one path of `e`, for an arbitrary charge `u` on names. A call
adds its charge to the largest count of an argument, so a copy beside the original costs nothing.

`PassNames u` lists the names that the passes write, which must be free. Then a pass that succeeds
never raises the count, at every contract, reader and scope: `orderNamed_count` (which needs no
condition) and `fnPure_count`.

Not treated here: `bytesPure`, `narrowPure`, statements, and which names meet `PassNames`. No
potential is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassCodings
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open OutputCodings (callWeights count)
open LoopCodings (calls callsList)
open ElabNarrowBounds (Obs obs_pure obs_bind obs_any)
open Correctness.Lowering.Total.FunctionTypeParserLaws (fnParts?_fnTyStr)

/-- The largest count in a list. -/
abbrev counts (u : String → Nat) : List RawExpr → Nat := exprPotentials (callWeights u)

/-- What the passes need of the names that `u` charges. -/
structure PassNames (u : String → Nat) : Prop where
  /-- `bytesPure` and `narrowPure` write casts `uintN(…)` and `intN(…)`; for simplicity the
  condition is on every primitive type, `bool` included, and every width. -/
  cast : ∀ p n, u (tyName p n) = 0
  /-- `fnPure` writes an external function value that is encoded as `bytes24(…)`. This is a case
  of `convert`, stated apart because `bytesTy?` does not reduce in the kernel. -/
  bytes24 : u "bytes24" = 0
  /-- `fnPure` converts an argument of `abi.encodeCall` to its parameter's type `T(…)`. -/
  convert : ∀ T, (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address" → u T = 0
  /-- `bytesPure` writes `bytes(…)` below a byte prefix. -/
  bytes : u "bytes" = 0
  /-- `bytesPure` reads `b[i]` of a `bytesN`, at an index that is no literal, by `#bytesIndex`. -/
  index : u bytesIndexName = 0
  /-- `bytesPure` hashes the key of a mapping from byte strings. -/
  key : u "keccak256" = 0
  /-- `bytesPure` marks a `bytesN` that an encoder reads. -/
  mark : ∀ n, u (abiBytesMark n) = 0
  /-- `bytesPure` replaces `bytesN(b)`, for a byte string `b`, by a prefix of `b`. -/
  pre : ∀ n : Nat, u ("#bytesPrefix" ++ toString n) = 0

variable {u : String → Nat} {C : Contract}

/-! ## Outcomes of a pass -/

private theorem obs_throw {α : Type} {err : String} {Q : α → Prop} :
    Obs (throw err : Except String α) Q := fun _ h => nomatch h
private theorem obs_throw_bind {α β : Type} {err : String} {f : α → Except String β}
    {Q : β → Prop} : Obs ((throw err : Except String α) >>= f) Q := fun _ h => nomatch h

private theorem obs_join {α : Type} {J : PUnit → Except String α}
    {F : (PUnit → Except String α) → Except String α} {Q : α → Prop}
    (hJ : ∀ v, Obs (J v) Q) (hF : ∀ j, (∀ v, Obs (j v) Q) → Obs (F j) Q) :
    Obs (have j := J; F j) Q := hF J hJ
private theorem obs_have {α β : Type} {v : α} {F : α → Except String β} {Q : β → Prop}
    (h : Obs (F v) Q) : Obs (have x := v; F x) Q := h

open Lean Elab Tactic Meta in
/-- Prove a continuation that several branches share once, and use that at each branch. -/
local elab "join_step" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Obs 3 do throwError "no run"
  let run := goal.appFn!.appArg!.consumeMData
  if run.isLet then
    evalTactic (← `(tactic| first
      | with_reducible refine obs_join (fun _ => ?_) (fun _ _ => ?_)
      | with_reducible refine obs_have ?_))
  else
    unless run.isApp && run.getAppFn.isFVar do throwError "no continuation"
    for fact in ← getLCtx do
      if let .forallE _ _ body _ ← instantiateMVars fact.type then
        if body.isAppOfArity ``Obs 3 && body.appFn!.appArg!.getAppFn == run.getAppFn then
          (← getMainGoal).assign (mkApp fact.toExpr run.appArg!)
          return ← replaceMainGoal []
    throwError "no fact"

private theorem obs_mapM {α : Type} {F : α → Except String RawExpr} {as : List α} {n : Nat}
    (h : ∀ a ∈ as, Obs (F a) (count u · ≤ n)) :
    Obs (as.mapM F) (counts u · ≤ n) := by
  induction as with
  | nil => exact obs_pure (Nat.zero_le _)
  | cons a as ih =>
    rw [List.mapM_cons]
    exact obs_bind (h a (by simp)) fun b hb => obs_bind (ih fun a ha => h a (by simp [ha]))
      fun bs hs => obs_pure (Nat.max_le.mpr ⟨hb, hs⟩)

/-- The count of each node: a call's own charge, and the largest of its parts. -/
private theorem count_node : (∀ n, count u (.num n) = 0) ∧ (∀ x, count u (.name x) = 0) ∧
    (∀ b, count u (.bool b) = 0) ∧ (∀ k, count u (.env k) = 0) ∧
    (∀ a f, count u (.field a f) = count u a) ∧ (∀ op a, count u (.unop op a) = count u a) ∧
    (∀ op a, count u (.incDec op a) = count u a) ∧ (∀ T a, count u (.newArr T a) = count u a) ∧
    (∀ a b, count u (.index a b) = max (count u a) (count u b)) ∧
    (∀ op a b, count u (.binop op a b) = max (count u a) (count u b)) ∧
    (∀ a b, count u (.assign a b) = max (count u a) (count u b)) ∧
    (∀ op a b, count u (.opAssign op a b) = max (count u a) (count u b)) ∧
    (∀ a b c, count u (.ternary a b c) = max (count u a) (max (count u b) (count u c))) ∧
    (∀ op a b c, count u (.modular op a b c) = max (count u a) (max (count u b) (count u c))) ∧
    (∀ f as, count u (.call f as) = u f + counts u as) ∧
    (∀ f ns as, count u (.named f ns as) = u f + counts u as) ∧
    (∀ as, count u (.tuple as) = counts u as) ∧ counts u [] = 0 ∧
    ∀ a as, counts u (a :: as) = max (count u a) (counts u as) := by
  simp only [count, counts, exprPotential, exprPotentials, callWeights, Nat.zero_add, implies_true, and_self]

private theorem uint_free (N : PassNames u) : u "uint" = 0 := N.cast .uint 256
private theorem int_free (N : PassNames u) : u "int" = 0 := N.cast .int 256
private theorem uint8_free (N : PassNames u) : u "uint8" = 0 := N.cast .uint 8

/-- Read the counts in the goal and in the hypotheses, and compare maxima. -/
local macro "compare" : tactic => `(tactic| (simp only [count_node, Nat.max_zero] at *; omega))

/-- Compare the counts of a returned expression and the input; the names that `N` lists are free. -/
local macro "leaf " N:ident : tactic => `(tactic|
  (simp only [count_node, Nat.max_zero, Nat.zero_max, Nat.zero_add, ($N).cast, ($N).bytes24,
     ($N).bytes, ($N).index, ($N).key, ($N).mark, uint_free $N, int_free $N, uint8_free $N]
   omega))

/-- Walk a pass: finish with a listed fact, bind one, or forget the stage. -/
local syntax "walk " ident " with " term,* : tactic
local macro_rules
  | `(tactic| walk $N with $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact obs_throw_bind
    | (first | fail $[| with_reducible exact $(hs.getElems)]*)
    | (first | fail $[| (with_reducible refine obs_bind $(hs.getElems) ?_; intro _ _)]*)
    | (with_reducible apply obs_pure; repeat' split
       all_goals first
         | leaf $N
         | omega
         | (cases ‹RawExpr.binop _ _ _ = RawExpr.binop _ _ _›; leaf $N)
         | (simp only [count_node, Nat.max_zero] at *; leaf $N)
         | (simp only [count_node, Nat.max_zero] at *; omega))
    | join_step
    | simp -zeta only [pure_bind]
    | split
    | (with_reducible apply obs_any; intro _))

/-! ## `orderNamed` -/

/-- **`orderNamed` never raises the count**, whichever names it charges. -/
theorem orderNamed_count (funs : List (Name × FunDecl)) (e out : RawExpr)
    (h : e.orderNamed funs = .ok out) : count u out ≤ count u e :=
  orderNamed_potential _ (Nat.le_refl _) (fun _ _ _ => Nat.zero_le _) funs e out h

section Passes
variable [FreshNames] {Γ : ECtx}

/-- `F` does not raise the count of `e`. -/
private abbrev Keeps (u : String → Nat) (F : RawExpr → Except String RawExpr) (e : RawExpr) : Prop :=
  Obs (F e) (count u · ≤ count u e)

omit [FreshNames] in
/-- A member of a list counts no more than the list. -/
private theorem member_le {a : RawExpr} {as : List RawExpr} (h : a ∈ as) :
    count u a ≤ counts u as := argument_le _ h

omit [FreshNames] in
private theorem keeps_list {F : RawExpr → Except String RawExpr} {as : List RawExpr}
    (h : ∀ a ∈ as, Keeps u F a) : Obs (as.mapM F) (counts u · ≤ counts u as) :=
  obs_mapM fun a ha b hb => Nat.le_trans (h a ha b hb) (member_le ha)

/-- A pass keeps the atoms, by its equations `h`. -/
local macro "atoms " h:term : tactic => `(tactic|
  (have ⟨num, name, bool, env⟩ := $h
   unfold Keeps
   first | rw [num] | rw [name] | rw [bool] | rw [env]
   exact obs_pure (Nat.le_refl _)))

/-! ## `fnPure` -/

private theorem extMember_count {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) : count u r ≤ count u e := by
  unfold extMember? extRecv? at h
  repeat' split at h
  all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; compare

/-- The receiver of an external member is rewritten in the member's place. -/
private theorem fn_member {e e' r : RawExpr} {g : String}
    (ih : ∀ a, a.nodes < e.nodes → Keeps u (fnPure C Γ) a) (hs : e'.nodes ≤ e.nodes)
    (hm : extMember? C Γ e' = some (r, g)) : Obs (fnPure C Γ r) (count u · ≤ count u e') :=
  fun b hb => Nat.le_trans (ih r (Nat.lt_of_lt_of_le (extMember?_nodes hm) hs) b hb) (extMember_count hm)

variable (N : PassNames u)
include N

omit N in
private theorem fn_field (_N : PassNames u) (e : RawExpr) (m : String)
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → Keeps u (fnPure C Γ) a) :
    Keeps u (fnPure C Γ) (.field e m) := by
  have own := ih e (by simp only [RawExpr.nodes]; omega)
  unfold Keeps
  rw [fnPure_field_old]
  walk _N with own, fn_member (e' := e) ih (by simp only [RawExpr.nodes]; omega) (by assumption),
    fn_member (e' := .field e m) ih (Nat.le_refl _) (by assumption)

/-- One argument of `abi.encodeCall`: converted, rewritten, and marked if it is a function. -/
private theorem fn_argument (T : String) (a : RawExpr)
    (ih : ∀ b, b.nodes ≤ 1 + a.nodes → Keeps u (fnPure C Γ) b) :
    Obs (do
      let a ← encodeCallArg C Γ T a
      let lowered ← fnPure C Γ a
      if ((rawFnTyOfExpr? C Γ a).bind fnParts?).any (fun (x : List String × List String × Bool) => x.2.2) then
        return RawExpr.call "bytes24" [lowered]
      return lowered) (count u · ≤ count u a) := by
  refine obs_bind (P := fun b => b.nodes ≤ 1 + a.nodes ∧ count u b ≤ count u a) (fun b run => ?_)
    fun b hb => ?_
  · rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, prim⟩
    · exact ⟨by omega, Nat.le_refl _⟩
    · have := N.convert T prim
      exact ⟨by simp only [RawExpr.nodes, RawExpr.nodesList]; omega, by compare⟩
  · have := hb.2
    walk N with ih b hb.1

private theorem fn_encodeCall (f : String) (h : RawExpr) (as : List RawExpr)
    (hf : (f == "abi.encodeCall") = true)
    (ih : ∀ a, a.nodes < (RawExpr.call f (h :: as)).nodes → Keeps u (fnPure C Γ) a) :
    Keeps u (fnPure C Γ) (.call f (h :: as)) := by
  unfold Keeps
  rw [fnPure_encodeCall C Γ f h as hf]
  extract_lets finish
  have pos := RawExpr.nodes_pos h
  have inside : h.nodes < (RawExpr.call f (h :: as)).nodes := by
    simp only [RawExpr.nodes, RawExpr.nodesList]; omega
  have rest (h' : RawExpr) (hh : count u h' ≤ count u h) :
      Obs (finish h') (count u · ≤ count u (.call f (h :: as))) := by
    dsimp -zeta only [finish]
    split
    · rename_i t
      extract_lets actual
      split
      · extract_lets emit
        have last (v : PUnit) : Obs (emit v) (count u · ≤ count u (.call f [h, t])) := by
          dsimp only [emit]
          refine obs_bind (obs_mapM (u := u) (n := count u t) fun p hp => ?_) fun bs hs =>
            obs_pure (by compare)
          have mem : p.2 ∈ actual := (List.of_mem_zip hp).2
          have small := encodeCallActual_nodes mem
          have low : count u p.2 ≤ count u t := by
            dsimp only [actual] at mem
            split at mem
            · have := member_le (u := u) mem; compare
            · cases List.mem_singleton.1 mem; exact Nat.le_refl _
          exact fun b hb => Nat.le_trans (fn_argument N p.1 p.2 (fun b hb => ih b (by
            simp only [RawExpr.nodes, RawExpr.nodesList]; omega)) b hb) low
        clear_value emit
        walk N with last _
      · exact obs_throw
    · exact obs_throw
  clear_value finish
  split
  · exact obs_bind (fn_member ih (Nat.le_of_lt inside) (by assumption)) fun b hb =>
      rest _ (by compare)
  · exact obs_bind (ih h inside) rest

private theorem fn_encode (f : String) (h : RawExpr) (as : List RawExpr)
    (hf : ¬(f == "abi.encodeCall") = true)
    (hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true)
    (own : ∀ a ∈ h :: as, Keeps u (fnPure C Γ) a) : Keeps u (fnPure C Γ) (.call f (h :: as)) := by
  unfold Keeps
  rw [fnPure_encodeBuiltin C Γ f h as hf hb]
  refine obs_bind (keeps_list (u := u) fun a ha => ?_) fun bs hs => obs_pure (by compare)
  have one := own a ha
  unfold Keeps
  clear own
  dsimp only
  walk N with one

omit N in
private theorem fn_callValue (f : String) (h : RawExpr) (as : List RawExpr)
    (hf : ¬(f == "abi.encodeCall") = true)
    (hb : ¬(encodeBuiltin f && (lookupBy f C.funs).isNone) = true) (hv : (f == callValueName) = true)
    (head : Keeps u (fnPure C Γ) h) (tail : Obs (as.mapM (fnPure C Γ)) (counts u · ≤ counts u as))
    (member : ∀ r g, extMember? C Γ h = some (r, g) → Obs (fnPure C Γ r) (count u · ≤ count u h)) :
    Keeps u (fnPure C Γ) (.call f (h :: as)) := by
  unfold Keeps
  rw [fnPure_callValue C Γ f h as hf hb hv]
  dsimp only
  walk N with head, tail, member _ _ (by assumption)

private theorem fn_call (f : String) (as : List RawExpr)
    (ih : ∀ a, a.nodes < (RawExpr.call f as).nodes → Keeps u (fnPure C Γ) a) :
    Keeps u (fnPure C Γ) (.call f as) := by
  have own (a : RawExpr) (ha : a ∈ as) := ih a (by
    have := RawExpr.nodes_lt_of_mem ha; simp only [RawExpr.nodes]; omega)
  cases as with
  | nil => unfold Keeps; rw [fnPure_call_nil]; exact obs_pure (Nat.le_refl _)
  | cons h as =>
    by_cases hf : (f == "abi.encodeCall") = true
    · exact fn_encodeCall N f h as hf ih
    by_cases hb : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
    · exact fn_encode N f h as hf hb own
    have tail := keeps_list fun a ha => own a (List.mem_cons_of_mem _ ha)
    have head := own h List.mem_cons_self
    by_cases hv : (f == callValueName) = true
    · exact fn_callValue f h as hf hb hv head tail fun r g => fn_member ih
        (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
    · unfold Keeps
      rw [fnPure_call_cons C Γ f h as hf hb hv]
      walk N with head, tail

private theorem fnPure_keeps (e : RawExpr) : Keeps u (fnPure C Γ) e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) : Keeps u (fnPure C Γ) a := fnPure_keeps a
  have list (as : List RawExpr) (hs : RawExpr.nodesList as < e.nodes) := keeps_list (u := u)
    fun a ha => ih a (Nat.lt_of_le_of_lt (RawExpr.nodes_lt_of_mem ha) hs)
  cases e with
  | num | name | bool | env => atoms fnPure_other C Γ
  | field a m => exact fn_field N a m ih
  | call f as => exact fn_call N f as ih
  | _ =>
    simp only [RawExpr.nodes] at ih list
    unfold Keeps
    first
    | rw [fnPure_index] | rw [fnPure_binop] | rw [fnPure_unop] | rw [fnPure_incDec]
    | rw [fnPure_newArr] | rw [fnPure_ternary] | rw [fnPure_modular] | rw [fnPure_assign]
    | rw [fnPure_opAssign] | rw [fnPure_named] | rw [fnPure_tuple]
    all_goals walk N with ih _ (by omega), list _ (by omega)
termination_by e.nodes

/-- **`fnPure` never raises the count.** -/
theorem fnPure_count (e out : RawExpr) (h : fnPure C Γ e = .ok out) : count u out ≤ count u e :=
  fnPure_keeps N e out h

end Passes

/-! ## A sum over all calls rises -/

/-- `contract C { function g() public {} }`. -/
private def one : Contract := { vars := [], funs := [("g", { params := [], body := [] })] }
/-- `abi.encode().length == 0 ? this.g : this.g`. -/
private def picked : RawExpr :=
  .ternary (.binop .eqB (.field (.call "abi.encode" []) "length") (.num 0))
    (.field (.name "this") "g") (.field (.name "this") "g")

private theorem picked_type [FreshNames] (canon : canonFnTy [] (fnTyStr [] [] false) = fnTyStr [] [] false) :
    ∃ ty, fnTyOfExpr one [] picked = some ty ∧ fnParts? ty = some ([], [], true) :=
  have parts (ext : Bool) : fnParts? (fnTyStr [] [] ext) = some ([], [], ext) :=
    fnParts?_fnTyStr ext (by simp) (by simp)
  ⟨fnTyStr [] [] true, by
    rw [show fnTyOfExpr one [] picked = FunDecl.extTy? one { params := [], body := [] } from rfl,
      FunDecl.extTy?, show FunDecl.sigTy? one { params := [], body := [] } =
        some (canonFnTy [] (fnTyStr [] [] false)) by
        simp only [FunDecl.sigTy?, List.mapM_nil, pure_bind]; rfl, canon]
    simp only [Option.map_some, parts], parts true⟩

/-- **`fnPure` raises a sum over all calls**, for every predicate that selects `abi.encode`:
`(abi.encode().length == 0 ? this.g : this.g).selector` has one such call and its result two,
because the pass writes the function value `v` as `v - v / 2^32 * 2^32`. `canonFnTy` is `partial`,
so that it keeps the type `function()` is a premise here, evaluated below. -/
theorem fnPure_raises_sum [FreshNames] {p : String → Bool} (hp : p "abi.encode" = true)
    (canon : canonFnTy [] (fnTyStr [] [] false) = fnTyStr [] [] false) :
    ∃ out, fnPure one [] (.field picked "selector") = .ok out ∧
      calls p (.field picked "selector") = 1 ∧ calls p out = 2 := by
  obtain ⟨ty, type, parts⟩ := picked_type canon
  obtain ⟨sel, hash⟩ : ∃ sel, fnSelector? one "g" = some sel := ⟨_, rfl⟩
  have member : fnPure one [] (.field (.name "this") "g") =
      .ok (.binop .add (.binop .mul (.env .selfAddress) (.num selShift)) (.num sel)) := by
    rw [fnPure_field_old, if_neg (by decide),
      show extMember? one [] (.field (.name "this") "g") = some (.env .selfAddress, "g") from rfl]
    simp only [hash, (fnPure_other one []).2.2.2]
    rfl
  have test : fnPure one [] (.field (.call "abi.encode" []) "length") =
      .ok (.field (.call "abi.encode" []) "length") := by
    rw [fnPure_field_old, if_neg (by decide),
      show extMember? one [] (.field (.call "abi.encode" []) "length") = none from rfl]
    simp only [fnPure_call_nil]
    rfl
  let v : RawExpr := .binop .add (.binop .mul (.env .selfAddress) (.num selShift)) (.num sel)
  let w : RawExpr := .ternary (.binop .eqB (.field (.call "abi.encode" []) "length") (.num 0)) v v
  have value : fnPure one [] picked = .ok w := by
    rw [picked, fnPure_ternary, fnPure_binop, test, (fnPure_other one []).1, member]
    rfl
  refine ⟨.binop .sub w (.binop .mul (.binop .div w (.num selShift)) (.num selShift)), ?_, ?_, ?_⟩
  · rw [fnPure_field_old, if_pos (by decide), show extMember? one [] picked = none from rfl]
    dsimp only
    rw [type]
    dsimp only
    rw [parts]
    dsimp only
    rw [value]
    rfl
  · simp [picked, calls, callsList, hp]
  · simp [w, v, calls, callsList, hp]

#guard canonFnTy [] (fnTyStr [] [] false) == fnTyStr [] [] false

/-- **`orderNamed` raises a sum over all calls** where a parameter name repeats: it looks the
argument up once per parameter. `f({x: abi.encode(), x: 0})` becomes `f(abi.encode(), abi.encode())`. -/
theorem orderNamed_raises_sum {p : String → Bool} (hp : p "abi.encode" = true) :
    let funs := [("f", ({ params := [("x", .prim .uint), ("x", .prim .uint)], body := [] } : FunDecl))]
    let e : RawExpr := .named "f" ["x", "x"] [.call "abi.encode" [], .num 0]
    ∃ out, e.orderNamed funs = .ok out ∧ calls p out = calls p e + 1 := by
  refine ⟨.call "f" [.call "abi.encode" [], .call "abi.encode" []], rfl, ?_⟩
  simp [calls, callsList, hp]

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.orderNamed_raises_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orderNamed_raises_sum
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.fnPure_raises_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms fnPure_raises_sum
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.orderNamed_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orderNamed_count
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.fnPure_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fnPure_count
end Solidity.ElabKnotLaws.RankClosed.PassCodings
