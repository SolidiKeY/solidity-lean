import Solidity.Correctness.Elab.KnotStable.StmtDecreases.SourceLoop

/-!
# The first preprocessing passes do not raise a count of calls

For an arbitrary charge `u` on call names, `count u e` is the most that nested calls cost along one
path of `e`: a call adds its charge to the largest count of an argument, and atoms and operators
cost nothing. It is the landed recursion `ElabV3.exprPotential` at weights that charge calls only.
It is a nesting depth and not a sum over subexpressions, because the passes copy subexpressions.

`PassNames u` lists the names that the passes write, which must be free. Then a pass that
succeeds never raises the count, at every contract, reader and scope: `orderNamed_count` (which
needs no condition), `fnPure_count`, `bytesPure_count`. `toBytesAt_count` is the same for the
implicit conversions of `bytesStmt`.

Not treated here: `narrowPure`, statements, and which names meet `PassNames`. No potential is
defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassCodings
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases

/-- Weights that charge a call of `f` with `u f` and nothing else. -/
def callWeights (u : String → Nat) : ExprWeights :=
  { atom := 0, unary := 0, binary := fun _ => 0, ternary := 0, assignment := 0,
    compound := fun _ => 0, call := u, named := 0, tuple := 0 }

/-- The most that nested calls cost along one path of an expression. -/
abbrev count (u : String → Nat) : RawExpr → Nat := exprPotential (callWeights u)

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

/-- Every result of `x` satisfies `Q`. -/
private def Obs {α : Type} (x : Except String α) (Q : α → Prop) : Prop := ∀ v, x = .ok v → Q v
private theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Obs (pure a) Q :=
  fun _ e => by cases e; exact h
private theorem obs_bind {α β : Type} {x : Except String α} {f : α → Except String β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P) (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q :=
  fun v h => let ⟨a, ha, h⟩ := bind_ok h; hf a (hx a ha) v h
private theorem obs_any {α β : Type} {x : Except String α} {f : α → Except String β}
    {Q : β → Prop} (hf : ∀ a, Obs (f a) Q) : Obs (x >>= f) Q :=
  obs_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hf a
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

/-! ## `bytesPure` -/

/-- An implicit conversion to a `bytesN` keeps the value, folds it, or widens it by a cast. -/
theorem toBytesAt_count (n : Option Nat) (o e out : RawExpr)
    (h : toBytesAt? C Γ n o e = .ok out) : count u out ≤ count u e := by
  suffices Obs (toBytesAt? C Γ n o e) (count u · ≤ count u e) from this out h
  cases n with
  | none => exact obs_pure (Nat.le_refl _)
  | some n =>
    unfold toBytesAt? toBytesAt widenBytes
    dsimp only
    walk N with

omit [FreshNames] in
private theorem bytesAt_count (n : Nat) (b i : RawExpr) :
    Obs (bytesAt n b i) (count u · ≤ max (count u b) (count u i)) := by
  unfold bytesAt
  walk N with

private theorem bytes_call (f : String) (as : List RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f as).nodes → Keeps u (bytesPure C Γ) a) :
    Keeps u (bytesPure C Γ) (.call f as) := by
  have list := keeps_list fun a (ha : a ∈ as) => ih a (by
    have := RawExpr.nodes_lt_of_mem ha; simp only [RawExpr.nodes]; omega)
  unfold Keeps
  rw [bytesPure_call C Γ f as hf]
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep
  have marked (o a : RawExpr) : count u (mark o a) ≤ count u a := by
    dsimp only [mark]
    split
    · simp only [count_node, N.mark]; omega
    · exact Nat.le_refl _
  have zipped (G : RawExpr → RawExpr → RawExpr) (hG : ∀ o a, count u (G o a) ≤ count u a)
      (os vs : List RawExpr) : counts u ((os.zip vs).map fun p => G p.1 p.2) ≤ counts u vs :=
    potentials_le _ _ _ fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact Nat.le_trans (hG _ _) (member_le (List.of_mem_zip hp).2)
  have hbody (v : PUnit) : Obs (body v) (count u · ≤ count u (.call f as)) := by
    dsimp -zeta only [body]
    clear prefixStep rebuild strings bytes isBytes erc body ih
    refine obs_bind list fun outs hs => ?_
    extract_lets user abi dyn
    have huser (v : PUnit) : Obs (user v) (count u · ≤ count u (.call f as)) := by
      dsimp only [user]
      split
      · split
        · exact obs_pure (by compare)
        · exact obs_any fun _ => obs_bind (obs_mapM (u := u) (n := counts u outs) fun p hp b hb =>
            Nat.le_trans (toBytesAt_count N _ _ _ _ hb) (member_le (List.of_mem_zip hp).2))
            fun bs hb => obs_pure (by compare)
      · exact obs_pure (by compare)
    clear_value user
    have habi (v : PUnit) : Obs (abi v) (count u · ≤ count u (.call f as)) := by
      dsimp only [abi]
      split
      · refine obs_pure ?_
        have := zipped (fun o a => match o, a with
          | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun p => mark p.1 p.2)
          | _, _ => mark o a) (fun o a => by
            dsimp only
            split
            · rename_i os vs
              have := zipped mark marked os vs
              simp only [count_node]
              exact this
            · exact marked _ _) as outs
        simp only [count_node]
        exact Nat.add_le_add_left (Nat.le_trans this hs) _
      · walk N with huser _
    clear_value abi
    have hdyn (v : PUnit) : Obs (dyn v) (count u · ≤ count u (.call f as)) := by
      dsimp only [dyn]
      walk N with habi _
    clear_value dyn
    split
    · rename_i n _
      have := N.pre n
      dsimp -zeta only [widenBytes]
      split
      · rename_i o a args
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj args
        have hs' : count u a ≤ count u o := by simpa only [count_node, Nat.max_zero] using hs
        clear hs hdyn habi huser
        repeat' first
          | with_reducible exact obs_throw
          | with_reducible refine obs_pure ?_
          | join_step
          | split
          | (with_reducible apply obs_any; intro _)
        all_goals leaf N
      · exact obs_throw
    · walk N with hdyn _
  clear_value body
  have herc (v : PUnit) : Obs (erc v) (count u · ≤ count u (.call f as)) := by
    dsimp only [erc]; walk N with hbody _
  clear_value erc
  have hbytes (v : PUnit) : Obs (bytes v) (count u · ≤ count u (.call f as)) := by
    dsimp only [bytes]; walk N with herc _
  clear_value bytes
  have hstrings (v : PUnit) : Obs (strings v) (count u · ≤ count u (.call f as)) := by
    dsimp only [strings]; walk N with hbytes _
  clear_value strings
  dsimp only [prefixStep, rebuild]
  walk N with hstrings _, ih _ (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)

private theorem bytesPure_keeps (e : RawExpr) : Keeps u (bytesPure C Γ) e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) : Keeps u (bytesPure C Γ) a := bytesPure_keeps a
  have list (as : List RawExpr) (hs : RawExpr.nodesList as < e.nodes) := keeps_list (u := u)
    fun a ha => ih a (Nat.lt_of_le_of_lt (RawExpr.nodes_lt_of_mem ha) hs)
  have to (n : Option Nat) (o e : RawExpr) : Obs (toBytesAt? C Γ n o e) (count u · ≤ count u e) :=
    fun b hb => toBytesAt_count N n o e b hb
  have one := bytesAt_count N
  cases e with
  | num | name | bool | env => atoms bytesPure_other C Γ
  | call f as =>
    by_cases hf : f = "#array"
    · exact fun _ h => by rw [hf, bytesPure_call_array] at h; cases h; rw [hf]; exact Nat.le_refl _
    · exact bytes_call N f as hf ih
  | field a m =>
    have own := ih a (by simp only [RawExpr.nodes]; omega)
    unfold Keeps
    by_cases hf : m = "length"
    · subst m; rw [bytesPure_field_length]; walk N with own
    · rw [bytesPure_field C Γ a m hf]; walk N with own
  | _ =>
    simp only [RawExpr.nodes] at ih list
    unfold Keeps
    first
    | rw [bytesPure_index] | rw [bytesPure_binop] | rw [bytesPure_unop] | rw [bytesPure_incDec]
    | rw [bytesPure_newArr] | rw [bytesPure_ternary] | rw [bytesPure_modular]
    | rw [bytesPure_assign] | rw [bytesPure_opAssign] | rw [bytesPure_named] | rw [bytesPure_tuple]
    all_goals walk N with ih _ (by omega), list _ (by omega), to _ _ _, one _ _ _
termination_by e.nodes

/-- **`bytesPure` never raises the count.** -/
theorem bytesPure_count (e out : RawExpr) (h : bytesPure C Γ e = .ok out) :
    count u out ≤ count u e := bytesPure_keeps N e out h

end Passes

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.orderNamed_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orderNamed_count
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.fnPure_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fnPure_count
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCodings.bytesPure_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytesPure_count
end Solidity.ElabKnotLaws.RankClosed.PassCodings
