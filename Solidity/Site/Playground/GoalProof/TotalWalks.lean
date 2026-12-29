import Solidity.Site.Playground.GoalProof.Commutes

/-! # Total versions of `anyDeep`, `readsMsgValue` and `layoutAt`

Preparation toward `Solidity.Goals.playground` (plan step `pg2-total-deep-walks`,
H13073); it proves no part of the goal. `RawStmt.anyDeep`
(`Syntax/Elab/Context.lean`), `readsMsgValue` and `layoutAt`
(`Calculus/SurfaceSpec.lean`) are `partial def`s: the kernel sees opaque
constants, so no theorem can prove their equations, or that they agree with a
total version, and this file claims no agreement. It defines total versions and proves that these satisfy the
equations the originals are written as:

- `anyDeep_eq`; the definition is structural and short-circuits as the original does;
- `readsMsgValue_eq`; the definition is `anyDeep` on each statement, with no `flatten`;
- `layoutAt_eq`, and one equation per arm. `layoutAt` ends on every type: a struct's
  members rank strictly below it (`structDef_rank_lt`), which also gives that no
  struct is its own direct member (`not_mem_structDef_self`);
- `hasReturn_eq`: `hasReturn` on the total `anyDeep` has the equation `HasReturnEq` states.

Two `example`s check that `AnyDeepEq`, the hypothesis of
`Commutes.lean` and `ReturnPath.lean`, and `HasReturnEq`, which follows from it, are
these same equations at the originals: `AnyDeepEq` stays a hypothesis until the
definitions are swapped. -/

namespace Solidity.Site.Playground.GoalProof.TotalWalks

open Solidity Solidity.Semantics
open Solidity.Site.Playground.LoopReturnProof

/-! ## `anyDeep` -/

mutual

/-- Whether `p` holds of the statement or of one in its blocks, at any depth:
`RawStmt.anyDeep`, structural over the statement and its blocks (`RawStmt.blocks`). -/
def anyDeep (p : RawStmt → Bool) (s : RawStmt) : Bool :=
  p s || match s with
    | .ite _ t e => anyDeepList p t || anyDeepList p e
    | .unchecked b | .checked _ b | .block b => anyDeepList p b
    | .tryCall _ _ _ _ ok err _ pnc other =>
      anyDeepList p ok || (anyDeepList p err || (anyDeepList p pnc || anyDeepList p other))
    | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b => anyDeepList p b
    | .forLoop _ i _ u b => anyDeepList p i || (anyDeepList p b || anyDeepList p u)
    | _ => false
termination_by structural s

/-- `ss.any (anyDeep p)`, structurally. -/
def anyDeepList (p : RawStmt → Bool) (ss : List RawStmt) : Bool :=
  match ss with
  | [] => false
  | s :: ss => anyDeep p s || anyDeepList p ss
termination_by structural ss

end

/-- The per-list helper `anyDeep` recurses through is `List.any`. -/
theorem anyDeepList_eq_any (p : RawStmt → Bool) (ss : List RawStmt) :
    anyDeepList p ss = ss.any (anyDeep p) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [anyDeepList, ih, List.any_cons]

/-- The equation `RawStmt.anyDeep` is written as, of the total `anyDeep`. -/
theorem anyDeep_eq (p : RawStmt → Bool) (s : RawStmt) :
    anyDeep p s = (p s || s.blocks.any (·.any (anyDeep p))) := by
  cases s <;> simp only [anyDeep, RawStmt.blocks, anyDeepList_eq_any, List.any_cons,
    List.any_nil, Bool.or_false]

/-- The equation of `RawStmt.anyDeep`, of any candidate `d`. -/
def AnyDeepEqOf (d : (RawStmt → Bool) → RawStmt → Bool) : Prop :=
  ∀ p s, d p s = (p s || s.blocks.any (·.any (d p)))

/-- `AnyDeepEq`, the hypothesis of `Commutes.lean` and `ReturnPath.lean`, is
that equation at the original. Neither side is proved here. -/
example : AnyDeepEq ↔ AnyDeepEqOf RawStmt.anyDeep := Iff.rfl

/-- The total `anyDeep` has it. -/
theorem anyDeepEqOf_anyDeep : AnyDeepEqOf anyDeep := anyDeep_eq

/-! ## `hasReturn` -/

/-- `RawStmt.hasReturn`, on the total `anyDeep`. -/
def hasReturn (s : RawStmt) : Bool := anyDeep (· matches .ret _) s

/-- The equation of `RawStmt.hasReturn`, of any candidate `r`. -/
def HasReturnEqOf (r : RawStmt → Bool) : Prop :=
  ∀ s : RawStmt, r s = ((s matches .ret _) || s.blocks.any (·.any r))

/-- `HasReturnEq`, which `Commutes.lean` derives from `AnyDeepEq`
(`hasReturnEq_of_anyDeepEq`), is that equation at the original. -/
example : HasReturnEq ↔ HasReturnEqOf RawStmt.hasReturn := Iff.rfl

/-- The total `hasReturn` has it, by the step of `hasReturnEq_of_anyDeepEq`. -/
theorem hasReturn_eq : HasReturnEqOf hasReturn := fun s => anyDeepEqOf_anyDeep _ s

/-! ## `readsMsgValue` -/

/-- Whether the statements read `msg.value`, their blocks included (not the
body of a function they call): `Solidity.readsMsgValue`, by `anyDeep`. -/
def readsMsgValue (ss : List RawStmt) : Bool :=
  ss.any (anyDeep fun s => s.exprs.any (RawExpr.any fun | .env .msgValue => true | _ => false))

/-- The equation `Solidity.readsMsgValue` is written as, of the total one. -/
theorem readsMsgValue_eq (ss : List RawStmt) :
    readsMsgValue ss =
      ss.any fun s => s.exprs.any (RawExpr.any fun | .env .msgValue => true | _ => false) ||
        readsMsgValue s.blocks.flatten := by
  simp only [readsMsgValue, List.any_flatten]
  congr 1
  funext s
  exact anyDeep_eq _ s

/-! ## `layoutAt` -/

variable {C : Contract}

/-- The layout premises of the type `T` at the path `p`: `Solidity.layoutAt`, by
the rank of the type (`tyRank`), then its size, as `abiTyName` recurses. -/
def layoutAt (T : Ty) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) : List (NRead C) :=
  match T with
  | .prim q =>
    [keys.foldl (fun φ (x, q) => .all x q φ) (rangeFml (.find .storage p) q)]
  | .ref (.mapping K V) =>
    let x : Var := .ofName s!"k{k}"
    layoutAt V (.at p (.pv x)) ((x, K) :: keys) (k + 1)
  | .ref (.struct s) =>
    -- (attached: the member's membership reaches the decrease)
    (structDef s).attach.flatMap fun ⟨m, _⟩ => layoutAt m.2 (.field p m.1) keys k
  | _ => []
termination_by (tyRank T, sizeOf T)
decreasing_by
  · exact lex_le_lt (Nat.le_refl _) (by simp; omega)
  · exact Prod.Lex.left _ _ (tyRank_lt_of_mem_structDef ‹_›)

/-- The equation `Solidity.layoutAt` is written as, of the total one. -/
theorem layoutAt_eq (T : Ty) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) :
    layoutAt T p keys k =
      match T with
      | .prim q =>
        [keys.foldl (fun φ (x, q) => .all x q φ) (rangeFml (.find .storage p) q)]
      | .ref (.mapping K V) =>
        let x : Var := .ofName s!"k{k}"
        layoutAt V (.at p (.pv x)) ((x, K) :: keys) (k + 1)
      | .ref (.struct s) => (structDef s).flatMap fun (f, T') => layoutAt T' (.field p f) keys k
      | _ => [] := by
  rw [layoutAt.eq_def]
  split <;> first
    | rfl
    | rw [List.flatMap_subtype (g := fun m : Name × Ty => layoutAt m.2 (.field p m.1) keys k)
        fun _ _ => rfl, List.unattach_attach]

theorem layoutAt_prim (q : PrimTy) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) :
    layoutAt (.prim q) p keys k =
      [keys.foldl (fun φ (x, q) => .all x q φ) (rangeFml (.find .storage p) q)] := by
  rw [layoutAt]

theorem layoutAt_mapping (K : PrimTy) (V : Ty) (p : NPTerm C) (keys : List (Var × PrimTy))
    (k : Nat) :
    layoutAt (.ref (.mapping K V)) p keys k =
      layoutAt V (.at p (.pv (.ofName s!"k{k}"))) ((.ofName s!"k{k}", K) :: keys) (k + 1) := by
  rw [layoutAt]

theorem layoutAt_struct (s : Name) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) :
    layoutAt (.ref (.struct s)) p keys k =
      (structDef s).flatMap fun (f, T') => layoutAt T' (.field p f) keys k := by
  rw [layoutAt_eq]

theorem layoutAt_array (E : Ty) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) :
    layoutAt (.ref (.array E)) p keys k = [] := by
  rw [layoutAt] <;> simp

theorem layoutAt_fixed (E : Ty) (n : Nat) (p : NPTerm C) (keys : List (Var × PrimTy)) (k : Nat) :
    layoutAt (.ref (.fixed E n)) p keys k = [] := by
  rw [layoutAt] <;> simp

/-- No struct is its own direct member. `layoutAt` ends by the rank drop this
follows from (`tyRank_lt_of_mem_structDef`), which excludes longer cycles too. -/
theorem not_mem_structDef_self (s f : Name) : (f, Ty.ref (.struct s)) ∉ structDef s :=
  fun h => Nat.lt_irrefl _ (tyRank_lt_of_mem_structDef h)

/-! ## Examples -/

/-- The kernel evaluates the total `anyDeep`: a `return` two blocks down. -/
example : hasReturn (.block [.ite (.bool true) [.ret none] []]) = true := rfl

example : hasReturn (.block [.ite (.bool true) [.revert] []]) = false := rfl

/-- A struct is followed through its members: `Account` is a `uint` and a `Token`. -/
example (p : NPTerm C) :
    layoutAt (.ref (.struct "Account")) p [] 1 =
      [rangeFml (.find .storage (.field p "balance")) .uint,
        rangeFml (.find .storage (.field (.field p "token") "value")) .uint] := by
  simp [layoutAt_struct, layoutAt_prim, structDef]

/-- A mapping is followed under a quantified key. -/
example (p : NPTerm C) :
    layoutAt (.ref (.mapping .uint (.prim .uint))) p [] 1 =
      [.all (.ofName "k1") .uint
        (rangeFml (.find .storage (.at p (.pv (.ofName "k1")))) .uint)] := by
  rw [layoutAt_mapping, layoutAt_prim]; rfl

/-- Arrays give no premise, also as the values of a mapping. -/
example (E : Ty) (n : Nat) (p : NPTerm C) :
    layoutAt (.ref (.mapping .uint (.ref (.array E)))) p [] 1 = [] ∧
      layoutAt (.ref (.mapping .uint (.ref (.fixed E n)))) p [] 1 = [] := by
  rw [layoutAt_mapping, layoutAt_mapping, layoutAt_array, layoutAt_fixed]; exact ⟨rfl, rfl⟩

/-! ## Axioms -/

/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.anyDeep_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms anyDeep_eq
/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.hasReturn_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms hasReturn_eq
/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.readsMsgValue_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms readsMsgValue_eq
/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.layoutAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layoutAt_eq
/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.layoutAt_struct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layoutAt_struct
/-- info: 'Solidity.Site.Playground.GoalProof.TotalWalks.not_mem_structDef_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_mem_structDef_self

end Solidity.Site.Playground.GoalProof.TotalWalks
