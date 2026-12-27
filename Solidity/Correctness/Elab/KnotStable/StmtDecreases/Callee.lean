import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Track the shape of `transfer`, `push`, and `pop` callees through preprocessing.
The function pass can pack an external member into a binary expression. Later
proofs use the resulting field or binary-expression shape. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

omit [FreshNames] in
/-- Named arguments are ordered below a member, which stays. -/
theorem orderNamed_field {funs : List (Name × FunDecl)} {e w : RawExpr} {m : String}
    (h : RawExpr.orderNamed funs (.field e m) = .ok w) : ∃ e', w = .field e' m := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.field e m).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at h
  rw [fuel, RawExpr.mapMFuel_succ] at h
  obtain ⟨_, first, h⟩ := bind_ok h
  cases first
  obtain ⟨e', _, eq⟩ := bind_ok h
  cases eq
  exact ⟨e', rfl⟩

/-- The members a statement calls on their receiver. -/
def Member (m : String) : Prop := m = "transfer" ∨ m = "push" ∨ m = "pop"

/-- A field named `m` on any receiver, or a binary expression with any operator
and operands. -/
def MemberCallee (m : String) (w : RawExpr) : Prop := (∃ e, w = .field e m) ∨ ∃ op a b, w = .binop op a b

/-- An external member so named becomes its packed value. -/
theorem fnPure_member {Γ : ECtx} {m : String} (own : Member m) {e w : RawExpr} (h : fnPure C Γ (.field e m) = .ok w) :
    MemberCallee m w := by
  rw [fnPure] at h
  simp only [show (m == "selector" || m == "address") = false from by rcases own with rfl | rfl | rfl <;> decide,
    Bool.false_eq_true, if_false] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · split at h
    · obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact .inr ⟨_, _, _, rfl⟩
    · cases h
  · obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact .inl ⟨_, rfl⟩

/-- The byte pass keeps either shape. -/
theorem bytesPure_member {Γ : ECtx} {m : String} (own : Member m) {f w : RawExpr} (shape : MemberCallee m f)
    (h : bytesPure C Γ f = .ok w) : MemberCallee m w := by
  rcases shape with ⟨e, rfl⟩ | ⟨op, a, b, rfl⟩
  · rw [bytesPure] at h
    simp only [show (m = "length") = False from by rcases own with rfl | rfl | rfl <;> simp, if_false] at h
    obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact .inl ⟨_, rfl⟩
  · cases op <;>
      (rw [bytesPure] at h
       obtain ⟨_, _, h⟩ := bind_ok h
       obtain ⟨_, _, h⟩ := bind_ok h
       first
       | (cases h; exact .inr ⟨_, _, _, rfl⟩)
       | (obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact .inr ⟨_, _, _, rfl⟩)
       all_goals (intro no; cases no))

omit [FreshNames] in
theorem mapM_one {f : RawExpr → Except String RawExpr} {a : RawExpr} {as : List RawExpr}
    (h : [a].mapM f = .ok as) : ∃ a', as = [a'] := by
  rw [List.mapM_cons] at h
  obtain ⟨a', _, eq⟩ := bind_ok h
  cases eq; exact ⟨a', rfl⟩

/-- So does its statement form. -/
theorem bytes_member {Γ : ECtx} {m : String} (own : Member m) {f : RawExpr} {as : List RawExpr} {s : RawStmt}
    (shape : MemberCallee m f) (h : bytesStmt C Γ (.call f as) = .ok s) : ∃ f' as', s = .call f' as' ∧
      MemberCallee m f' ∧ ∀ a, as = [a] → ∃ a', as' = [a'] := by
  obtain ⟨_, pass, h⟩ := bind_ok h
  obtain ⟨f', pure, pass⟩ := bind_ok pass
  obtain ⟨as', args, eq⟩ := bind_ok pass; cases eq
  have one : ∀ a, as = [a] → ∃ a', as' = [a'] := by rintro a rfl; exact mapM_one args
  have shape' := bytesPure_member own shape pure
  split at h
  all_goals first
    | (cases ‹RawStmt.call _ _ = _›; done)
    | (cases ‹RawStmt.call f as = _›; cases ‹RawStmt.call f' as' = _›
       obtain ⟨_, _, eq⟩ := bind_ok h; cases eq; exact ⟨_, _, rfl, shape', fun _ _ => ⟨_, rfl⟩⟩)
    | (cases h; exact ⟨_, _, rfl, shape', one⟩)

/-- The field-or-binary-expression shape at `transfer`. -/
def Callee (w : RawExpr) : Prop := (∃ e, w = .field e "transfer") ∨ ∃ op a b, w = .binop op a b

/-- `fnPure_member` at `transfer`. -/
theorem fnPure_callee {Γ : ECtx} {e w : RawExpr} (h : fnPure C Γ (.field e "transfer") = .ok w) : Callee w :=
  fnPure_member (.inl rfl) h

/-- `bytesPure_member` at `transfer`. -/
theorem bytesPure_callee {Γ : ECtx} {f w : RawExpr} (shape : Callee f) (h : bytesPure C Γ f = .ok w) : Callee w :=
  bytesPure_member (.inl rfl) shape h

/-- `bytes_member` at a `transfer` of one argument. -/
theorem bytes_callee {Γ : ECtx} {f a : RawExpr} {s : RawStmt} (shape : Callee f)
    (h : bytesStmt C Γ (.call f [a]) = .ok s) : ∃ f' a', s = .call f' [a'] ∧ Callee f' := by
  obtain ⟨f', _, eq, shape', one⟩ := bytes_member (.inl rfl) shape h
  obtain ⟨a', rfl⟩ := one a rfl
  exact ⟨f', a', eq, shape'⟩

/-- Neither a member nor a name. -/
def computed : RawExpr → Bool
  | .field .. | .name _ => false
  | _ => true

private def Obs (x : Except String RawExpr) : Prop := ∀ w, x = .ok w → computed w = true

omit [FreshNames] in
private theorem obs_bind {β : Type} {x : Except String β} {f : β → Except String RawExpr} (h : ∀ v, Obs (f v)) :
    Obs (x >>= f) := fun w run => let ⟨v, _, rest⟩ := bind_ok run; h v w rest

omit [FreshNames] in
private theorem obs_pure {w : RawExpr} (h : computed w = true) : Obs (pure w) := fun _ run => by cases run; exact h

omit [FreshNames] in
private theorem obs_throw {m : String} : Obs (throw m) := fun _ run => by cases run

local syntax "obs_steps" : tactic

/-- A local definition is read once, however often it is called. -/
local macro "obs_local" : tactic => `(tactic|
  (extract_lets +onlyGivenNames j
   first
   | (have fact : ∀ a, Obs (pure (j a)) := fun _ => obs_pure rfl
      clear_value j)
   | (have fact : ∀ y, Obs (j y) := by
        intro y; dsimp -zeta only [j]; clear j
        obs_steps
      clear_value j)
   | clear_value j))

local macro_rules
  | `(tactic| obs_steps) => `(tactic|
    repeat' first
      | with_reducible exact obs_throw
      | with_reducible exact obs_pure rfl
      | (with_reducible apply_assumption; done)
      | obs_local
      | with_reducible refine obs_bind fun _ => ?_
      | dsimp -zeta only
      | split)

private theorem wrap_computed (Γ : ECtx) (u : Bool) (op : BinOp) (a b : RawExpr) :
    Obs (narrowWrapNode C u Γ (.binop op a b)) := by
  unfold narrowWrapNode
  obs_steps

/-- The narrow pass computes an operation from an operation. -/
theorem narrow_computed {Γ : ECtx} {u : Bool} {op : BinOp} {a b w : RawExpr}
    (h : narrowPure C u Γ (.binop op a b) = .ok w) : computed w = true := by
  rw [narrowPure_binop] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  exact wrap_computed _ _ _ _ _ w h

end Solidity.ElabAgree.StmtDecreases
