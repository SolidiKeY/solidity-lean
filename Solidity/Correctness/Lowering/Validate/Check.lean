import Solidity.Correctness.Lowering.Loops.Correct

/-!
# A compact checker for the normal loop family (measured prototype)

The checker rebuilds the family member `Shape.lowered` from its parameters and
compares it with the proposed output by proof-carrying comparators on the
fragment the family emits. Soundness is carried by the comparators;
completeness is proved for members whose intrinsic extra data the comparator
accepts against itself.
-/
namespace Solidity.Correctness.Lowering.Validate

open Solidity.Lowering.V07 Loops

/-- A proof-carrying answer: `some` only with a proof. -/
abbrev Dec (P : Prop) := Option (PLift P)

def Dec.of (P : Prop) [Decidable P] : Dec P := if h : P then some ⟨h⟩ else none

variable {C : Contract}

/-- Equality of value locals, possibly at different types. -/
def idx? {Γ : Ctx} {p p' : PrimTy} (i : Idx Γ (.val p)) (j : Idx Γ (.val p')) :
    Dec ((⟨p, i⟩ : Σ p, Idx Γ (.val p)) = ⟨p', j⟩) :=
  (Dec.of (p = p' ∧ i.toNat = j.toNat)).map fun ⟨⟨hp, h⟩⟩ => ⟨by subst hp; rw [Idx.toNat_inj i j h]⟩

/-- Equality of values on the fragment the family emits (Boolean literals,
locals, unary and binary operators); anything else is refused. -/
def val? {Γ : Ctx} {t' : PrimTy} (b : Val C Γ t') : {t : PrimTy} → (a : Val C Γ t) →
    Dec ((⟨t, a⟩ : Σ t, Val C Γ t) = ⟨t', b⟩)
  | _, .simple (.bool x) => match b with
    | .simple (.bool y) => (Dec.of (x = y)).map fun ⟨h⟩ => ⟨by subst h; rfl⟩
    | _ => none
  | _, .simple (.local i) => match b with
    | .simple (.local j) => (idx? i j).map fun ⟨h⟩ => ⟨by cases h; rfl⟩
    | _ => none
  | _, .unop o _ hq a => match b with
    | .unop o' _ hq' b =>
      (Dec.of (o = o')).bind fun ⟨ho⟩ => (val? b a).map fun ⟨h⟩ =>
        ⟨by subst ho; cases h; subst hq; subst hq'; rfl⟩
    | _ => none
  | _, .binop o _ hq a₁ a₂ => match b with
    | .binop o' _ hq' b₁ b₂ =>
      (Dec.of (o = o')).bind fun ⟨ho⟩ => (val? b₁ a₁).bind fun ⟨h⟩ => (val? b₂ a₂).map fun ⟨h'⟩ =>
        ⟨by subst ho; cases h; cases h'; subst hq; subst hq'; rfl⟩
    | _ => none
  | _, _ => none

mutual
/-- Equality of statements on the fragment the family emits. -/
def stmt? {Γ Δ' : Ctx} (b : Stmt C Γ Δ') : {Δ : Ctx} → (a : Stmt C Γ Δ) →
    Dec ((⟨Δ, a⟩ : (Δ : Ctx) × Stmt C Γ Δ) = ⟨Δ', b⟩)
  | _, .declLocal p x (some v) => match b with
    | .declLocal p' x' (some v') =>
      (Dec.of (p = p')).bind fun ⟨hp⟩ => (Dec.of (x = x')).bind fun ⟨hx⟩ => (val? v' v).map fun ⟨h⟩ =>
        ⟨by subst hp hx; cases h; rfl⟩
    | _ => none
  | _, .assignLocal i v => match b with
    | .assignLocal i' v' => (idx? i i').bind fun ⟨h⟩ => (val? v' v).map fun ⟨h'⟩ =>
        ⟨by cases h; cases h'; rfl⟩
    | _ => none
  | _, .ite c t e => match b with
    | .ite c' t' e' => (val? c' c).bind fun ⟨h⟩ => (prog? t' t).bind fun ⟨h₁⟩ =>
        (prog? e' e).map fun ⟨h₂⟩ => ⟨by cases h; cases h₁; cases h₂; rfl⟩
    | _ => none
  | _, .loop .auto c body => match b with
    | .loop .auto c' body' => (val? c' c).bind fun ⟨h⟩ => (prog? body' body).map fun ⟨h₁⟩ =>
        ⟨by cases h; cases h₁; rfl⟩
    | _ => none
  | _, _ => none

/-- Equality of programs on the fragment the family emits. -/
def prog? {Γ Δ' : Ctx} (b : Prog C Γ Δ') : {Δ : Ctx} → (a : Prog C Γ Δ) →
    Dec ((⟨Δ, a⟩ : Blk C Γ) = ⟨Δ', b⟩)
  | _, .nil => match b with
    | .nil => some ⟨rfl⟩
    | _ => none
  | _, .cons s P => match b with
    | .cons s' P' => (stmt? s' s).bind fun ⟨h⟩ =>
        (prog? (by cases h; exact P') P).map fun ⟨h'⟩ => ⟨by cases h; cases h'; rfl⟩
    | _ => none
end

variable {E : Source.Env} {returns : List Source.STy} {M u : Bool} {srcΓ : Source.RCtx} {Γ : Ctx}
  {m : ContextMap srcΓ Γ}

/-- The checker: rebuild the family member from its parameters and compare. -/
def check (k : Loops.Shape) (p : Pair m) (x : k.Extra E returns M u srcΓ C Γ) (names : Fresh)
    (output : Blk C Γ) : Bool :=
  (prog? output.2 (k.lowered p x names).2).isSome

theorem check_sound {k : Loops.Shape} {p : Pair m} {x : k.Extra E returns M u srcΓ C Γ} {names : Fresh}
    {output : Blk C Γ} : check k p x names output = true → Accepts k p x names output := by
  unfold check
  cases prog? output.2 (k.lowered p x names).2 with
  | none => intro h; cases h
  | some r => intro _; exact r.down.symm

/-- The intrinsic extra data lies in the comparators' fragment. -/
def Native : (k : Loops.Shape) → k.Extra E returns M u srcΓ C Γ → Prop
  | .forBreak, x => ∀ upd ∈ x.2, prog? upd.2 upd.2 = some ⟨rfl⟩
  | .doBreak, x => val? x.2.2 x.2.2 = some ⟨rfl⟩
  | _, _ => True

theorem Dec.of_pos {P : Prop} [Decidable P] (h : P) : Dec.of P = some ⟨h⟩ := by simp [Dec.of, h]

section Refl
variable {Γ : Ctx}
attribute [local simp] Dec.of_pos Idx.toNat_inj idx? Option.bind Option.map
theorem val?_bool (y : Bool) : val? (C := C) (Γ := Γ) (.simple (.bool y)) (.simple (.bool y)) = some ⟨rfl⟩ := by
  show Option.map _ _ = _; simp
theorem val?_local (i : Idx Γ (.val .bool)) :
    val? (C := C) (.simple (.local i)) (.simple (.local i)) = some ⟨rfl⟩ := by
  show Option.map _ _ = _; simp
theorem val?_unop {p q : PrimTy} {o : UnOp} {h : o.accepts p = true} {hq : o.ret p = q} {a : Val C Γ p}
    (ha : val? a a = some ⟨rfl⟩) : val? (.unop o h hq a) (.unop o h hq a) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [ha]
theorem val?_binop {p q : PrimTy} {o : BinOp} {h : o.accepts p = true} {hq : o.ret p = q}
    {a b : Val C Γ p} (ha : val? a a = some ⟨rfl⟩) (hb : val? b b = some ⟨rfl⟩) :
    val? (.binop o h hq a b) (.binop o h hq a b) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [ha, hb]
theorem stmt?_decl {p : PrimTy} {x : Var} {v : Val C Γ p} (hv : val? v v = some ⟨rfl⟩) :
    stmt? (.declLocal p x (some v)) (.declLocal p x (some v)) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [hv]
theorem stmt?_assign {p : PrimTy} {i : Idx Γ (.val p)} {v : Val C Γ p} (hv : val? v v = some ⟨rfl⟩) :
    stmt? (.assignLocal i v) (.assignLocal i v) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [hv]
theorem stmt?_ite {Γ₁ Γ₂ : Ctx} {c : Val C Γ .bool} {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂}
    (hc : val? c c = some ⟨rfl⟩) (ht : prog? t t = some ⟨rfl⟩) (he : prog? e e = some ⟨rfl⟩) :
    stmt? (.ite c t e) (.ite c t e) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [hc, ht, he]
theorem stmt?_loop {Γ₁ : Ctx} {c : Val C Γ .bool} {body : Prog C Γ Γ₁}
    (hc : val? c c = some ⟨rfl⟩) (hb : prog? body body = some ⟨rfl⟩) :
    stmt? (.loop .auto c body) (.loop .auto c body) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [hc, hb]
theorem prog?_nil {Γ : Ctx} : prog? (C := C) (.nil : Prog C Γ Γ) .nil = some ⟨rfl⟩ := rfl
theorem prog?_cons {Γ₁ Δ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Δ} (hs : stmt? s s = some ⟨rfl⟩)
    (hP : prog? P P = some ⟨rfl⟩) : prog? (.cons s P) (.cons s P) = some ⟨rfl⟩ := by
  show Option.bind _ _ = _; simp [hs, hP]
end Refl

theorem check_complete {k : Loops.Shape} {p : Pair m} {x : k.Extra E returns M u srcΓ C Γ}
    {names : Fresh} {output : Blk C Γ} (hx : Native k x) :
    Accepts k p x names output → check k p x names output = true := by
  intro h; subst h
  cases k <;> (try rcases x with ⟨_, _ | ⟨_, upd⟩⟩) <;>
    simp_all (maxDischargeDepth := 16) [Native, check, Shape.lowered, whileBreakProg, forBreakProg,
      forBreakBody, whileContinueProg, whileContinueBody, whileContinueTail, doBreakProg,
      whileResetProg, doContinueProg, whileBreakBody, whileBreakTail, flagGuard, notB, prog?_nil,
      prog?_cons, stmt?_decl, stmt?_assign, stmt?_ite, stmt?_loop, val?_bool, val?_local, val?_unop,
      val?_binop]

/-- A refused output is not the family member. -/
theorem check_refuses {k : Loops.Shape} {p : Pair m} {x : k.Extra E returns M u srcΓ C Γ}
    {names : Fresh} {output : Blk C Γ} (hx : Native k x) (h : check k p x names output = false) :
    ¬ Accepts k p x names output := fun a => by simp [check_complete hx a] at h

/-- An accepted output reaches the family endpoint. -/
theorem check_endpoint {l : Bool} {k : Loops.Shape} {p : Pair m}
    {x : k.Extra E returns M u srcΓ C Γ} {names : Fresh} {output : Blk C Γ}
    (h : check k p x names output = true) :
    ∃ embedding : Thin Γ output.1, Endpoint (k.source (l := l) p x) k.offset m output.2 embedding :=
  normalFamily_correct k m p x names output (check_sound h)

namespace Samples
open Loops.Coverage Checker

/-! The actual producer outputs (`Loops.Capture`, `Checker.IntrinsicProbe`) are accepted. -/
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .whileBreak
    whileBreakPair () whileBreakNames IntrinsicProbe.actual.program = true := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .forBreak
    whileBreakPair (.none, none) forBreakNames Capture.forBreak = true := rfl
example {E : Source.Env} (post : Source.ROptExpr E [.bool, .bool]) : check (returns := []) (M := false)
    (u := false) .forBreak whileBreakPair (post, some updateProg) forBreakNames
    Capture.forBreakUpdate = true := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .whileContinue
    whileBreakPair (Var.fresh "cnt" 2, ⟨_, .nil⟩) whileContinueNames Capture.whileContinue = true := rfl
example {E : Source.Env} {tailΓ : Source.RCtx}
    (tail : Source.RItems E [] false ⟨true, false⟩ [.bool, .bool] tailΓ) :
    check (returns := []) (M := false) (u := false) .whileContinue whileBreakPair
      (Var.fresh "cnt" 2, ⟨_, tail⟩) whileContinueNames Capture.whileContinueTail = true := rfl
example {E : Source.Env} (c : Source.RExpr E [.bool, .bool] .bool) : check (returns := []) (M := false)
    (u := false) .doBreak whileBreakPair (Var.fresh "first" 2, c, doCondition) whileBreakNames
    Capture.doBreak = true := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .whileReset
    whileBreakPair () whileBreakNames Capture.whileReset = true := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .doContinue
    whileBreakPair (Var.fresh "cnt" 1, ⟨_, .nil⟩) doContinueNames Capture.doContinue = true := rfl

/-! Negative controls: another shape's output, a missing update, swapped names. -/
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .whileBreak
    whileBreakPair () whileBreakNames Capture.forBreak = false := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .forBreak
    whileBreakPair (.none, none) forBreakNames Capture.forBreakUpdate = false := rfl
example {E : Source.Env} : check (E := E) (returns := []) (M := false) (u := false) .whileReset
    whileBreakPair () ⟨Var.fresh "se" 2, Var.fresh "brk" 1⟩ Capture.whileReset = false := rfl
end Samples

end Solidity.Correctness.Lowering.Validate
