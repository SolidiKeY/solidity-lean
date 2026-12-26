import Solidity.Correctness.Elab.KnotStable.ReceiverPushDecreases
import Solidity.Correctness.Elab.KnotStable.RankClosed.Loops
import Solidity.Correctness.Elab.KnotStable.TryDecreasesV2

/-!
# The statement bounds at a lexicographic pair with any first component

`pair d q` puts a first component `d`, in any type with a well-founded relation, before a second
part `q` in `Nat`. **Every lift here is conditional on `d`**: the plan step
`et3r-rank-potential-bounds-rest` supplies `d`, and `et3r-rank-closed-stmt` discharges the hypotheses.

* `Falls`: `d` drops, or `d` is equal and `q` drops. This is the order of the pair (`rel_iff`), so
  nothing weaker is enough. For `d` in `Nat`, `falls_nat_iff` and `Falls.of_le` let `d` not rise.
* `Stmt`: one lift for each field of `StmtBounds`: `block`, `branch`, `body`, `clause`,
  `unchecked`, `checked`, `own`, `message`, `reason`, `loop`.
* `Try`: one for each field of `TryBounds`: `operand`, `attempt`, `check`, `own`, `clause`, `binder`.
  `Try.bounds` puts them together: `TryBoundsV2` at the pair.
* `ReceiverPush`: one for each field of `ReceiverPushBounds`: `first`, `late`, `getter`, `pushed`.
* `Potential`: `block`, `branch`, `body`, `unchecked` and `checked` at `pair d (potential C)`, where
  `d` only `Stays`: it drops or is equal. `const` shows that a constant `d` meets the hypotheses.

A lift takes the leading variables of its field as arguments and speaks of those values only; the
field in full is the lift at all values. No lift assumes another field, and `Falls.first` needs
nothing of `q`. So `clause` and `loop`, which fail for `potential` alone (`clause_fails`,
`loop_fails`), and `own`, the one field that the proof of `own_conflict` refutes from
`MemberBounds` at `Within`, can still come from `d`.

No final potential or output relation is chosen, no `d` is shown to pay where `potential` does not,
and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementLexLift
open Semantics ElabV2 ElabAgree StmtDecreases RankPotential

variable {α : Type} [WellFoundedRelation α]

/-! ## The order -/

/-- The first component `d` before the second part `q`. -/
abbrev pair (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) :
    α × Nat := (d i sc, q i sc)

/-- The call `i` at `sc` falls below `(m, n)`: `d` drops, or `d` is equal and `q` drops. -/
def Falls (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) (i : Call) (sc : ElabScope)
    (m : α) (n : Nat) : Prop :=
  WellFoundedRelation.rel (d i sc) m ∨ d i sc = m ∧ q i sc < n

/-- What `Falls` asks of `d` where `q` drops: `d` drops or is equal. -/
def Stays (d : Call → ElabScope → α) (i : Call) (sc : ElabScope) (m : α) : Prop :=
  WellFoundedRelation.rel (d i sc) m ∨ d i sc = m

variable {d : Call → ElabScope → α} {q : Call → ElabScope → Nat} {i : Call} {sc : ElabScope}
  {m : α} {n : Nat}

/-- **The pointwise rule**: `Falls` is exactly the lexicographic order of the pair. -/
theorem rel_iff : WellFoundedRelation.rel (pair d q i sc) (m, n) ↔ Falls d q i sc m n :=
  Prod.lex_def

/-- A drop of `d` is enough, whatever `q` does. -/
theorem Falls.first (h : WellFoundedRelation.rel (d i sc) m) : Falls d q i sc m n := .inl h

/-- Where `q` drops, `d` may also be equal. -/
theorem Falls.of_stays (h : Stays d i sc m) (low : q i sc < n) : Falls d q i sc m n :=
  h.imp_right (⟨·, low⟩)

/-- `Stays` is necessary, whatever `q` does. -/
theorem Falls.stays (h : Falls d q i sc m n) : Stays d i sc m := h.imp_right And.left

/-- For `d` in `Nat`, `Stays` says that `d` does not rise. -/
theorem stays_nat_iff {d : Call → ElabScope → Nat} {m : Nat} : Stays d i sc m ↔ d i sc ≤ m :=
  Nat.le_iff_lt_or_eq.symm

/-- **For `d` in `Nat`**: `d` does not rise and `q` drops. -/
theorem Falls.of_le {d : Call → ElabScope → Nat} {m : Nat} (h : d i sc ≤ m) (low : q i sc < n) :
    Falls d q i sc m n := .of_stays (stays_nat_iff.mpr h) low

/-- For `d` in `Nat`, the pair falls exactly when `d` drops, or does not rise while `q` drops. -/
theorem falls_nat_iff {d : Call → ElabScope → Nat} {m : Nat} :
    Falls d q i sc m n ↔ d i sc < m ∨ d i sc ≤ m ∧ q i sc < n :=
  ⟨fun h => h.imp_right fun h => ⟨Nat.le_of_eq h.1, h.2⟩,
    fun h => h.elim (fun h => .inl h) fun h => .of_le h.1 h.2⟩

/-! ## The fields of `StmtBounds` -/
namespace Stmt

/-- The field `block`. -/
theorem block (ss : List RawStmt) (sc : ElabScope)
    (h : ∀ t ∈ ss, Falls d q (.stmt t) {sc with top := false}
      (d (.stmt (.block ss)) sc) (q (.stmt (.block ss)) sc)) :
    ∀ t ∈ ss, WellFoundedRelation.rel (pair d q (.stmt t) {sc with top := false})
      (pair d q (.stmt (.block ss)) sc) :=
  fun t ht => rel_iff.mpr (h t ht)

/-- The field `branch`. -/
theorem branch (c : RawExpr) (t e : List RawStmt) (sc : ElabScope)
    (h : ∀ s, s ∈ t ∨ s ∈ e → Falls d q (.stmt s) {sc with top := false}
      (d (.stmt (.ite c t e)) sc) (q (.stmt (.ite c t e)) sc)) :
    ∀ s, s ∈ t ∨ s ∈ e → WellFoundedRelation.rel (pair d q (.stmt s) {sc with top := false})
      (pair d q (.stmt (.ite c t e)) sc) :=
  fun s hs => rel_iff.mpr (h s hs)

/-- The field `body`. -/
theorem body (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope)
    (h : ∀ t ∈ ss, Falls d q (.stmt t) {sc with top := false}
      (d (.stmt (.loop a c ss)) sc) (q (.stmt (.loop a c ss)) sc)) :
    ∀ t ∈ ss, WellFoundedRelation.rel (pair d q (.stmt t) {sc with top := false})
      (pair d q (.stmt (.loop a c ss)) sc) :=
  fun t ht => rel_iff.mpr (h t ht)

/-- The field `unchecked`. -/
theorem unchecked (ss body : List RawStmt) (sc : ElabScope)
    (h : uncheckStmts ss = .ok body → ∀ t ∈ body,
      Falls d q (.stmt t) {sc with unchecked := true, top := false}
        (d (.stmt (.unchecked ss)) sc) (q (.stmt (.unchecked ss)) sc)) :
    uncheckStmts ss = .ok body → ∀ t ∈ body,
      WellFoundedRelation.rel (pair d q (.stmt t) {sc with unchecked := true, top := false})
        (pair d q (.stmt (.unchecked ss)) sc) :=
  fun lowered t ht => rel_iff.mpr (h lowered t ht)

/-- The field `checked`. -/
theorem checked (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (h : sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
      Falls d q (.stmt t) {sc with overflow := some o, top := false}
        (d (.stmt (.checked o ss)) sc) (q (.stmt (.checked o ss)) sc)) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair d q (.stmt t) {sc with overflow := some o, top := false})
        (pair d q (.stmt (.checked o ss)) sc) :=
  fun mode t ht => rel_iff.mpr (h mode t ht)

/-- The field `message`. -/
theorem message (c : RawExpr) (m : String) (sc : ElabScope)
    (h : Falls d q (.stmt (.revertMsg m)) {sc with top := false}
      (d (.stmt (.requireMsg c m)) sc) (q (.stmt (.requireMsg c m)) sc)) :
    WellFoundedRelation.rel (pair d q (.stmt (.revertMsg m)) {sc with top := false})
      (pair d q (.stmt (.requireMsg c m)) sc) :=
  rel_iff.mpr h

variable {C : Contract} [FreshNames]

/-- The field `clause`. -/
theorem clause (a a' : RawLoopSpec) (c c' : RawExpr) (ss : List RawStmt) (Γ : ECtx) (sc : ElabScope)
    (h : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
        Falls d q (.hoist r) sc (d (.stmt (.loop a c ss)) sc) (q (.stmt (.loop a c ss)) sc)) :
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
      ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
        WellFoundedRelation.rel (pair d q (.hoist r) sc) (pair d q (.stmt (.loop a c ss)) sc) :=
  fun prep e he hq r hr => rel_iff.mpr (h prep e he hq r hr)

/-- The field `own`. -/
theorem own (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (h : ownHoisted s = true → Prepared C sc Γ s s' →
      ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e,
        Falls d q (.hoist r) sc (d (.stmt s) sc) (q (.stmt s) sc)) :
    ownHoisted s = true → Prepared C sc Γ s s' →
      ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e,
        WellFoundedRelation.rel (pair d q (.hoist r) sc) (pair d q (.stmt s) sc) :=
  fun one prep e he hq r hr => rel_iff.mpr (h one prep e he hq r hr)

/-- The field `reason`. -/
theorem reason (c c' m m' : RawExpr) (Γ : ECtx) (sc : ElabScope)
    (h : Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
      Falls d q (.stmt (.revertReason m')) {sc with top := false}
        (d (.stmt (.requireReason c m)) sc) (q (.stmt (.requireReason c m)) sc)) :
    Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
      WellFoundedRelation.rel (pair d q (.stmt (.revertReason m')) {sc with top := false})
        (pair d q (.stmt (.requireReason c m)) sc) :=
  fun prep literal => rel_iff.mpr (h prep literal)

/-- The field `loop`. -/
theorem loop (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (ss : List RawStmt)
    (h : sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Falls d q (.stmt t) sc (d (.stmt s) sc) (q (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, WellFoundedRelation.rel (pair d q (.stmt t) sc) (pair d q (.stmt s) sc) :=
  fun source prep low t ht => rel_iff.mpr (h source prep low t ht)

end Stmt

/-! ## The fields of `TryBounds`, below any bound `(m, n)` -/
namespace Try
open TryDecreases
open HoistCallTailDecreases (Requests)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- The field `operand`. -/
theorem operand [FreshNames] (e : RawExpr) (g : String) (args : List RawExpr)
    (rets : List (RawTy × String)) (ok err : List RawStmt) (code : Option String)
    (pnc other : List RawStmt) (sc : ElabScope)
    (h : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
      ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → Falls d q i sc m n) :
    ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
      ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → WellFoundedRelation.rel (pair d q i sc) (m, n) :=
  fun s' Γ prep a ha i hi => rel_iff.mpr (h s' Γ prep a ha i hi)

/-- The field `attempt`. -/
theorem attempt (g : String) (args : List RawExpr) (sc : ElabScope)
    (h : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        Falls d q (.callRet g raw none 256 targets false false true) sc m n) :
    sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        WellFoundedRelation.rel (pair d q (.callRet g raw none 256 targets false false true) sc)
          (m, n) :=
  fun declared entry raw targets len simple => rel_iff.mpr (h declared entry raw targets len simple)

/-- The field `check`. -/
theorem check (rets : List (RawTy × String)) (sc : ElabScope)
    (h : ∀ t, DecodeCheck rets t → Falls d q (.stmt t) sc m n) :
    ∀ t, DecodeCheck rets t → WellFoundedRelation.rel (pair d q (.stmt t) sc) (m, n) :=
  fun t ht => rel_iff.mpr (h t ht)

/-- The field `own`. -/
theorem own (ok pnc : List RawStmt) (sc : ElabScope)
    (h : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
      Falls d q (.stmt t) sc m n) :
    ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
      WellFoundedRelation.rel (pair d q (.stmt t) sc) (m, n) :=
  fun t ht => rel_iff.mpr (h t ht)

/-- The field `clause`. -/
theorem clause (err pnc other : List RawStmt) (sc : ElabScope)
    (h : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other → Falls d q (.stmt t) {sc with top := false} m n) :
    ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other →
      WellFoundedRelation.rel (pair d q (.stmt t) {sc with top := false}) (m, n) :=
  fun t ht => rel_iff.mpr (h t ht)

/-- The field `binder`. -/
theorem binder (err pnc other : List RawStmt) (sc : ElabScope)
    (h : ∀ T x k, .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
      Falls d q (.stmt (.declMemory T x none)) {sc with top := false} m n) :
    ∀ T x k, .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
      WellFoundedRelation.rel (pair d q (.stmt (.declMemory T x none)) {sc with top := false})
        (m, n) :=
  fun T x k hk => rel_iff.mpr (h T x k hk)

/-- **`TryBoundsV2` at the pair**, from the condition of each field. -/
theorem bounds [FreshNames] {e : RawExpr} {g : String} {args : List RawExpr}
    {rets : List (RawTy × String)} {ok err : List RawStmt} {code : Option String}
    {pnc other : List RawStmt} {sc : ElabScope}
    (operands : ∀ s' Γ, Prepared C sc Γ (.tryCall e g args rets ok err code pnc other) s' →
      ∀ a ∈ s'.exprs, ∀ i, Requests C R a i → Falls d q i sc m n)
    (attempts : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true →
      ∀ raw targets, raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) →
        Falls d q (.callRet g raw none 256 targets false false true) sc m n)
    (checks : ∀ t, DecodeCheck rets t → Falls d q (.stmt t) sc m n)
    (owns : ∀ t, t ∈ ok ∨ (RawStmt.catchBinder? pnc).1 = none ∧ t ∈ pnc →
      Falls d q (.stmt t) sc m n)
    (clauses : ∀ t, t ∈ err ∨ t ∈ pnc ∨ t ∈ other → Falls d q (.stmt t) {sc with top := false} m n)
    (binders : ∀ T x k, .declMemory T x (some (.name k)) ∈ err ++ pnc ++ other →
      Falls d q (.stmt (.declMemory T x none)) {sc with top := false} m n) :
    TryBoundsV2 C R (pair d q) e g args rets ok err code pnc other sc (m, n) where
  operand := operand e g args rets ok err code pnc other sc operands
  attempt := attempt g args sc attempts
  check := check rets sc checks
  own := own ok pnc sc owns
  clause := clause err pnc other sc clauses
  binder := binder err pnc other sc binders

end Try

/-! ## The fields of `ReceiverPushBounds` -/
namespace ReceiverPush
open ReceiverPushDecreases
open HoistCallTailDecreases (Requests)

/-- The field `late`. -/
theorem late (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope)
    (h : ∀ T y x, Falls d q (.stmt (.declMemory T y (some (.name x)))) sc
      (d (.stmt (pushOn (.call f args) a)) sc) (q (.stmt (pushOn (.call f args) a)) sc)) :
    ∀ T y x, WellFoundedRelation.rel (pair d q (.stmt (.declMemory T y (some (.name x)))) sc)
      (pair d q (.stmt (pushOn (.call f args) a)) sc) :=
  fun T y x => rel_iff.mpr (h T y x)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} [FreshNames]

/-- The field `first`. -/
theorem first (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope) (Γ : ECtx)
    (r b : RawExpr)
    (h : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
      ∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i → Falls d q i sc
        (d (.stmt (pushOn (.call f args) a)) sc) (q (.stmt (pushOn (.call f args) a)) sc)) :
    Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) →
      ∀ e ∈ hoistedFirst b r, ∀ i, Requests C R e i → WellFoundedRelation.rel (pair d q i sc)
        (pair d q (.stmt (pushOn (.call f args) a)) sc) :=
  fun prep e he i hi => rel_iff.mpr (h prep e he i hi)

/-- The field `getter`. -/
theorem getter (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope) (Γ : ECtx)
    (r b : RawExpr) (g : String) (as : List RawExpr) (b' : RawExpr)
    (h : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      Falls d q (getterCall g as) sc
        (d (.stmt (pushOn (.call f args) a)) sc) (q (.stmt (pushOn (.call f args) a)) sc)) :
    Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      WellFoundedRelation.rel (pair d q (getterCall g as) sc)
        (pair d q (.stmt (pushOn (.call f args) a)) sc) :=
  fun prep received => rel_iff.mpr (h prep received)

/-- The field `pushed`. -/
theorem pushed (f : String) (args : List RawExpr) (a : RawExpr) (sc : ElabScope) (Γ : ECtx)
    (r b : RawExpr) (g : String) (as : List RawExpr) (b' : RawExpr)
    (h : Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      ∀ i, Requests C R b' i → Falls d q i sc
        (d (.stmt (pushOn (.call f args) a)) sc) (q (.stmt (pushOn (.call f args) a)) sc)) :
    Prepared C sc Γ (pushOn (.call f args) a) (pushOn r b) → Received R b r g as b' →
      ∀ i, Requests C R b' i → WellFoundedRelation.rel (pair d q i sc)
        (pair d q (.stmt (pushOn (.call f args) a)) sc) :=
  fun prep received i hi => rel_iff.mpr (h prep received i hi)

end ReceiverPush

/-! ## The landed potential as the second part -/
namespace Potential

/-- **`block` at `pair d (potential C)`**, conditional on `d` alone. -/
theorem block (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (h : ∀ t ∈ ss, Stays d (.stmt t) {sc with top := false} (d (.stmt (.block ss)) sc)) :
    ∀ t ∈ ss, WellFoundedRelation.rel (pair d (potential C) (.stmt t) {sc with top := false})
      (pair d (potential C) (.stmt (.block ss)) sc) :=
  Stmt.block ss sc fun t ht => .of_stays (h t ht) ((potential_scopeBounds C).block ss sc t ht)

/-- **`branch` at `pair d (potential C)`**, conditional on `d` alone. -/
theorem branch (C : Contract) (c : RawExpr) (t e : List RawStmt) (sc : ElabScope)
    (h : ∀ s, s ∈ t ∨ s ∈ e →
      Stays d (.stmt s) {sc with top := false} (d (.stmt (.ite c t e)) sc)) :
    ∀ s, s ∈ t ∨ s ∈ e →
      WellFoundedRelation.rel (pair d (potential C) (.stmt s) {sc with top := false})
        (pair d (potential C) (.stmt (.ite c t e)) sc) :=
  Stmt.branch c t e sc fun s hs =>
    .of_stays (h s hs) ((potential_scopeBounds C).branch c t e sc s hs)

/-- **`body` at `pair d (potential C)`**, conditional on `d` alone. -/
theorem body (C : Contract) (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope)
    (h : ∀ t ∈ ss, Stays d (.stmt t) {sc with top := false} (d (.stmt (.loop a c ss)) sc)) :
    ∀ t ∈ ss, WellFoundedRelation.rel (pair d (potential C) (.stmt t) {sc with top := false})
      (pair d (potential C) (.stmt (.loop a c ss)) sc) :=
  Stmt.body a c ss sc fun t ht => .of_stays (h t ht) (Loops.potential_body C a c ss sc t ht)

/-- **`unchecked` at `pair d (potential C)`**, conditional on `d` alone. -/
theorem unchecked (C : Contract) (ss body : List RawStmt) (sc : ElabScope)
    (h : uncheckStmts ss = .ok body → ∀ t ∈ body,
      Stays d (.stmt t) {sc with unchecked := true, top := false} (d (.stmt (.unchecked ss)) sc)) :
    uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (pair d (potential C) (.stmt t) {sc with unchecked := true, top := false})
      (pair d (potential C) (.stmt (.unchecked ss)) sc) :=
  Stmt.unchecked ss body sc fun lowered t ht =>
    .of_stays (h lowered t ht) ((potential_scopeBounds C).unchecked ss body sc lowered t ht)

/-- **`checked` at `pair d (potential C)`**, conditional on `d` alone. -/
theorem checked (C : Contract) (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (h : sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
      Stays d (.stmt t) {sc with overflow := some o, top := false}
        (d (.stmt (.checked o ss)) sc)) :
    sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (pair d (potential C) (.stmt t) {sc with overflow := some o, top := false})
      (pair d (potential C) (.stmt (.checked o ss)) sc) :=
  Stmt.checked o ss sc fun mode t ht =>
    .of_stays (h mode t ht) ((potential_scopeBounds C).checked o ss sc mode t ht)

/-- A constant `d` meets every hypothesis `Stays`: it is equal everywhere. -/
theorem stays_const (a : α) (i : Call) (sc : ElabScope) : Stays (fun _ _ => a) i sc a := .inr rfl

/-- **A constant `d` meets the hypotheses** of the five lifts above, which then hold in full. -/
theorem const (C : Contract) (a : α) :
    let p := pair (fun _ _ => a) (potential C)
    (∀ ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.block ss)) sc)) ∧
    (∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e → WellFoundedRelation.rel
      (p (.stmt s) {sc with top := false}) (p (.stmt (.ite c t e)) sc)) ∧
    (∀ l c ss sc, ∀ t ∈ ss, WellFoundedRelation.rel (p (.stmt t) {sc with top := false})
      (p (.stmt (.loop l c ss)) sc)) ∧
    (∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body, WellFoundedRelation.rel
      (p (.stmt t) {sc with unchecked := true, top := false}) (p (.stmt (.unchecked ss)) sc)) ∧
    ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss, WellFoundedRelation.rel
      (p (.stmt t) {sc with overflow := some o, top := false}) (p (.stmt (.checked o ss)) sc) :=
  ⟨fun ss sc => block C ss sc fun _ _ => stays_const ..,
    fun c t e sc => branch C c t e sc fun _ _ => stays_const ..,
    fun l c ss sc => body C l c ss sc fun _ _ => stays_const ..,
    fun ss body sc => unchecked C ss body sc fun _ _ _ => stays_const ..,
    fun o ss sc => checked C o ss sc fun _ _ _ => stays_const ..⟩

end Potential

/-! ## Where `d` pays and `potential` does not

The fields `own`, `clause` and `loop` at `pair d (potential C)`, from a drop of `d` alone. -/
section Pays
variable {C : Contract} [FreshNames]

example (s s' Γ sc) (h : ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs,
    quiet e = true → ∀ r ∈ requests C e, WellFoundedRelation.rel (d (.hoist r) sc) (d (.stmt s) sc)) :
    ownHoisted s = true → Prepared C sc Γ s s' → ∀ e ∈ s'.exprs, quiet e = true →
      ∀ r ∈ requests C e, WellFoundedRelation.rel (pair d (potential C) (.hoist r) sc)
        (pair d (potential C) (.stmt s) sc) :=
  Stmt.own s s' Γ sc fun one prep e he hq r hr => .first (h one prep e he hq r hr)

example (a a' c c' ss Γ sc) (h : Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) →
    ∀ e ∈ loopHoists a' c', quiet e = true → ∀ r ∈ requests C e,
      WellFoundedRelation.rel (d (.hoist r) sc) (d (.stmt (.loop a c ss)) sc)) :
    Prepared C sc Γ (.loop a c ss) (.loop a' c' ss) → ∀ e ∈ loopHoists a' c', quiet e = true →
      ∀ r ∈ requests C e, WellFoundedRelation.rel (pair d (potential C) (.hoist r) sc)
        (pair d (potential C) (.stmt (.loop a c ss)) sc) :=
  Stmt.clause a a' c c' ss Γ sc fun prep e he hq r hr => .first (h prep e he hq r hr)

example (s s' Γ sc ss) (h : sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
    ∀ t ∈ ss, WellFoundedRelation.rel (d (.stmt t) sc) (d (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair d (potential C) (.stmt t) sc)
        (pair d (potential C) (.stmt s) sc) :=
  Stmt.loop s s' Γ sc ss fun source prep low t ht => .first (h source prep low t ht)

end Pays

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.rel_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms rel_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.falls_nat_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms falls_nat_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Stmt.own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Stmt.own
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Stmt.clause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Stmt.clause
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Stmt.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Stmt.loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Try.operand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Try.operand
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Try.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Try.bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.ReceiverPush.pushed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReceiverPush.pushed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Potential.unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Potential.unchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementLexLift.Potential.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Potential.const

end Solidity.ElabKnotLaws.RankClosed.StatementLexLift
