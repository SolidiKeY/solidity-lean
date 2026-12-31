import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedDeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry

/-!
# The declared call-value route at the entry rank

`RankCompose.DeclaredCallValue` where the head and the call charges are those of `RaisedEntry.entry`: the
leading count at `DecodeDeclaredSlice.leadV2` with reserve 1, and the payment at
`sliced hoistWeights.call` with reserve 3 (`entry_rank`, `entry_refined`). `#callValue` is raised in every
scope, so it pays at both (`entry_pays`).

* **Any two schemes** that pay at `#callValue` where a scope declares it, before any last component `q`
  that meets `Transfer`: `schemes`. `Transfer` is all that is asked of `q`: at each of the seven reached
  requests where the earlier components tie, a drop of `FreshCallValue.refined C` is one of `q`. A
  transfer without the tie gives it, and `refined C` meets it (`transfer_refined`).
* **Another statement value.** `declaredCallValue` is for components `U` and `V` that need not be
  `DispatchReserve.value`. `Sites` names what the proof uses of one, request by request: it is no less than the
  landed value at the parent, and no more at the named call, the captured callee, a captured operand, the
  destination and the memory chain; at the captured call and at the external call `r.g(…)` it may also
  charge the head of the function called, with the arguments. The landed value meets it (`value_sites`),
  and so does one that also charges calls read off a `try`, a send or an error statement, if those of
  `try r.g(…)` are calls of `g` on the same arguments (`extra_sites`). `entry_sites` is the route at
  the entry charges for such components.

Not shown here: `Transfer` at a last component other than `refined C`, and `Sites` at a final statement
value. This is one hypothesis on the way to `Solidity.Goals.elabKernelTotal`, which is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDeclaredCallValue
open Semantics ElabV2 ElabV3 ElabAgree.CallDispatchConditional CallArm
open DecodeDeclaredSlice (leadV2 leadV2_le_one)
open DispatchReserve (Scheme Pays value)
open ElabLoopMeasure (stmtCount)
open FreshCallValue (refined)
open LoopCodings (most most_le)
open NestedCallLift (CallValueClauses callValueBounds_iff callValueBounds_iff_clauses)
open RaisedEntry (entry payment)

variable [FreshNames] {C : Contract} {A B S : ElabScope → Scheme} {U V : Call → ElabScope → Nat}
  {q : Call → ElabScope → Nat} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-! ## What is used of the components -/

/-- **What the route uses of a component `V`** over the scheme `S`, at each request of `#callValue(h, rest…)`.
Only `captured` and `member` allow more than the landed value: the head of the function called, with
the arguments. -/
structure Sites (C : Contract) (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) (sc : ElabScope)
    (h : RawExpr) (rest : List RawExpr) (res : Option (Var × PrimTy)) : Prop where
  parent : ∀ w rn sf, value S (.callRet callValueName (h :: rest) res w false false rn sf) sc ≤
    V (.callRet callValueName (h :: rest) res w false false rn sf) sc
  named : ∀ g w rn, h = .name g → V (.callRet g rest res w false false rn false) sc ≤
    value S (.callRet g rest res w false false rn false) sc
  callee : ∀ ty y, V (.stmt (.decl (.named ty) y (some h))) sc ≤
    value S (.stmt (.decl (.named ty) y (some h))) sc
  captured : ∀ k, V (.stmt (candidateCall res rest (seName k))) sc ≤
    max (value S (.stmt (candidateCall res rest (seName k))) sc)
      ((S sc).head (seName k) + exprPotentials (S sc).w rest)
  member : ∀ r r' g s, h = .field r g → (r' = r ∨ r' = .env .selfAddress) →
    GeneratedExtCall r' g rest s → V (.stmt s) sc ≤
      max (value S (.stmt s) sc) ((S sc).head g + exprPotentials (S sc).w rest)
  capture : res = none → ∀ s, Capture (Operand (h :: rest)) s → V (.stmt s) sc ≤ value S (.stmt s) sc
  destination : res = none → ∀ T y, V (.stmt (.declMemory T y none)) sc ≤
    value S (.stmt (.declMemory T y none)) sc
  memoryChain : res = none → ∀ tag dst as cands fail, Operand (h :: rest) tag →
    ElabAgree.DispatchNames as → as.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) → (fail = .revert ∨ fail = panicRevert) →
    V (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤
      value S (.stmt (CallArm.memoryChain tag dst as fail cands)) sc

/-- The landed value meets it, at every scheme. -/
theorem value_sites : Sites C S (value S) sc h rest res :=
  ⟨fun _ _ _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _,
    fun _ => Nat.le_max_left _ _, fun _ _ _ _ _ _ _ => Nat.le_max_left _ _, fun _ _ _ => Nat.le_refl _,
    fun _ _ _ => Nat.le_refl _, fun _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl _⟩

/-- **No reached request rises** at such a component, where `#callValue` pays. -/
theorem sites_stay (P : Pays (S sc) sc callValueName) (M : Sites C S V sc h rest res) :
    CallValueClauses C sc h rest res w rn fun i =>
      V i sc ≤ V (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  have low := callValueBounds_iff_clauses.mp (DispatchReserve.callValue_stays (C := C) (h := h)
    (rest := rest) (res := res) (w := w) (rn := rn) (sf := sf) P)
  have up := M.parent w rn sf
  refine CallValueClauses.mono (P := fun i =>
    V i sc ≤ value S (.callRet callValueName (h :: rest) res w false false rn sf) sc)
    (fun _ k => Nat.le_trans k up) ?_
  have call (g) : (S sc).head g + exprPotentials (S sc).w rest ≤
      value S (.callRet callValueName (h :: rest) res w false false rn sf) sc :=
    Nat.add_le_add (P.head g) (Nat.le_max_right _ _)
  constructor
  case named => exact fun g e => Nat.le_trans (M.named g w rn e) (Nat.le_of_lt_succ (low.named g e))
  case callee => exact fun ty y => Nat.le_trans (M.callee ty y) (Nat.le_of_lt_succ (low.callee ty y))
  case captured =>
    exact fun k => Nat.le_trans (M.captured k)
      (Nat.max_le.mpr ⟨Nat.le_of_lt_succ (low.captured k), call _⟩)
  case member =>
    exact fun r r' g s e hr hs => Nat.le_trans (M.member r r' g s e hr hs)
      (Nat.max_le.mpr ⟨Nat.le_of_lt_succ (low.member r r' g s e hr hs), call g⟩)
  case capture =>
    exact fun e s hs => Nat.le_trans (M.capture e s hs) (Nat.le_of_lt_succ (low.capture e s hs))
  case destination =>
    exact fun e T y => Nat.le_trans (M.destination e T y) (Nat.le_of_lt_succ (low.destination e T y))
  case memoryChain =>
    exact fun e tag dst as cands fail ht hn len short scope hf =>
      Nat.le_trans (M.memoryChain e tag dst as cands fail ht hn len short scope hf)
        (Nat.le_of_lt_succ (low.memoryChain e tag dst as cands fail ht hn len short scope hf))

/-- **What the route uses of the last component `q`** behind `p`: at each request that a declared
`#callValue(h, rest…)` reaches and where `p` ties, a drop of `refined C` is a drop of `q`. -/
def Transfer (C : Contract) {α : Type} (p : Call → ElabScope → α) (q : Call → ElabScope → Nat) :
    Prop := ∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
    CallValueClauses C sc h rest res w rn fun i =>
      p i sc = p (.callRet callValueName (h :: rest) res w false false rn sf) sc →
      refined C i sc < refined C (.callRet callValueName (h :: rest) res w false false rn sf) sc →
      q i sc < q (.callRet callValueName (h :: rest) res w false false rn sf) sc

/-- `refined C` meets it, behind anything. -/
theorem transfer_refined {α : Type} (p : Call → ElabScope → α) : Transfer C p (refined C) :=
  fun _ _ _ _ _ _ _ _ => by constructor <;> intros <;> assumption

/-! ## The route -/

/-- The nested rank: `U`, then `V`, then `q`. -/
abbrev rank (U V q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair U V) q

/-- **The declared route at any two components** that meet `Sites` over schemes that pay at `#callValue`,
before a last component `q` that meets `Transfer`. All is asked only in scopes that declare the name. -/
theorem declaredCallValue
    (first : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (A sc) sc callValueName)
    (second : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (B sc) sc callValueName)
    (one : ∀ sc h rest res, sc.funs.all (·.1 != callValueName) = false → Sites C A U sc h rest res)
    (two : ∀ sc h rest res, sc.funs.all (·.1 != callValueName) = false → Sites C B V sc h rest res)
    (last : Transfer C (StatementLexLift.pair U V) q) :
    RankCompose.DeclaredCallValue C (rank U V q) :=
  declaredCallValue_of_bounds C fun h rest res w rn sf sc declared => by
    have keep := (sites_stay (w := w) (rn := rn) (sf := sf) (first sc declared)
      (one sc h rest res declared)).map₂ (fun _ a b => NestedOrdinaryOutside.stays_pair_iff.mpr
        (.inr ⟨a, b⟩)) (sites_stay (sf := sf) (second sc declared) (two sc h rest res declared))
    have drop := callValueBounds_iff_clauses.mp
      (RaisedDeclaredCallValue.refined_bounds (C := C) declared h rest res w rn sf)
    exact callValueBounds_iff.mpr (keep.map₂ (fun _ stays low =>
      stays.imp_right fun tie => ⟨tie, low tie⟩)
      ((last h rest res w rn sf sc declared).map₂ (fun _ t low tie => t tie low) drop))

/-- **The declared route at any two schemes** that pay at `#callValue`, at the landed value.
`RaisedDeclaredCallValue.declaredCallValue` is the case `q := refined C`. -/
theorem schemes
    (first : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (A sc) sc callValueName)
    (second : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (B sc) sc callValueName)
    (last : Transfer C (StatementLexLift.pair (value A) (value B)) q) :
    RankCompose.DeclaredCallValue C (rank (value A) (value B) q) :=
  declaredCallValue first second (fun _ _ _ _ _ => value_sites) (fun _ _ _ _ _ => value_sites) last

/-! ## At the entry charges -/

/-- The leading scheme at the entry charges; the payment is `RaisedEntry.payment`. -/
local notation "leading" => entry 1 leadV2 DispatchReserve.Part.leading

/-- **`#callValue` pays at both entry schemes**, in every scope. -/
theorem entry_pays (sc : ElabScope) :
    Pays (leading sc) sc callValueName ∧ Pays (payment sc) sc callValueName :=
  ⟨RaisedEntry.entry_pays (leadV2_le_one sc) (.inl rfl), (RaisedEntry.final_pays (.inl rfl)).2⟩

/-- **The declared route at the entry charges**, for components that meet `Sites` over them. -/
theorem entry_sites
    (one : ∀ sc h rest res, sc.funs.all (·.1 != callValueName) = false → Sites C leading U sc h rest res)
    (two : ∀ sc h rest res, sc.funs.all (·.1 != callValueName) = false → Sites C payment V sc h rest res)
    (last : Transfer C (StatementLexLift.pair U V) q) : RankCompose.DeclaredCallValue C (rank U V q) :=
  declaredCallValue (fun sc _ => (entry_pays sc).1) (fun sc _ => (entry_pays sc).2) one two last

/-- **The declared route at the entry rank**, before any `q` that meets `Transfer`. -/
theorem entry_rank (C : Contract)
    (last : Transfer C (StatementLexLift.pair (value leading) (value payment)) q) :
    RankCompose.DeclaredCallValue C (rank (value leading) (value payment) q) :=
  schemes (fun sc _ => (entry_pays sc).1) (fun sc _ => (entry_pays sc).2) last

/-- **The same before `refined C`**, for every contract. -/
theorem entry_refined (C : Contract) :
    RankCompose.DeclaredCallValue C (rank (value leading) (value payment) (refined C)) :=
  RaisedDeclaredCallValue.declaredCallValue (fun sc _ => (entry_pays sc).1) fun sc _ => (entry_pays sc).2

/-! ## A statement value that charges more calls -/

omit [FreshNames] in
private theorem chain_none {extra : RawStmt → List RawExpr} (ite : ∀ c a b, extra (.ite c a b) = [])
    (assign : ∀ l r, extra (.assign l r) = []) (revert : extra .revert = [])
    (panic : extra panicRevert = []) (tag : RawExpr) (dst : String) (as : List RawExpr) {fail : RawStmt}
    (hf : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat)) :
    (CallArm.memoryChain tag dst as fail cands).flatMapDeep extra = [] := by
  unfold CallArm.memoryChain
  induction cands with
  | nil =>
    rcases hf with rfl | rfl
    · simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, revert]
    · rw [List.foldr_nil, RawStmt.flatMapDeep_eq, panic]; rfl
  | cons c cs ih =>
    rw [List.foldr_cons, RawStmt.flatMapDeep_eq, ite]
    simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, ih, List.append_nil, List.nil_append]
    rw [RawStmt.flatMapDeep_eq, assign]; rfl

omit [FreshNames] in
private theorem chain_count (tag : RawExpr) (dst : String) (as : List RawExpr) {fail : RawStmt}
    (hf : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat)) :
    stmtCount (CallArm.memoryChain tag dst as fail cands) = 0 := by
  unfold CallArm.memoryChain
  induction cands with
  | nil => rcases hf with rfl | rfl <;> rfl
  | cons c cs ih => simp only [List.foldr_cons, stmtCount, ElabLoopMeasure.listCount, ih]

/-- **A value that also charges the calls `extra`**, at any depth, meets `Sites`, if `extra` reads only a
`try`, a send or an error statement, and off `try e.g(as)` only the call `g(as)`. -/
theorem extra_sites {extra : RawStmt → List RawExpr}
    (silent : ∀ s, (s matches .tryCall .. | .send .. | .revertErr .. | .requireErr ..) = false →
      extra s = [])
    (self : ∀ e g as rets ok err code pnc other, ∀ x ∈ extra (.tryCall e g as rets ok err code pnc other),
      x = .call g as)
    (callRet : ∀ f as res w rn sf, V (.callRet f as res w false false rn sf) sc =
      value S (.callRet f as res w false false rn sf) sc)
    (stmt : ∀ s, V (.stmt s) sc ≤ max (value S (.stmt s) sc)
      (most (S sc).root (s.flatMapDeep extra) + (S sc).unit * stmtCount s)) :
    Sites C S V sc h rest res := by
  have plain {s : RawStmt} (count : stmtCount s = 0) (none : s.flatMapDeep extra = []) :
      V (.stmt s) sc ≤ value S (.stmt s) sc := by
    have := stmt s; simpa [none, count, most] using this
  refine ⟨fun w rn sf => Nat.le_of_eq (callRet _ _ res w rn sf).symm,
    fun g w rn _ => Nat.le_of_eq (callRet _ _ res w rn false), fun ty y => plain rfl ?_,
    fun k => Nat.le_trans ?_ (Nat.le_max_left _ _),
    fun r r' g s _ _ hs => ?_, ?_, fun _ T y => plain rfl ?_, fun _ tag dst as cands fail _ _ _ _ _ hf => ?_⟩
  · simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, silent]
  · rcases res with _ | ⟨x, p⟩ <;> exact plain rfl (by
      simp [candidateCall, RawStmt.flatMapDeep_eq, RawStmt.blocks, silent])
  · refine Nat.le_trans (stmt s)
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩)
    cases hs <;>
    · simp only [stmtCount, ElabLoopMeasure.listCount, Nat.mul_zero, Nat.add_zero]
      refine most_le.mpr fun x hx => ?_
      rw [RawStmt.flatMapDeep_eq] at hx
      simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, RawStmt.flatMapDeep_eq, silent,
        List.append_nil] at hx
      rw [self _ _ _ _ _ _ _ _ _ x hx]; exact Nat.le_refl _
  · rintro _ s ⟨e, T, y, _, rfl | rfl | rfl⟩ <;>
      exact plain rfl (by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, silent])
  · simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, silent]
  · refine plain ?_ (chain_none (fun _ _ _ => silent _ rfl) (fun _ _ => silent _ rfl) (silent _ rfl)
      (silent _ rfl) tag dst as hf cands)
    exact chain_count tag dst as hf cands

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDeclaredCallValue.entry_refined' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDeclaredCallValue.entry_sites' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDeclaredCallValue.extra_sites' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms extra_sites

end Solidity.ElabKnotLaws.RankClosed.EntryDeclaredCallValue
