import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryResidual

/-!
# A component in front of the leading count

`EntryResidual.captured_conflict` leaves one case: where `#callValue` is declared and a fresh name spells a counted
coder, the leading count rises at the captured call. The runs at the end make all requests of that conflict, with
its shared parameters, from two statements at one scope and state, for one contract and one `FreshNames`, in the
production body `knotF` without a cut (evaluated, not proved). So the case is not excluded, and `front` repairs it:
it counts the arguments still to be captured.

* `front` does not rise at the steps to a `.callRet` (`enters`), at a clause of `LeadingBounds` at a name that is not
  `Entered` (`dispatch`; production dispatches only undeclared names) or at one of `CallValueBounds` (`callValue`),
  and it drops at the captured call (`captured`).
* The leading count rises only where `front` drops (`leading_pays`). So `front`, then `leading`, then any rank with
  `CallValueBounds` has them, for every spelling of the fresh names (`final`).
* `Keeps` is the condition on every other route of a rank that starts with `front`, but for the body of a callee, where
  the scope component before it falls. If no hoisted output costs more than its source, it holds at each request of
  the call tail (`tail`) and of hoisting an expression (`requests_le`); also from a statement to its parts (`statement`).

**Left**: `Keeps` at the other requests, which need: the outputs that `tail` assumes; the pure passes (`own` reduces an
own expression to them); that the prepared arguments of a statement's call meet `enters`; calls in push receivers; the
lowering of `unchecked` and of loops; the hoist arms before the tail (slices, encoders, decoders, hashes) and what they
write; statements rewritten as others (tuples, `#sliceBase`, reasons, errors, pushes, sends, `try`, compound
assignments). `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.HoistCallTailDecreases
open LoopCodings (most most_le) open OutsideOrdinary (LeadingBounds) open TailLexLift (TailRequest pair)
open NestedCallLift (CallValueClauses callValueBounds_iff_clauses) open TryPushCodings (le_most)
open DispatchReserve (roots) open EntryResidual (Declared leading)

variable {C : Contract} {m n : Nat} {sc : ElabScope} {f : String} {args as : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t c₀ rn sf v : Bool} {R : RawExpr → RawExpr → Prop} {i : Call}
  {a h : RawExpr} {rest : List RawExpr}
/-! ## The charge -/
/-- The charge of a call of `n` arguments, the largest of which costs `m`: one per argument. -/
def full (n m : Nat) : Nat := if n = 0 then m else max m 1 + (n - 1)
theorem full_le : m ≤ full n m := by unfold full; split <;> omega
theorem full_mono {i j : Nat} (len : n ≤ m) (h : i ≤ j) : full n i ≤ full m j := by
  unfold full; repeat' split
  all_goals omega

/-- The built-ins for which passes and arms write unary calls of other names, such as `#abiBytes8(b)`. -/
def holder (f : String) : Bool :=
  encodeBuiltin f || f == "ecrecover" || f == "erc7201" || (bytesTy? f).isSome || f.startsWith "#bytesPrefix"
/-- `f` is in scope and its call is free: not a `holder`, nor `#callValue`, which production takes as a value call. -/
def Entered (sc : ElabScope) (f : String) : Prop := Declared sc f ∧ f ≠ callValueName ∧ holder f = false
/-- `f(as)` is hoisted as a struct literal, of any number of arguments. -/
def Struct (C : Contract) (sc : ElabScope) (f : String) (as : List RawExpr) : Prop :=
  Enters sc f as ∧ Conversion.select C sc f as = none ∧ ¬ Declared sc f ∧ (C.structFields f).isEmpty = false
/-- The calls that an assignment can pass on to the `.callRet` though their hoist does not dispatch them. -/
def Routed (C : Contract) (sc : ElabScope) (f : String) (as : List RawExpr) : Prop :=
  Conversion.dedicated f as = true ∨ (RawExpr.call f as).bytesLit?.isSome = true ∨ Struct C sc f as
/-- What a call costs that is not dispatched, if its arguments cost at most `m`. -/
def held (f : String) (n m : Nat) : Nat := if holder f = true ∧ n ≠ 0 then max m 1 else m
open Classical in
/-- What the `.callRet` of `f` costs on `n` arguments that cost at most `m`. -/
noncomputable def head (sc : ElabScope) (f : String) (n m : Nat) : Nat := if Entered sc f then m else full n m
open Classical in
mutual
/-- **The arguments still to be captured** in an expression that is assigned (`true`) or hoisted (`false`). -/
noncomputable def arity (C : Contract) (sc : ElabScope) : Bool → RawExpr → Nat
  | _, .field a _ | _, .unop _ a | _, .incDec _ a | _, .newArr _ a => arity C sc true a
  | _, .index a b | _, .assign a b | _, .opAssign _ a b | _, .binop _ a b => max (arity C sc true a) (arity C sc true b)
  | _, .ternary c a b | _, .modular _ c a b =>
    max (arity C sc true c) (max (arity C sc true a) (arity C sc true b))
  | v, .call f as =>
    if Dispatched C sc f as then head sc f as.length (arities C sc true as)
    else if v = true ∧ Routed C sc f as then full as.length (arities C sc true as)
    else held f as.length (if f = "#array" ∨ Struct C sc f as then arities C sc true as else arities C sc false as)
  | _, .named f ns as => full (max (max ns.length as.length) (C.structFields f).length) (arities C sc true as)
  | _, .tuple as => arities C sc true as
  | _, .num _ | _, .name _ | _, .bool _ | _, .env _ => 0
/-- The largest `arity` in a list. -/
noncomputable def arities (C : Contract) (sc : ElabScope) (v : Bool) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (arity C sc v a) (arities C sc v as)
end
theorem arities_most (as : List RawExpr) : arities C sc v as = most (arity C sc v) as := by
  induction as <;> simp_all [arities, most]
theorem head_le : head sc f n m ≤ full n m := by
  unfold head; split <;> first | exact full_le | exact Nat.le_refl _
theorem held_le {i j : Nat} (h : i ≤ j) : held f n i ≤ full n j := by
  unfold held full; repeat' split
  all_goals simp_all <;> omega
mutual
/-- Hoisting an expression costs no more than assigning it. -/
theorem below : ∀ e, arity C sc false e ≤ arity C sc true e
  | .call f as => by
    have := belows as
    rw [arity, arity]; repeat' split
    all_goals first | exact Nat.le_refl _ | exact held_le this | exact held_le (Nat.le_refl _) | simp_all
  | .field .. | .unop .. | .incDec .. | .newArr .. | .index .. | .assign .. | .opAssign .. | .binop ..
  | .ternary .. | .modular .. | .named .. | .tuple .. | .num .. | .name .. | .bool .. | .env .. => by
    simp only [arity]; exact Nat.le_refl _
theorem belows : ∀ as, arities C sc false as ≤ arities C sc true as
  | [] => Nat.le_refl _
  | a :: as => by have := below a; have := belows as; simp only [arities]; omega
end
theorem plain_eq {e : RawExpr} (p : TryPushCodings.plain e = true) :
    arity C sc v e = most (arity C sc true) e.parts := by
  cases e <;> first | (cases p; done) | (simp only [arity, RawExpr.parts, most, arities_most]; try omega)
theorem node_le {e : RawExpr} (p : TryPushCodings.plain e = true) (all : ∀ a ∈ e.parts, arity C sc true a ≤ n) :
    arity C sc v e ≤ n := plain_eq p ▸ most_le.mpr all
theorem name_le (z : String) : arity C sc v (.name z) ≤ n := node_le rfl nofun
theorem num_le (z : Nat) : arity C sc v (.num z) ≤ n := node_le rfl nofun
/-- A call costs at most one per argument. -/
theorem call_le (f as) : arity C sc v (.call f as) ≤ full as.length (most (arity C sc true) as) := by
  refine Nat.le_trans (m := arity C sc true (.call f as)) (by cases v <;> first | exact below _ | exact Nat.le_refl _) ?_
  rw [arity, ← arities_most]; repeat' split
  all_goals first | exact head_le | exact Nat.le_refl _ | exact held_le (belows as) | exact held_le (Nat.le_refl _)
/-- An argument that is hoisted costs no more than the call. -/
theorem arg_le {a : RawExpr} (h : a ∈ as) : arity C sc false a ≤ arity C sc false (.call f as) := by
  have low : arity C sc false a ≤ arities C sc false as := arities_most (v := false) as ▸ le_most h
  have := belows (C := C) (sc := sc) as; rw [arity]; unfold head held full; repeat' split
  all_goals first | omega | simp_all
theorem names_zero (h : DispatchNames as) : most (arity C sc v) as = 0 :=
  Nat.le_zero.mp (most_le.mpr fun a ha => by obtain ⟨z, rfl⟩ := h a ha; exact name_le z)
private theorem unheld : holder "address" = false ∧ holder "#bytes" = false ∧ holder "#selector" = false := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold holder bytesTy? <;>
    rw [HoistConditional.prefix_first_ne_export _ "bytes" (by decide) (by decide)] <;> decide
theorem literal_zero (bs : List Nat) : arity C sc false (.bytesLit bs) = 0 := by
  have zero : arities C sc false (bs.map .num) = 0 := by
    rw [arities_most, ← Nat.le_zero, most_le]
    intro a ha; obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; exact num_le n
  have lit : (RawExpr.call bytesLitName (bs.map .num)).bytesLit? ≠ none := by
    have h : (bs.map RawExpr.num).mapM (fun | .num n => some n | _ => none) = some bs := by
      clear zero
      induction bs <;> first | rfl | (rename_i ih; simp [List.mapM_cons, ih])
    simpa only [RawExpr.bytesLit?, beq_self_eq_true, if_true] using fun none => nomatch h.symm.trans none
  rw [RawExpr.bytesLit, arity, if_neg fun d => lit d.enters.literal, if_neg nofun, zero,
    if_neg fun h => h.elim (by decide) fun s => lit s.1.literal]
  simp [held, show holder bytesLitName = false from unheld.2.1]
theorem undeclared_iff : sc.funs.all (·.1 != f) = true ↔ ¬ Declared sc f := by
  simp only [Declared, List.any_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, not_exists, not_and, ne_eq]
/-- `address(z)`, which the dispatch of an external value writes, is free. -/
theorem address_le (z : String) : arity C sc true (.call "address" [.name z]) ≤ n := by
  refine Nat.le_trans (Nat.le_of_eq (?_ : _ = 0)) (Nat.zero_le _)
  have zero v : arities C sc v [.name z] = 0 := by simp [arities, arity]
  have sel (e : Enters sc "address" [.name z]) (undeclared : ¬ Declared sc "address") :
      Conversion.select C sc "address" [.name z] ≠ none := by
    have later := e.later; rw [← undeclared_iff] at undeclared; rw [undeclared] at later
    simp [Conversion.select, e.generic, e.literal, undeclared, later]
  rw [arity, zero, zero]; split
  · next d => exact if_pos (Classical.byContradiction fun k => sel d.enters (fun h => k ⟨h, by decide, unheld.1⟩) d.unselected)
  · rw [if_neg]; simp [held, unheld.1]
    rintro ⟨-, h | h | ⟨e, s, u, _⟩⟩ <;> first | exact sel e u s | simp [Conversion.dedicated, RawExpr.bytesLit?, bytesLitName] at h
/-! ## The component -/
/-- The right side of an assignment or a declaration, which can make its call without a hoist. -/
def direct : RawStmt → List RawExpr
  | .assign _ e | .decl _ _ (some e) | .declMemory _ _ (some e) | .declStorage _ _ (some e) => [e] | _ => []
/-- The calls that a statement makes besides hoisting: those of a call statement, the right side of a tuple,
whose function value is dispatched in place, and `f(as)` in `require(c, f(as))`. -/
def made : RawStmt → List RawExpr
  | .requireErr _ f as => [.call f as]
  | .tupleAssign _ e | .tupleDecl _ e => [e]
  | s => roots s
/-- The charge of a call that a statement makes; both branches of a conditional can. -/
noncomputable def headed (C : Contract) (sc : ElabScope) : RawExpr → Nat
  | .call f as => head sc f as.length (most (arity C sc true) as)
  | .ternary _ a b => max (headed C sc a) (headed C sc b)
  | e => arity C sc true e
open Classical in
/-- What the call of `try this.f(as)` costs, which the contract makes itself if `f` is in scope. -/
noncomputable def tried (C : Contract) (sc : ElabScope) : RawStmt → List Nat
  | .tryCall _ f as .. => if Declared sc f then [head sc f as.length (most (arity C sc true) as)] else []
  | _ => []
/-- The largest charge in `s`: of its expressions, `direct`, `made` and `tried`, and in its nested statements. -/
noncomputable def spread (C : Contract) (sc : ElabScope) (s : RawStmt) : Nat :=
  (s.flatMapDeep fun s => s.exprs.map (arity C sc false) ++ (direct s).map (arity C sc true) ++
    (made s).map (headed C sc) ++ tried C sc s).foldr max 0
/-- What the measure reads of a scope: its functions. -/
abbrev bare (sc : ElabScope) : ElabScope := { funs := sc.funs }
/-- **The component in front of the leading count.** -/
noncomputable def front (C : Contract) : Call → ElabScope → Nat
  | .hoist e, sc => arity C (bare sc) false e
  | .callRet f as .., sc => head (bare sc) f as.length (most (arity C (bare sc) true) as)
  | .stmt s, sc => spread C (bare sc) s
theorem spread_le {s : RawStmt} : spread C sc s ≤ n ↔ (∀ e ∈ s.exprs, arity C sc false e ≤ n) ∧
    (∀ e ∈ direct s, arity C sc true e ≤ n) ∧ (∀ e ∈ made s, headed C sc e ≤ n) ∧
    (∀ c ∈ tried C sc s, c ≤ n) ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, spread C sc t ≤ n := by
  have fold {l : List Nat} : l.foldr max 0 ≤ n ↔ ∀ c ∈ l, c ≤ n := by
    induction l <;> simp_all [Nat.max_le]
  simp only [spread, fold]; rw [RawStmt.flatMapDeep_eq]; simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  grind
/-- A statement that makes no call costs no more than its parts, all read as assigned. -/
theorem stmt_le {s : RawStmt} (own : ∀ e ∈ s.exprs, arity C sc true e ≤ n) (none : made s = []) (call : tried C sc s = [])
    (all : ∀ b ∈ s.blocks, ∀ t ∈ b, spread C sc t ≤ n) : spread C sc s ≤ n :=
  spread_le.mpr ⟨fun e he => Nat.le_trans (below e) (own e he), fun e he => own e (by
    unfold direct at he; split at he <;> simp_all [RawStmt.exprs]), by rw [none]; nofun, by rw [call]; nofun, all⟩
theorem literal_le (bs : List Nat) : spread C sc (.revertRaw (.bytesLit bs)) ≤ n := by
  rw [spread_le]; exact ⟨fun e he => by cases List.mem_singleton.mp he; simp [literal_zero], nofun, nofun, nofun, nofun⟩
theorem candidate_le [FreshNames] : spread C sc (candidateCall res as f) ≤ full as.length (most (arity C sc true) as) := by
  have own := call_le (C := C) (sc := sc) (v := true) f as
  have low := call_le (C := C) (sc := sc) (v := false) f as
  have all := fun a (ha : a ∈ as) =>
    Nat.le_trans (below (C := C) (sc := sc) a) (Nat.le_trans (le_most ha) (full_le (n := as.length)))
  rcases res with _ | ⟨x, p⟩ <;> refine spread_le.mpr ⟨?_, ?_, ?_, nofun, nofun⟩ <;>
    simp_all [candidateCall, RawStmt.exprs, direct, made, roots, headed, head_le, name_le]
/-! ## What the dispatches write -/
/-- Bounds a written statement that makes no call by its expressions, with the bounds in the context. -/
local macro "calm" : tactic => `(tactic| repeat' first
  | assumption | exact name_le _ | exact num_le _ | exact literal_le _ | exact address_le _ | exact List.forall_mem_nil _
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  | refine stmt_le ?_ rfl rfl ?_
  | refine node_le rfl ?_)
/-- An external call. `#selector` can have an argument more than the parent, but is free if it is in scope. -/
theorem external_le {r : RawExpr} {g : String} {s : RawStmt} (gen : GeneratedExtCall r g as s)
    (hr : arity C sc true r ≤ n) (ha : ∀ a ∈ as, arity C sc true a ≤ n)
    (room : g = "#selector" ∨ full as.length (most (arity C sc true) as) ≤ n) : spread C sc s ≤ n := by
  have all : ∀ e ∈ r :: as, arity C sc true e ≤ n := List.forall_mem_cons.mpr ⟨hr, ha⟩
  have call : ∀ c ∈ (if Declared sc g then [head sc g as.length (most (arity C sc true) as)] else []), c ≤ n := by
    split
    · next d => exact fun c hc => List.mem_singleton.mp hc ▸ room.elim (fun e => by
        subst e; rw [head, if_pos ⟨d, by decide, unheld.2.2⟩]; exact most_le.mpr ha) (Nat.le_trans head_le)
    · exact nofun
  cases gen <;> refine spread_le.mpr ⟨fun e he => Nat.le_trans (below e) (all e he), nofun, nofun, by simpa [tried] using call, ?_⟩ <;> calm
theorem selectorChain_le {r sl : String} {j : Nat} {s : RawStmt} (h : SelectorChain r sl as j s)
    (ha : ∀ a ∈ as, arity C sc true a ≤ n) (room : full as.length (most (arity C sc true) as) ≤ n) : spread C sc s ≤ n := by
  induction h with
  | other e => exact external_le e (name_le _) (List.forall_mem_cons.mpr ⟨name_le _, ha⟩) (.inl rfl)
  | test h sel _ e ih => have := external_le e (name_le _) ha (.inr room); calm
theorem memoryChain_le {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (htag : arity C sc true tag ≤ n) (hn : DispatchNames as) (len : full as.length 0 ≤ n)
    (hf : fail = .revert ∨ fail = panicRevert) : spread C sc (CallArm.memoryChain tag dst as fail cands) ≤ n := by
  have call c : arity C sc true (.call c as) ≤ n := Nat.le_trans (call_le c as) (by rwa [names_zero hn])
  unfold CallArm.memoryChain; induction cands with
  | nil => rcases hf with rfl | rfl <;> calm
  | cons c cs ih => have := call c.1; calm
theorem operand_le {e : RawExpr} (h : Operand args e) (hn : most (arity C sc true) args ≤ n) :
    arity C sc true e ≤ n := by
  rcases h with h | ⟨z, rfl⟩ <;> first | exact name_le z | exact Nat.le_trans (le_most h) hn
theorem capture_le {s : RawStmt} (h : Capture (Operand args) s) (hn : most (arity C sc true) args ≤ n) :
    spread C sc s ≤ n := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;> have := operand_le he hn <;> calm
/-! ## The condition on the other routes -/
/-- **The condition on a parent and a call that it requests**: the front does not rise. -/
def Keeps (C : Contract) (parent : Call) (sc : ElabScope) (child : Call) (sc' : ElabScope) : Prop :=
  front C child sc' ≤ front C parent sc
/-- **The steps to a `.callRet` do not rise** from the hoist of a `Dispatched` call, from a statement that makes
the call, from one that assigns a `Dispatched` or `Routed` call, or from a `try` of a function in scope, on
arguments that are no more and cost no more. -/
theorem enters (len : args.length ≤ as.length)
    (le : most (arity C (bare sc) true) args ≤ most (arity C (bare sc) true) as) : (Dispatched C (bare sc) f as →
      front C (.callRet f args res w t c₀ rn sf) sc ≤ front C (.hoist (.call f as)) sc) ∧
    ∀ s, (.call f as ∈ made s ∨ .call f as ∈ direct s ∧ (Dispatched C (bare sc) f as ∨ Routed C (bare sc) f as) ∨
        Declared sc f ∧ ∃ r rets ok err code pnc other, s = .tryCall r f as rets ok err code pnc other) →
      front C (.callRet f args res w t c₀ rn sf) sc ≤ front C (.stmt s) sc := by
  have base : front C (.callRet f args res w t c₀ rn sf) sc ≤ front C (.callRet f as res w t c₀ rn sf) sc := by
    simp only [front, head]; split <;> first | exact le | exact full_mono len le
  have hoisted (v) (d : Dispatched C (bare sc) f as) := show _ ≤ arity C (bare sc) v (.call f as) by
    rw [arity, if_pos d, arities_most]; exact base
  refine ⟨hoisted _, fun s h => ?_⟩
  have low := spread_le.mp (Nat.le_refl (spread C (bare sc) s))
  rcases h with h | ⟨h, d⟩ | ⟨d, _, _, _, _, _, _, _, rfl⟩
  · exact Nat.le_trans base (low.2.2.1 _ h)
  rotate_left
  · exact Nat.le_trans base (low.2.2.2.1 _ (by rw [tried, if_pos d]; exact .head _))
  refine Nat.le_trans ?_ (low.2.1 _ h); by_cases e : Dispatched C (bare sc) f as
  · exact hoisted _ e
  · rw [arity, if_neg e, if_pos ⟨rfl, d.resolve_left e⟩, arities_most]; exact Nat.le_trans base head_le
/-- The call of a named construction's arguments in the order of the members costs no more than the construction. -/
theorem named_le (f ns as) : arity C sc false (.call f
    (((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip as)).getD (.num 0))) ≤
      arity C sc true (.named f ns as) := by
  refine Nat.le_trans (call_le _ _) ?_; rw [arity, arities_most]
  refine full_mono (by simp; omega) (most_le.mpr fun a ha => ?_)
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  cases found : lookupBy g (ns.zip as) with
  | none => exact num_le 0
  | some b => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem found)).2
theorem output_le (out : ∀ e e', R e e' → arity C sc true e' ≤ arity C sc true e) {b : RawExpr}
    (o : Output R a b) : arity C sc true b ≤ arity C sc true a := by
  rcases o with ⟨x, rfl⟩ | o <;> first | exact name_le x | exact out _ _ o
/-- **What hoisting an expression requests costs no more than it**, if no output costs more than its source. -/
theorem requests_le (out : ∀ e e', R e e' → arity C (bare sc) true e' ≤ arity C (bare sc) true e)
    (r : Requests C R a i) : front C i sc ≤ arity C (bare sc) false a := by
  induction r with
  | call f as => exact Nat.le_refl _
  | named f ns as => exact Nat.le_trans (named_le f ns as) (by simp only [arity]; exact Nat.le_refl _)
  | @operand e a i m _ ih =>
    refine Nat.le_trans ih (Nat.le_trans (below a) ?_)
    cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at m <;>
      simp only [arity] <;> rcases m with rfl | rfl | rfl <;> omega
  | @generated e s g =>
    rw [plain_eq (by cases g <;> rfl)]
    have part {a b} (h : a ∈ e.parts) (o : Output R a b) := Nat.le_trans (output_le out o) (le_most h)
    have self {a} (h : a ∈ e.parts) := le_most (g := arity C (bare sc) true) h
    simp only [front]
    generalize most (arity C (bare sc) true) e.parts = N at part self ⊢
    cases g with
    | assign o => have := self (.head _); have := part (.tail _ (.head _)) o; calm
    | opAssign op l r => have := self (.head _); have := self (.tail _ (.head _)); calm
    | ternary T x o m =>
      have := part (.head _) (.inr o); have := self (.tail _ (.head _)); have := self (.tail _ (.tail _ (.head _)))
      rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, m⟩⟩⟩ <;> first | cases m | calm
    | @shortCircuit op _ _ _ _ x _ o m =>
      have := part (.head _) (.inr o); have := self (.tail _ (.head _))
      rcases m with _ | ⟨_, _ | ⟨_, m⟩⟩ <;> first | cases m | (cases op == .and <;> calm)
    | power T r i oa ob m =>
      have := part (.head _) oa; have := part (.tail _ (.head _)) ob
      rcases m with _ | ⟨_, _ | ⟨_, m⟩⟩ <;> first | cases m | calm
/-- **The condition holds at every request of the call tail**, under the same hypothesis on outputs. -/
theorem tail (out : ∀ e e', R e e' → arity C (bare sc) true e' ≤ arity C (bare sc) true e)
    (r : TailRequest C R sc f args i) : Keeps C (.hoist (.call f args)) sc i sc := by
  have low {f args} (d : Dispatched C sc f args) : front C (.hoist (.call f args)) sc =
      head (bare sc) f args.length (most (arity C (bare sc) true) args) := by
    simp only [front]; rw [arity, if_pos (show Dispatched C (bare sc) f args from
      ⟨⟨d.enters.generic, d.enters.literal, d.enters.later⟩, d.unselected, d.plain⟩), arities_most]
  have cover {f args a} (d : Dispatched C sc f args) (h : a ∈ args) :
      arity C (bare sc) true a ≤ front C (.hoist (.call f args)) sc := by
    rw [low d]; refine Nat.le_trans (le_most h) ?_
    unfold head; split <;> first | exact Nat.le_refl _ | exact full_le
  have struct {f args a} (l : Literal C sc f args) (h : a ∈ args) :
      arity C (bare sc) true a ≤ front C (.hoist (.call f args)) sc := by
    have e : Struct C (bare sc) f args :=
      ⟨⟨l.enters.generic, l.enters.literal, l.enters.later⟩, l.unselected, undeclared_iff.mp l.undeclared, l.members⟩
    refine Nat.le_trans (arities_most (C := C) (sc := bare sc) (v := true) args ▸ le_most h) ?_
    rw [front, arity, if_neg fun d => by have := d.plain; simp_all [l.undeclared, l.members], if_neg nofun, if_pos (.inr e)]
    unfold held; split <;> first | exact Nat.le_refl _ | exact Nat.le_max_left _ _
  have operand {f args h rest e} (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) :
      arity C (bare sc) true e ≤ front C (.hoist (.call f args)) sc := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
      first | exact name_le _ | exact cover v.dispatched (.head _) | exact cover v.dispatched (.tail _ he) |
        exact cover v.dispatched he
  unfold Keeps; cases r with
  | conversion _ _ r => exact Nat.le_trans (requests_le out r) (arg_le (.head _))
  | argument _ _ m r => exact Nat.le_trans (requests_le out r) (arg_le m)
  | base _ r =>
    refine Nat.le_trans (requests_le out r) (Nat.le_trans (Nat.le_trans (below _) ?_) (arg_le (a := .field _ "push") (.head _)))
    simp only [arity]; exact Nat.le_refl _
  | lateCopy T y x d => unfold front; calm
  | @declaredResult f args args' res w rn d n k a l s =>
    have m : most (arity C (bare sc) true) args' ≤ most (arity C (bare sc) true) args := most_le.mpr fun b hb => by
      rcases a b hb with h | ⟨a, h, o⟩ <;> first | exact le_most h | exact Nat.le_trans (output_le out o) (le_most h)
    rw [low d]; simp only [front, head]; split <;> first | exact m | exact full_mono l m
  | valueResult x w v => rw [low v.dispatched]; exact Nat.le_refl _
  | @structCapture f args m n y l _ _ h =>
    have := struct l (List.of_mem_zip h).2
    unfold front at this ⊢; unfold StructLiterals.capture; dsimp only; split <;> calm
  | @structWrite f args values x s l v m =>
    have vals : ∀ e ∈ values, arity C (bare sc) true e ≤ front C (.hoist (.call f args)) sc := by
      rcases v with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩ <;> intro e he
      · exact struct l he
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp he; exact name_le y
    unfold front at vals ⊢
    rcases List.mem_cons.mp m with rfl | m; calm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m; have := vals _ (List.of_mem_zip hp).2; calm
  | push T x d r =>
    have := cover d (.head _); rw [plain_eq rfl] at this
    have := Nat.le_trans (out _ _ r) (most_le.mp this _ (.head _))
    unfold front at this ⊢; calm
  | @redirect g rest d k =>
    rw [low d, head, if_neg fun k => k.2.1 rfl]
    exact Nat.le_trans (call_le _ _) (full_mono (Nat.le_succ _) (Nat.le_max_right _ _))
  | @dispatchCapture f args h rest T y e s v he m =>
    have := operand v he; unfold front at this ⊢
    rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, m⟩⟩⟩⟩ <;> first | cases m | calm
  | @dispatchTree f args h rest tag dst ys cands v t n _ _ =>
    refine memoryChain_le (operand v t) (fun a ha => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact ⟨y, rfl⟩) ?_
      (by split <;> simp [panicRevert])
    rw [low v.dispatched, List.length_map, n]
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨u, _, rfl⟩
    · rw [head, if_neg fun k => k.2.1 rfl]; exact full_mono (Nat.le_succ _) (Nat.zero_le _)
    · rw [head, if_neg fun k => undeclared_iff.mp u k.1]; exact full_mono (Nat.le_refl _) (Nat.zero_le _)
/-- **The condition holds from a statement** to the hoist of its expressions, to its nested statements in any mode
of the scope, and to the reverts written for `require(c, "m")` and for a literal reason. -/
theorem statement {s : RawStmt} {sc' : ElabScope} (funs : sc'.funs = sc.funs) :
    (∀ e ∈ s.exprs, Keeps C (.stmt s) sc (.hoist e) sc') ∧
    (∀ b ∈ s.blocks, ∀ t ∈ b, Keeps C (.stmt s) sc (.stmt t) sc') ∧
    (∀ m, Keeps C (.stmt s) sc (.stmt (.revertMsg m)) sc') ∧
    ∀ m, m.bytesLit?.isSome = true → Keeps C (.stmt s) sc (.stmt (.revertReason m)) sc' := by
  have low := spread_le.mp (Nat.le_refl (spread C (bare sc) s))
  simp only [Keeps, front, bare, funs]; refine ⟨low.1, low.2.2.2.2, fun m => by calm, fun m lit => ?_⟩
  obtain ⟨bs, h⟩ := Option.isSome_iff_exists.mp lit; rw [bytesLit_shape m bs h]
  exact spread_le.mpr ⟨fun e he => by cases List.mem_singleton.mp he; simp [literal_zero], nofun, nofun, nofun, nofun⟩
/-- **The requests of an own expression**, prepared by the passes, need one inequality on the prepared expression. -/
theorem own {s : RawStmt} {e r : RawExpr} (passes : Keeps C (.stmt s) sc (.hoist e) sc)
    (h : r ∈ StmtDecreases.requests C e) : Keeps C (.stmt s) sc (.hoist r) sc :=
  Nat.le_trans (requests_le (R := fun _ _ => False) nofun (ReceiverPushDecreases.requests_mem e r h)) passes
/-! ## The call of a value -/
/-- What `#callValue(h, rest…)` costs. -/
theorem value_eq (h rest) : front C (.callRet callValueName (h :: rest) res w t c₀ rn sf) sc =
    full (rest.length + 1) (most (arity C (bare sc) true) (h :: rest)) := if_neg fun k => k.2.1 rfl
private theorem fewer (h rest) : full rest.length (most (arity C sc true) rest) <
    full (rest.length + 1) (most (arity C sc true) (h :: rest)) := by
  unfold full; cases rest <;> simp [most] <;> omega
variable [FreshNames]
/-- **No clause of `LeadingBounds` rises** at a name that is not entered. -/
theorem dispatch (value : ¬ Entered (bare sc) f) :
    LeadingBounds C (front C) sc f args res (front C (.callRet f args res w t false rn sf) sc) := by
  rw [show front C (.callRet f args res w t false rn sf) sc = _ from if_neg value]
  have up {e} (o : Operand args e) := operand_le (C := C) (sc := bare sc) o (full_le (n := args.length))
  have low {as : List RawExpr} (hn : DispatchNames as) (len : as.length ≤ args.length) :
      full as.length (most (arity C (bare sc) true) as) ≤
        full args.length (most (arity C (bare sc) true) args) := names_zero (v := true) hn ▸ full_mono len (Nat.zero_le _)
  exact {
    capture := fun _ hs => capture_le hs full_le
    destination := fun _ _ => by unfold front; calm
    memoryChain := fun _ _ _ _ ht hn len _ => memoryChain_le (up ht) hn
      (Nat.le_trans (full_mono (Nat.le_refl _) (Nat.zero_le _)) (low hn len)) (by unfold memoryFail; split <;> simp)
    candidate := fun _ _ _ _ hn len => Nat.le_trans candidate_le (low hn (Nat.le_of_eq len))
    selectorChain := fun _ _ _ _ _ _ ha len _ chain => selectorChain_le chain (fun a h => up (ha a h))
      (full_mono len (most_le.mpr fun a h => operand_le (ha a h) (Nat.le_refl _)))
    receiver := fun _ _ _ a => by unfold front; calm
    address := fun _ _ _ => by unfold front; calm, selector := fun _ _ _ _ => by unfold front; calm }
/-- **The component drops at the captured call**, whatever the fresh name spells: an argument fewer. -/
theorem captured (y : String) : front C (.stmt (candidateCall res rest y)) sc <
    front C (.callRet callValueName (h :: rest) res w t c₀ rn sf) sc :=
  value_eq (C := C) h rest ▸ Nat.lt_of_le_of_lt candidate_le (fewer h rest)
/-- **No clause of `CallValueBounds` rises.** -/
theorem callValue : CallValueClauses C sc h rest res w rn fun i =>
    front C i sc ≤ front C (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  have less := fewer (C := C) (sc := bare sc) h rest
  simp only [value_eq]
  have up {e} (o : Operand (h :: rest) e) := operand_le (C := C) (sc := bare sc) o (full_le (n := rest.length + 1))
  exact {
    named := fun _ _ => Nat.le_trans head_le (Nat.le_of_lt less)
    callee := fun _ y => capture_le ⟨h, _, y, .inl (.head _), .inl rfl⟩ full_le
    captured := fun _ => Nat.le_of_lt (Nat.lt_of_le_of_lt candidate_le less)
    member := fun r _ g _ e hr hs => external_le hs
      (hr.elim (fun k => k ▸ by
          subst e; have := up (.inl (.head _)); rw [plain_eq rfl] at this
          exact most_le.mp this _ (.head _)) fun k => k ▸ node_le rfl nofun) (fun _ ha => up (.inl (.tail _ ha))) (.inr (Nat.le_of_lt less))
    capture := fun _ _ hs => capture_le hs full_le
    destination := fun _ _ _ => by unfold front; calm
    memoryChain := fun _ _ _ as _ _ ht hn len _ _ hf => memoryChain_le (up ht) hn
      (full_mono (Nat.le_succ_of_le (Nat.le_of_eq len)) (Nat.zero_le _)) hf }
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {a : α}
/-- **The leading count rises only where the front drops**. The other clauses do not mention the fresh names. -/
theorem leading_pays : CallValueClauses C sc h rest res w rn fun i =>
    leading i sc ≤ leading (.callRet callValueName (h :: rest) res w false false rn sf) sc ∨
    front C i sc < front C (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  obtain ⟨n, c, _, m, o, d, g⟩ :=
    (@EntryResidual.final_callValue sc res w rn sf (.ofPrefixes "se" "sp" "ie" "mv") C h rest).1 fun _ => EntryResidual.default_quiet
  exact .mono (P := fun i => leading i sc < _ + 1 ∨ _) (fun _ => .imp_left Nat.le_of_lt_succ) {
    named := fun g e => .inl (n g e), callee := fun T y => .inl (c T y), captured := fun _ => .inr (captured _)
    member := fun r r' g s e hr hs => .inl (m r r' g s e hr hs), capture := fun e s hs => .inl (o e s hs)
    destination := fun e T y => .inl (d e T y)
    memoryChain := fun e tag dst as cands fail o ns l len fs hf => .inl (g e tag dst as cands fail o ns l len fs hf) }
/-- **`CallValueBounds` at the front, the leading count and any later rank `p` with the bounds.** -/
theorem final (low : CallValueBounds C p sc h rest res w rn a) :
    CallValueBounds C (pair (front C) (pair leading p)) sc h rest res w rn
      (front C (.callRet callValueName (h :: rest) res w false false rn sf) sc,
        leading (.callRet callValueName (h :: rest) res w false false rn sf) sc, a) :=
  callValueBounds_iff_clauses.mpr <| ((callValue (sf := sf)).map₂ (fun _ => And.intro) (leading_pays (sf := sf))).map₂
    (fun _ x z => Prod.lex_def.mpr <| (Nat.lt_or_eq_of_le x.1).imp_right fun e => ⟨e, Prod.lex_def.mpr <|
      (Nat.lt_or_eq_of_le (x.2.resolve_right (Nat.not_lt.mpr (Nat.le_of_eq e.symm)))).imp_right (⟨·, z⟩)⟩)
    (callValueBounds_iff_clauses.mp low)
/-! ## Runs -/
/-- `#callValue() returns (uint)`. -/
private def world : Contract :=
  { vars := [], funs := [(callValueName, { params := [], rets := [("r", .prim .uint)], body := [] })] }
/-- The scope in which every request below is made: a later function, with nothing else set. -/
private def plainScope (sc : ElabScope) : Bool :=
  sc.funs.map (·.1) == [callValueName] && !sc.top && sc.inlined.isEmpty && sc.mutableFreshNames.isEmpty &&
    sc.overflow.isNone && !sc.unchecked && !sc.selfFrame && !sc.retainFailureData && sc.recs.isEmpty
/-- The production body, unfolded `n` times, stopping at the first request at `plainScope` that `stop` picks. -/
private def upTo [FreshNames] (stop : Call → Bool) : Nat → DecodeKnot world
  | 0 => fun _ => throw "fuel"
  | n + 1 => fun i => do
    if stop i && plainScope (← read) then throw "reached" else knotF world (upTo stop n) i
private instance spelling : FreshNames := .ofTable [("abi.encode", "se1")]
/-- `y = e + 1;` reaches `stop`, where `bool8` and `h` are locals of type `function() returns (uint)`. -/
private def reaches (e : RawExpr) (stop : Call → Bool) : Bool :=
  let row (x : String) : String × LocalTy := (x, .val .uint 256 [("#function()returns(uint)", 1)])
  match upTo stop 40 (.stmt (.assign (.name "y") (.binop .add e (.num 1)))) { funs := world.funs, top := false }
      ([row "bool8", row "h", ("y", .val .uint 256 [])], 0) {} with
  | .ok _ => false | .error e => e == "reached"
-- The parameters of `captured_conflict`: `f` is `bool8`, `names` and `as` are `[]`, `h` is `true ? h : h`, `i` is 1
-- and `x` is `se0`, in both `.callRet`s and as the target of both assignments. After these requests the runs fail.
example : TryPushCodings.Written "bool8" := .type .bool 8
#guard seName 0 == "se0" && LeadingCount.lead { funs := world.funs, top := false } (seName 1) == 1
#guard [(· matches .hoist (.call "bool8" [])), (· matches .callRet "bool8" [] (some (.fresh "se" 0, .uint)) _ _ false ..),
  (· matches .stmt (.assign (.name "se0") (.call "#callValue" [])))].all (reaches (.call "bool8" []))
#guard [(· matches .hoist (.call "#callValue" [.ternary (.bool true) (.name "h") (.name "h")])),
  (· matches .callRet "#callValue" [.ternary (.bool true) (.name "h") (.name "h")] (some (.fresh "se" 0, .uint)) _ false false ..),
  (· matches .stmt (.assign (.name "se0") (.call "abi.encode" [])))].all
    (reaches (.call callValueName [.ternary (.bool true) (.name "h") (.name "h")]))
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms final
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.enters' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms enters
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms own

end Solidity.ElabKnotLaws.RankClosed.EntryCaptureFront
