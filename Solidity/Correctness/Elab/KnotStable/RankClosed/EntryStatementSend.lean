import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementEffects
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAllGasSendGeneralOrder

/-!
# The all-gas send where a head costs what its call costs

The comparisons of `StatementCasesV2.StatementFamilies.sendAllGas` at `rank c₁ c₂ q`: the leading count at
the charge `c₁`, the payment at `c₂`, then `q`. `priced c` charges a head and a call alike; `c` may read
the scope. `Arm` lists the four sites with the readers and guards of
`StatementAllGasSendGeneralOrder.anyValueSendV2`, but a write of a declaration only where its target is a
name. The field itself is not derived here. *The two charges* are `DecodeDeclaredSlice.leadV2` with the
reserve 1 and `sliced hoistWeights.call` with the reserve 3, at raised names `K sc`.

* `noRise`: no site rises above `n` in either component, if hoisted values cost no more than their sources
  (`OutputsKeep`) and `n` is at least the value of the send and pays for the head (`HeadPaid`), so also at
  any dearer statement. Of the charge it uses only `Meets`, which the two charges have if `K` raises no
  name in `Written` and agrees at the three readers (`meets_lead`, `meets_sliced`, `meets_charge`).
* `HeadPaid` is the named bound. `value` meets it where a declared `receive` is free (`head_free`), as at
  the two charges if `K` does not raise that name (`receive_free`); otherwise `value` can miss it.
* `descends`: under the hypotheses of `noRise` in both components, `OutputsKeep` included, the rank
  descends at every site if the last component drops at every site.
* `last`: `refined C` drops at every site if what the passes leave fits in the charge of the send (`Fits`)
  and hoisted values weigh no more than their sources (`Within`).
* `final`: the rank at the two charges with `refined C` last descends under `Fits`, `Within` and
  `OutputsKeep` at both charges, if `K` raises neither a name in `Written` nor a declared `receive` and
  agrees at the three readers. `Fits` fails where receiver, amount and target are all names or literals,
  as in `(ok, ) = to.call{value: amount}("");`: the charge of that send is 1, and `write_last_iff` asks
  for more.
* `pays`: under the hypotheses of `noRise` in both components, if the statement pays one more than those
  ask in either, the rank descends at every site before any later component, without `Fits`.

**What fails** with `refined C` last (the comparisons, not the goal):

* `write_fails`: at `(y, ) = 0.call{value: 0}("");` the writes of the outcome tie in all three components,
  at any charges, contract and scope. Production asks for them only after a usable body of `receive`.
* `body_fails`: where a plain `receive` is declared and hoisting may keep the literal 0, the receive
  request does not drop there either, even if the statement pays for the head exactly. Here and in the
  next case the charges meet `Meets`.
* `operand_fails`: the receiver `x[y]` of a `bytes32` ties in the first two components, and the call that
  the passes write for it rises in the last.

**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementSend
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open DispatchReserve (Scheme Part scheme value charge roots scheme_call)
open FreshCallValue (refined)
open LoopCodings (most peak peaks most_le)
open LoopPayment (hoistWeights)
open RankPotential (Within weight weights hoistCost charges weight_pos byteCtx byteAt)
open SlicePayment (sliced)
open TryPushCodings (Written)

/-- **`P` at the four sites of the arm** of `.send T x r a true`, with the preparation, the readers and
the guards of `anyValueSendV2`. The writes are listed for the target of an assignment and for a declared
name: a declaration does not pay for any other target, and the arm refuses it. -/
structure Arm [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (T : Option RawTy)
    (x r a : RawExpr) (sc : ElabScope) (P : Call → ElabScope → Prop) : Prop where
  operands : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ∀ e, e = r' ∨ e = a' → ∀ i, Requests C R e i → P i sc
  body : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    ∀ v, R a' v → ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        P (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc)
  write : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    T = none ∨ (∃ n, x' = .name n) → ∀ b, P (.stmt (.assign x' (.bool b))) sc
  nested : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    T = none ∨ (∃ n, x' = .name n) → P (.stmt (.assign x' (.bool false))) {sc with top := false}

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {T : Option RawTy} {x r a x' r' a' e : RawExpr}
  {sc sc' : ElabScope} {Γ : ECtx} {i : Call} {p : Part} {n : Nat} {c : ElabScope → String → Nat}

theorem Arm.map₂ [FreshNames] {P Q S : Call → ElabScope → Prop} (h : Arm C R T x r a sc P)
    (k : Arm C R T x r a sc Q) (f : ∀ i sc, P i sc → Q i sc → S i sc) : Arm C R T x r a sc S where
  operands _ _ _ _ prep _ he _ q := f _ _ (h.operands _ _ _ _ prep _ he _ q) (k.operands _ _ _ _ prep _ he _ q)
  body _ _ _ _ prep _ hv _ found plain :=
    f _ _ (h.body _ _ _ _ prep _ hv _ found plain) (k.body _ _ _ _ prep _ hv _ found plain)
  write _ _ _ _ prep known b := f _ _ (h.write _ _ _ _ prep known b) (k.write _ _ _ _ prep known b)
  nested _ _ _ _ prep known := f _ _ (h.nested _ _ _ _ prep known) (k.nested _ _ _ _ prep known)

/-! ## The scheme -/

/-- **A head costs what the call costs**, at a charge `c` that may read the scope. -/
abbrev priced (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) : Scheme :=
  scheme (c sc) (c sc) p

/-- **What the comparisons use of a charge**: names of `Written` are free, and the two other readers of
the arm charge as the statement's reader does. -/
structure Meets (c : ElabScope → String → Nat) : Prop where
  free : ∀ sc f, Written f → c sc f = 0
  receive : ∀ sc d, c (receiveReader d sc) = c sc
  branch : ∀ sc : ElabScope, c {sc with top := false} = c sc

/-- `receiveReader` declares the same names. -/
theorem receive_names (d : FunDecl) (sc : ElabScope) (f : String) :
    (receiveReader d sc).funs.all (·.1 != f) = sc.funs.all (·.1 != f) := by
  simp only [receiveReader, List.all_map]
  congr 1; funext q; dsimp only [Function.comp]; split <;> rfl

/-- **A reserve keeps the conditions**, for raised names that may depend on the scope. -/
theorem meets_charge {K : ElabScope → String → Prop} {u : ElabScope → String → Nat} (r₀ : Nat)
    (h : Meets u) (out : ∀ sc f, Written f → ¬ K sc f)
    (receive : ∀ sc d, K (receiveReader d sc) = K sc)
    (branch : ∀ sc : ElabScope, K {sc with top := false} = K sc) :
    Meets fun sc => charge (K sc) r₀ (u sc) where
  free sc f w := (if_neg (out sc f w)).trans (h.free sc f w)
  receive sc d := by simp only [receive, h.receive]
  branch sc := by simp only [branch, h.branch]

/-- The second leading charge meets them. -/
theorem meets_lead : Meets DecodeDeclaredSlice.leadV2 where
  free sc f w := by
    have out := PassCodings.coding_unwritten w
    exact (DecodeDeclaredSlice.leadV2_other fun h => out
      ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ CallCodings.coders) f h)).trans
        (LeadingCount.lead_other out)
  receive sc d := by
    have code : PassCodings.codingIn (receiveReader d sc) = PassCodings.codingIn sc := by
      funext f; simp only [PassCodings.codingIn, CallCodings.coding, receive_names]
    simp only [DecodeDeclaredSlice.leadV2, code]
  branch _ := rfl

/-- The payment charge meets them. -/
theorem meets_sliced : Meets fun _ => sliced hoistWeights.call where
  free _ f w := by
    by_cases lit : f = bytesLitName
    · subst lit; decide
    · exact PassPaymentCharges.sliced_free.free f w lit
  receive _ _ := rfl
  branch _ := rfl

/-! ## Leading count and payment -/

/-- A hoisted value costs no more than its source, at the charge `c`. -/
abbrev OutputsKeep (c : ElabScope → String → Nat) (p : Part) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) : Prop :=
  ∀ e v, R e v → exprPotential (priced c p sc).w v ≤ exprPotential (priced c p sc).w e

/-- Both parts are a landed instance of the passes and of the requests of an expression. -/
private theorem landed [FreshNames] (h : Meets c) (keep : OutputsKeep c p R sc) (s : RawStmt) :
    RaisedStatementEffects.Meets C R (priced c p) sc s := by
  cases p with
  | payment => exact RaisedStatementEffects.payment_meets rfl (h.free sc) keep s
  | leading => exact RaisedStatementEffects.leading_meets rfl (h.free sc) keep s

/-- The passes raise no maximum over a statement. -/
private theorem peak_low [FreshNames] (h : Meets c) {s s' : RawStmt} (prep : Prepared C sc Γ s s') :
    peak (exprPotential (priced c p sc).w) s' ≤ peak (exprPotential (priced c p sc).w) s :=
  (landed (R := fun _ _ => False) h (fun _ _ no => no.elim) s).passes Γ s' prep

/-- **The passes do not raise the amount.** -/
theorem amount_le [FreshNames] (h : Meets c)
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :
    exprPotential (priced c p sc).w a' ≤ exprPotential (priced c p sc).w a := by
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  have split {f : RawExpr → Except String RawExpr} {x r a s}
      (run : (RawStmt.send T x r a true).mapExprsM f = .ok s) :
      ∃ x' r' a', s = .send T x' r' a' true ∧ f a = .ok a' := by
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨_, ha, ⟨⟩⟩ := bind_ok run
    exact ⟨_, _, _, rfl, ha⟩
  obtain ⟨_, _, a₁, rfl, h₁⟩ := split order
  obtain ⟨_, _, a₂, rfl, h₂⟩ := split fn
  obtain ⟨_, mid, ⟨⟩⟩ := bind_ok bytes
  obtain ⟨_, _, a₃, rfl, h₃⟩ := split mid
  obtain ⟨_, _, _, ⟨⟩, h₄⟩ := split narrow
  have prep : Prepared C sc Γ (.eval [a]) (.eval [a']) := by
    refine ⟨.eval [a₁], .eval [a₂], .eval [a₃], ?_⟩
    simp only [bytesStmt, RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, h₁, h₂, h₃, h₄]
    exact ⟨rfl, rfl, rfl, rfl⟩
  simpa [peak, RawStmt.exprs, most, peaks, RawStmt.blocks] using peak_low (p := p) h prep

/-- **What hoisting requests costs no more than its expression**, if hoisted values cost no more. -/
theorem request_cost [FreshNames] (h : Meets c) (keep : OutputsKeep c p R sc) (q : Requests C R e i) :
    value (priced c p) i sc ≤ exprPotential (priced c p sc).w e := by
  have free : value (priced c p) i sc = value (RaisedStatementEffects.freed (priced c p)) i sc := by
    induction q with
    | operand _ _ ih => exact ih
    | generated g =>
      rw [RaisedStatementEffects.plain_value (.generated g),
        RaisedStatementEffects.plain_value (.generated g)]; rfl
    | _ => rfl
  exact free ▸ (landed h keep (.eval [e])).requests e i q

/-- **The named bound: what the statement has to pay for its head**, `receive` with the source amount,
asked only where `receive` passes the guards. `head_free` gives it at `value` where the head is free. -/
abbrev HeadPaid (c : ElabScope → String → Nat) (p : Part) (sc : ElabScope) (a : RawExpr) (n : Nat) : Prop :=
  ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
    (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
      (priced c p sc).root (.call "receive" [a]) ≤ n

/-- The send at `value`: its own expressions, without the target in a declaration. -/
theorem send_value : value (priced c p) (.stmt (.send T x r a true)) sc =
    most (exprPotential (priced c p sc).w) (RawStmt.send T x r a true).exprs := by
  rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]
  simp [peak, roots, RawStmt.blocks, most, ElabLoopMeasure.stmtCount]

/-- **`value` pays for the head where a declared `receive` is free.** -/
theorem head_free (free : ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      c sc "receive" = 0)
    (whole : value (priced c p) (.stmt (.send T x r a true)) sc ≤ n) : HeadPaid c p sc a n := by
  intro d found _
  rw [send_value] at whole
  have := most_le.mp whole a (by cases T <;> simp [RawStmt.exprs])
  simp only [Scheme.root, scheme_call, free d found, exprPotentials]; omega

/-- **At the two charges a declared `receive` is free**, unless it is a raised name. -/
theorem receive_free {K : String → Prop} (out : ¬ K "receive") (r₀ : Nat) :
    charge K r₀ (DecodeDeclaredSlice.leadV2 sc) "receive" = 0 ∧
      charge K r₀ (sliced hoistWeights.call) "receive" = 0 :=
  ⟨(if_neg out).trans ((DecodeDeclaredSlice.leadV2_other (by decide)).trans
    (LeadingCount.lead_other (by decide))), (if_neg out).trans (by decide)⟩

/-- An outcome write costs its target. -/
theorem write_value (x : RawExpr) (b : Bool) :
    value (priced c p) (.stmt (.assign x (.bool b))) sc = exprPotential (priced c p sc).w x := by
  rw [value, Scheme.weight, RawStmt.flatMapDeep_eq]
  have atom : (priced c p sc).w.atom = 0 := (DispatchReserve.scheme_light ..).atom
  simp [peak, roots, RawStmt.blocks, RawStmt.exprs, most, ElabLoopMeasure.stmtCount, exprPotential, atom]

/-- **No site rises above `n`**, in the leading count and in the payment, if hoisted values cost no more
than their sources (`OutputsKeep`) and `n` is at least the value of the send and pays for the head:
so `n` may be the value, or that and any charge more. -/
theorem noRise [FreshNames] (h : Meets c) (keep : OutputsKeep c p R sc)
    (whole : value (priced c p) (.stmt (.send T x r a true)) sc ≤ n) (head : HeadPaid c p sc a n) :
    Arm C R T x r a sc fun i sc' => value (priced c p) i sc' ≤ n := by
  rw [send_value] at whole
  have own {Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) :=
    most_le.mp (Nat.le_trans (by simpa [peak, RawStmt.blocks] using peak_low (p := p) h prep) whole)
  have target {Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
      (known : T = none ∨ ∃ m, x' = .name m) : exprPotential (priced c p sc).w x' ≤ n := by
    rcases known with rfl | ⟨m, rfl⟩
    · exact own prep x' (by simp [RawStmt.exprs])
    · cases p <;> exact Nat.zero_le _
  constructor
  · intro Γ x' r' a' prep e he i q
    refine Nat.le_trans (request_cost h keep q) (own prep e ?_)
    rcases he with rfl | rfl <;> cases T <;> simp [RawStmt.exprs]
  · intro Γ x' r' a' prep v out d found plain
    have := keep _ _ out
    have := amount_le (p := p) h prep
    have := head d found plain
    have same : priced c p (receiveReader d sc) = priced c p sc :=
      congrArg (fun k => scheme k k p) (h.receive sc d)
    simp only [Scheme.root, value, same, exprPotentials] at this ⊢; omega
  · intro Γ x' r' a' prep known b
    rw [write_value]; exact target prep known
  · intro Γ x' r' a' prep known
    rw [write_value]; simp only [priced, h.branch]; exact target prep known

/-! ## The last component -/

/-- What the landed potential charges a send for its own expressions. -/
abbrev room (C : Contract) (T : Option RawTy) (x r a : RawExpr) (sc : ElabScope) : Nat :=
  charges C sc false (RawStmt.send T x r a true).exprs

theorem refined_send : refined C (.stmt (.send T x r a true)) sc = 4 * (1 + room C T x r a sc) := by
  show 4 * (1 + max _ 0) = _
  rw [Nat.max_zero]; rfl

/-- `receive` is declared at its own reader. -/
private theorem receive_declared {d : FunDecl}
    (found : sc.funs.find? (·.1 == "receive") = some ("receive", d)) :
    (receiveReader d sc).funs.any (·.1 == "receive") = true := by
  have here : sc.funs.any (·.1 == "receive") = true :=
    List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩
  have := receive_names d sc "receive"
  simp only [List.all_eq_not_any_not, bne, Bool.not_not] at this
  simpa [here] using this

/-- **The receive request drops exactly if its value weighs less than the charge of the send**: where
`receive` is declared its call costs one more than its argument. -/
theorem receive_last_iff {d : FunDecl} {v : RawExpr}
    (found : sc.funs.find? (·.1 == "receive") = some ("receive", d)) :
    refined C (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc) <
      refined C (.stmt (.send T x r a true)) sc ↔ weight C v < room C T x r a sc := by
  have declared := receive_declared found
  rw [refined_send]
  simp only [refined, RankPotential.callCost]
  rw [if_pos ⟨by decide, declared⟩]
  simp only [weights]; omega

/-- **An outcome write drops exactly if its target, and the literal, cost less than the charge of the
send**, in the statement's scope and in a branch. -/
theorem write_last_iff (x' : RawExpr) (b t : Bool) :
    refined C (.stmt (.assign x' (.bool b))) {sc with top := t} <
      refined C (.stmt (.send T x r a true)) sc ↔
    RankPotential.charge C sc true x' < room C T x r a sc ∧ 1 < room C T x r a sc := by
  have other : FreshCallValue.selfCall? (.assign x' (.bool b)) = none := by cases x' <;> rfl
  have cost : RankPotential.stmtCost C {sc with top := t} (.assign x' (.bool b)) =
      1 + max (max (RankPotential.charge C sc true x') (max 1 0)) 0 := rfl
  rw [refined_send]
  simp only [refined, other, cost]; omega

/-- Every prepared receiver stays in the charge of the send, and every amount below it, as every target
that `Arm` lists a write for. -/
abbrev Fits [FreshNames] (C : Contract) (T : Option RawTy) (x r a : RawExpr) (sc : ElabScope) : Prop :=
  ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
    hoistCost C r' ≤ room C T x r a sc ∧ weight C a' < room C T x r a sc ∧
      (T = none ∨ (∃ n, x' = .name n) → RankPotential.charge C sc true x' < room C T x r a sc)

/-- **The last component drops at every site** if every prepared receiver, amount and target stays in the
charge of the send (the receiver may reach it, the amount and the target may not) and hoisted values weigh
no more than their sources (`Within`). -/
theorem last [FreshNames] (narrow : ∀ e v, R e v → Within C e v) (fits : Fits C T x r a sc) :
    Arm C R T x r a sc fun i sc' => refined C i sc' < refined C (.stmt (.send T x r a true)) sc := by
  have write {Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true))
      (known : T = none ∨ ∃ n, x' = .name n) (b t) :=
    have ⟨_, ha, hx⟩ := fits _ _ _ _ prep
    (write_last_iff (C := C) (sc := sc) (T := T) (x := x) (r := r) (a := a) x' b t).mpr
      ⟨hx known, Nat.lt_of_le_of_lt (weight_pos a') ha⟩
  constructor
  · intro Γ x' r' a' prep e he i q
    have ⟨hr, ha, _⟩ := fits _ _ _ _ prep
    have := RankPotential.hoistCost_le (C := C) a'
    have own : hoistCost C e ≤ room C T x r a sc := by rcases he with rfl | rfl <;> omega
    refine RefinedPotential.transfer_stmt rfl (Nat.lt_of_le_of_lt
      (Try.request_le (TailLexLift.requests_mono narrow q)) ?_)
    show hoistCost C e < 1 + max (room C T x r a sc) 0
    omega
  · exact fun Γ x' r' a' prep v out d found _ => (receive_last_iff found).mpr
      (Nat.lt_of_le_of_lt (narrow _ _ out) (fits _ _ _ _ prep).2.1)
  · exact fun Γ x' r' a' prep known b => write prep known b sc.top
  · exact fun Γ x' r' a' prep known => write prep known false false

/-! ## The rank -/

/-- The leading count at `c₁`, the payment at `c₂`, then `q`. -/
abbrev rank (c₁ c₂ : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (priced c₁ .leading)) (value (priced c₂ .payment))) q

variable {c₁ c₂ : ElabScope → String → Nat} {q : Call → ElabScope → Nat} {n₁ n₂ m m₁ m₂ : Nat}

/-- The order of the triple, read off its parts. -/
private theorem below_iff {a b c a' b' c' : Nat} :
    WellFoundedRelation.rel (((a, b), c) : (Nat × Nat) × Nat) ((a', b'), c') ↔
      a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  change Prod.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·) _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq]; omega

section Rank
variable [FreshNames] (h₁ : Meets c₁) (h₂ : Meets c₂)
  (keep₁ : OutputsKeep c₁ .leading R sc) (keep₂ : OutputsKeep c₂ .payment R sc)
  (whole₁ : value (priced c₁ .leading) (.stmt (.send T x r a true)) sc ≤ n₁)
  (whole₂ : value (priced c₂ .payment) (.stmt (.send T x r a true)) sc ≤ n₂)
  (head₁ : HeadPaid c₁ .leading sc a n₁) (head₂ : HeadPaid c₂ .payment sc a n₂)
include h₁ h₂ keep₁ keep₂ whole₁ whole₂ head₁ head₂

/-- **One more in the leading count or in the payment is enough**, under the hypotheses of `noRise` in
both components, whatever the last component does. -/
theorem pays (more : n₁ < m₁ ∨ n₁ = m₁ ∧ n₂ < m₂) :
    Arm C R T x r a sc fun i sc' => WellFoundedRelation.rel (rank c₁ c₂ q i sc') ((m₁, m₂), m) :=
  (noRise h₁ keep₁ whole₁ head₁).map₂ (noRise h₂ keep₂ whole₂ head₂) fun _ _ _ _ =>
    below_iff.mpr (by omega)

/-- **The rank descends at every site** if the last component drops at every site, under the hypotheses of
`noRise` in both components. -/
theorem descends (low : Arm C R T x r a sc fun i sc' => q i sc' < m) :
    Arm C R T x r a sc fun i sc' => WellFoundedRelation.rel (rank c₁ c₂ q i sc') ((n₁, n₂), m) :=
  ((noRise h₁ keep₁ whole₁ head₁).map₂ (noRise h₂ keep₂ whole₂ head₂) fun _ _ => And.intro).map₂ low
    fun _ _ ⟨_, _⟩ _ => below_iff.mpr (by omega)

end Rank

/-- **The rank at the two charges, with the raised names `K sc` and `refined C` last**, at `value` itself:
it descends at every site under all of these: hoisted values cost no more than their sources at both charges
(`OutputsKeep`) and weigh no more (`Within`), `Fits`, and `K` raises neither a declared `receive` nor a
name in `Written` and agrees at the three readers. -/
theorem final [FreshNames] {K : ElabScope → String → Prop} (out : ∀ sc f, Written f → ¬ K sc f)
    (receive : ∀ sc d, K (receiveReader d sc) = K sc)
    (branch : ∀ sc : ElabScope, K {sc with top := false} = K sc)
    (plain : sc.funs.any (·.1 == "receive") = true → ¬ K sc "receive")
    (narrow : ∀ e v, R e v → Within C e v) (fits : Fits C T x r a sc) :
    let c₁ := fun sc => charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc)
    let c₂ := fun sc => charge (K sc) 3 (sliced hoistWeights.call)
    OutputsKeep c₁ .leading R sc → OutputsKeep c₂ .payment R sc →
    Arm C R T x r a sc fun i sc' => WellFoundedRelation.rel (rank c₁ c₂ (refined C) i sc')
      (rank c₁ c₂ (refined C) (.stmt (.send T x r a true)) sc) := fun keep₁ keep₂ =>
  have free {d} (found : sc.funs.find? (·.1 == "receive") = some ("receive", d)) :=
    plain (List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩)
  descends (meets_charge 1 meets_lead out receive branch) (meets_charge 3 meets_sliced out receive branch)
    keep₁ keep₂ (Nat.le_refl _) (Nat.le_refl _)
    (head_free (fun _ found => (receive_free (free found) 1).1) (Nat.le_refl _))
    (head_free (fun _ found => (receive_free (sc := sc) (free found) 3).2) (Nat.le_refl _))
    (last narrow fits)

/-! ## Where the last component does not drop -/

variable [FreshNames]

/-- The passes keep the literal 0 and a name. -/
private theorem zero_prepared (y : String) : Prepared C sc Γ
    (.send T (.name y) (.num 0) (.num 0) true) (.send T (.name y) (.num 0) (.num 0) true) := by
  refine ⟨.send T (.name y) (.num 0) (.num 0) true, .send T (.name y) (.num 0) (.num 0) true,
    .send T (.name y) (.num 0) (.num 0) true, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bytesStmt, RawStmt.mapExprsM, (orderNamed_leaves sc.funs).1,
      (orderNamed_leaves sc.funs).2.1, (fnPure_other C Γ).1, (fnPure_other C Γ).2.1,
      (bytesPure_other C Γ).1, (bytesPure_other C Γ).2.1, (narrowPure_other C sc.unchecked Γ).1,
      (narrowPure_other C sc.unchecked Γ).2.1, pure_bind] <;> rfl

/-- **The rank with `refined C` last does not descend at `(y, ) = 0.call{value: 0}("");`**, in every
contract and scope and at any charges: the outcome writes tie with it in all three components. -/
theorem write_fails (y : String) : ¬ Arm C R T (.name y) (.num 0) (.num 0) sc fun i sc' =>
    WellFoundedRelation.rel (rank c₁ c₂ (refined C) i sc')
      (rank c₁ c₂ (refined C) (.stmt (.send T (.name y) (.num 0) (.num 0) true)) sc) := fun arm => by
  have low := below_iff.mp (arm.write [] _ _ _ (zero_prepared y) (.inr ⟨y, rfl⟩) true)
  have one (c p) : value (priced c p) (.stmt (.assign (.name y) (.bool true))) sc =
      value (priced c p) (.stmt (.send T (.name y) (.num 0) (.num 0) true)) sc := by
    rw [write_value, send_value]; cases T <;> cases p <;> rfl
  have last : refined C (.stmt (.assign (.name y) (.bool true))) sc =
      refined C (.stmt (.send T (.name y) (.num 0) (.num 0) true)) sc := by cases T <;> rfl
  simp only [one, last] at low; omega

/-- **Nor to the receive request**, where a declared `receive` passes the guards and hoisting may keep
the literal 0, at charges that meet `Meets`, even if the statement pays for the head: at most the charge of
the head is not enough. -/
theorem body_fails (h₁ : Meets c₁) (h₂ : Meets c₂) (refl : R (.num 0) (.num 0)) {d : FunDecl}
    (found : sc.funs.find? (·.1 == "receive") = some ("receive", d))
    (plain : (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true)
    (exact₁ : n₁ ≤ (priced c₁ .leading sc).root (.call "receive" [.num 0]))
    (exact₂ : n₂ ≤ (priced c₂ .payment sc).root (.call "receive" [.num 0])) (y : String) :
    ¬ Arm C R T (.name y) (.num 0) (.num 0) sc fun i sc' =>
      WellFoundedRelation.rel (rank c₁ c₂ (refined C) i sc')
        ((n₁, n₂), refined C (.stmt (.send T (.name y) (.num 0) (.num 0) true)) sc) := fun arm => by
  have low := below_iff.mp (arm.body [] _ _ _ (zero_prepared y) _ refl d found plain)
  have last := (receive_last_iff (C := C) (T := T) (x := .name y) (r := .num 0) (a := .num 0)
    (v := .num 0) found).mp
  have light : ¬ weight C (.num 0) < room C T (.name y) (.num 0) (.num 0) sc := by
    cases T <;> exact Nat.lt_irrefl 1
  simp only [value, priced, h₁.receive, h₂.receive, Scheme.root] at low exact₁ exact₂
  have := fun h => light (last h)
  omega

/-- The passes at `(y, ) = x[y].call{value: 0}("");` where `x` is a `bytes32`. -/
private theorem byte_prepared (y : String) : Prepared C sc byteCtx
    (.send T (.name y) (.index (.name "x") (.name "y")) (.num 0) true)
    (.send T (.name y) (byteAt (.name "y")) (.num 0) true) := by
  have known : bytesOf? C byteCtx (.name "x") = some 32 := by
    rw [bytesOf?_name]; simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have plain : (RawExpr.name "y").hasIncDec = false := by
    simp only [RawExpr.hasIncDec, RawExpr.any]; rfl
  have byte : bytesPure C byteCtx (.index (.name "x") (.name "y")) = pure (byteAt (.name "y")) := by
    rw [bytesPure_index]
    simp only [(bytesPure_other C byteCtx).2.1, known, plain, pure_bind]; rfl
  have order : (RawExpr.index (.name "x") (.name "y")).orderNamed sc.funs =
      pure (.index (.name "x") (.name "y")) := rfl
  refine ⟨.send T (.name y) (.index (.name "x") (.name "y")) (.num 0) true,
    .send T (.name y) (.index (.name "x") (.name "y")) (.num 0) true,
    .send T (.name y) (byteAt (.name "y")) (.num 0) true, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bytesStmt, RawStmt.mapExprsM, (orderNamed_leaves sc.funs).1, order, byte, byteAt,
      (orderNamed_leaves sc.funs).2.1, (fnPure_other C byteCtx).1, (fnPure_other C byteCtx).2.1,
      fnPure_index, (bytesPure_other C byteCtx).1, (bytesPure_other C byteCtx).2.1,
      (narrowPure_other C sc.unchecked byteCtx).1, (narrowPure_other C sc.unchecked byteCtx).2.1,
      narrowPure_call, List.mapM_cons, List.mapM_nil, pure_bind] <;> rfl

/-- **An operand that a pass rewrites can rise in the last component**, while the other two tie at charges
that meet `Meets`: the receiver `x[y]` of a `bytes32` becomes `uint8(#bytesIndex(x, y, 32))`. -/
theorem operand_fails (h₁ : Meets c₁) (h₂ : Meets c₂) (y : String) :
    ¬ Arm C R T (.name y) (.index (.name "x") (.name "y")) (.num 0) sc fun i sc' =>
      WellFoundedRelation.rel (rank c₁ c₂ (refined C) i sc')
        (rank c₁ c₂ (refined C)
          (.stmt (.send T (.name y) (.index (.name "x") (.name "y")) (.num 0) true)) sc) := fun arm => by
  have low := below_iff.mp (arm.operands _ _ _ _ (byte_prepared y) _ (.inl rfl) _ (.call _ _))
  have written : c₁ sc "uint8" = 0 ∧ c₁ sc bytesIndexName = 0 ∧ c₂ sc "uint8" = 0 ∧
      c₂ sc bytesIndexName = 0 :=
    ⟨h₁.free _ _ (.fixed (by decide)), h₁.free _ _ (.fixed (by decide)),
      h₂.free _ _ (.fixed (by decide)), h₂.free _ _ (.fixed (by decide))⟩
  have zero (c p) : value (priced c p) (.stmt (.send T (.name y) (.index (.name "x") (.name "y"))
      (.num 0) true)) sc = 0 := by rw [send_value]; cases T <;> cases p <;> rfl
  have high : 8 + RankPotential.weights C [.call bytesIndexName [.name "x", .name "y", .num 32]] ≤
      hoistCost C (byteAt (.name "y")) := RankPotential.weights_lt_hoistCost "uint8" _
  have rises : refined C (.hoist (byteAt (.name "y"))) sc = 4 * hoistCost C (byteAt (.name "y")) := by
    simp only [refined, byteAt]; exact if_neg fun h => absurd h.1 (by decide)
  have send : refined C (.stmt (.send T (.name y) (.index (.name "x") (.name "y")) (.num 0) true)) sc =
      12 := by cases T <;> rfl
  simp only [byteAt, zero] at low rises high
  omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementSend.final' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms final
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementSend.write_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms write_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementSend.operand_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms operand_fails

end Solidity.ElabKnotLaws.RankClosed.EntryStatementSend
