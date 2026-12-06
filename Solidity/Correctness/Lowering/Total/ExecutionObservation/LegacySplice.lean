import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.StmtProgress

namespace Solidity.Source.LegacySplice

open EM

private def restoreAt {D : Layout} {Δ : RCtx} (l : Locals D Δ) (Γ : RCtx) (n : Nat) :
    R (Locals D Γ) :=
  if h : Δ.drop n = Γ then pure (h ▸ l.drop n) else stuck "scope"

private theorem restore_cons {D : Layout} {Γ Δ : RCtx} {τ : STy} (v : Val D τ)
    (l : Locals D Δ) (small : Γ.length ≤ Δ.length) :
    (Locals.cons v l).restore Γ = l.restore Γ := by
  have size : (τ :: Δ).length - Γ.length = (Δ.length - Γ.length) + 1 := by
    simp only [List.length_cons]; omega
  change restoreAt (.cons v l) Γ ((τ :: Δ).length - Γ.length) =
    restoreAt l Γ (Δ.length - Γ.length)
  rw [size]
  rfl

private theorem restore_same {D : Layout} {Γ : RCtx} (l : Locals D Γ) :
    l.restore Γ = .ok l := by
  change restoreAt l Γ (Γ.length - Γ.length) = _
  rw [Nat.sub_self]
  simp [restoreAt, Locals.drop]
  rfl

private theorem restore_twice {D : Layout} {Γ Θ Δ : RCtx} (l : Locals D Δ)
    (inside : ∃ ys, Θ = ys ++ Γ) (outside : ∃ zs, Δ = zs ++ Θ) :
    (l.restore Θ >>= fun x => x.restore Γ) = l.restore Γ := by
  obtain ⟨ys, ey⟩ := inside
  have bound : Γ.length ≤ Θ.length := by rw [ey, List.length_append]; omega
  obtain ⟨zs, rfl⟩ := outside
  induction zs with
  | nil => simp only [List.nil_append] at l ⊢; rw [restore_same]; rfl
  | cons τ zs ih =>
    cases l with
    | cons v l =>
      rw [restore_cons v l (Γ := Θ) (by simp), restore_cons v l (Γ := Γ) (by simp; omega)]
      exact ih l

private theorem up_same {D : Layout} {Γ Δ : RCtx} (out : Out D Γ Δ) :
    out.up Γ = .ok out := by
  cases out <;> simp only [Out.up, restore_same] <;> rfl

/-- Nested Source statement exits restore exactly the same caller locals as one combined cut. -/
private theorem up_twice {D : Layout} {Γ Θ Δ Ξ : RCtx} (out : Out D Δ Ξ)
    (inside : ∃ ys, Θ = ys ++ Γ) (outside : ∃ zs, Δ = zs ++ Θ) :
    (out.up Θ >>= fun middle => middle.up Γ) = out.up Γ := by
  cases out with
  | normal => rfl
  | brk l | cont l | ret l =>
    have same := restore_twice l inside outside
    cases first : l.restore Θ with
    | error why =>
      rw [first] at same
      change (.error why : R _) = l.restore Γ at same
      simp [Out.up, first, ← same] <;> rfl
    | ok locals =>
      rw [first] at same
      change locals.restore Γ = l.restore Γ at same
      simp [Out.up, first, ← same] <;> rfl

private def continueWith {E : Env} {Γ Θ Δ : RCtx}
    (tail : Locals E.layout Θ → EM E [] (Out E.layout Θ Δ)) :
    Out E.layout Γ Θ → EM E [] (Out E.layout Γ Δ)
  | .normal next => tail next >>= fun out => lift (out.up Γ)
  | .brk l => pure (.brk l)
  | .cont l => pure (.cont l)
  | .ret l => pure (.ret l)

private theorem continueUp {E : Env} {Γ Θ Δ Ξ : RCtx}
    (out : Out E.layout Θ Δ) (tail : Locals E.layout Δ → EM E [] (Out E.layout Δ Ξ))
    (inside : ∃ ys, Θ = ys ++ Γ) (outside : ∃ zs, Δ = zs ++ Θ) :
    (lift (out.up Γ) >>= continueWith tail) =
      (continueWith tail out >>= fun next => lift (next.up Γ)) := by
  cases out with
  | normal l =>
    change (tail l >>= fun result => lift (result.up Γ)) =
      ((tail l >>= fun result => lift (result.up Θ)) >>= fun next => lift (next.up Γ))
    rw [bind_assoc]
    apply congrArg (Bind.bind (tail l))
    funext result
    rw [← up_twice result inside outside]
    cases h : result.up Θ <;> rfl
  | brk l | cont l | ret l =>
    simp only [Out.up, continueWith, pure_bind]
    cases h : l.restore Γ <;> rfl

section Compare

variable {E : Env} (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E))
  (plan : FailureExecution.RuntimePlan) (known : Bool)

private def seq {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n m : Nat) (locals : Locals E.layout Γ) : EM E [] (Out E.layout Γ Δ) :=
  execItems G F n nps ph p locals plan known >>= fun out =>
    continueWith (fun next => execItems G F m nps ph q next plan known) out

/-- Erase the segment boundary without changing the order or types of its legacy statements. -/
def legacySplice {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ) :
    RItems E R M k Γ Δ :=
  (Solidity.Correctness.Lowering.Total.LoopExhaustionReference.Items.thenLegacy p
    (.legacy q)).erase

/-- The number of predecessor steps along a legacy prefix before reaching its appended tail. -/
def legacySpliceWidth {R M k Γ Δ} : RItems E R M k Γ Δ → Nat
  | .nil => 0
  | .stmt _ rest | .unchecked _ rest => legacySpliceWidth rest + 1

private theorem seqNil {R M k Γ Δ} (q : RItems E R M k Γ Δ)
    (n m : Nat) (locals : Locals E.layout Γ) :
    seq G F nps ph plan known .nil q (n + 1) m locals =
      execItems G F m nps ph q locals plan known := by
  simp only [seq, execItems, pure_bind, continueWith, up_same, lift]
  exact bind_pure _

private theorem seqStmt {R M k Γ Θ Δ Ξ} (s : RStmt E R M k Γ Θ)
    (p : RItems E R M k Θ Δ) (q : RItems E R M k Δ Ξ)
    (n m : Nat) (locals : Locals E.layout Γ) :
    seq G F nps ph plan known (.stmt s p) q (n + 1) m locals =
      (execS G F n nps ph s locals plan known >>= fun out =>
        continueWith (seq G F nps ph plan known p q n m) out) := by
  simp only [seq, execItems, bind_assoc]
  apply congrArg (Bind.bind (execS G F n nps ph s locals plan known))
  funext out
  cases out with
  | normal l =>
    simp only [continueWith, seq, bind_assoc]
    apply congrArg (Bind.bind (execItems G F n nps ph p l plan known))
    funext result
    exact continueUp result (fun next => execItems G F m nps ph q next plan known)
      (RStmt.ext s) (RItems.ext p)
  | brk _ | cont _ | ret _ => rfl

private theorem seqUnchecked {R M lp Γ Θ Δ Ξ} (body : RItems E R M ⟨lp, true⟩ Γ Θ)
    (p : RItems E R M ⟨lp, false⟩ Γ Δ) (q : RItems E R M ⟨lp, false⟩ Δ Ξ)
    (n m : Nat) (locals : Locals E.layout Γ) :
    seq G F nps ph plan known (.unchecked body p) q (n + 1) m locals =
      (execItems G { F with checked := false } n nps ph body locals plan known >>= fun out =>
        match out with
        | .normal l => lift (l.restore Γ) >>= seq G F nps ph plan known p q n m
        | .brk l => pure (.brk l)
        | .cont l => pure (.cont l)
        | .ret l => pure (.ret l)) := by
  simp only [seq, execItems, bind_assoc]
  apply congrArg (Bind.bind (execItems G { F with checked := false } n nps ph body locals plan known))
  funext out
  cases out <;> simp only [bind_assoc, pure_bind, continueWith] <;> rfl

private theorem itemsApprox {R M k Γ Δ} (p : RItems E R M k Γ Δ)
    (n m : Nat) (le : n ≤ m) (locals : Locals E.layout Γ) :
    Approx (execItems G F n nps ph p locals plan known) (execItems G F m nps ph p locals plan known) := by
  have adjacent (fuel : Nat) : Approx (execItems G F fuel nps ph p locals plan known)
      (execItems G F (fuel + 1) nps ph p locals plan known) := by
    cases plan with
    | none => exact (approxAtKnown G fuel).execItems known F nps ph p locals
    | some points =>
      exact (FailureExecution.PlannedApprox.approxAtKnown G (points := points) fuel).execItems known F nps ph p locals
  exact Approx.mono adjacent (fun k => (adjacent k).1) le

private theorem stmtApprox {R M k Γ Δ} (s : RStmt E R M k Γ Δ)
    (n m : Nat) (le : n ≤ m) (locals : Locals E.layout Γ) :
    Approx (execS G F n nps ph s locals plan known) (execS G F m nps ph s locals plan known) := by
  have adjacent (fuel : Nat) : Approx (execS G F fuel nps ph s locals plan known)
      (execS G F (fuel + 1) nps ph s locals plan known) := by
    cases plan with
    | none => exact (approxAtKnown G fuel).execS known F nps ph s locals
    | some points =>
      exact (FailureExecution.PlannedApprox.approxAtKnown G (points := points) fuel).execS known F nps ph s locals
  exact Approx.mono adjacent (fun k => (adjacent k).1) le

private theorem liftGrow {α : Type} (result : R α) : Grow (lift result : EM E [] α) := by
  cases result with
  | ok r => exact Grow.pure r
  | error why => exact Grow.halt why

private theorem seqGrow {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n m : Nat) (locals : Locals E.layout Γ) :
    Grow (seq G F nps ph plan known p q n m locals) := by
  apply Grow.bind (itemsApprox G F nps ph plan known p n n (Nat.le_refl _) locals).1
  intro out
  cases out with
  | normal l =>
    exact Grow.bind (itemsApprox G F nps ph plan known q m m (Nat.le_refl _) l).1
      (fun result => liftGrow (result.up Γ))
  | brk _ | cont _ | ret _ => exact Grow.pure _

private theorem flatStmt {R M k Γ Θ Δ Ξ} (s : RStmt E R M k Γ Θ)
    (p : RItems E R M k Θ Δ) (q : RItems E R M k Δ Ξ) (n : Nat) (locals : Locals E.layout Γ) :
    execItems G F (n + 1) nps ph (legacySplice (.stmt s p) q) locals plan known =
      (execS G F n nps ph s locals plan known >>= fun out =>
        continueWith (fun next => execItems G F n nps ph (legacySplice p q) next plan known) out) := rfl

private theorem flatUnchecked {R M lp Γ Θ Δ Ξ} (body : RItems E R M ⟨lp, true⟩ Γ Θ)
    (p : RItems E R M ⟨lp, false⟩ Γ Δ) (q : RItems E R M ⟨lp, false⟩ Δ Ξ)
    (n : Nat) (locals : Locals E.layout Γ) :
    execItems G F (n + 1) nps ph (legacySplice (.unchecked body p) q) locals plan known =
      (execItems G { F with checked := false } n nps ph body locals plan known >>= fun out =>
        match out with
        | .normal l => lift (l.restore Γ) >>= fun next =>
            execItems G F n nps ph (legacySplice p q) next plan known
        | .brk l => pure (.brk l)
        | .cont l => pure (.cont l)
        | .ret l => pure (.ret l)) := rfl

private theorem continueApprox {Γ Θ Δ : RCtx}
    {tail later : Locals E.layout Θ → EM E [] (Out E.layout Θ Δ)}
    (bound : ∀ l, Approx (tail l) (later l)) (out : Out E.layout Γ Θ) :
    Approx (continueWith tail out) (continueWith later out) := by
  cases out with
  | normal l => exact Approx.bind (bound l) (fun result => Approx.refl (liftGrow (result.up Γ)))
  | brk _ | cont _ | ret _ => exact Approx.refl (Grow.pure _)

private theorem flatApproxSeq {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (fuel n m : Nat) (prefixFuel : fuel ≤ n) (tailFuel : fuel ≤ m) (locals : Locals E.layout Γ) :
    Approx (execItems G F fuel nps ph (legacySplice p q) locals plan known)
      (seq G F nps ph plan known p q n m locals) := by
  induction fuel generalizing Γ Θ Δ n m with
  | zero => exact Approx.timeout (seqGrow G F nps ph plan known p q n m locals)
  | succ fuel ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases p with
      | nil =>
        rw [seqNil]
        exact itemsApprox G F nps ph plan known q (fuel + 1) m tailFuel locals
      | stmt s p =>
        rw [flatStmt, seqStmt]
        exact Approx.bind (stmtApprox G F nps ph plan known s fuel n (by omega) locals)
          (continueApprox fun next => ih (p := p) (q := q) (n := n) (m := m)
            (prefixFuel := by omega) (tailFuel := by omega) (locals := next))
      | unchecked body p =>
        rw [flatUnchecked, seqUnchecked]
        apply Approx.bind (itemsApprox G { F with checked := false } nps ph plan known
          body fuel n (by omega) locals)
        intro out
        cases out with
        | normal l =>
          exact Approx.bind (Approx.refl (liftGrow (l.restore _))) fun next =>
            ih (p := p) (q := q) (n := n) (m := m)
              (prefixFuel := by omega) (tailFuel := by omega) (locals := next)
        | brk _ | cont _ | ret _ => exact Approx.refl (Grow.pure _)

private theorem seqApproxFlat {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n m fuel : Nat) (prefixFuel : n + legacySpliceWidth p ≤ fuel) (tailFuel : m + legacySpliceWidth p ≤ fuel)
    (locals : Locals E.layout Γ) :
    Approx (seq G F nps ph plan known p q n m locals)
      (execItems G F fuel nps ph (legacySplice p q) locals plan known) := by
  induction n generalizing Γ Θ Δ m fuel with
  | zero => exact Approx.timeout (itemsApprox G F nps ph plan known (legacySplice p q) fuel fuel (Nat.le_refl _) locals).1
  | succ n ih =>
    cases p with
    | nil =>
      rw [seqNil]
      exact itemsApprox G F nps ph plan known q m fuel (by simpa [legacySpliceWidth] using tailFuel) locals
    | stmt s p =>
      simp only [legacySpliceWidth] at prefixFuel tailFuel
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [flatStmt, seqStmt]
        exact Approx.bind (stmtApprox G F nps ph plan known s n fuel (by omega) locals)
          (continueApprox fun next => ih (p := p) (q := q) (m := m) (fuel := fuel)
            (prefixFuel := by omega) (tailFuel := by omega) (locals := next))
    | unchecked body p =>
      simp only [legacySpliceWidth] at prefixFuel tailFuel
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [flatUnchecked, seqUnchecked]
        apply Approx.bind (itemsApprox G { F with checked := false } nps ph plan known
          body n fuel (by omega) locals)
        intro out
        cases out with
        | normal l =>
          exact Approx.bind (Approx.refl (liftGrow (l.restore _))) fun next =>
            ih (p := p) (q := q) (m := m) (fuel := fuel)
              (prefixFuel := by omega) (tailFuel := by omega) (locals := next)
        | brk _ | cont _ | ret _ => exact Approx.refl (Grow.pure _)

open Solidity.Correctness.Lowering.Total in
private theorem segmentSeq {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n : Nat) (locals : Locals E.layout Γ) (state : EMState E []) (path : List Nat) :
    LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy p (.legacy q)) locals state plan known path =
      LoopExhaustionReference.inject ((seq G F nps ph plan known p q n n locals).run state) := by
  simp only [LoopExhaustionReference.run, seq, Source.run_bind]
  rcases first : (execItems G F n nps ph p locals plan known).run state with ⟨r, after⟩
  cases r with
  | error why => rfl
  | ok r =>
    cases r with
    | brk _ | cont _ | ret _ => rfl
    | normal l =>
      simp only [continueWith, Source.run_bind]
      rcases last : (execItems G F n nps ph q l plan known).run after with ⟨r, final⟩
      cases r with
      | error why => rfl
      | ok out =>
        cases h : out.up Γ <;> simp only [h, LoopExhaustionReference.inject,
          LoopExhaustionReference.liftResult, lift] <;> rfl

open Solidity.Correctness.Lowering.Total in
private theorem segmentNotTimeout {Γ Δ : RCtx} (result : R (Out E.layout Γ Δ) × EMState E []) :
    LoopExhaustionReference.TimedOut (LoopExhaustionReference.inject result) ↔
      result.1 = .error .timeout := by
  rcases result with ⟨r, state⟩
  cases r <;> simp [LoopExhaustionReference.TimedOut, LoopExhaustionReference.inject,
    LoopExhaustionReference.liftResult]

open Solidity.Correctness.Lowering.Total in
open AssumptionV2 in
/-- From the segment to the splice, retain ordered events even at timeouts, and the full result on completion. -/
theorem segmentEventApprox {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n : Nat) (locals : Locals E.layout Γ) (state : EMState E [])
    (segmentPath recursivePath bodyPath modsPath : List Nat) (calls : List Decl) :
    let segment := LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy p (.legacy q))
      locals state plan known segmentPath
    let rich := (family G (Program.legacy G.prog) plan (n + legacySpliceWidth p)).items F known recursivePath calls nps
      (ph.map (fun continuation => Continuation.ofSource continuation bodyPath modsPath calls))
      (.legacy (legacySplice p q)) locals
    (LoopExhaustionReference.TimedOut segment ∧ segment.2.2.events <+: (rich.run state).2.2.events) ∨
      (LoopExhaustionReference.forget segment, segment.2) = (AM.forget (rich.run state), (rich.run state).2) := by
  dsimp only
  rw [segmentSeq, family_items_legacy_run]
  have comparable := (seqApproxFlat G F nps ph plan known p q n n (n + legacySpliceWidth p)
    (Nat.le_refl _) (Nat.le_refl _) locals).2.2 state
  rcases comparable with ⟨timeout, events⟩ | same
  · exact .inl ⟨(segmentNotTimeout _).2 timeout, events⟩
  · right
    rw [same, LoopExhaustionReference.forget_inject, AM.forget_inject]
    rfl

open Solidity.Correctness.Lowering.Total in
open AssumptionV2 in
/-- From the splice to the next segment horizon, retain the dual ordered-event and completion relation. -/
theorem recursiveEventApprox {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n : Nat) (locals : Locals E.layout Γ) (state : EMState E [])
    (segmentPath recursivePath bodyPath modsPath : List Nat) (calls : List Decl) :
    let segment := LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy p (.legacy q))
      locals state plan known segmentPath
    let rich := (family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps
      (ph.map (fun continuation => Continuation.ofSource continuation bodyPath modsPath calls))
      (.legacy (legacySplice p q)) locals
    ((rich.run state).1 = .error (.source .timeout) ∧ (rich.run state).2.2.events <+: segment.2.2.events) ∨
      (LoopExhaustionReference.forget segment, segment.2) = (AM.forget (rich.run state), (rich.run state).2) := by
  dsimp only
  rw [segmentSeq, family_items_legacy_run]
  have comparable := (flatApproxSeq G F nps ph plan known p q n n n (Nat.le_refl _) (Nat.le_refl _)
    locals).2.2 state
  rcases comparable with ⟨timeout, events⟩ | same
  · left
    refine ⟨?_, events⟩
    change (AM.inject ((execItems G F n nps ph (legacySplice p q) locals plan known).run state)).1 = _
    rcases actual : (execItems G F n nps ph (legacySplice p q) locals plan known).run state with ⟨r, after⟩
    rw [actual] at timeout
    cases timeout
    rfl
  · right
    rw [← same, LoopExhaustionReference.forget_inject, AM.forget_inject]
    rfl

open Solidity.Correctness.Lowering.Total in
open AssumptionV2 in
/-- Every complete segmented legacy run is reproduced by the actual recursive splice with enough fuel. -/
theorem segmentCompletion {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n : Nat) (locals : Locals E.layout Γ) (state : EMState E [])
    (segmentPath recursivePath bodyPath modsPath : List Nat) (calls : List Decl) :
    let segment := LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy p (.legacy q))
      locals state plan known segmentPath
    let rich := (family G (Program.legacy G.prog) plan (n + legacySpliceWidth p)).items F known recursivePath calls nps
      (ph.map (fun continuation => Continuation.ofSource continuation bodyPath modsPath calls))
      (.legacy (legacySplice p q)) locals
    ¬ LoopExhaustionReference.TimedOut segment →
      (LoopExhaustionReference.forget segment, segment.2) = (AM.forget (rich.run state), (rich.run state).2) := by
  dsimp only
  intro completed
  exact (segmentEventApprox G F nps ph plan known p q n locals state
    segmentPath recursivePath bodyPath modsPath calls).resolve_left (fun cut => completed cut.1)

open Solidity.Correctness.Lowering.Total in
open AssumptionV2 in
/-- Every complete recursive legacy splice is reproduced at the next segment horizon. -/
theorem recursiveCompletion {R M k Γ Θ Δ} (p : RItems E R M k Γ Θ) (q : RItems E R M k Θ Δ)
    (n : Nat) (locals : Locals E.layout Γ) (state : EMState E [])
    (segmentPath recursivePath bodyPath modsPath : List Nat) (calls : List Decl) :
    let segment := LoopExhaustionReference.run G F (n + 1) nps ph (.thenLegacy p (.legacy q))
      locals state plan known segmentPath
    let rich := (family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps
      (ph.map (fun continuation => Continuation.ofSource continuation bodyPath modsPath calls))
      (.legacy (legacySplice p q)) locals
    (rich.run state).1 ≠ .error (.source .timeout) →
      (LoopExhaustionReference.forget segment, segment.2) = (AM.forget (rich.run state), (rich.run state).2) := by
  dsimp only
  intro completed
  exact (recursiveEventApprox G F nps ph plan known p q n locals state
    segmentPath recursivePath bodyPath modsPath calls).resolve_left (fun cut => completed cut.1)

#print axioms segmentEventApprox
#print axioms recursiveEventApprox
#print axioms segmentCompletion
#print axioms recursiveCompletion

end Compare

end Solidity.Source.LegacySplice
