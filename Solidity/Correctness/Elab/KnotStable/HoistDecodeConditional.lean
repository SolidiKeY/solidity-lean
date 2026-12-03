import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.Total

/-! Conditional cut agreement for the unchanged ABI decoder producers.
The measure and knot remain arbitrary; no stability property is assumed. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The actual public decoder producer, with the same record as `knotF`. -/
abbrev hoistDecode (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  abiDecodeWith C (callBodyRec C k).hoist (callBodyRec C k).abiMemBytes
    (callBodyRec C k).elabStmtsP (callBodyRec C k).abiDecodeBytes f args

/-- `abi.decode(b,T)` reaches exactly its generated internal ordinary call.
A tuple type refuses before this callback, so its decrease is not required. -/
theorem hoistDecode_public_cut_agree
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (b ty : RawExpr)
    (generated_call_lt : (ty matches .tuple _) = false →
      WellFoundedRelation.rel
        (μ (.hoist (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])) sc) a) :
    Agree sc (hoistDecode C k "abi.decode" [b, ty])
      (hoistDecode C (ElabV2.cut μ a k) "abi.decode" [b, ty]) := by
  apply abiDecodeWith_public_agree
  intro hty st memo
  change hoistWithCallbacks C _ _ _ _ sc st memo =
    hoistWithCallbacks C _ _ _ _ sc st memo
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_call,
    ElabV2.cut, if_pos (generated_call_lt hty), ReaderT.run]

/-- Malformed public and internal argument lists preserve the exact refusal
without any recursive decrease. -/
theorem hoistDecode_refusal_cut_agree
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (public_shape : f = "abi.decode" → ∀ b ty, args ≠ [b, ty])
    (internal_shape : f ≠ "abi.decode" → ∀ b ty i n, args ≠ [b, ty, .num i, .num n]) :
    Agree sc (hoistDecode C k f args) (hoistDecode C (ElabV2.cut μ a k) f args) := by
  exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc f args public_shape internal_shape

/-- Exact statement-prefix reachability: the tail is considered only after
its predecessor succeeded, at that predecessor's complete resulting state. -/
def DecodeStmtReached
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    List RawStmt → (ECtx × Nat) → CallMemo → RawStmt → (ECtx × Nat) → CallMemo → Prop
  | [], _, _, _, _, _ => False
  | s :: ss, st, memo, t, st', memo' =>
    (t = s ∧ st' = st ∧ memo' = memo) ∨
    ∃ P next nextMemo, k (.stmt s) sc st memo = .ok ((P, next), nextMemo) ∧
      DecodeStmtReached k sc ss next nextMemo t st' memo'

omit [FreshNames] in
/-- A generated block needs a decrease only for statements whose callbacks
are reached, including a failing callback but excluding the tail after it. -/
theorem decodeStmts_cut_run
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (statement_lt : ∀ s next nextMemo,
      DecodeStmtReached C k sc ss st memo s next nextMemo →
      WellFoundedRelation.rel (μ (.stmt s) sc) a) :
    elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    have first_lt := statement_lt s st memo (Or.inl ⟨rfl, rfl, rfl⟩)
    change (do let ((P, next), nextMemo) ← k (.stmt s) sc st memo
               let ((Q, last), lastMemo) ← elabStmtsPWith C (fun t => k (.stmt t)) ss sc next nextMemo
               pure ((P ++ Q, last), lastMemo)) = (do
               let ((P, next), nextMemo) ← ElabV2.cut μ a k (.stmt s) sc st memo
               let ((Q, last), lastMemo) ← elabStmtsPWith C (fun t => ElabV2.cut μ a k (.stmt t)) ss sc next nextMemo
               pure ((P ++ Q, last), lastMemo))
    have first_eq : ElabV2.cut μ a k (.stmt s) sc st memo = k (.stmt s) sc st memo := by
      simp only [ElabV2.cut, if_pos first_lt, ReaderT.run]
    rw [first_eq]
    cases he : k (.stmt s) sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨P, next⟩, nextMemo⟩
      have tail := ih next nextMemo (fun t last lastMemo h =>
        statement_lt t last lastMemo (Or.inr ⟨P, next, nextMemo, he, h⟩))
      simp only [bind, Except.bind]
      rw [tail]

/-- Dynamic byte decoding reaches its exact generated block after four fresh
allocations. The length check remains `require`, including literal short views. -/
theorem decodeBytes_cut_run
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (T : String) (d : ByteSrc) (h n : Nat) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    let o := toString (Var.fresh "se" q)
    let L := toString (Var.fresh "se" (q + 1))
    let x := toString (Var.fresh "mv" (q + 2))
    let j := toString (Var.fresh "se" (q + 3))
    let start : RawExpr := (RawExpr.name o).addN 32
    let ss : List RawStmt :=
      [.require (.binop .ge d.len (.num (32 * n)))] ++ abiAssemble d o (.num h) 32 ++
      abiBounds d (.name o) (.num 32) ++ abiAssemble d L (.name o) 32 ++
      abiBounds d start (.name L) ++ [
        .declMemory (.named T) x (some (.newArr (.named T) (.name L))),
        .decl (.named "uint") j (some (.num 0)),
        .whileLoop {} (.binop .lt (.name j) (.name L))
          [.assign (.index (.name x) (.name j)) (abiByte d (.binop .add start (.name j))),
           .assign (.name j) (.binop .add (.name j) (.num 1))]]
    ∀ (statement_lt : ∀ s next nextMemo, DecodeStmtReached C k sc ss (Γ, q + 4) memo s next nextMemo →
      WellFoundedRelation.rel (μ (.stmt s) sc) a),
    abiDecodeBytesWith C (fun s => k (.stmt s)) T d h n sc (Γ, q) memo =
      abiDecodeBytesWith C (fun s => ElabV2.cut μ a k (.stmt s)) T d h n sc (Γ, q) memo := by
  intro o L x j start ss statement_lt
  change (do
    let ((P, last), lastMemo) ← elabStmtsPWith C (fun s => k (.stmt s)) ss sc (Γ, q + 4) memo
    pure (((P, x), last), lastMemo)) = (do
    let ((P, last), lastMemo) ← elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc (Γ, q + 4) memo
    pure (((P, x), last), lastMemo))
  rw [decodeStmts_cut_run C μ a k sc ss (Γ, q + 4) memo statement_lt]

/-- Memory lookup runs on the transformed expression in its current context.
Only a non-memory input reaches the fresh byte-copy declaration. -/
theorem decodeMemBytes_cut_run
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (e : RawExpr) (Γ : ECtx) (q : Nat) (memo : CallMemo)
    (copy_lt : (match (generalizing := false) e with
      | .name _ => match synth C (ECtx.toNCtx Γ) e with
        | .ok (.mpath ..) => true
        | _ => false
      | _ => false) = false →
      WellFoundedRelation.rel
        (μ (.stmt (.declMemory (.named "bytes") (toString (Var.fresh "mv" q)) (some e))) sc) a) :
    abiMemBytesWith C (fun s => k (.stmt s)) e sc (Γ, q) memo =
      abiMemBytesWith C (fun s => ElabV2.cut μ a k (.stmt s)) e sc (Γ, q) memo := by
  let copy (stmt : RawStmt → ElabM (SProg C)) : ElabM (SProg C × String) := do
    let x := toString (← freshCapture "mv")
    pure (← elabStmtsPWith C stmt [.declMemory (.named "bytes") x (some e)], x)
  have copy_eq (not_memory : (match (generalizing := false) e with
      | .name _ => match synth C (ECtx.toNCtx Γ) e with
        | .ok (.mpath ..) => true
        | _ => false
      | _ => false) = false) :
      copy (fun s => k (.stmt s)) sc (Γ, q) memo =
        copy (fun s => ElabV2.cut μ a k (.stmt s)) sc (Γ, q) memo := by
    change (do
      let ((P, last), lastMemo) ← elabStmtsPWith C (fun s => k (.stmt s))
        [.declMemory (.named "bytes") (toString (Var.fresh "mv" q)) (some e)] sc (Γ, q + 1) memo
      pure (((P, toString (Var.fresh "mv" q)), last), lastMemo)) = (do
      let ((P, last), lastMemo) ← elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s))
        [.declMemory (.named "bytes") (toString (Var.fresh "mv" q)) (some e)] sc (Γ, q + 1) memo
      pure (((P, toString (Var.fresh "mv" q)), last), lastMemo))
    rw [decodeStmts_cut_run C μ a k sc _ (Γ, q + 1) memo (by
      intro s next nextMemo reached
      rcases reached with ⟨rfl, _, _⟩ | ⟨P, st', memo', _, impossible⟩
      · exact copy_lt not_memory
      · cases impossible)]
  cases e <;> try exact copy_eq rfl
  case name x =>
    simp only [abiMemBytesWith, nctx, bind, ReaderT.bind, StateT.bind, pure,
      ReaderT.pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
      liftM, MonadLift.monadLift, MonadLiftT.monadLift, Except.bind, Except.pure]
    cases hs : synth C (ECtx.toNCtx Γ) (.name x) with
    | error err => exact copy_eq (by simp only [hs])
    | ok v => cases v <;> first | rfl | exact copy_eq (by simp only [hs])

/-- The callback family traced by decoder producer proofs. -/
abbrev DecodeKnot (C : Contract) := ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)

/-- An actual recursive invocation, including its complete incoming state. -/
structure DecodeSite where
  entry : ElabV2.Call
  scope : ElabScope
  state : ECtx × Nat
  memo : CallMemo

/-- A trace of an unchanged knot-parametric producer. Constant stages cannot
hide calls to the varying knot. Failed prefixes have no continuation trace. -/
inductive DecodeTrace (C : Contract) (k : DecodeKnot C) :
    {β : Type} → (DecodeKnot C → ElabM β) →
    ElabScope → (ECtx × Nat) → CallMemo → List DecodeSite → Prop
  | constant {β} (op : ElabM β) (sc st memo) :
      DecodeTrace C k (fun _ => op) sc st memo []
  | call (i : ElabV2.Call) (sc st memo) :
      DecodeTrace C k (fun K => K i) sc st memo [⟨i, sc, st, memo⟩]
  | bindError {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es err}
      (prior : DecodeTrace C k F sc st memo es)
      (failed : F k sc st memo = .error err) :
      DecodeTrace C k (fun K => F K >>= G K) sc st memo es
  | bindOk {β γ} {F : DecodeKnot C → ElabM β}
      {G : DecodeKnot C → β → ElabM γ} {sc st memo es v next nextMemo fs}
      (prior : DecodeTrace C k F sc st memo es)
      (returned : F k sc st memo = .ok ((v, next), nextMemo))
      (suffix : DecodeTrace C k (fun K => G K v) sc next nextMemo fs) :
      DecodeTrace C k (fun K => F K >>= G K) sc st memo (es ++ fs)
  | reader {β} {F : DecodeKnot C → ElabM β} {sc st memo es}
      (f : ElabScope → ElabScope)
      (inner : DecodeTrace C k F (f sc) st memo es) :
      DecodeTrace C k (fun K => withReader f (F K)) sc st memo es

namespace DecodeTrace
omit [FreshNames] in
/-- Only recorded invocations need to survive the cut. Concrete producer
lemmas must establish their traces before applying this compositional rule. -/
theorem cut_run {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : DecodeTrace C k F sc st memo sites)
    (μ : ElabV2.Call → ElabScope → α) (a : α)
    (site_lt : ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) a) :
    F k sc st memo = F (ElabV2.cut μ a k) sc st memo := by
  revert site_lt
  induction trace with
  | constant => intro _; rfl
  | call i sc st memo =>
      intro site_lt
      have h := site_lt ⟨i, sc, st, memo⟩ (by simp only [List.mem_singleton])
      simp only [ElabV2.cut, if_pos h, ReaderT.run]
  | @bindError β γ F G sc st memo es err prior failed ih =>
      intro site_lt
      have hp := ih site_lt
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F (ElabV2.cut μ a k) sc st memo
            G (ElabV2.cut μ a k) v sc next nextMemo)
      simp only [← hp, failed, bind, Except.bind]
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
      intro site_lt
      have hp := ihPrefix (fun site hs => site_lt site (List.mem_append.mpr (Or.inl hs)))
      have hq := ihSuffix (fun site hs => site_lt site (List.mem_append.mpr (Or.inr hs)))
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F (ElabV2.cut μ a k) sc st memo
            G (ElabV2.cut μ a k) v sc next nextMemo)
      simpa only [← hp, returned, bind, Except.bind] using hq
  | reader f inner ih => exact ih

omit [FreshNames] in
/-- Continuation traces are needed only after actual successful priores. -/
theorem bind_exists {C : Contract} {k : DecodeKnot C}
    {β γ : Type} {F : DecodeKnot C → ElabM β}
    {G : DecodeKnot C → β → ElabM γ} {sc st memo}
    (prior : ∃ es, DecodeTrace C k F sc st memo es)
    (suffix : ∀ v next nextMemo, F k sc st memo = .ok ((v, next), nextMemo) →
      ∃ fs, DecodeTrace C k (fun K => G K v) sc next nextMemo fs) :
    ∃ sites, DecodeTrace C k (fun K => F K >>= G K) sc st memo sites := by
  obtain ⟨es, hp⟩ := prior
  cases h : F k sc st memo with
  | error err => exact ⟨es, .bindError hp h⟩
  | ok result =>
      rcases result with ⟨⟨v, next⟩, nextMemo⟩
      obtain ⟨fs, hq⟩ := suffix v next nextMemo h
      exact ⟨es ++ fs, .bindOk hp h hq⟩
end DecodeTrace

/-- A site visited by a trace of this producer from this exact initial state. -/
def DecodeReached {C : Contract} {β : Type} (k : DecodeKnot C)
    (F : DecodeKnot C → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (site : DecodeSite) : Prop := ∃ sites, DecodeTrace C k F sc st memo sites ∧ site ∈ sites

omit [FreshNames] in
/-- The actual statement producer always has a finite invocation trace. -/
theorem decodeStmts_trace (k : DecodeKnot C) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo sites := by
  induction ss generalizing st memo with
  | nil => exact ⟨[], .constant (pure []) sc st memo⟩
  | cons s ss ih =>
    apply DecodeTrace.bind_exists ⟨_, .call (.stmt s) sc st memo⟩
    intro P next nextMemo _
    apply DecodeTrace.bind_exists (ih next nextMemo)
    intro Q last lastMemo _
    exact ⟨[], .constant (pure (P ++ Q)) sc last lastMemo⟩

omit [FreshNames] in
/-- Trace-based block agreement establishes trace existence internally. -/
theorem decodeStmts_trace_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : DecodeKnot C) (sc : ElabScope) (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (statement_lt : ∀ site, DecodeReached k
      (fun K => elabStmtsPWith C (fun s => K (.stmt s)) ss) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => ElabV2.cut μ a k (.stmt s)) ss sc st memo := by
  obtain ⟨sites, traced⟩ := decodeStmts_trace C k sc ss st memo
  exact traced.cut_run μ a (fun site reached => statement_lt site ⟨sites, traced, reached⟩)

/-- Argument traces retain capture effects and stop at the first failing prefix. -/
theorem decodeHoistArgs_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e ∈ args, ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistArgsWith C (H K) args) sc st memo sites := by
  induction args generalizing st memo with
  | nil => exact ⟨[], .constant (pure ([], [])) sc st memo⟩
  | cons e es ih =>
    apply DecodeTrace.bind_exists (child e (by simp) st memo)
    rintro ⟨P, e'⟩ next nextMemo returned; clear returned
    dsimp only
    split <;> split
    all_goals
      apply DecodeTrace.bind_exists ⟨[], .constant _ sc next nextMemo⟩
      rintro ⟨Pc, e''⟩ next' nextMemo' _
      apply DecodeTrace.bind_exists (ih next' nextMemo' (fun a ha => child a (by simp [ha])))
      rintro ⟨Q, rest⟩ last lastMemo _
      exact ⟨[], .constant (pure (P ++ Pc ++ Q, e'' :: rest)) sc last lastMemo⟩

end Solidity.ElabAgree
