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

omit [FreshNames] in
/-- List iteration traces only successful yield continuations. -/
theorem decodeForIn_trace {δ β : Type} (k : DecodeKnot C) (xs : List δ) (initial : β)
    (F : DecodeKnot C → δ → β → ElabM (ForInStep β))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (body : ∀ x ∈ xs, ∀ b st memo,
      ∃ sites, DecodeTrace C k (fun K => F K x b) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => forIn xs initial (F K)) sc st memo sites := by
  induction xs generalizing initial st memo with
  | nil => exact ⟨[], .constant (pure initial) sc st memo⟩
  | cons x xs ih =>
    simp only [List.forIn_cons]
    apply DecodeTrace.bind_exists (body x (by simp) initial st memo)
    intro step next nextMemo returned
    clear returned
    cases step with
    | done b => exact ⟨[], .constant (pure b) sc next nextMemo⟩
    | yield b => exact ih b next nextMemo (fun y hy => body y (List.mem_cons.mpr (Or.inr hy)))

/-- Pair traces retain the post-capture context and the optional last operand. -/
theorem decodeHoistPair_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)) (first last : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (first_trace : ∃ sites, DecodeTrace C k (fun K => H K first) sc st memo sites)
    (last_trace : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K last) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistPairWith C (H K) first last) sc st memo sites := by
  unfold hoistPairWith
  apply DecodeTrace.bind_exists first_trace
  rintro ⟨P, first'⟩ st1 memo1 _
  apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st1 memo1⟩
  intro scopeNow st2 memo2 _
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st2 memo2⟩
  intro Γ st3 memo3 _
  dsimp only
  split
  all_goals
    apply DecodeTrace.bind_exists ⟨[], .constant _ sc st3 memo3⟩
    rintro ⟨Pc, first''⟩ st4 memo4 _
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st4 memo4⟩
    intro Γ' st5 memo5 _
    split
    · apply DecodeTrace.bind_exists (last_trace st5 memo5)
      rintro ⟨Q, last'⟩ st6 memo6 _
      exact ⟨[], .constant (pure (P ++ Pc ++ Q, first'', last')) sc st6 memo6⟩
    · exact ⟨[], .constant _ sc st5 memo5⟩

/-- Binary operand traces follow the contract's actual evaluation order. -/
theorem decodeHoistBinop_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)) (op : BinOp) (a b : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (left_trace : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K a) sc st memo sites)
    (right_trace : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K b) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistBinopWith C (H K) op a b) sc st memo sites := by
  unfold hoistBinopWith
  dsimp only
  split
  · apply DecodeTrace.bind_exists (decodeHoistPair_trace C k H a b sc st memo
      (left_trace st memo) right_trace)
    rintro ⟨P, first, last⟩ next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩
  · apply DecodeTrace.bind_exists (decodeHoistPair_trace C k H b a sc st memo
      (right_trace st memo) left_trace)
    rintro ⟨P, first, last⟩ next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩

/-- Eager traces preserve indexed expected types, discard checks and late captures. -/
theorem decodeEagerArgs_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (args : List RawExpr) (discard : Bool) (expected : List (Option PrimTy))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e ∈ args, ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => eagerArgsWith C (H K) args discard expected) sc st memo sites := by
  unfold eagerArgsWith
  apply DecodeTrace.bind_exists
  · apply decodeForIn_trace
    rintro ⟨e, i⟩ reached acc current currentMemo
    apply DecodeTrace.bind_exists (child e
      (List.of_mem_zip (l₂ := List.range' 0 args.length)
        (by simpa [List.zipIdx_eq_zip_range'] using reached)).1 current currentMemo)
    rintro ⟨Q, e'⟩ next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩
  · intro result next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩

/-- Direct structural arms trace their folded operand before unchanged typed checks. -/
theorem decodeHoistDirect_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e folded : RawExpr) (folded_ok : e.foldConst = .ok folded)
    (direct : match folded with
      | .field .. | .unop .. | .incDec .. | .newArr .. => True
      | _ => False)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => H K a) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with hoist := H K} e) sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure folded := by rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  cases folded <;> try contradiction
  all_goals
    apply DecodeTrace.bind_exists (child _ st memo)
    rintro ⟨P, a⟩ next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩

/-- Assignment traces include the transformed RHS and the actual generated write. -/
theorem decodeHoistAssign_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e l r : RawExpr) (folded_ok : e.foldConst = .ok (.assign l r))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (rhs_trace : ∃ sites, DecodeTrace C k (fun K => H K r) sc st memo sites)
    (write_trace : ∀ r st memo,
      ∃ sites, DecodeTrace C k (fun K => S K [.assign l r]) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with hoist := H K, elabStmtsP := S K} e)
      sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.assign l r) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  apply DecodeTrace.bind_exists rhs_trace
  rintro ⟨P, r'⟩ next nextMemo _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc next nextMemo⟩
  intro Γ captured capturedMemo _
  split
  all_goals
    apply DecodeTrace.bind_exists ⟨[], .constant _ sc captured capturedMemo⟩
    rintro ⟨Pc, value⟩ current currentMemo _
    apply DecodeTrace.bind_exists (write_trace value current currentMemo)
    intro Q last lastMemo _
    exact ⟨[], .constant _ sc last lastMemo⟩

/-- Compound assignment refuses effectful targets before any write callback. -/
theorem decodeHoistOpAssign_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e l r : RawExpr) (op : BinOp) (folded_ok : e.foldConst = .ok (.opAssign op l r))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (write_trace : l.hasIncDec = false →
      ∃ sites, DecodeTrace C k (fun K => S K [.opAssign op l r]) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with elabStmtsP := S K} e) sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.opAssign op l r) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  split
  · exact ⟨[], .bindError (.constant _ sc st memo) rfl⟩
  · apply DecodeTrace.bind_exists (write_trace (by simpa using ‹¬l.hasIncDec = true›))
    intro Q next nextMemo _
    exact ⟨[], .constant _ sc next nextMemo⟩

/-- Index traces preserve branch-specific base captures and skipped callbacks. -/
theorem decodeHoistIndex_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e base index : RawExpr) (folded_ok : e.foldConst = .ok (.index base index))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (base_trace : ∃ sites, DecodeTrace C k (fun K => H K base) sc st memo sites)
    (index_trace : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K index) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with hoist := H K} e) sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.index base index) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  apply DecodeTrace.bind_exists base_trace
  rintro ⟨P, base'⟩ st1 memo1 _
  split
  · apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st1 memo1⟩
    intro Γ st2 memo2 _
    dsimp only
    split
    all_goals
      apply DecodeTrace.bind_exists ⟨[], .constant _ sc st2 memo2⟩
      rintro ⟨Pc, base''⟩ st3 memo3 _
      apply DecodeTrace.bind_exists (index_trace st3 memo3)
      rintro ⟨Q, index'⟩ st4 memo4 _
      exact ⟨[], .constant _ sc st4 memo4⟩
  · apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st1 memo1⟩
    intro scopeNow st2 memo2 _
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st2 memo2⟩
    intro Γ st3 memo3 _
    split
    · apply DecodeTrace.bind_exists ⟨[], .constant _ sc st3 memo3⟩
      rintro ⟨Pc, base''⟩ st4 memo4 _
      apply DecodeTrace.bind_exists (index_trace st4 memo4)
      rintro ⟨Q, index'⟩ st5 memo5 _
      exact ⟨[], .constant _ sc st5 memo5⟩
    · apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st3 memo3⟩
      intro Γ' st4 memo4 _
      split
      · apply DecodeTrace.bind_exists (index_trace st4 memo4)
        rintro ⟨Q, index'⟩ st5 memo5 _
        exact ⟨[], .constant _ sc st5 memo5⟩
      · exact ⟨[], .constant _ sc st4 memo4⟩

/-- Terminal expressions and tuple refusals invoke no recursive callback. -/
theorem decodeHoistTerminal_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (e folded : RawExpr) (folded_ok : e.foldConst = .ok folded)
    (terminal : match folded with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
      | _ => False)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTrace C k (fun K => hoistWith C (R K) e) sc st memo [] := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure folded := by rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  cases folded <;> try contradiction
  all_goals exact .constant _ sc st memo

/-- Constant-fold failure stops before dispatch, independent of all knot fields. -/
theorem decodeHoistFoldError_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (e : RawExpr) (err : String) (folded_error : e.foldConst = .error err)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTrace C k (fun K => hoistWith C (R K) e) sc st memo [] := by
  unfold hoistWith
  exact .bindError (.constant _ sc st memo) (by rw [folded_error]; rfl)

/-- Modular evaluation retains the early zero refusal and both operand schedules. -/
theorem decodeHoistModular_trace (knot : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e a b modulus : RawExpr) (op : ModOp)
    (folded_ok : e.foldConst = .ok (.modular op a b modulus))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C knot (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C knot
      (fun K => hoistWith C {R K with hoist := H K, hoistArgs := hoistArgsWith C (H K)} e)
      sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.modular op a b modulus) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  apply DecodeTrace.bind_exists ⟨[], .constant nctx sc st memo⟩
  intro Γ st1 memo1 _
  dsimp only
  split
  all_goals
    try (split <;> try exact ⟨[], .bindError (.constant _ sc st1 memo1) rfl⟩)
  all_goals
    try dsimp only
    try split
  all_goals
    first
    | (apply DecodeTrace.bind_exists (decodeHoistArgs_trace C knot H _ sc st1 memo1
         (fun e _ st memo => child e st memo))
       rintro ⟨P, args⟩ next nextMemo _
       dsimp only
       split <;> first
         | exact ⟨[], .constant _ sc next nextMemo⟩
         | exact ⟨[], .bindError (.constant _ sc next nextMemo) rfl⟩)
    | (apply DecodeTrace.bind_exists (child modulus st1 memo1)
       rintro ⟨P, modulus'⟩ st2 memo2 _
       apply DecodeTrace.bind_exists ⟨[], .constant _ sc st2 memo2⟩
       rintro ⟨Pc, modulus''⟩ st3 memo3 _
       apply DecodeTrace.bind_exists ⟨[], .constant nctx sc st3 memo3⟩
       intro Γ' st4 memo4 _
       apply DecodeTrace.bind_exists ⟨[], .constant _ sc st4 memo4⟩
       intro guard st5 memo5 _
       apply DecodeTrace.bind_exists (decodeHoistArgs_trace C knot H _ sc st5 memo5
         (fun e _ st memo => child e st memo))
       rintro ⟨Q, args⟩ st6 memo6 _
       exact ⟨[], .constant _ sc st6 memo6⟩)

/-- Named requests trace the checked reordered call; other inputs trace their direct fallback. -/
theorem decodeNamedClosure_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fallback : ∀ e, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => ElabHoist.namedClosure C (R K) (H K) e) sc st memo sites := by
  cases e <;> try exact fallback _
  rename_i f names args
  change ∃ sites, DecodeTrace C k
    (fun K => hoistWith C {R K with hoist := H K} (.named f names args)) sc st memo sites
  have hfold : (liftM (RawExpr.named f names args).foldConst : ElabM RawExpr) =
      pure (.named f names args) := rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp only
  split
  · exact ⟨[], .bindError (.constant _ sc st memo) rfl⟩
  · split
    · split
      · exact ⟨[], .bindError (.constant _ sc st memo) rfl⟩
      · exact fallback _
    · exact ⟨[], .bindError (.constant _ sc st memo) rfl⟩

/-- Binary arms trace checked power, short-circuit blocks and ordinary operand schedules. -/
theorem decodeHoistBinary_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e a b : RawExpr) (op : BinOp) (folded_ok : e.foldConst = .ok (.binop op a b))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with
        hoist := H K, elabStmtsP := S K
        hoistBinop := hoistBinopWith C (H K)} e) sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
    | exact child _ _ _
    | exact statements _ _ _
    | exact decodeHoistBinop_trace C k H _ _ _ sc _ _ (child _) (child _)
    | exact decodeEagerArgs_trace C k H _ _ _ sc _ _ (fun e _ st memo => child e st memo)
    | apply DecodeTrace.bind_exists
    | (intro v)
    | (dsimp only)
    | split

/-- A reference probe restores both state layers only after hoisting and synthesis succeed. -/
theorem decodeTernaryProbe_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => do
      let saved ← get
      let savedMemo ← getThe CallMemo
      let (_, e') ← H K e
      let ⟨_, t⟩ ← synthM C e'
      let loc := match t with | .mpath .. => true | _ => false
      let ty := t.ty
      set saved
      modifyThe CallMemo fun _ => savedMemo
      pure (ty, loc)) sc st memo sites := by
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st memo⟩
  intro saved st1 memo1 _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st1 memo1⟩
  intro savedMemo st2 memo2 _
  apply DecodeTrace.bind_exists (child st2 memo2)
  rintro ⟨P, e'⟩ st3 memo3 _
  exact ⟨[], .constant _ sc st3 memo3⟩

omit [FreshNames] in
/-- Split the actual outer guard without splitting matches inside its predicate. -/
theorem decodeIf_trace {β : Type} (k : DecodeKnot C) (p : Prop) [Decidable p]
    (F G : DecodeKnot C → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (yes : p → ∃ sites, DecodeTrace C k F sc st memo sites)
    (no : ¬p → ∃ sites, DecodeTrace C k G sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => if p then F K else G K) sc st memo sites := by
  by_cases hp : p
  · simpa only [if_pos hp] using yes hp
  · simpa only [if_neg hp] using no hp

/-- Transparent proof-local copy of the effectful ternary type-inference path. -/
abbrev decodeTernaryTyped
    (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (stmts : List RawStmt → ElabM (SProg C))
    (P : SProg C) (c a b : RawExpr) : ElabM (SProg C × RawExpr) := do
  let typed := if a.isLit then b else a
  let st ← get
  let memo ← getThe CallMemo
  let (_, typed) ← hoist typed
  let ⟨_, t⟩ ← synthM C typed
  let w := widthIn C (← ctx) typed
  set st
  modifyThe CallMemo fun _ => memo
  if let .ref R := t.ty then
    let probe (e : RawExpr) : ElabM (Ty × Bool) := do
      let saved ← get
      let memo ← getThe CallMemo
      let (_, e) ← hoist e
      let ⟨_, t⟩ ← synthM C e
      let loc := match t with | .mpath .. => true | _ => false
      let ty := t.ty
      set saved
      modifyThe CallMemo fun _ => memo
      pure (ty, loc)
    let (ta, ma) ← probe a
    let (tb, mb) ← probe b
    unless ta == .ref R && tb == .ref R && (ma || mb) do
      throw "a conditional of references with effects in a branch needs one memory endpoint and equal types"
    let Γ ← ctx
    let ws := exprShape C Γ a
    ElabM.lift (shapeCheck C Γ ws b)
    let x := toString (← freshCapture "mv")
    let D ← stmts [.declMemory (rawTyW ws (.ref R) "") x none]
    declareShape x ws
    let Q ← stmts [.ite c [.assign (.name x) a] [.assign (.name x) b]]
    return (P ++ D ++ Q, .name x)
  let some ⟨p, _⟩ := t.toVal? | throw "a conditional of references with effects in a branch"
  let x := toString (← freshCapture "se")
  let Q ← stmts [.decl (.named (tyName p w)) x none,
    .ite c [.assign (.name x) a] [.assign (.name x) b]]
  return (P ++ Q, .name x)

/-- The inferred-type path traces probes and generated blocks at their actual states. -/
theorem decodeTernaryTyped_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (P : SProg C) (c a b : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => decodeTernaryTyped C (H K) (S K) P c a b) sc st memo sites := by
  unfold decodeTernaryTyped
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st memo⟩
  intro saved st1 memo1 _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st1 memo1⟩
  intro savedMemo st2 memo2 _
  apply DecodeTrace.bind_exists (child (if a.isLit then b else a) st2 memo2)
  rintro ⟨Ptyped, typed⟩ st3 memo3 _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st3 memo3⟩
  rintro ⟨Γt, t⟩ st4 memo4 _
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st4 memo4⟩
  intro Γw st5 memo5 _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st5 memo5⟩
  intro restored st6 memo6 _
  apply DecodeTrace.bind_exists ⟨[], .constant _ sc st6 memo6⟩
  intro restoredMemo st7 memo7 _
  dsimp only
  split
  · apply DecodeTrace.bind_exists (decodeTernaryProbe_trace C k H a sc st7 memo7 (child a))
    rintro ⟨ta, ma⟩ st8 memo8 _
    apply DecodeTrace.bind_exists (decodeTernaryProbe_trace C k H b sc st8 memo8 (child b))
    rintro ⟨tb, mb⟩ st9 memo9 _
    dsimp only
    apply decodeIf_trace
    · intro compatible
      repeat' first
        | exact ⟨[], .constant _ _ _ _⟩
        | exact statements _ _ _
        | apply DecodeTrace.bind_exists
        | (intro v)
        | (dsimp only)
    · intro incompatible
      exact ⟨[], .bindError (.constant _ sc st9 memo9) rfl⟩
  · split
    · repeat' first
        | exact ⟨[], .constant _ _ _ _⟩
        | exact statements _ _ _
        | apply DecodeTrace.bind_exists
        | (intro v)
        | (dsimp only)
    · exact ⟨[], .constant _ sc st7 memo7⟩

/-- The effectful ternary path keeps a callback-free tail opaque during tracing. -/
theorem decodeTernaryEffects_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (P : SProg C) (c a b : RawExpr) (fallback : ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => do
      if a.hasCall || b.hasCall || a.hasIncDec || b.hasIncDec ||
          (a matches .ternary ..) || (b matches .ternary ..) ||
          hasNarrow C (← ctx) a || hasNarrow C (← ctx) b ||
          powerDataNeeded C (← read) (← ctx) a || powerDataNeeded C (← read) (← ctx) b then
        -- a branch's effects, calls and checks run only in the branch solc
        -- evaluates: `T se; if (c) { se = a; } else { se = b; }`, solkey's
        -- `ternaryToIf` on a capture.  `T` is the type of the branch that is
        -- not a literal, read after its effects are hoisted, which is undone
        decodeTernaryTyped C (H K) (S K) P c a b
      else fallback) sc st memo sites := by
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st memo⟩
  intro Γa st1 memo1 _
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st1 memo1⟩
  intro Γb st2 memo2 _
  apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st2 memo2⟩
  intro scopeA st3 memo3 _
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st3 memo3⟩
  intro Γpa st4 memo4 _
  apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st4 memo4⟩
  intro scopeB st5 memo5 _
  apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st5 memo5⟩
  intro Γpb st6 memo6 _
  dsimp only
  apply decodeIf_trace
  · intro effectful
    exact decodeTernaryTyped_trace C k H S P c a b sc st6 memo6 child statements
  · intro pureBranch
    exact ⟨[], .constant fallback sc st6 memo6⟩

/-- Ternary traces retain probe state/memo restoration and exact conditional blocks. -/
theorem decodeHoistTernary_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e c a b : RawExpr) (folded_ok : e.foldConst = .ok (.ternary c a b))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with hoist := H K, elabStmtsP := S K} e)
      sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.ternary c a b) := by
    rw [folded_ok]; rfl
  unfold hoistWith
  rw [hfold]
  simp -zeta only [pure_bind]
  apply DecodeTrace.bind_exists (child c st memo)
  rintro ⟨P, c'⟩ next nextMemo _
  dsimp only
  apply decodeIf_trace
  · intro strings
    apply DecodeTrace.bind_exists ⟨[], .constant _ sc next nextMemo⟩
    intro x current currentMemo _
    apply DecodeTrace.bind_exists (statements _ current currentMemo)
    intro Q last lastMemo _
    exact ⟨[], .constant _ sc last lastMemo⟩
  · intro nonstrings
    exact decodeTernaryEffects_trace C k H S P c' a b _ sc next nextMemo child statements

/-- Every actual structural arm has a trace when its child producers have traces. -/
theorem decodeHoistStructuralStep_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e : RawExpr) (structural : ElabHoist.structural e = true)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistWith C {R K with
        hoist := H K, elabStmtsP := S K
        hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)} e)
      sc st memo sites := by
  let R' := fun K => {R K with
    hoist := H K, elabStmtsP := S K
    hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)}
  change ∃ sites, DecodeTrace C k (fun K => hoistWith C (R' K) e) sc st memo sites
  cases hf : e.foldConst with
  | error err => exact ⟨[], decodeHoistFoldError_trace C k R' e err hf sc st memo⟩
  | ok folded =>
    have hs : ElabHoist.structural folded = true := by
      rcases ElabHoist.foldConst_same_or_lit e folded hf with he | hl
      · subst folded; exact structural
      · cases folded <;> simp_all only [ElabHoist.structural, RawExpr.isLit, Bool.false_eq_true]
    cases folded <;> simp only [ElabHoist.structural, Bool.false_eq_true] at hs
    all_goals first
      | exact ⟨[], decodeHoistTerminal_trace C k R' e _ hf (by trivial) sc st memo⟩
      | exact decodeHoistDirect_trace C k R' H e _ hf (by trivial) sc st memo child
      | exact decodeHoistIndex_trace C k R' H e _ _ hf sc st memo (child _ st memo) (child _)
      | exact decodeHoistBinary_trace C k R' H S e _ _ _ hf sc st memo child statements
      | exact decodeHoistTernary_trace C k R' H S e _ _ _ hf sc st memo child statements
      | exact decodeHoistModular_trace C k R' H e _ _ _ _ hf sc st memo child
      | exact decodeHoistAssign_trace C k R' H S e _ _ hf sc st memo
          (child _ st memo) (fun _ st memo => statements _ st memo)
      | exact decodeHoistOpAssign_trace C k R' S e _ _ _ hf sc st memo (fun _ => statements _ st memo)

/-- Fuel induction supplies every structural child trace at its actual incoming state. -/
theorem decodeHoistFuel_trace (k : DecodeKnot C)
    (R : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (F : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (fuel : Nat) (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fallback : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => F K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => ElabHoist.hoistFuel C (R K) (S K) (F K) fuel e) sc st memo sites := by
  induction fuel generalizing e st memo with
  | zero => exact fallback e st memo
  | succ n ih =>
    by_cases hs : ElabHoist.structural e = true
    · simp only [ElabHoist.hoistFuel, if_pos hs]
      exact decodeHoistStructuralStep_trace C k
        (fun K => R K (ElabHoist.hoistFuel C (R K) (S K) (F K) n))
        (fun K => ElabHoist.hoistFuel C (R K) (S K) (F K) n)
        S e hs sc st memo (fun a next nextMemo => ih a next nextMemo) statements
    · simp only [ElabHoist.hoistFuel, if_neg hs]
      exact fallback e st memo

/-- Named structural closure uses the unchanged node fuel and checked named fallback. -/
theorem decodeNamedStructural_trace (k : DecodeKnot C)
    (R : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (F : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fallback : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => F K e) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => ElabHoist.namedStructural C (R K) (S K) (F K) e) sc st memo sites := by
  exact decodeHoistFuel_trace C k R S
    (fun K => ElabHoist.namedClosure C (R K (F K)) (F K)) e.nodes e sc st memo
    (fun a next nextMemo => decodeNamedClosure_trace C k (fun K => R K (F K)) F
      a sc next nextMemo (fun b => fallback b next nextMemo)) statements

/-- The actual call-body hoister has a finite trace, with no remaining child premise. -/
theorem decodeActualHoist_trace (k : DecodeKnot C)
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => (callBodyRec C K).hoist e) sc st memo sites := by
  change ∃ sites, DecodeTrace C k
    (fun K => hoistWithCallbacks C (fun a => K (.hoist a)) (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame)) e) sc st memo sites
  unfold hoistWithCallbacks
  apply decodeNamedStructural_trace
  · intro a next nextMemo
    exact ⟨_, .call (.hoist a) sc next nextMemo⟩
  · intro ss next nextMemo
    exact decodeStmts_trace C k sc ss next nextMemo

/-- Actual structural hoisting agrees with the cut at exactly its reached recursive sites. -/
theorem decodeActualHoist_cut_run
    (μ : ElabV2.Call → ElabScope → α) (a : α) (k : DecodeKnot C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hoist_site_lt : ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    (callBodyRec C k).hoist e sc st memo =
      (callBodyRec C (ElabV2.cut μ a k)).hoist e sc st memo := by
  obtain ⟨sites, traced⟩ := decodeActualHoist_trace C k e sc st memo
  exact traced.cut_run μ a (fun site reached => hoist_site_lt site ⟨sites, traced, reached⟩)

/-- Memory conversion traces only the actual copy block, after transformed-path lookup. -/
theorem decodeMemBytes_trace (k : DecodeKnot C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => abiMemBytesWith C (fun s => K (.stmt s)) e) sc st memo sites := by
  unfold abiMemBytesWith
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact decodeStmts_trace C k sc _ _ _
    | apply DecodeTrace.bind_exists
    | (intro v)
    | (dsimp only)
    | apply decodeIf_trace
    | split

/-- Dynamic byte decoding traces its unchanged generated block after fresh allocation. -/
theorem decodeDynamicBytes_trace (k : DecodeKnot C) (T : String) (d : ByteSrc) (h n : Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => abiDecodeBytesWith C (fun s => K (.stmt s)) T d h n) sc st memo sites := by
  unfold abiDecodeBytesWith
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact decodeStmts_trace C k sc _ _ _
    | apply DecodeTrace.bind_exists
    | (intro v)
    | (dsimp only)

/-- Decoder type dispatch, with the aggregate continuation left as a producer. -/
abbrev decodeAbiTyped (stmts : List RawStmt → ElabM (SProg C))
    (bytes : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (P Q : SProg C) (d : ByteSrc) (Te : RawExpr) (i n : Nat) (enough : RawStmt)
    (fallback : ElabM (SProg C × RawExpr)) : ElabM (SProg C × RawExpr) := do
  if let .name T := Te then
    if dynBytesTy T then
      let (R, x) ← bytes T d (32 * i) n
      return (P ++ Q ++ R, .name x)
    if let some ms := lookupBy T C.enums then
      let w := toString (← freshCapture "se")
      let x := toString (← freshCapture "se")
      let some (reads, _) := abiDecodeAt "uint8" d w (.num (32 * i)) |
        throw s!"abi.decode at {T}: internal: the enum's word"
      let R ← stmts ([enough] ++ reads ++
        [.require (.binop .lt (.name w) (.num ms.length)),
         .decl (.named T) x (some (.call T [.name w]))])
      return (P ++ Q ++ R, .name x)
    if (valueKind? T).isSome then
      let w := toString (← freshCapture "se")
      let x := toString (← freshCapture "se")
      let some (reads, v) := abiDecodeAt T d w (.num (32 * i)) |
        throw s!"abi.decode at {T}: only value types are decoded"
      let R ← stmts ([enough] ++ reads ++ [.decl (.named T) x (some v)])
      return (P ++ Q ++ R, .name x)
  fallback

/-- Named byte, enum and value routes retain all refusals before their actual callbacks. -/
theorem decodeAbiTyped_trace (k : DecodeKnot C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (D : DecodeKnot C → String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (P Q : SProg C) (d : ByteSrc) (Te : RawExpr) (i n : Nat) (enough : RawStmt)
    (F : DecodeKnot C → ElabM (SProg C × RawExpr))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (statement_trace : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites)
    (bytes_trace : ∀ T d h n st memo,
      ∃ sites, DecodeTrace C k (fun K => D K T d h n) sc st memo sites)
    (fallback_trace : ∀ st memo, ∃ sites, DecodeTrace C k F sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => decodeAbiTyped C (S K) (D K) P Q d Te i n enough (F K)) sc st memo sites := by
  unfold decodeAbiTyped
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
    | exact statement_trace _ _ _
    | exact bytes_trace _ _ _ _ _ _
    | exact fallback_trace _ _
    | apply DecodeTrace.bind_exists
    | (intro v)
    | (dsimp only)
    | apply decodeIf_trace
    | split

/-- Exact internal decoder traces at the four-argument producer boundary. -/
theorem decodeAbiInternal_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (M : DecodeKnot C → RawExpr → ElabM (SProg C × String))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (D : DecodeKnot C → String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (b Te : RawExpr) (i n : Nat) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hoist_trace : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (memory_trace : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => M K e) sc st memo sites)
    (statement_trace : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites)
    (bytes_trace : ∀ T d h n st memo,
      ∃ sites, DecodeTrace C k (fun K => D K T d h n) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => abiDecodeWith C (H K) (M K) (S K) (D K) abiDecodeName [b, Te, .num i, .num n]) sc st memo sites := by
  unfold abiDecodeWith
  simp -zeta only [show (abiDecodeName == "abi.decode") = false from rfl,
    Bool.false_eq_true, if_false, pure_bind]
  dsimp only
  apply DecodeTrace.bind_exists
  ·
    repeat' first
      | exact ⟨[], .constant _ _ _ _⟩
      | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
      | exact hoist_trace _ _ _
      | exact memory_trace _ _ _
      | exact statement_trace _ _ _
      | exact bytes_trace _ _ _ _ _ _
      | apply DecodeTrace.bind_exists
      | (intro v)
      | (dsimp only)
      | apply decodeIf_trace
      | split
  · rintro ⟨P, Q, d⟩ next nextMemo _
    apply decodeAbiTyped_trace C k S D P Q d Te i n _ _ sc next nextMemo
      statement_trace bytes_trace
    intro current currentMemo
    dsimp only
    repeat' first
      | exact ⟨[], .constant _ _ _ _⟩
      | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
      | exact statement_trace _ _ _
      | apply DecodeTrace.bind_exists
      | (intro v)
      | (dsimp only)
      | apply decodeIf_trace
      | split

/-- Public transformation and malformed shapes preserve the same internal trace boundary. -/
theorem decodeAbiProducer_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (M : DecodeKnot C → RawExpr → ElabM (SProg C × String))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (D : DecodeKnot C → String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hoist_trace : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites)
    (memory_trace : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => M K e) sc st memo sites)
    (statement_trace : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites)
    (bytes_trace : ∀ T d h n st memo,
      ∃ sites, DecodeTrace C k (fun K => D K T d h n) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => abiDecodeWith C (H K) (M K) (S K) (D K) f args) sc st memo sites := by
  unfold abiDecodeWith
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
    | exact hoist_trace _ _ _
    | exact decodeAbiInternal_trace C k H M S D _ _ _ _ sc _ _
        hoist_trace memory_trace statement_trace bytes_trace
    | apply DecodeTrace.bind_exists
    | (intro v)
    | (dsimp only)
    | apply decodeIf_trace
    | split

/-- All public/internal decoder routes have concrete traces for the actual callback record. -/
theorem hoistDecode_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => hoistDecode C K f args) sc st memo sites := by
  apply decodeAbiProducer_trace
  · exact fun e st memo => decodeActualHoist_trace C k e sc st memo
  · exact fun e st memo => decodeMemBytes_trace C k e sc st memo
  · exact fun ss st memo => decodeStmts_trace C k sc ss st memo
  · exact fun T d h n st memo => decodeDynamicBytes_trace C k T d h n sc st memo

/-- Exact decoder agreement follows only from strict decreases at its reached invocations. -/
theorem hoistDecode_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decoder_site_lt : ∀ site,
      DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) a) :
    hoistDecode C k f args sc st memo = hoistDecode C (ElabV2.cut μ a k) f args sc st memo := by
  obtain ⟨sites, traced⟩ := hoistDecode_trace C k f args sc st memo
  exact traced.cut_run μ a (fun site reached => decoder_site_lt site ⟨sites, traced, reached⟩)

end Solidity.ElabAgree
