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

end Solidity.ElabAgree
