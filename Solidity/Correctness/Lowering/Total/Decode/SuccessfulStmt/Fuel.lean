import Solidity.Source.Infer
import Solidity.Source.Ctor

/-! Outer-fuel transport preserves the complete dependent result. Expression inference
uses its unchanged fixed wrapper. These laws do not establish producer completeness. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

private def Keeps {α : Type} (a b : Option α) : Prop :=
  ∀ r, a = some r → b = some r

private theorem keeps_refl {α : Type} (a : Option α) : Keeps a a :=
  fun _ h => h

private theorem keeps_map {α β : Type} {a b : Option α} (f : α → β)
    (h : Keeps a b) : Keeps (a.map f) (b.map f) := by
  intro r hr
  cases ha : a with
  | none => simp only [ha, Option.map_none] at hr; cases hr
  | some x => rw [h x ha]; simpa only [ha] using hr

private theorem keeps_bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : Keeps a b) (hf : ∀ x, Keeps (f x) (g x)) : Keeps (a.bind f) (b.bind g) := by
  intro r hr
  cases ha : a with
  | none => simp only [ha, Option.none_bind] at hr; cases hr
  | some x => rw [h x ha]; exact hf x r (by simpa only [ha, Option.some_bind] using hr)

private abbrev Trans (n m : Nat) :=
  (∀ C k L (s : Syn (.stmt k)), n ≤ m ∨ s.nodes.length < m →
    Keeps (StmtD.inferN n C L s) (StmtD.inferN m C L s)) ∧
  (∀ C k L (b : Syn (.list (.item k))), n ≤ m ∨ b.nodes.length < m →
    Keeps (ItemsD.inferN n C L b) (ItemsD.inferN m C L b))

private theorem transport_library {n m : Nat} (ih : Trans n m) {C : Ctx} {k : SCtx}
    {L : List (String × STy)} {c : Syn .expr} {f : String} {args : Syn (.list .expr)}
    {rets : Syn (.list .param)} {okb cb : Syn (.list (.item k))} {name : Option String}
    (bound : n + 1 ≤ m + 1 ∨ (Syn.tryStmt (.call (.member c f) (.positional args)) rets
      (.block okb) (.catchSig (some "Error") (.param (.elem .string) (some .memory) name)
      .nil (.block cb)) .nil).nodes.length < m + 1) :
    Keeps (StmtD.inferN (n+1) C L (.tryStmt (.call (.member c f) (.positional args)) rets
      (.block okb) (.catchSig (some "Error") (.param (.elem .string) (some .memory) name) .nil (.block cb)) .nil))
      (StmtD.inferN (m+1) C L (.tryStmt (.call (.member c f) (.positional args)) rets
      (.block okb) (.catchSig (some "Error") (.param (.elem .string) (some .memory) name) .nil (.block cb)) .nil)) := by
  let run (fuel : Nat) : Option (StmtInferred C L (.tryStmt (.call (.member c f) (.positional args)) rets
      (.block okb) (.catchSig (some "Error") (.param (.elem .string) (some .memory) name) .nil (.block cb)) .nil)) :=
    (TypedArgs.infer (C.at L) ((C.at L).libraryArgs c args)).bind fun ⟨sigmas, da⟩ =>
    match ho : (C.at L).libraryOverloads c f sigmas with
    | [d] =>
      match hs : d.fnSig C.env with
      | some (ps, rs) =>
        if hf : argsFit C.isBase C.mapFree sigmas ps = true then
          if hb : libraryBoundary ps rs = true then
            match ht : rets.tys C.env C.scope .memory with
            | some tys =>
              if same : (tys.isEmpty || STy.sameList tys rs) = true then
                (ItemsD.inferN fuel C ((tryLocals rets.paramNames rs).reverse ++ L) okb).bind fun ⟨_, success⟩ =>
                (ItemsD.inferN fuel C ((name.getD "", .string .memory) :: L) cb).map fun ⟨_, failure⟩ =>
                  ⟨L, .tryLibrary da ho hs hf hb ht same success failure⟩
              else none
            | none => none
          else none
        else none
      | none => none
    | _ => none
  change Keeps (run n) (run m)
  dsimp only [run]
  repeat first
    | exact keeps_refl _
    | apply keeps_map
    | refine keeps_bind ?_ (fun x => ?_)
    | apply ih.2; simp only [Syn.nodes, List.length_cons, List.length_append] at bound ⊢; omega
    | split

private theorem transport_step {n m : Nat} (ih : Trans n m) {C : Ctx} {k : SCtx}
    {L L' : List (String × STy)} {s : Syn (.stmt k)} (d : StmtD C L s L')
    (bound : n + 1 ≤ m + 1 ∨ s.nodes.length < m + 1) :
    Keeps (StmtD.inferN (n+1) C L s) (StmtD.inferN (m+1) C L s) := by
  cases d
  case' tryCall => cases ‹CatchD _ _ _›
  case' tryLibrary => exact transport_library ih bound
  all_goals try (with_unfolding_all exact keeps_refl _)
  all_goals (unfold StmtD.inferN; dsimp only [StmtD.inferN.match_37])
  all_goals repeat first
    | exact keeps_refl _
    | apply keeps_map
    | refine keeps_bind ?_ (fun x => ?_)
    | apply ih.1; simp only [Syn.nodes, List.length_cons, List.length_append] at bound ⊢; omega
    | apply ih.2; simp only [Syn.nodes, List.length_cons, List.length_append] at bound ⊢; omega
    | split

private theorem transport (n : Nat) : ∀ m, Trans n m := by
  induction n with
  | zero =>
    intro m
    constructor <;> intros <;> intro r h <;> cases h
  | succ n ih =>
    intro m
    cases m with
    | zero => constructor <;> intros <;> omega
    | succ m =>
      constructor
      · intro C k L s bound ⟨L', d⟩ h
        exact transport_step (ih m) d bound ⟨L', d⟩ h
      · intro C k L b bound
        unfold ItemsD.inferN
        repeat first
          | exact keeps_refl _
          | apply (ih m).1; simp only [Syn.nodes, List.length_cons, List.length_append] at bound ⊢; omega
          | apply (ih m).2; simp only [Syn.nodes, List.length_cons, List.length_append] at bound ⊢; omega
          | apply keeps_map
          | refine keeps_bind ?_ (fun x => ?_)
          | split

variable {n m : Nat} {C : Ctx} {k : SCtx} {L : List (String × STy)}
  {s : Syn (.stmt k)} {b : Syn (.list (.item k))}

/-- Preserve a successful statement result when increasing fuel or exceeding its node count. -/
theorem stmt_inferN_transport {r : StmtInferred C L s}
    (bound : n ≤ m ∨ s.nodes.length < m) (h : StmtD.inferN n C L s = some r) :
    StmtD.inferN m C L s = some r := (transport n m).1 C k L s bound r h

/-- Item transport includes the inferred context and every dependent derivation. -/
theorem items_inferN_transport {r : (L' : List (String × STy)) × ItemsD C L b L'}
    (bound : n ≤ m ∨ b.nodes.length < m) (h : ItemsD.inferN n C L b = some r) :
    ItemsD.inferN m C L b = some r := (transport n m).2 C k L b bound r h

theorem stmt_inferN_mono {r : StmtInferred C L s} (hn : n ≤ m)
    (h : StmtD.inferN n C L s = some r) : StmtD.inferN m C L s = some r :=
  stmt_inferN_transport (.inl hn) h

theorem items_inferN_mono {r : (L' : List (String × STy)) × ItemsD C L b L'} (hn : n ≤ m)
    (h : ItemsD.inferN n C L b = some r) : ItemsD.inferN m C L b = some r :=
  items_inferN_transport (.inl hn) h

theorem stmt_infer_of_inferN {r : StmtInferred C L s}
    (h : StmtD.inferN n C L s = some r) : StmtD.infer C L s = some r :=
  stmt_inferN_transport (.inr (Nat.lt_succ_self _)) h

theorem items_infer_of_inferN {r : (L' : List (String × STy)) × ItemsD C L b L'}
    (h : ItemsD.inferN n C L b = some r) : ItemsD.infer C L b = some r :=
  items_inferN_transport (.inr (Nat.lt_succ_self _)) h

/-- The wrapper's outer step leaves the parent's node count for a recursive child. -/
theorem stmt_infer_childFuel {cat : Cat} (parent : Syn cat) {r : StmtInferred C L s}
    (size : s.nodes.length < parent.nodes.length) (h : StmtD.infer C L s = some r) :
    StmtD.inferN parent.nodes.length C L s = some r := stmt_inferN_transport (.inr size) h

theorem items_infer_childFuel {cat : Cat} (parent : Syn cat)
    {r : (L' : List (String × STy)) × ItemsD C L b L'}
    (size : b.nodes.length < parent.nodes.length) (h : ItemsD.infer C L b = some r) :
    ItemsD.inferN parent.nodes.length C L b = some r := items_inferN_transport (.inr size) h

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
