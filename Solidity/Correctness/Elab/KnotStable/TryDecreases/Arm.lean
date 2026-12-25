import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Certificate
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes

/-! The certificate of the final `try` arm, at any knot: the attempted self
call, the decode checks and the success block at the arm's own reader, then the
clauses. No rank, potential or decrease occurs here. -/
namespace Solidity.ElabAgree.TryDecreases
open Semantics ElabV2 StmtTraceExistence StmtDecreases

variable {C : Contract} {k : DecodeKnot C} {B : DecodeSite → Prop} {β : Type}

/-- Production's recovery: the attempt's callbacks stay in the certificate, and
the handler starts from the original state and memo, only after a refusal. -/
theorem recover_below {F : DecodeKnot C → ElabM β} {H : DecodeKnot C → String → ElabM β}
    {sc st memo} (attempt : Below C k B F sc st memo)
    (handler : ∀ err, F k sc st memo = .error err → Below C k B (fun K => H K err) sc st memo) :
    Below C k B (fun K => tryCatch (F K) (H K)) sc st memo := by
  obtain ⟨es, traced, all⟩ := attempt
  cases run : F k sc st memo
  · obtain ⟨fs, rest, tail⟩ := handler _ run
    exact ⟨es ++ fs, .catchError traced run rest, fun site m =>
      (List.mem_append.mp m).elim (all site) (tail site)⟩
  · exact ⟨es, .catchOk traced run, all⟩

/-- What a simple value reads back as (`Simple.toRaw`): at most two nodes. -/
def SimpleRaw : RawExpr → Prop
  | .num _ | .unop .neg (.num _) | .bool _ | .name _ | .env _ => True
  | _ => False

/-- The checks production writes before a success block: a declared return
within its width, or an enum return below its member count. -/
inductive DecodeCheck (rets : List (RawTy × String)) : RawStmt → Prop
  | width {T x} (p : PrimTy) (n : Nat) : (T, x) ∈ rets →
      DecodeCheck rets (.require (inTyCond p n (.name x)))
  | member {T x} (m : Nat) : (T, x) ∈ rets →
      DecodeCheck rets (.require (.binop .lt (.name x) (.num m)))

theorem pairs_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : AbiDecodePairs R xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

/-- A join point of production, certified once from every state for all its uses. -/
theorem join {γ δ : Type} (J : DecodeKnot C → γ → ElabM δ)
    (G : DecodeKnot C → (γ → ElabM δ) → ElabM β) {sc st memo}
    (point : ∀ v st memo, Below C k B (fun K => J K v) sc st memo)
    (use : ∀ J : DecodeKnot C → γ → ElabM δ,
      (∀ v st memo, Below C k B (fun K => J K v) sc st memo) →
        Below C k B (fun K => G K (J K)) sc st memo) :
    Below C k B (fun K => G K (J K)) sc st memo := use J point

open Lean Meta Elab Tactic in
/-- Take the leading local definition of the producer: `arm_let` substitutes
it, `arm_let point` certifies it once, as a join point. -/
elab "arm_let" point:(" point")? : tactic => liftMetaTactic fun g => do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Below 8 do throwError "not a certificate"
  let args := t.getAppArgs
  let .lam K dom body bi := args[4]!.consumeMData | throwError "not a producer"
  let .letE x type value rest _ := body.consumeMData | throwError "no local definition"
  if point.isSome then
    let G := .lam K dom (.lam x type rest .default) bi
    g.apply (← mkAppOptM ``join #[args[1]!, args[2]!, args[3]!, none, none, none,
      some (.lam K dom value bi), some G])
  else
    return [← g.change (mkAppN t.getAppFn (args.set! 4 (.lam K dom (rest.instantiate1 value) bi)))]

/-- **The sites of the final `try` arm** at the reader `sc`, each from every state. -/
structure ArmSites (C : Contract) (B : DecodeSite → Prop) (sc : ElabScope) (g : String)
    (args : List RawExpr) (rets : List (RawTy × String)) (ok err pnc other : List RawStmt) : Prop where
  /-- The self call, whether or not it is refused, on as many simple values as there are arguments. -/
  attempt : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → ∀ raw targets,
    raw.length = args.length → (∀ a ∈ raw, SimpleRaw a) → ∀ st memo,
      B ⟨.callRet g raw none 256 targets false false true, sc, st, memo⟩
  check : ∀ t, DecodeCheck rets t → ∀ st memo, B ⟨.stmt t, sc, st, memo⟩
  success : ∀ t ∈ ok, ∀ st memo, B ⟨.stmt t, sc, st, memo⟩
  /-- A `Panic` clause that binds no data keeps the reader, `top` included. -/
  panic : (RawStmt.catchBinder? pnc).1 = none → ∀ t ∈ (RawStmt.catchBinder? pnc).2,
    ∀ st memo, B ⟨.stmt t, sc, st, memo⟩
  clause : ∀ ss, ss = err ∨ ss = pnc ∨ ss = other → ∀ t ∈ (RawStmt.catchBinder? ss).2,
    ∀ st memo, B ⟨.stmt t, {sc with top := false}, st, memo⟩

variable [FreshNames]

theorem simple_toRaw {Γ : Ctx} {p : PrimTy} (ns : List Var) (v : Simple C Γ p) :
    SimpleRaw (Simple.toRaw C ns v) := by
  cases v <;> simp only [Simple.toRaw] <;> (try split) <;> trivial

/-- The self-call attempt, refused or not: one callback, at the arm's reader. -/
theorem self_below (g : String) (Γ : NCtx) (args : List (ExtArg C Γ.ctx)) (ρ : Ctx) (sc st memo)
    (h : sc.funs.any (·.1 == g) = true → fnExternalEntry C g = true → ∀ targets st memo,
      B ⟨.callRet g (args.map fun a => Simple.toRaw C Γ.names a.2) none 256 targets false false true,
        sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).trySelfBody g (Γ := Γ) args ρ) sc st memo := by
  change Below C k B (fun K => trySelfBodyWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) g args ρ) sc st memo
  unfold trySelfBodyWith
  refine .ite (fun entry => ?_) fun _ => .const _ _ _ _
  refine .known rfl (.known rfl ?_)
  split
  · rename_i d found
    have declared : sc.funs.any (·.1 == g) = true :=
      List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
    iterate 2 refine .ite (fun _ => .known rfl ?_) fun _ => .const _ _ _ _
    refine .bind (recover_below ?_ fun _ _ => .const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
    exact .bind (.call _ _ _ _ (h declared entry _ _ _)) fun _ _ _ _ => .const _ _ _ _
  · exact .const _ _ _ _

/-- A clause runs its own statements, below the top, whether or not it binds data. -/
theorem clause_below (Γ : NCtx) (ss : List RawStmt) (G : CatchKind → Blk C Γ.ctx → ElabM (Blk C Γ.ctx))
    (sc st memo) (h : ∀ t ∈ (RawStmt.catchBinder? ss).2, ∀ st memo,
      B ⟨.stmt t, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => match RawStmt.catchBinder? ss with
      | (some kind, ss) => (callBodyRec C K).elabScope Γ ss >>= G kind
      | (none, ss) => (callBodyRec C K).elabScope Γ ss) sc st memo := by
  split <;> rename_i eq <;> rw [eq] at h
  · exact .bind (scope_below Γ _ sc st memo h) fun _ _ _ _ => .const _ _ _ _
  · exact scope_below Γ _ sc st memo h

/-- One step of the arm that asks for nothing. -/
local macro "own" : tactic =>
  `(tactic| refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_)

/-- **The final arm** issues `ArmSites` only, in production's order. -/
theorem arm_below (e : RawExpr) (g : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err : List RawStmt) (code : Option String) (pnc other : List RawStmt) (sc st memo)
    (sites : ArmSites C B sc g args rets ok err pnc other) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K)
      (.tryCall e g args rets ok err code pnc other)) sc st memo := by
  unfold elabStmt1With
  dsimp -zeta only
  refine .known rfl ?_
  extract_lets funs e' args₀ rets₀ widths₀ staticSelf checks₀
  refine .bind (.const _ _ _ _) fun addr _ _ _ => ?_
  arm_let
  refine .bind (.const _ _ _ _) fun values _ _ run => ?_
  have count : values.2.length = args.length := by
    refine ElabKnotLaws.CallArm.out_forIn_prefix (sc := sc) (fun seen b => b.2.length = seen.length)
      (seen := []) ?_ rfl ⟨_, _, _, _, run⟩
    intro seen a b r _ hb hr
    obtain ⟨v, _, hr⟩ := hr.bind
    split at hr
    · obtain ⟨w, _, hr⟩ := hr.bind
      cases Out.pure_value hr
      exact ⟨_, rfl, by simp [hb]⟩
    · obtain ⟨_, bad, _⟩ := hr.bind
      exact (ElabKnotLaws.CallArm.Out.not_throw bad).elim
  iterate 3 own
  arm_let
  refine .bind (.const _ _ _ _) fun args' _ _ run => ?_
  have same : args'.length = values.2.length :=
    (pairs_length (Out.mapM (R := fun _ _ => True) (sc := sc) _ ⟨_, _, _, _, run⟩
      fun _ _ _ => trivial)).symm
  refine .bind (self_below g _ args' _ sc _ _ fun declared entry targets =>
    sites.attempt declared entry _ targets (by simp [same, count])
      (List.forall_mem_map.mpr fun _ _ => simple_toRaw ..)) fun sb _ _ _ => ?_
  arm_let point
  · intro _ st memo
    arm_let point
    · intro _ st memo
      own
      refine .bind (.const _ _ _ _) fun checks _ _ run => ?_
      have generated : ∀ t ∈ checks, DecodeCheck rets t := by
        refine ElabKnotLaws.CallArm.out_forIn_prefix (sc := sc)
          (fun _ b => ∀ t ∈ b, DecodeCheck rets t) (seen := []) ?_ (by simp [checks₀]) ⟨_, _, _, _, run⟩
        intro _ x b r hx hb hr
        have named : (x.1.1.1, x.1.1.2) ∈ rets := (List.of_mem_zip (List.of_mem_zip hx).1).1
        have grown {c t} (hc : DecodeCheck rets c) (ht : t ∈ b ++ [c]) : DecodeCheck rets t :=
          (List.mem_append.mp ht).elim (hb t) fun h => List.mem_singleton.mp h ▸ hc
        repeat' first | (with_reducible obtain ⟨_, _, hr⟩ := hr.bind) | split at hr
        all_goals
          cases Out.pure_value hr
          exact ⟨_, rfl, fun t ht => by
            first | exact hb t ht | exact grown (.width _ _ named) ht | exact grown (.member _ named) ht⟩
      arm_let
      refine .bind (stmts_below (checks ++ ok) sc _ _ fun t ht => ?_) fun _ _ _ _ => ?_
      · exact (List.mem_append.mp ht).elim (fun h => sites.check t (generated t h)) (sites.success t)
      iterate 3 own
      iterate 2 arm_let
      refine .bind (clause_below _ err _ sc _ _ (sites.clause err (by simp))) fun _ _ _ _ => ?_
      iterate 2 own
      arm_let point
      · intros
        iterate 2 own
        exact .bind (clause_below _ other _ sc _ _ (sites.clause other (by simp))) fun _ _ _ _ => .const _ _ _ _
      intro J tail
      split
      · split
        · refine .bind (clause_below _ pnc _ sc _ _ (sites.clause pnc (by simp))) fun _ _ _ _ => ?_
          own; exact tail _ _ _
        · exact .refused _ _ _ _ _
      · arm_let point
        · intros
          refine .bind (stmts_below _ sc _ _ (sites.panic (by assumption))) fun _ _ _ _ => ?_
          own; exact tail _ _ _
        intro J finish
        cases code <;> (own; exact finish _ _ _)
    intro J finish
    split
    · split
      · arm_let point
        · intros; own; own; exact finish _ _ _
        intro J finish
        split <;> first | exact .refused _ _ _ _ _ | (own; exact finish _ _ _)
      · exact .refused _ _ _ _ _
    · own; exact finish _ _ _
  · intro J finish
    split <;> first | exact .refused _ _ _ _ _ | (own; exact finish _ _ _)

end Solidity.ElabAgree.TryDecreases
