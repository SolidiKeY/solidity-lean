import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings

/-! Local expression inequalities for the passes that prepare a source loop. -/

namespace Solidity.ElabKnotLaws.RankClosed.LoopPreparationPeak
open Semantics ElabAgree.StmtDecreases LoopCodings
variable {g : RawExpr → Nat}
abbrev Keeps (g : RawExpr → Nat) (f : RawExpr → Except String RawExpr) : Prop :=
  ∀ a b, f a = .ok b → g b ≤ g a
inductive ArgsLE (g : RawExpr → Nat) : List RawExpr → List RawExpr → Prop
  | nil : ArgsLE g [] []
  | cons : g b ≤ g a → ArgsLE g bs as → ArgsLE g (b :: bs) (a :: as)
private theorem mapM_projected {α : Type} (src : α → RawExpr) {F : α → Except String RawExpr}
    {xs : List α} {ys : List RawExpr} (keep : ∀ a ∈ xs, ∀ b, F a = .ok b → g b ≤ g (src a))
    (run : xs.mapM F = .ok ys) : ArgsLE g ys (xs.map src) := by
  induction xs generalizing ys with
  | nil => cases run; exact .nil
  | cons a xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := bind_ok run
    obtain ⟨bs, hs, run⟩ := bind_ok run
    cases run
    exact .cons (keep a (.head _) b hb) (ih (fun x hx => keep x (.tail _ hx)) hs)
private theorem mapM_args {F : RawExpr → Except String RawExpr} {xs ys : List RawExpr}
    (keep : ∀ a ∈ xs, ∀ b, F a = .ok b → g b ≤ g a) (run : xs.mapM F = .ok ys) : ArgsLE g ys xs := by
  simpa only [List.map_id] using mapM_projected id keep run
/-- Monotonicity when rebuilding a constructor from bounded children. -/
structure Constructors (g : RawExpr → Nat) : Prop where
  field' : ∀ f a b, g b ≤ g a → g (.field b f) ≤ g (.field a f)
  index : ∀ a b c d, g c ≤ g a → g d ≤ g b → g (.index c d) ≤ g (.index a b)
  binop : ∀ op a b c d, g c ≤ g a → g d ≤ g b → g (.binop op c d) ≤ g (.binop op a b)
  unop : ∀ op a b, g b ≤ g a → g (.unop op b) ≤ g (.unop op a)
  ternary : ∀ a b c d e f, g d ≤ g a → g e ≤ g b → g f ≤ g c →
    g (.ternary d e f) ≤ g (.ternary a b c)
  incDec : ∀ op a b, g b ≤ g a → g (.incDec op b) ≤ g (.incDec op a)
  newArr : ∀ ty a b, g b ≤ g a → g (.newArr ty b) ≤ g (.newArr ty a)
  modular : ∀ op a b c d e f, g d ≤ g a → g e ≤ g b → g f ≤ g c →
    g (.modular op d e f) ≤ g (.modular op a b c)
  call : ∀ f as bs, ArgsLE g bs as → g (.call f bs) ≤ g (.call f as)
  named : ∀ f ns as bs, ArgsLE g bs as → g (.named f ns bs) ≤ g (.named f ns as)
  tuple : ∀ as bs, ArgsLE g bs as → g (.tuple bs) ≤ g (.tuple as)
  assign : ∀ a b c d, g c ≤ g a → g d ≤ g b → g (.assign c d) ≤ g (.assign a b)
  opAssign : ∀ op a b c d, g c ≤ g a → g d ≤ g b → g (.opAssign op c d) ≤ g (.opAssign op a b)
local macro "rebuild" L:term : tactic => `(tactic|
  solve_by_elim only [*, Nat.le_refl, ($L).field', ($L).index, ($L).binop, ($L).unop,
    ($L).ternary, ($L).incDec, ($L).newArr, ($L).modular, ($L).call, ($L).named,
    ($L).tuple, ($L).assign, ($L).opAssign])
private theorem mapMFuel_keep (L : Constructors g) {F : RawExpr → Except String RawExpr}
    (keep : Keeps g F) (fuel : Nat) (e out : RawExpr)
    (run : e.mapMFuel F fuel = .ok out) : g out ≤ g e := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    apply Nat.le_trans ?_ (keep _ _ hm)
    cases mid <;> simp only [] at run
    all_goals
      repeat' first
        | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ _ hb)
        | (obtain ⟨bs, hs, run⟩ := bind_ok run
           have := mapM_args (fun a _ b => ih a b) hs)
      cases run <;> rebuild L
/-- The two root rewrites of named-argument ordering. -/
structure OrderTerms (g : RawExpr → Nat) : Prop where
  modular : ∀ f op a b k, ModOp.ofName? f = some op →
    g (.modular op a b k) ≤ g (.call f [a, b, k])
  select : ∀ f ns args (ps : List String),
    g (.call f (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0))) ≤
      g (.named f ns args)
theorem orderNamed_keep (L : Constructors g) (O : OrderTerms g) (funs : List (Name × FunDecl)) :
    Keeps g (RawExpr.orderNamed funs) := by
  intro e out run
  unfold RawExpr.orderNamed at run
  apply mapMFuel_keep L ?_ _ e out run
  intro a b hb
  cases a <;> simp only [] at hb
  all_goals repeat' first | simp only [pure_bind] at hb | split at hb
  all_goals cases hb <;>
    first | exact O.modular _ _ _ _ _ (by assumption) | exact O.select _ _ _ _ | exact Nat.le_refl _
private theorem keepBlocks {s out : RawStmt} (h : out.blocks = s.blocks) :
    ∀ b ∈ out.blocks, peaks g b ≤ peak g s :=
  fun b hb => peaks_le.mpr fun t ht =>
    peaks_le.mp ((peak_le.mp (Nat.le_refl (peak g s))).2 b (h ▸ hb)) t ht
private theorem mapExprs_own {F : RawExpr → Except String RawExpr} (keep : Keeps g F)
    {s out : RawStmt} (run : s.mapExprsM F = .ok out) {n : Nat}
    (input : ∀ e ∈ s.exprs, g e ≤ n) (e : RawExpr) (he : e ∈ out.exprs) : g e ≤ n := by
  simpa only [Nat.one_mul, Nat.add_zero] using RawStmt.mapExprsM_own_bound F s out run e he g 1 0 n
    (by decide) input (fun a b h => by simpa only [Nat.one_mul, Nat.add_zero] using keep a b h)
private theorem mapExprs_peak {F : RawExpr → Except String RawExpr} (keep : Keeps g F)
    {s out : RawStmt} (run : s.mapExprsM F = .ok out) : peak g out ≤ peak g s :=
  peak_le.mpr ⟨mapExprs_own keep run (peak_le.mp (Nat.le_refl (peak g s))).1,
    keepBlocks (RawStmt.mapExprsM_blocks F s out run)⟩
private theorem zip_args {α : Type} {F : α × RawExpr → Except String RawExpr}
    {ts : List α} {xs ys : List RawExpr} (len : ts.length = xs.length)
    (keep : ∀ p ∈ ts.zip xs, ∀ b, F p = .ok b → g b ≤ g p.2)
    (run : (ts.zip xs).mapM F = .ok ys) : ArgsLE g ys xs := by
  simpa only [List.map_snd_zip (Nat.le_of_eq len.symm)] using mapM_projected Prod.snd keep run
private theorem ArgsLE.length_eq {as bs} (h : ArgsLE g bs as) : as.length = bs.length := by
  induction h <;> simp_all
variable [FreshNames] {C : Contract} {Γ : ECtx}
/-- The two insertions made by implicit bytes conversion. -/
structure ByteCasts (g : RawExpr → Nat) : Prop where
  literal : ∀ v e, g (.num v) ≤ g e
  widen : ∀ m n e, m < n → g (widenBytes m n e) ≤ g e
theorem toBytesAt_keep (B : ByteCasts g) (w : Option Nat) (o e out : RawExpr)
    (run : toBytesAt? C Γ w o e = .ok out) : g out ≤ g e := by
  cases w <;> simp only [toBytesAt?, toBytesAt] at run
  all_goals repeat' split at run
  all_goals first
    | (obtain ⟨v, _, run⟩ := bind_ok run; cases run; exact B.literal _ _)
    | (cases run; exact Nat.le_refl _)
    | (cases run; exact B.widen _ _ _ (by assumption))
    | cases run

private theorem bytesStmt_own (B : ByteCasts g) (keep : Keeps g (bytesPure C Γ))
    (s out : RawStmt) (success : bytesStmt C Γ s = .ok out) (y : RawExpr) (hy : y ∈ out.exprs)
    (n : Nat) (input : ∀ x ∈ s.exprs, g x ≤ n) : g y ≤ n := by
  unfold bytesStmt at success
  obtain ⟨mid, step, finish⟩ := bind_ok success
  have retained (e : RawExpr) (hm : e ∈ mid.exprs) : g e ≤ n := mapExprs_own keep step input e hm
  have converted {w : Option Nat} {original e z : RawExpr}
      (cast : toBytesAt? C Γ w original e = .ok z) (hm : e ∈ mid.exprs) : g z ≤ n :=
    Nat.le_trans (toBytesAt_keep B _ _ _ _ cast) (retained e hm)
  split at finish
  case h_5 => cases finish; exact retained y hy
  all_goals first
    | (obtain ⟨cast, castRun, finish⟩ := bind_ok finish; cases finish
       first
         | (have eq := List.mem_singleton.mp hy; subst y; exact converted castRun (.head _))
         | (rcases List.mem_cons.mp hy with eq | tail
            · exact retained _ (List.mem_cons.mpr (.inl eq))
            · have eq := List.mem_singleton.mp tail
              subst y; exact converted castRun (.tail _ (.head _))))
private theorem bytesStmt_peak (B : ByteCasts g) (keep : Keeps g (bytesPure C Γ))
    {s out : RawStmt} (run : bytesStmt C Γ s = .ok out) : peak g out ≤ peak g s :=
  peak_le.mpr ⟨fun y hy => bytesStmt_own B keep s out run y hy _
    (peak_le.mp (Nat.le_refl (peak g s))).1, keepBlocks (RawStmt.bytesStmt_blocks C Γ s out run)⟩
/-- The non-structural rewrites of function-value preprocessing. -/
structure FunctionTerms (C : Contract) (Γ : ECtx) (g : RawExpr → Nat) : Prop where
  receiver : ∀ h r f, extMember? C Γ h = some (r, f) → g (.field r f) ≤ g h
  projectAddress : ∀ r f, g r ≤ g (.field (.field r f) "address")
  project : ∀ m e, (m == "selector" || m == "address") = true →
    let a := RawExpr.binop .div e (.num selShift)
    g (if m == "selector" then .binop .sub e (.binop .mul a (.num selShift)) else a) ≤ g (.field e m)
  member : ∀ r f sel, g (.binop .add (.binop .mul r (.num selShift)) (.num sel)) ≤ g (.field r f)
  bytes24 : ∀ e, g (.call "bytes24" [e]) ≤ g e
  cast : ∀ T a b, encodeCallArg C Γ T a = .ok b → g b ≤ g a
  singleton : ∀ e, g (.tuple [e]) ≤ g e
private theorem fnReceiver_keep (L : Constructors g) (F : FunctionTerms C Γ g)
    {h out : RawExpr} (ih : ∀ a, a.nodes ≤ h.nodes → ∀ b, fnPure C Γ a = .ok b → g b ≤ g a)
    (k : RawExpr → Except String RawExpr)
    (run : (match extMember? C Γ h with
      | some (r, f) => do k (.field (← fnPure C Γ r) f)
      | none => do k (← fnPure C Γ h)) = .ok out) :
    ∃ b, g b ≤ g h ∧ k b = .ok out := by
  split at run
  · rename_i r f hr
    obtain ⟨b, hb, run⟩ := bind_ok run
    exact ⟨.field b f, Nat.le_trans (L.field' _ _ _ (ih _ (Nat.le_of_lt (extMember?_nodes hr)) _ hb))
      (F.receiver _ _ _ hr), run⟩
  · obtain ⟨b, hb, run⟩ := bind_ok run
    exact ⟨b, ih h (Nat.le_refl _) b hb, run⟩
private theorem fnField_keep (L : Constructors g) (B : ByteCasts g) (F : FunctionTerms C Γ g)
    {e out : RawExpr} {m : String}
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → ∀ b, fnPure C Γ a = .ok b → g b ≤ g a)
    (run : fnPure C Γ (.field e m) = .ok out) : g out ≤ g (.field e m) := by
  rw [fnPure_field] at run
  have child (b) (h : fnPure C Γ e = .ok b) := ih e (by simp [RawExpr.nodes]) b h
  have recv {x r : RawExpr} {f : String} (hx : x.nodes ≤ (RawExpr.field e m).nodes)
      (hr : extMember? C Γ x = some (r, f)) (b) (hb : fnPure C Γ r = .ok b) :=
    ih r (Nat.lt_of_lt_of_le (extMember?_nodes hr) hx) b hb
  extract_lets base typed at run
  have finish (u : PUnit) (h : base u = .ok out) : g out ≤ g (.field e m) := by
    dsimp only [base] at h
    split at h
    · rename_i r f hr
      split at h
      · obtain ⟨b, hb, h⟩ := bind_ok h
        cases h; exact Nat.le_trans (F.member _ _ _) (Nat.le_trans
          (L.field' _ _ _ (recv (Nat.le_refl _) hr _ hb)) (F.receiver _ _ _ hr))
      · cases h
    · obtain ⟨b, hb, h⟩ := bind_ok h
      cases h; exact L.field' _ _ _ (child _ hb)
  split at run
  · rename_i member
    split at run
    · rename_i r f hr
      by_cases address : (m == "address") = true
      · rw [if_pos address] at run
        cases beq_iff_eq.mp address
        have low := recv (by simp [RawExpr.nodes]) hr out (by simpa only [bind_pure] using run)
        exact Nat.le_trans low (Nat.le_trans (F.projectAddress _ _) (L.field' _ _ _ (F.receiver _ _ _ hr)))
      · simp only [if_neg address, pure_bind] at run
        split at run <;> cases run <;> exact B.literal _ _
    · simp only [pure_bind] at run
      dsimp -zeta only [typed] at run
      split at run
      · split at run
        · obtain ⟨b, hb, run⟩ := bind_ok run
          cases run; exact Nat.le_trans (F.project m b member) (L.field' _ _ _ (child _ hb))
        · simp only [pure_bind] at run; exact finish PUnit.unit run
      · simp only [pure_bind] at run; exact finish PUnit.unit run
  · simp only [pure_bind] at run; exact finish PUnit.unit run
private theorem fnBuiltin_keep (L : Constructors g) (F : FunctionTerms C Γ g) {f h args out}
    (enc : ¬(f == "abi.encodeCall") = true)
    (builtin : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true)
    (arg : ∀ a ∈ h :: args, ∀ b, fnPure C Γ a = .ok b → g b ≤ g a)
    (run : fnPure C Γ (.call f (h :: args)) = .ok out) : g out ≤ g (.call f (h :: args)) := by
  rw [fnPure_encodeBuiltin C Γ f h args enc builtin] at run
  obtain ⟨outs, hs, run⟩ := bind_ok run
  cases run
  apply L.call
  apply mapM_args ?_ hs
  intro a ha b hb
  obtain ⟨lowered, hl, hb⟩ := bind_ok hb
  have low := arg a ha lowered hl
  extract_lets rest fallback at hb
  have kept (u : PUnit) (hr : rest u = .ok b) : g b ≤ g a := by
    dsimp only [rest] at hr; cases hr; exact low
  split at hb
  · extract_lets encode at hb
    split at hb
    · cases hb
    · simp only [pure_bind] at hb
      dsimp -zeta only [encode] at hb
      split at hb <;> cases hb <;> exact Nat.le_trans (F.bytes24 _) low
  · simp only [pure_bind] at hb
    dsimp -zeta only [fallback] at hb
    repeat' first | exact kept PUnit.unit hb | simp only [pure_bind] at hb | split at hb | cases hb
private theorem fnCall_keep (L : Constructors g) (F : FunctionTerms C Γ g) {f h args out}
    (ih : ∀ a, a.nodes < (RawExpr.call f (h :: args)).nodes → ∀ b, fnPure C Γ a = .ok b → g b ≤ g a)
    (run : fnPure C Γ (.call f (h :: args)) = .ok out) : g out ≤ g (.call f (h :: args)) := by
  simp only [RawExpr.nodes, RawExpr.nodesList] at ih
  have arg (a) (ha : a ∈ h :: args) := ih a (by
    have := RawExpr.nodes_lt_of_mem ha
    simp only [RawExpr.nodesList] at this
    omega)
  have receiver (a) (ha : a.nodes ≤ h.nodes) := ih a (by omega)
  by_cases enc : (f == "abi.encodeCall") = true
  · rw [fnPure_encodeCall C Γ f h args enc] at run
    extract_lets finish at run
    obtain ⟨head, headBound, run⟩ := fnReceiver_keep L F (out := out) receiver finish (by
      cases hr : extMember? C Γ h <;> simpa only [hr, pure_bind] using run)
    dsimp -zeta only [finish] at run
    split at run
    · rename_i t _
      extract_lets actual at run
      split at run
      · rename_i expected _
        split at run
        · rename_i same
          simp only [pure_bind] at run
          obtain ⟨outs, hs, run⟩ := bind_ok run
          have len : expected.length = actual.length := (beq_iff_eq.mp same).symm
          have ha := zip_args len
            (fun p hp b hb => by
              rcases p with ⟨T, a⟩
              obtain ⟨a', hc, hb⟩ := bind_ok hb
              obtain ⟨out, ho, hb⟩ := bind_ok hb
              have hm := encodeCallActual_nodes (List.of_mem_zip hp).2
              have small : a'.nodes < 1 + (h.nodes + RawExpr.nodesList [t]) := by
                have := RawExpr.nodes_pos h
                rcases encodeCallArg_ok hc with rfl | rfl <;>
                  simp only [RawExpr.nodes, RawExpr.nodesList] at * <;> omega
              have low := Nat.le_trans (ih a' small out ho) (F.cast _ _ _ hc)
              split at hb <;> cases hb
              · exact Nat.le_trans (F.bytes24 _) low
              · exact low) hs
          cases run
          apply L.call
          refine .cons headBound (.cons (Nat.le_trans (L.tuple _ _ ha) ?_) .nil)
          dsimp only [actual]
          split <;> first | exact Nat.le_refl _ | exact F.singleton _
        · cases run
      · cases run
    · cases run
  · by_cases builtin : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
    · exact fnBuiltin_keep L F enc builtin arg run
    · by_cases value : (f == callValueName) = true
      · rw [fnPure_callValue C Γ f h args enc builtin value] at run
        extract_lets finish at run
        obtain ⟨head, low, run⟩ := fnReceiver_keep L F (out := out) receiver finish (by
          cases hr : extMember? C Γ h <;> simpa only [hr, pure_bind] using run)
        dsimp only [finish] at run
        obtain ⟨tail, ht, run⟩ := bind_ok run
        cases run
        exact L.call _ _ _ (.cons low (mapM_args (fun a ha => arg a (.tail _ ha)) ht))
      · rw [fnPure_call_cons C Γ f h args enc builtin value] at run
        obtain ⟨head, hh, run⟩ := bind_ok run
        obtain ⟨tail, ht, run⟩ := bind_ok run
        cases run
        exact L.call _ _ _ (.cons (arg h (.head _) head hh)
          (mapM_args (fun a ha => arg a (.tail _ ha)) ht))

local macro "child_bound" I:ident H:ident : tactic => `(tactic|
  first
    | (obtain ⟨b, hb, $H⟩ := bind_ok $H; have := $I _ (by omega) b hb)
    | (obtain ⟨bs, hs, $H⟩ := bind_ok $H
       have := mapM_args (fun a ha b hb => $I a (by
         have := RawExpr.nodes_lt_of_mem ha; omega) b hb) hs))
theorem fnPure_keep (L : Constructors g) (B : ByteCasts g) (F : FunctionTerms C Γ g)
    (e out : RawExpr) (run : fnPure C Γ e = .ok out) : g out ≤ g e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : fnPure C Γ a = .ok b) :=
    fnPure_keep L B F a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case field a m => exact fnField_keep L B F ih run
  case call f args =>
    cases args with
    | nil => rw [fnPure_call_nil] at run; cases run; exact Nat.le_refl _
    | cons h args =>
      exact fnCall_keep L F ih run
  all_goals
    simp only [(fnPure_other C Γ).1, (fnPure_other C Γ).2.1, (fnPure_other C Γ).2.2.1, (fnPure_other C Γ).2.2.2,
      fnPure_index, fnPure_binop, fnPure_unop, fnPure_ternary,
      fnPure_incDec, fnPure_newArr, fnPure_modular, fnPure_named,
      fnPure_tuple, fnPure_assign, fnPure_opAssign] at run
    repeat' child_bound ih run
    all_goals cases run <;> rebuild L
termination_by e.nodes
decreasing_by assumption
/-- The non-structural rewrites of byte expressions, at the rewritten children. -/
structure ByteTerms (C : Contract) (Γ : ECtx) (g : RawExpr → Nat) : Prop where
  wrap : ∀ a, g (.call "bytes" [a]) ≤ g a
  erase : ∀ f a, dynBytesTy f = true → g a ≤ g (.call f [a])
  fixed : ∀ f n (o a out : RawExpr), bytesTy? f = some n → ((do
      if let some bs := o.bytesLit? then return RawExpr.num (← bytesAlign n bs)
      if dynamicBytesExpr C Γ o then return RawExpr.call ("#bytesPrefix" ++ toString n) [.call "bytes" [a]]
      return match bytesOf? C Γ o with
        | some m => if m == n then a else if m < n then widenBytes m n a
            else .call (tyName .uint (8 * n)) [.binop .shr a (.num (8 * (m - n)))]
        | none => .call (tyName .uint (8 * n)) [a]) : Except String RawExpr) = .ok out →
    g out ≤ g (.call f [a])
  mark : ∀ n a, g (.call (abiBytesMark n) [a]) ≤ g a
  byteIndex : ∀ n b i y, bytesAt n b i = .ok y → g y ≤ g (.index b i)
  hash : ∀ a, g (.call "keccak256" [a]) ≤ g a
  complement : ∀ n a, g (.binop .subW (.num (2 ^ (8 * n) - 1)) a) ≤ g (.unop .bnot a)
private theorem markArgs_keep (L : Constructors g) (D : ByteTerms C Γ g)
    {os vs : List RawExpr} (run : os.mapM (bytesPure C Γ) = .ok vs) :
    let mark := fun o a => match bytesOf? C Γ o with
      | some n => RawExpr.call (abiBytesMark n) [a]
      | none => a
    ArgsLE g ((os.zip vs).map fun (o, a) => match o, a with
      | .tuple ts, .tuple us => .tuple ((ts.zip us).map fun (x, y) => mark x y)
      | _, _ => mark o a) vs := by
  intro mark
  have one (o a : RawExpr) : g (mark o a) ≤ g a := by
    dsimp only [mark]; split <;> first | exact D.mark _ _ | exact Nat.le_refl _
  induction os generalizing vs with
  | nil => cases run; exact .nil
  | cons o os ih =>
    rw [List.mapM_cons] at run
    obtain ⟨a, ha, run⟩ := bind_ok run
    obtain ⟨as, hs, run⟩ := bind_ok run
    cases run; refine .cons ?_ (ih hs)
    dsimp -zeta only
    split <;> try exact one _ _
    rw [bytesPure_tuple] at ha
    obtain ⟨rs, hr, ha⟩ := bind_ok ha
    cases ha
    have len := (mapM_args (g := fun _ => 0) (fun _ _ _ _ => Nat.le_refl _) hr).length_eq
    exact L.tuple _ _ (zip_args (F := fun p => pure (mark p.1 p.2)) len
      (fun p _ b hb => by cases hb; exact one p.1 p.2) (by rw [List.mapM_pure]; rfl))
private theorem bytesCall_keep (L : Constructors g) (B : ByteCasts g) (D : ByteTerms C Γ g)
    {f args out} (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes →
      ∀ b, bytesPure C Γ a = .ok b → g b ≤ g a)
    (run : bytesPure C Γ (.call f args) = .ok out) : g out ≤ g (.call f args) := by
  by_cases hf : f = "#array"
  · subst f; rw [bytesPure_call_array] at run; cases run; exact Nat.le_refl _
  rw [bytesPure_call C Γ f args hf] at run
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep at run
  have main (u : PUnit) (h : body u = .ok out) : g out ≤ g (.call f args) := by
    dsimp -zeta only [body] at h
    obtain ⟨bs, hs, h⟩ := bind_ok h
    have le := mapM_args (fun a ha b hb => ih a (by
      have := RawExpr.nodes_lt_of_mem ha; simp only [RawExpr.nodes]; omega) b hb) hs
    extract_lets user abi dyn at h
    have userKeep (u : PUnit) (h : user u = .ok out) : g out ≤ g (.call f bs) := by
      dsimp -zeta only [user] at h
      split at h
      · rename_i d hd
        split at h
        · cases h; exact Nat.le_refl _
        · simp only [pure_bind] at h
          obtain ⟨cs, hc, h⟩ := bind_ok h
          cases h; apply L.call
          apply zip_args (xs := bs) ?_ (fun p _ b hb => toBytesAt_keep B _ _ _ b hb) hc
          have same : d.params.length = args.length := by
            exact Decidable.not_not.mp (fun hn => ‹¬(d.params.length != args.length) = true› (bne_iff_ne.mpr hn))
          simp [List.length_zip, same, le.length_eq]
      · cases h; exact Nat.le_refl _
    have abiKeep (u : PUnit) (h : abi u = .ok out) : g out ≤ g (.call f bs) := by
      dsimp -zeta only [abi] at h
      split at h
      · cases h; exact L.call _ _ _ (markArgs_keep L D hs)
      · simp only [pure_bind] at h; exact userKeep PUnit.unit h
    apply Nat.le_trans ?_ (L.call _ _ _ le)
    cases hty : bytesTy? f with
    | some n =>
      simp only [hty] at h
      split at h
      · rename_i o a heq
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact D.fixed f n o a out hty h
      · cases h
    | none =>
      simp only [hty, pure_bind] at h
      dsimp -zeta only [dyn] at h
      split at h
      · split at h
        · cases h; exact D.erase _ _ (by assumption)
        · cases h
      · simp only [pure_bind] at h; exact abiKeep PUnit.unit h
  have pref (u : PUnit) (h : prefixStep u = .ok out) : g out ≤ g (.call f args) := by
    dsimp -zeta only [prefixStep] at h
    split at h
    · extract_lets go at h
      split at h
      · simp only [pure_bind] at h
        dsimp only [go] at h
        split at h <;> obtain ⟨b, hb, h⟩ := bind_ok h <;> dsimp only [rebuild] at h <;> cases h
        · exact L.call _ _ _ (.cons (L.call _ _ _ (.cons
            (ih _ (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega) _ hb) .nil)) .nil)
        · exact L.call _ _ _ (.cons (Nat.le_trans (D.wrap _)
            (ih _ (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega) _ hb)) .nil)
      · cases h
    · cases h
  split at run
  · split at run
    · split at run
      · simp only [pure_bind] at run; exact pref PUnit.unit run
      · cases run
    · cases run
  · simp only [pure_bind, strings, bytes, erc] at run
    repeat' first | exact main PUnit.unit run | simp only [pure_bind] at run | split at run | cases run
theorem bytesPure_keep (L : Constructors g) (B : ByteCasts g) (D : ByteTerms C Γ g)
    (e out : RawExpr) (run : bytesPure C Γ e = .ok out) : g out ≤ g e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : bytesPure C Γ a = .ok b) :=
    bytesPure_keep L B D a b hb
  cases e <;> simp only [RawExpr.nodes] at ih
  case call f args => exact bytesCall_keep L B D ih run
  case field a f =>
    by_cases name : f = "length"
    · subst f
      rw [bytesPure_field_length] at run
      split at run
      · split at run <;> cases run <;> exact B.literal _ _
      · simp only [pure_bind] at run
        obtain ⟨b, hb, run⟩ := bind_ok run
        cases run; exact L.field' _ _ _ (ih _ (by omega) _ hb)
    · rw [bytesPure_field C Γ _ _ name] at run
      obtain ⟨b, hb, run⟩ := bind_ok run
      cases run; exact L.field' _ _ _ (ih _ (by omega) _ hb)
  case index b i =>
    rw [bytesPure_index] at run
    obtain ⟨b', hb, run⟩ := bind_ok run
    obtain ⟨i', hi, run⟩ := bind_ok run
    have lb := ih _ (by omega) _ hb
    have li := ih _ (by omega) _ hi
    repeat' first | simp only [pure_bind, bind_pure] at run | split at run
    all_goals first
      | exact Nat.le_trans (D.byteIndex _ _ _ _ run) (L.index _ _ _ _ lb li)
      | (cases run; exact L.index _ _ _ _ lb (Nat.le_trans (D.hash _) li))
      | (obtain ⟨j, hj, run⟩ := bind_ok run; cases run
         exact L.index _ _ _ _ lb (Nat.le_trans (toBytesAt_keep B _ _ _ _ hj) li))
      | cases run
  case unop op a =>
    rw [bytesPure_unop] at run
    obtain ⟨b, hb, run⟩ := bind_ok run
    have low := ih a (by omega) b hb
    split at run
    · split at run
      · have : op = .bnot := by simpa only [beq_iff_eq] using ‹(op == .bnot) = true›
        subst op; cases run
        exact Nat.le_trans (D.complement _ _) (L.unop _ _ _ low)
      · simp only [pure_bind] at run; cases run; exact L.unop _ _ _ low
    · cases run; exact L.unop _ _ _ low
  all_goals
    simp only [(bytesPure_other C Γ).1, (bytesPure_other C Γ).2.1, (bytesPure_other C Γ).2.2.1, (bytesPure_other C Γ).2.2.2,
      bytesPure_binop, bytesPure_ternary,
      bytesPure_incDec, bytesPure_newArr, bytesPure_modular, bytesPure_named,
      bytesPure_tuple, bytesPure_assign, bytesPure_opAssign] at run
    repeat' first
      | child_bound ih run
      | (obtain ⟨b, hb, run⟩ := bind_ok run
         have := Nat.le_trans (toBytesAt_keep B _ _ _ b hb) (by assumption))
      | simp only [pure_bind] at run
      | split at run
    all_goals cases run <;> rebuild L
termination_by e.nodes
decreasing_by assumption
/-- All three successful passes of loop preparation preserve the statement peak. -/
theorem passesKeep (L : Constructors g) (O : OrderTerms g) (F : FunctionTerms C Γ g)
    (B : ByteCasts g) (D : ByteTerms C Γ g) (sc : ElabScope) (s : RawStmt) :
    PassesKeep C g sc Γ s := by
  rintro out ⟨named, fn, hn, hf, hb⟩
  exact Nat.le_trans (bytesStmt_peak B (bytesPure_keep L B D) hb)
    (Nat.le_trans (mapExprs_peak (fnPure_keep L B F) hf) (mapExprs_peak (orderNamed_keep L O _) hn))
end Solidity.ElabKnotLaws.RankClosed.LoopPreparationPeak
