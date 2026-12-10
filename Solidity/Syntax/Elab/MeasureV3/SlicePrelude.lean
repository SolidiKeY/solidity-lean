import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! Local append bounds for slice-bound declarations and guards. These do not
account for base capture or callbacks and do not assert global rank readiness. -/
namespace Solidity.ElabV3.SlicePrelude

open Semantics ElabSliceOpen

/-- An append preserves its prefix and adds only leaves, with an independent
statement-count and maximum-expression-potential bound. Empty child blocks
also give structural depth at most one for every emitted statement. -/
def AppendBound (w : ExprWeights) (pre out : Array RawStmt) (count potential : Nat) : Prop :=
  ∃ tail : Array RawStmt, out = pre ++ tail ∧ tail.size ≤ count ∧
    ∀ s ∈ tail, s.blocks = [] ∧ CalleeKernel.stmtWeight s = 1 ∧
      exprPotentials w s.exprs ≤ potential

/-- Keeping a prefix emits no statements. -/
theorem unchanged (w : ExprWeights) (pre : Array RawStmt) (n p : Nat) :
    AppendBound w pre pre n p := by
  refine ⟨#[], ?_, ?_, ?_⟩
  · simp only [Array.append_empty]
  · simp only [Array.size_empty]; omega
  · intro s hs; simp only [Array.mem_empty_iff] at hs

/-- Capturing one expression preserves the prefix and charges precisely its
initializer potential, independently of the returned bound atom. -/
theorem declaration (w : ExprWeights) (pre : Array RawStmt) (name : String) (x : RawExpr) :
    AppendBound w pre (pre.push (.decl (.named "uint") name (some x))) 1
      (exprPotential w x) := by
  refine ⟨#[.decl (.named "uint") name (some x)], ?_, ?_, ?_⟩
  · simp only [Array.append_singleton]
  · exact Nat.le_refl 1
  · intro s hs
    simp only [Array.mem_singleton] at hs
    subst s
    simp only [RawStmt.blocks, CalleeKernel.stmtWeight, RawStmt.exprs,
      Option.toList, exprPotentials, Nat.max_zero, Nat.le_refl, and_self]

/-- Both production binding branches append at most one leaf declaration;
fixed operands emit nothing and captured operands charge the actual input. -/
theorem bindBound_append (w : ExprWeights) (t base sfx : String)
    (x : RawExpr) (pre : Array RawStmt) :
    AppendBound w pre (bindBound t base sfx x pre).2 1 (exprPotential w x) := by
  unfold bindBound
  split
  · exact unchanged w pre 1 (exprPotential w x)
  · exact declaration w pre _ x

/-- A guard is one leaf with precisely the potential of its condition. -/
theorem guard (w : ExprWeights) (pre : Array RawStmt) (x : RawExpr) :
    AppendBound w pre (pre.push (.require x)) 1 (exprPotential w x) := by
  refine ⟨#[.require x], ?_, ?_, ?_⟩
  · simp only [Array.append_singleton]
  · exact Nat.le_refl 1
  · intro s hs
    simp only [Array.mem_singleton] at hs
    subst s
    simp only [RawStmt.blocks, CalleeKernel.stmtWeight, RawStmt.exprs,
      exprPotentials, Nat.max_zero, Nat.le_refl, and_self]

/-- Independent append bounds compose without charging the supplied prefix. -/
theorem AppendBound.trans {w : ExprWeights} {a b c : Array RawStmt} {n m p q : Nat}
    (h : AppendBound w a b n p) (k : AppendBound w b c m q) :
    AppendBound w a c (n + m) (max p q) := by
  obtain ⟨xs, rfl, hn, hx⟩ := h
  obtain ⟨ys, rfl, hm, hy⟩ := k
  refine ⟨xs ++ ys, Array.append_assoc, ?_, ?_⟩
  · simp only [Array.size_append]; omega
  · intro s hs
    simp only [Array.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨hb, hw, hp⟩ := hx s hs
      exact ⟨hb, hw, Nat.le_trans hp (Nat.le_max_left ..)⟩
    · obtain ⟨hb, hw, hp⟩ := hy s hs
      exact ⟨hb, hw, Nat.le_trans hp (Nat.le_max_right ..)⟩

/-- Bounds can be enlarged without changing the emitted statements. -/
theorem AppendBound.mono {w : ExprWeights} {a b : Array RawStmt} {n m p q : Nat}
    (h : AppendBound w a b n p) (hn : n ≤ m) (hp : p ≤ q) :
    AppendBound w a b m q := by
  obtain ⟨xs, he, hs, hx⟩ := h
  exact ⟨xs, he, Nat.le_trans hs hn, fun s hm =>
    ⟨(hx s hm).1, (hx s hm).2.1, Nat.le_trans (hx s hm).2.2 hp⟩⟩

/-- Folding addition cannot exceed the actual operand potentials plus the
existing addition reserve, even when constructor weights are zero. -/
theorem sliceAdd_potential (w : ExprWeights) (a b : RawExpr) :
    exprPotential w (sliceAdd a b) ≤
      w.binary .add + max (exprPotential w a) (exprPotential w b) := by
  unfold sliceAdd
  split <;> simp only [exprPotential] <;> omega

/-- Numeric invalid ranges emit false, zero starts need no ordering guard,
and all other ranges compare the actual bound operands. -/
theorem ordering (w : ExprWeights) (pre : Array RawStmt) (st e : RawExpr) :
    AppendBound w pre
      (match st, e with
       | .num a, .num c => if a > c then pre.push (.require (.bool false)) else pre
       | .num 0, _ => pre
       | _, _ => pre.push (.require (.binop .le st e))) 1
      (max w.atom (w.binary .le + max (exprPotential w st) (exprPotential w e))) := by
  split
  · split
    · exact (guard w pre (.bool false)).mono (Nat.le_refl _) (Nat.le_max_left ..)
    · exact unchanged ..
  · exact unchanged ..
  · exact (guard w pre (.binop .le st e)).mono (Nat.le_refl _) (Nat.le_max_right ..)

/-- The selected end mode emits at most one upper-bound guard. -/
theorem upper (w : ExprWeights) (pre : Array RawStmt) (toEnd : Bool) (e len : RawExpr) :
    AppendBound w pre
      (if toEnd then pre else pre.push (.require (.binop .le e len)))
      (if toEnd then 0 else 1) (w.binary .le + max (exprPotential w e) (exprPotential w len)) := by
  cases toEnd
  · exact guard w pre (.binop .le e len)
  · exact unchanged ..

/-- The suffix's operand-sensitive budget. Bound operands are the production
binding results, not an assumed atom classification. -/
def suffixPotential (w : ExprWeights) (t : String) (outer : SliceView) (i j : RawExpr) : Nat :=
  let st := (bindBound t outer.base "s" i #[]).1
  let e := (bindBound t outer.base "e" j (bindBound t outer.base "s" i #[]).2).1
  max (max (exprPotential w i) (exprPotential w j))
    (max (max w.atom (w.binary .le + max (exprPotential w st) (exprPotential w e)))
      (max (w.binary .le + max (exprPotential w e) (exprPotential w outer.len))
        (max (w.binary .add + max (exprPotential w outer.off) (exprPotential w st))
          (w.binary .add + max (exprPotential w outer.off) (exprPotential w e)))))

/-- The local let-chain used by `openWith`: four captures and at most two
leaf guards. This equation is connected to the producer below. -/
theorem suffix_bound (w : ExprWeights) (t : String) (outer : SliceView)
    (i j : RawExpr) (toEnd : Bool) :
    let bind := bindBound t outer.base
    let (st, ss) := bind "s" i #[]
    let (e, ss) := bind "e" j ss
    let ss := match st, e with
      | .num a, .num c => if a > c then ss.push (.require (.bool false)) else ss
      | .num 0, _ => ss
      | _, _ => ss.push (.require (.binop .le st e))
    let ss := if toEnd then ss else ss.push (.require (.binop .le e outer.len))
    let (_, ss) := bind "o" (sliceAdd outer.off st) ss
    let (_, ss) := bind "f" (sliceAdd outer.off e) ss
    AppendBound w #[] ss (5 + if toEnd then 0 else 1) (suffixPotential w t outer i j) := by
  dsimp only
  let sb := bindBound t outer.base "s" i #[]
  let eb := bindBound t outer.base "e" j sb.2
  have hs := bindBound_append w t outer.base "s" i #[]
  have he := bindBound_append w t outer.base "e" j sb.2
  have ho := ordering w eb.2 sb.1 eb.1
  let ordered := match sb.1, eb.1 with
    | .num a, .num c => if a > c then eb.2.push (.require (.bool false)) else eb.2
    | .num 0, _ => eb.2
    | _, _ => eb.2.push (.require (.binop .le sb.1 eb.1))
  have hu := upper w ordered toEnd eb.1 outer.len
  let checked := if toEnd then ordered else ordered.push (.require (.binop .le eb.1 outer.len))
  have hoff := bindBound_append w t outer.base "o" (sliceAdd outer.off sb.1) checked
  have hfin := bindBound_append w t outer.base "f" (sliceAdd outer.off eb.1)
    (bindBound t outer.base "o" (sliceAdd outer.off sb.1) checked).2
  have ha := sliceAdd_potential w outer.off sb.1
  have hb := sliceAdd_potential w outer.off eb.1
  have hall := ((((hs.trans he).trans ho).trans hu).trans hoff).trans hfin
  apply hall.mono
  · omega
  · dsimp only [suffixPotential]
    dsimp only [sb, eb] at ha hb ⊢
    omega

/-- Appending a locally bounded suffix preserves an arbitrary existing prefix. -/
theorem AppendBound.prepend {w : ExprWeights} {ss : Array RawStmt} {n p : Nat}
    (h : AppendBound w #[] ss n p) (pre : Array RawStmt) :
    AppendBound w pre (pre ++ ss) n p := by
  obtain ⟨tail, he, hn, hp⟩ := h
  simp only [Array.empty_append] at he
  subst ss
  exact ⟨tail, rfl, hn, hp⟩

/-- The production implicit-end sentinel, named to keep theorem types independent
of proof-context-dependent matcher generation. -/
def implicitEnd : RawExpr → Bool
  | .call "#sliceEnd" [] => true
  | _ => false

/-- Direct production linkage for the post-callback suffix. Descriptor input
exposes the already-open outer view; the two equations allow arbitrary callback
state changes, including arbitrary nonempty emitted prefixes. -/
theorem openWith_suffix (w : ExprWeights)
    (recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) (t : String) (outer : SliceView)
    (i j i' j' : RawExpr) (u u' u'' : Bool × Bool) (s s' s'' : SliceSt)
    (hi : i.mapM node u s = ((i', u'), s'))
    (hj : (if implicitEnd j then pure outer.len else j.mapM node : SliceM RawExpr)
      u' s' = ((j', u''), s'')) :
    AppendBound w s''.2.2.2
      ((openWith recur node t (.call "#sliceDesc" [.name outer.base, outer.off, outer.fin]) i j)
        u s).2.2.2.2
      (5 + if implicitEnd j then 0 else 1)
      (suffixPotential w ("#slice$" ++ t) outer i' j') := by
  rcases outer with ⟨base, off, fin⟩
  unfold openWith
  unfold implicitEnd at hj
  simp only [bind, StateT.bind, pure, StateT.pure] at hi hj ⊢
  rw [hi]
  dsimp only at hj ⊢
  have ht := (suffix_bound w ("#slice$" ++ t) ⟨base, off, fin⟩ i' j' true).prepend s''.2.2.2
  have hf := (suffix_bound w ("#slice$" ++ t) ⟨base, off, fin⟩ i' j' false).prepend s''.2.2.2
  split at hj <;> simp_all only [Bool.false_eq_true, if_false, if_true]
  · exact ht
  · simpa only [implicitEnd] using hf

end Solidity.ElabV3.SlicePrelude
