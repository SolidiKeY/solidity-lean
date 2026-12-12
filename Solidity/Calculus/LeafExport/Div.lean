import Solidity.Calculus.LeafExport.Tactic

/-!
# `sol_div`: truncated division in an exported goal

A checked `/` on `uint` evaluates to `Int.tdiv`, which `omega` reads only
for a literal divisor and `grind` does not bound.  On an exported goal
(`sol_export`) `sol_div` handles each `a.tdiv b` whose dividend is provably
nonnegative and divisor provably positive (both by `omega` from the
hypotheses):

* it rewrites `a.tdiv b` to `a / b` (`Int.tdiv_eq_ediv_of_nonneg`), and
* it adds the division facts `a / b * b + a % b = a`, `0 ≤ a % b < b`,
  `0 ≤ a / b`, `0 ≤ a / b * b` and `1 ≤ a / b → b ≤ a / b * b`.

It then distributes products over sums and differences, so `(q - 1) * b`
and `q * b` share the atom `q * b`.  The products `a / b * b` stay
nonlinear; `omega` reads them as atoms.  Everything it adds is an instance
of a core lemma, so it changes no meaning.  `sol_div_plain` is `sol_div`
followed by `sol_plain`.
-/
namespace Solidity.LeafExport

open Lean Meta Elab Tactic

/-- The `Int.tdiv a b` subterms of `e`, innermost first. -/
partial def tdivs (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  let acc := match e with
    | .app f a => tdivs a (tdivs f acc)
    | .lam _ d b _ | .forallE _ d b _ => tdivs b (tdivs d acc)
    | .letE _ t v b _ => tdivs b (tdivs v (tdivs t acc))
    | .mdata _ b | .proj _ _ b => tdivs b acc
    | _ => acc
  if e.isAppOfArity ``Int.tdiv 2 && !e.hasLooseBVars then
    let p := (e.appFn!.appArg!, e.appArg!)
    if acc.contains p then acc else acc.push p
  else acc

/-- The `Int.tdiv` subterms of the main goal and its hypotheses. -/
def goalTdivs : TacticM (Array (Expr × Expr)) := withMainContext do
  let mut acc := tdivs (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    acc := tdivs (← instantiateMVars d.type) acc
  return acc

/-- One `a.tdiv b` read as `a / b` with its division facts; `false` when the
signs are not provable. -/
def divOne (a b : Expr) : TacticM Bool := withMainContext do
  let aS ← Term.exprToSyntax a
  let bS ← Term.exprToSyntax b
  let saved ← saveState
  try
    evalTactic (← `(tactic| (
      have ha : (0 : Int) ≤ $aS := by omega
      have hb : (0 : Int) < $bS := by omega
      simp only [Int.tdiv_eq_ediv_of_nonneg ha] at *
      have := Int.ediv_mul_add_emod $aS $bS
      have := Int.emod_nonneg $aS (Int.ne_of_gt hb)
      have := Int.emod_lt_of_pos $aS hb
      have := Int.ediv_nonneg ha (Int.le_of_lt hb)
      have := Int.mul_nonneg (Int.ediv_nonneg ha (Int.le_of_lt hb)) (Int.le_of_lt hb)
      have : 1 ≤ $aS / $bS → $bS ≤ $aS / $bS * $bS := fun h1 => by
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hb)
        rwa [Int.one_mul] at h2
      clear ha hb)))
    return true
  catch _ =>
    saved.restore
    return false

/-- Each truncated division of the exported goal read through its division
facts; then products distributed. -/
elab "sol_div" : tactic => do
  evalTactic (← `(tactic| intros))
  let mut n := 0
  -- a rewrite can change the other divisions' dividends: recollect each time
  for _ in [0:16] do
    let ds ← goalTdivs
    let mut progress := false
    for (a, b) in ds do
      if ← divOne a b then
        n := n + 1; progress := true; break
    unless progress do break
  if n == 0 then throwError "sol_div: no truncated division with provable signs"
  evalTactic (← `(tactic| try simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one] at *))

/-- `sol_div`, then the conjuncts closed by `omega` or `grind`. -/
macro "sol_div_plain" : tactic => `(tactic| (sol_div; sol_plain))

end Solidity.LeafExport
