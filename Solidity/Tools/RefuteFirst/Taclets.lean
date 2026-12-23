import Solidity.Goals.SolkeyTaclets
import Solidity.Tools.Counterexample
import Solidity.Tools.RefuteFirst.Statement

/-!
# Refute-first: a table of obligations

`Settled obls refuted` says that `⊢ φ` for every `φ ∈ obls` outside `refuted`. `⊢` is sound
(`Proves.not_of_not_valid`), so a state where such a `φ` is false refutes the statement. The
search is `#counterexample`'s (`searchFml`), and a hit is `certified` when the kernel accepts
its witness (`certifyRefl`).

The tables hold formulas without compiled code, so each is evaluated by its value
(`Symex.evaluable`): this needs the elaborator, hence a `Hook` and no `Probe`.
-/

namespace Solidity.Tools.RefuteFirst.Taclets

open Lean Meta Solidity Solidity.Tools

/-- The elements of a list expression, unfolding tables and appends to reach them. -/
partial def elements (l : Expr) : MetaM (Array Expr) := do
  match l.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, a, t]) => return #[a] ++ (← elements t)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← elements a) ++ (← elements b)
  | _ =>
    let some l' ← unfoldDefinition? l | throwError "not a list of obligations: {l}"
    elements l'

/-- The names `N.f` of the obligations `N.f.problem`, by their formula. -/
def names (contract : Lean.Name) : MetaM (Std.HashMap Expr Lean.Name) := do
  let found := (← getEnv).constants.fold (init := #[]) fun ns n _ =>
    match n with
    | .str f "problem" => if contract.isPrefixOf f then ns.push f else ns
    | _ => ns
  let mut m := {}
  for f in found do
    m := m.insert (← Symex.evaluable (mkConst (f ++ `problem))) f
  return m

/-- Candidates per obligation for a budget of `cases`: half are pooled arguments, the rest
random storages. -/
def candidates (b : Budget) : Nat := max 20 (b.cases / 5)

/-- How many of twenty random candidates evaluate `φ` to neither true nor false, as when a loop
outruns its fuel. -/
def undecided (C : Contract) (φ : Fml C []) : Nat :=
  let ps := (Fml.params φ).filterMap fun | (.user n, p) => some (n, p) | _ => none
  (((times 20 (genCandidate C [] ps true)).run (mkStdGen 1)).1).countP fun c =>
    Fml.eval3Peel (poolDom c.argInts) c.vals (c.tstate C) φ = .unknown

/-- What the search of one obligation shows. -/
inductive Found where
  /-- A witness, and whether the kernel accepted it. -/
  | hit (lines : List String) (sure : Bool)
  /-- No witness; `all` when every sampled candidate was decided. -/
  | none (all : Bool)

/-- The search of one obligation. It fails when nothing is found and no candidate decides it. -/
def refute? (cE φE : Expr) (C : Contract) (budget : Nat) : MetaM Found := do
  let ty ← inferType φE
  let φ ← evalAs (Fml C []) ty (← Symex.evaluable φE)
  let some w := (searchFml C φ budget).witness
    | let k := undecided C φ
      if k < 20 then return .none (k = 0) else throwError "no candidate decides it"
  let c := w.cand
  return .hit (w.lines C) (← certifyRefl cE φE c.argInts c.vals c)

instance {C : Contract} {obls refuted : List (Fml C [])} :
    Whole (Solidity.Taclets.Settled obls refuted) where

/-- The `Settled` table that `e` is by definition. -/
partial def table? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOf ``Solidity.Taclets.Settled then return some e
  let some e' ← unfoldHead? e | return none
  table? e'

/-- **The obligations of one `Settled` conjunct**: every false one that is not listed. A
listed obligation is a name and a table entry a formula, so both are compared by formula
(`Symex.evaluable`). -/
@[refute_hook]
def settled : Hook := fun e b => do
  let some e ← table? e | return none
  let (``Solidity.Taclets.Settled, #[cE, obls, refuted]) := e.getAppFnArgs | return none
  let C ← evalAs Contract (mkConst ``Contract) cE
  let known ← (← elements refuted).mapM (Symex.evaluable ·)
  let open' := (← (← elements obls).mapM (Symex.evaluable ·)).filter (!known.contains ·)
  let called ← names cE.constName!
  let nameOf (φ : Expr) : MetaM String := match called[φ]? with
    | some f => pure s!"{f}"
    | none => short φ
  let mut gaps := #["only truth is tested: an obligation with no false state found may have no derivation"]
  if known.size > 0 then
    gaps := gaps.push s!"not tested: that the {known.size} listed as refuted have no derivation"
  let mut certified := true
  let mut failed := 0
  let mut partly := 0
  let mut hits : Array (String × List String) := #[]
  for φ in open' do
    -- the elaborator's heartbeats for each obligation: running out of them skips only it
    let r : Except String Found ← withCurrHeartbeats <| tryCatchRuntimeEx
      (.ok <$> refute? cE φ C (candidates b)) fun err => return .error (← err.toMessageData.toString)
    match r with
    | .ok (.none all) => unless all do partly := partly + 1
    | .ok (.hit lines sure) =>
      certified := certified && sure
      hits := hits.push (← nameOf φ, if sure then lines else "(not certified)" :: lines)
    | .error err =>
      failed := failed + 1
      gaps := gaps.push s!"not evaluated: {← nameOf φ}: {err.take 120}"
  if partly > 0 then
    gaps := gaps.push s!"{partly} obligations are not decided at every candidate"
  let witness := if hits.isEmpty then none else some <|
    s!"{hits.size} obligations are false and not listed as refuted:" ::
      hits.toList.flatMap fun (n, ls) => n :: ls.map ("  " ++ ·)
  return some { statement := ← short e 100
                evidence := if !hits.isEmpty && certified then "certified" else "evaluated"
                tally := { witness, tried := open'.size, discarded := failed }, gaps }

end Solidity.Tools.RefuteFirst.Taclets
