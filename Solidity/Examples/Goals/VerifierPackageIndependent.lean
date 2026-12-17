import Solidity.Goals.VerifierPackageIndependent

/-! Pin and controls for the plan goal `verifierPackageIndependent`. -/

namespace Solidity.Goals

open Solidity.Controls Solidity.Controls.VerifierPackage

-- The boundary half holds for the candidate library. The goal stays open: the compiler
-- half is false while a crossing is reported, and its theorem is left unnamed until
-- the Lake libraries are bound to the partition.
example : ∀ parent child : String, member parent → imports parent child → member child := closed

example : ∀ name, compilerClassified name → member name → reportedCrossing name :=
  compiler_outside_or_reported

/-- With no reported crossing, the two candidate theorems are the goal. -/
example (clean : ∀ name, ¬ reportedCrossing name) : verifierPackageIndependent :=
  ⟨closed, fun name classified isMember =>
    clean name (compiler_outside_or_reported name classified isMember)⟩

/--
info: open Solidity.Goals.verifierPackageIndependent ← Solidity.Controls.VerifierPackage.independent plan pk1-verifier-package-split
-/
#guard_msgs in
#roadmap_goal verifierPackageIndependent

/-! Controls on the certificate types: a table with an omitted member or an unlisted
compiler member has no certificate. The checker's tests cover the real inventory. -/

-- An omitted member: a table whose member 0 imports the non-member 1 has no certificate.
example : ¬ ∃ chunk : ImportChunk 1, (0, 1) ∈ chunk.edges := by
  intro ⟨chunk, edge⟩
  exact absurd (of_decide_eq_true ((List.all_eq_true.mp chunk.checked) (0, 1) edge) (by decide))
    (by decide)

-- A verifier-to-compiler edge: a compiler-classified member must be a listed crossing.
example : ¬ ∃ chunk : CompilerChunk 1 [], 0 ∈ chunk.members := by
  intro ⟨chunk, listed⟩
  exact absurd ((List.all_eq_true.mp chunk.checked) 0 listed) (by decide)

-- Required membership and classification of the generated tables.
#guard names.size == (names.foldl (·.insert ·) ({} : Std.HashSet String)).size
#guard 0 < bound && bound < names.size
#guard names.zipIdx.all fun (name, id) => !(requiredSeeds.any (under name)) || id < bound
#guard requiredSeeds.all fun seed => names.any (under · seed)
#guard ["Solidity.Finish.VerifierAssembly", "Solidity.Calculus.Closers",
  "Solidity.Calculus.TacticSyntax", "Solidity.TestSuite.Report", "Solidity.Corpus.Basic",
  "Solidity.Examples.Benchmark.ERC20"].all fun name => (lookup name).any (· < bound)
#guard ["Solidity.Backend.CompilerEndpoint", "Solidity.Finish.Assembly", "Solidity"].all
  fun name => (lookup name).any (bound ≤ ·)
/-- info: 'Solidity.Controls.VerifierPackage.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed

/--
info: 'Solidity.Controls.VerifierPackage.compiler_outside_or_reported' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms compiler_outside_or_reported

/-! The inventory dump: sorted verifier members and compiler-classified members, grouped
by parent module (`Parent: Leaf …`, `(top)` for names without a dot), then each crossing
edge as `module -> imported module`. The PK1 comparison consumes this output.

The dump reads the tree afresh with the control's `readSnapshot`, the procedure that built
the imported tables. Lake's artifact cache keys `Solidity.Controls.VerifierPackageImports`
by its imports, not by the module listing that procedure reads, so a cached build can
predate a module added elsewhere. The command after the dump warns when the imported
tables differ from the tree and names the modules that differ. -/

/-- The names grouped by parent module, sorted by parent then leaf: one `Parent: Leaf …` line
per parent. -/
def groupedNames (names : List String) : List String :=
  let split (name : String) : String × String :=
    match name.splitOn "." with
    | [leaf] => ("(top)", leaf)
    | parts => (".".intercalate parts.dropLast, parts.getLast!)
  let sorted := (names.map split).toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let groups := sorted.foldl (init := ([] : List (String × List String))) fun acc (parent, leaf) =>
    match acc with
    | (p, leaves) :: rest => if p == parent then (p, leaf :: leaves) :: rest
        else (parent, [leaf]) :: acc
    | [] => [(parent, [leaf])]
  groups.reverse.map fun (p, leaves) => s!"{p}: {" ".intercalate leaves.reverse}"

/-- The dump of a snapshot: its members, its compiler-classified members and its crossing
edges, each sorted. -/
def dumpOf (s : Snapshot) : String :=
  let memberNames := (s.names.extract 0 s.bound).toList
  let compilerNames := s.compiler.toList.map (s.names[·]!)
  let crossingEdges := s.edges.toList.filter fun (parent, child) =>
    parent < s.bound && s.crossings.contains child && !s.compiler.contains parent
  let edgeLines := (crossingEdges.map fun (p, c) => s!"{s.names[p]!} -> {s.names[c]!}").toArray
    |>.qsort (· < ·) |>.toList
  "\n".intercalate <|
    [s!"verifier {memberNames.length}"] ++ groupedNames memberNames ++
    [s!"compiler {compilerNames.length}"] ++ groupedNames compilerNames ++
    [s!"crossings {edgeLines.length}"] ++ edgeLines

#eval do IO.println (dumpOf (← readSnapshot))

/-- The members on which `names`/`bound` disagree with a fresh read, in a stale build. -/
def staleMembers (fresh : Snapshot) : List String × List String :=
  let tables := (names.extract 0 bound).toList
  let current := (fresh.names.extract 0 fresh.bound).toList
  let inTables := tables.foldl (·.insert ·) ({} : Std.HashSet String)
  let inCurrent := current.foldl (·.insert ·) ({} : Std.HashSet String)
  (current.filter (!inTables.contains ·), tables.filter (!inCurrent.contains ·))

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let fresh ← readSnapshot
  unless fresh.fingerprint == fingerprint do
    let (added, dropped) := staleMembers fresh
    logWarning m!"the imported verifier package tables predate the tree; rebuild \
      Solidity.Controls.VerifierPackageImports without the artifact cache. \
      Members only in the tree: {added.take 20}; only in the tables: {dropped.take 20}; \
      compiler-classified: {fresh.compiler.size} in the tree, \
      {(compiler.flatMap (·.members)).length} in the tables"

end Solidity.Goals
