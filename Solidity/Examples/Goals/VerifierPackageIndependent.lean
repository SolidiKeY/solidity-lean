import Solidity.Goals.VerifierPackageIndependent

/-! Pin and controls for the plan goal `verifierPackageIndependent`. -/

namespace Solidity.Goals

open Solidity.Controls Solidity.Controls.VerifierPackage

-- The boundary half holds for the candidate library; the goal stays open until the
-- crossings are gone and the Lake libraries are bound to the partition.
example : ∀ parent child : String, member parent → imports parent child → member child := closed

example : ∀ name, compilerClassified name → member name → reportedCrossing name :=
  compiler_outside_or_reported

/-- With no reported crossing, the two candidate theorems are the goal. -/
example (clean : ∀ name, ¬ reportedCrossing name) : verifierPackageIndependent :=
  ⟨closed, fun name classified isMember =>
    clean name (compiler_outside_or_reported name classified isMember)⟩

-- Fresh filesystem validation is separate from the kernel proof and must not be
-- replaced by a cached build: reading import headers adds no Lake dependency.
#check_verifier_package_imports

/--
info: open Solidity.Goals.verifierPackageIndependent ← Solidity.Controls.VerifierPackage.independent plan pk1-verifier-package-split
-/
#guard_msgs in
#roadmap_goal verifierPackageIndependent

/-! Controls: the tables cannot hide an omitted member or a compiler member. -/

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
#guard names.size == names.toList.eraseDups.length
#guard 0 < bound && bound < names.size
#guard (names.extract 0 bound).all fun name => !(compilerRoots.any (under name)) ||
  (lookup name).any crossings.contains
#guard names.zipIdx.all fun (name, id) => !(requiredSeeds.any (under name)) || id < bound
#guard requiredSeeds.all fun seed => names.any (under · seed)
#guard ["Solidity.Finish.VerifierAssembly", "Solidity.Calculus.Closers",
  "Solidity.Calculus.TacticSyntax", "Solidity.TestSuite.Report", "Solidity.Corpus.Basic",
  "Solidity.Examples.Benchmark.ERC20"].all fun name => (lookup name).any (· < bound)
#guard ["Solidity.Backend.CompilerEndpoint", "Solidity.Finish.Assembly", "Solidity"].all
  fun name => (lookup name).any (bound ≤ ·)
-- Every edge that leaves a member is in the table: the member's own imports are members.
#guard (edges.flatMap ImportChunk.edges).all fun (parent, child) => parent < bound && child < bound

/-- info: 'Solidity.Controls.VerifierPackage.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed

/--
info: 'Solidity.Controls.VerifierPackage.compiler_outside_or_reported' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms compiler_outside_or_reported

end Solidity.Goals
