import Solidity.Tools.GoalPins
import Solidity.Tools.GoalPins.Sha256
/-! Split goal pins (H2437): a digest for goals whose single canonical tree
(`GoalPinSpecV2.RootGraph`) is too large to build. Every node is classified by the
reference `step` and keeps its tag, names and numbers; its source syntax is kept only
where its children do not repeat it (`shallow`). A constant that `step` would follow
(expand, fold or sign) becomes a component, keyed by its name and by whether its value
is expanded. Each component is digested once, from its uninstantiated templates, and
is referred to by name; use-site instantiations of bodies and signatures are not
walked, since their arguments are children of the occurrence. The pin hashes the
ordered list of component digests, so it changes when any reachable component does.
This is a separate route: `Solidity.GoalPins.digest` and `GoalPinsSpec` are unchanged,
and a split pin is not a `GoalPinSpecV2.Pin` digest.

Limit: `step` decides expansion on the instantiated term, a component on its template.
A definition whose result sort becomes `Prop` only through its arguments (a `Sort u`
parameter instantiated at `Prop`) is expanded by the reference but contributes only
its signature here, so an edit to its value does not change the split pin. No goal
reaches such a definition today. -/
namespace Solidity.GoalPins.Split
open Lean
open Solidity.Goals.GoalPinSpecV2

/-- A component: a constant, and whether its value is expanded (tag 2) or only its
signature is followed (tags 1 and 3). -/
abbrev Key := Lean.Name × Bool

/-- Components a node refers to: its head constant, and an inductive's constructors
and projections. A self-reference (tag 4) refers to nothing new. -/
def references (env : Environment) (t : Task) (lab : Label) : List Key :=
  match (erase t.expression).getAppFn with
  | .const n _ =>
    match lab.tag with
    | 1 => [(n, false)]
    | 2 => [(n, true)]
    | 3 => match env.toKernelEnv.find? n with
      | some (.inductInfo d) =>
        let fields := match getStructureInfo? env n with
          | some si => si.fieldNames.toList.filterMap fun f =>
              (si.fieldInfo.toList.find? (·.fieldName == f)).map (·.projFn)
          | none => []
        (n, false) :: (d.ctors ++ fields).map ((·, false))
      | _ => [(n, false)]
    | _ => []
  | _ => []

open Solidity.Goals.GoalPinSpec in
/-- The part of a node's source syntax its children do not repeat: a spine's head, or
the top constructor with its subterms replaced by a hole. A `let` keeps its body, which
its children give only instantiated. -/
def shallow (c : Canonical) : Canonical :=
  let hole := Canonical.sort .zero
  match c with
  | .app f _ =>
    let rec head : Canonical → Option Canonical
      | .app g _ => head g
      | .const n ls => some (.const n ls)
      | _ => none
    (head f).getD (.app hole hole)
  | .lam _ _ bi => .lam hole hole bi
  | .forallE _ _ bi => .forallE hole hole bi
  | .proj n i _ => .proj n i hole
  | c => c

/-- One component's tree: `step` at every node, keeping only argument children below a
constant head, and only the shallow source in each label (the constant's signature and
value are its own component); the constants met are returned in preorder. -/
def walk (env : Environment) : Nat → Task → Except Error (Tree × List Key)
  | 0, _ => .error .resource
  | fuel + 1, t => do
    let (lab, tasks) ← step env fuel t
    let lab := { lab with rawSyntax := (lab.rawSyntax.head?.map shallow).toList }
    let e := erase t.expression
    let (tasks, refs) := match e.getAppFn with
      | .const .. => (tasks.take e.getAppNumArgs, references env t lab)
      | _ => (tasks, [])
    let mut children := #[]
    let mut found := refs
    for task in tasks do
      let (tree, more) ← walk env fuel task
      children := children.push tree
      found := found ++ more
    pure (.node lab children.toList, found)

/-- The root tasks of a component, as `step` builds its templates with the component
itself active, so the result depends on the key alone. -/
def roots (env : Environment) (key : Key) : Except Error (List Task) := do
  let some ci := env.toKernelEnv.find? key.1 | throw (.definition .missing)
  let task := fun e => template ⟨[], [], [], e⟩ ci e
  match ci, key.2 with
  | .defnInfo d, true => pure [task d.type, task d.value]
  | _, _ => pure [task ci.type]

/-- Digest one component tree list. -/
def treeDigest (trees : List Tree) : Except Error (List Nat) := do
  let some bytes := EncodingV2.forestBytes trees | throw .unsupported
  pure (Sha256.hashList ([71, 80, 3, 0] ++ bytes))

/-- Component digests in discovery order, each walked with `fuel`. The goal itself comes
first, as `root` gives it (its declaration label over its value); then at most `limit`
further components, else `resource`. -/
def components (env : Environment) (fuel limit : Nat) (name : Lean.Name) :
    Except Error (List (Key × List Nat)) := do
  let (lab, task) ← root env name
  let (body, first) ← walk env fuel task
  let mut out := #[((name, true), ← treeDigest [.node lab [body]])]
  let mut seen : Std.HashSet Key := {}
  seen := seen.insert (name, true)
  let mut queue := #[]
  for k in first do
    unless seen.contains k do
      seen := seen.insert k
      queue := queue.push k
  let mut next := 0
  for _ in [0:limit] do
    let some key := queue[next]? | return out.toList
    next := next + 1
    let mut trees := #[]
    for t in ← roots env key do
      let (tree, refs) ← walk env fuel t
      trees := trees.push tree
      for k in refs do
        unless seen.contains k do
          seen := seen.insert k
          queue := queue.push k
    out := out.push (key, ← treeDigest trees.toList)
  if queue.size ≤ next then return out.toList
  throw .resource

/-- The split pin: SHA-256 over the ordered component records (name, kind, digest). -/
def digest (env : Environment) (fuel limit : Nat) (name : Lean.Name) :
    Except Error (List Nat) := do
  let parts ← components env fuel limit name
  let record := fun (p : Key × List Nat) =>
    Solidity.Goals.GoalPinSpec.Encoding.name p.1.1 ++ [if p.1.2 then 1 else 0] ++ p.2
  let some bytes := EncodingV2.listOf (fun p => some (record p)) parts | throw .unsupported
  pure (Sha256.hashList ([71, 80, 3, 1] ++ bytes))

end Solidity.GoalPins.Split
