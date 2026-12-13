import Solidity.Tools.Goal

/-! The plan goal `proseRatioRuleSound` (`x.md`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

/-! Code-relative prose ratchet (plan step pb2-prose-ratio-rule): area `a`, category
`k` allows `r * C + m` prose lines (process-id tokens), with eligible code count `C`.

* Frozen `Scope` and `Entries` fix area mapping, generated-file list, path kinds,
  ratios and margins before measuring `Tree`. `accepts` takes policy and tree
  separately: even candidate policy bytes cannot supply or raise policy; proposed
  entries enter only through `shrink`.
* Ratios `num / den` require `0 < den` and compare by cross multiplication.
  Margins are whole lines; `Allowance.lines` floors the ratio part, while `accepts`
  decides the cross-multiplied inequality without division.
* Eligible Lean lines count once if a code segment outside comments is nonblank.
  Comments, docstrings and process ids are prose, never code. Docs lines count as
  `docs` prose without code, so docs-area bounds are margins alone. Generated files,
  `docs/audits` (until r1-regen-out-of-git, via its own `Exclusion` constructor),
  and `outside` paths contribute neither code nor prose.
* Missing entries allow zero, never unbounded prose.

`proseRatioRuleSound` certifies only arithmetic over classified lines. Separate
obligations remain: the `Segment` lexer, Python checker, Git provenance of frozen
policy (including generated list and path kinds), generator-output equality,
registered-module process-id exemption, lexer Unicode blankness, history-calibrated
ratios and margins, and merged-head CI. Counts do not establish added code's
usefulness; splitting code across lines raises `C`. -/
namespace ProseRatio

/-- A repository path by components, e.g. `["docs", "audits", "x.md"]`. -/
abbrev Path := List String

/-- Four `scripts/check-prose-budget` metrics; docstrings also count as comments. -/
inductive Category where
  | docs | comment | docstring | processId
deriving DecidableEq

def Category.all : List Category := [.docs, .comment, .docstring, .processId]

/-- Lean lexical piece: delimiters belong to comment/docstring segments; process-id
tokens split out wherever they occur. -/
inductive Segment where
  | code (text : String)
  | comment (text : String)
  | docstring (text : String)
  | processId (token : String)

abbrev Line := List Segment

def nonblank (s : String) : Bool := s.toList.any fun c => !c.isWhitespace

def Segment.isCode : Segment → Bool
  | .code s => nonblank s
  | _ => false

def Segment.isComment : Segment → Bool
  | .comment _ => true
  | _ => false

def Segment.isDocstring : Segment → Bool
  | .docstring _ => true
  | _ => false

def Segment.isProcessId : Segment → Bool
  | .processId _ => true
  | _ => false

/-- Nonblank code outside comments; blank/comment/docstring/process-id-only lines are not code. -/
def Line.hasCode (l : Line) : Bool := l.any Segment.isCode

def Line.code (l : Line) : Nat := if l.hasCode then 1 else 0

/-- Prose in category `k`; mixed lines count as both code and prose. -/
def Line.prose (l : Line) : Category → Nat
  | .docs => 0
  | .comment => if l.any fun s => s.isComment || s.isDocstring then 1 else 0
  | .docstring => if l.any Segment.isDocstring then 1 else 0
  | .processId => (l.filter Segment.isProcessId).length

/-- Uncounted paths: removing temporary `docs/audits` exclusion deletes
`auditsUntilRegen`, visibly changing this goal. -/
inductive Exclusion where
  | generated | auditsUntilRegen
deriving DecidableEq

/-- Frozen classification of paths neither generated nor under `docs/audits`. -/
inductive Kind where
  | source | docs | outside
deriving DecidableEq

inductive Treatment where
  | source | docs | outside | excluded (why : Exclusion)
deriving DecidableEq

def Treatment.counted : Treatment → Bool
  | .source | .docs => true
  | _ => false

def InAudits (p : Path) : Bool := p.take 2 == ["docs", "audits"]

/-- The frozen classification half of the policy. -/
structure Scope (A : Type) where
  area : Path → A
  generated : List Path
  kind : Path → Kind

def Scope.treat {A : Type} (s : Scope A) (p : Path) : Treatment :=
  if p ∈ s.generated then .excluded .generated
  else if InAudits p then .excluded .auditsUntilRegen
  else match s.kind p with
    | .source => .source
    | .docs => .docs
    | .outside => .outside

/-- A nonnegative rational ratio `num / den`. -/
structure Ratio where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- By value, not by numerator. -/
def Ratio.le (r s : Ratio) : Prop := r.num * s.den ≤ s.num * r.den

instance (r s : Ratio) : Decidable (r.le s) := inferInstanceAs (Decidable (_ ≤ _))

def Ratio.min (r s : Ratio) : Ratio := if r.le s then r else s

structure Allowance where
  ratio : Ratio
  margin : Nat

def Allowance.zero : Allowance := ⟨⟨0, 1, Nat.one_pos⟩, 0⟩

def Allowance.le (w v : Allowance) : Prop := w.ratio.le v.ratio ∧ w.margin ≤ v.margin

def Allowance.Equiv (w v : Allowance) : Prop := w.le v ∧ v.le w

def Allowance.min (w v : Allowance) : Allowance := ⟨w.ratio.min v.ratio, Nat.min w.margin v.margin⟩

/-- Whole prose lines allowed beside `C` code lines: `⌊num * C / den⌋ + margin`. -/
def Allowance.lines (w : Allowance) (C : Nat) : Nat := w.ratio.num * C / w.ratio.den + w.margin

/-- The cross-multiplied test the checker decides. -/
def Allowance.fits (w : Allowance) (P C : Nat) : Bool :=
  decide (P * w.ratio.den ≤ w.ratio.num * C + w.margin * w.ratio.den)

/-- Ratios and margins per area and category; the first entry for a key wins. -/
abbrev Entries (A : Type) := List ((A × Category) × Allowance)

def Entries.allowance {A : Type} [DecidableEq A] (es : Entries A) (key : A × Category) :
    Allowance :=
  match es.find? (fun e => decide (e.1 = key)) with
  | some e => e.2
  | none => .zero

structure Policy (A : Type) where
  scope : Scope A
  entries : Entries A

def Policy.allowance {A : Type} [DecidableEq A] (pol : Policy A) (key : A × Category) :
    Allowance :=
  pol.entries.allowance key

/-- Shrink each frozen entry to its value minimum with the proposal (omissions give
zero), preserving frozen scope and entry keys. -/
def Policy.shrink {A : Type} [DecidableEq A] (frozen : Policy A) (proposed : Entries A) :
    Policy A :=
  { frozen with entries := frozen.entries.map fun e => (e.1, e.2.min (proposed.allowance e.1)) }

/-- One measured file: its path and its lexically classified lines. -/
structure File where
  path : Path
  lines : List Line

abbrev Tree := List File

def fileProse {A : Type} (s : Scope A) (f : File) (k : Category) : Nat :=
  match s.treat f.path with
  | .source => (f.lines.map (Line.prose · k)).sum
  | .docs => if k = .docs then f.lines.length else 0
  | _ => 0

def fileCode {A : Type} (s : Scope A) (f : File) : Nat :=
  match s.treat f.path with
  | .source => (f.lines.map Line.code).sum
  | _ => 0

variable {A : Type} [DecidableEq A]

def prose (s : Scope A) (t : Tree) (a : A) (k : Category) : Nat :=
  ((t.filter fun f => decide (s.area f.path = a)).map (fileProse s · k)).sum

def code (s : Scope A) (t : Tree) (a : A) : Nat :=
  ((t.filter fun f => decide (s.area f.path = a)).map (fileCode s)).sum

/-- Areas of counted files in the tree, newly encountered ones included. -/
def checkedAreas (s : Scope A) (t : Tree) : List A :=
  (t.filter fun f => (s.treat f.path).counted).map (s.area ·.path)

/-- The decision model: every checked area and category fits its frozen allowance. -/
def accepts (pol : Policy A) (t : Tree) : Bool :=
  (checkedAreas pol.scope t).all fun a => Category.all.all fun k =>
    (pol.allowance (a, k)).fits (prose pol.scope t a k) (code pol.scope t a)

def Within (pol : Policy A) (t : Tree) (a : A) (k : Category) : Prop :=
  prose pol.scope t a k ≤ (pol.allowance (a, k)).lines (code pol.scope t a)

/-- The specification, over every area of the type, listed or not. -/
def WithinAllowance (pol : Policy A) (t : Tree) : Prop := ∀ a k, Within pol t a k

/-- Obligations of the code-relative ratchet. -/
structure Laws (A : Type) [DecidableEq A] : Prop where
  /-- Acceptance is exactly the per-area bound: equality passes, one line over fails. -/
  decides : ∀ (pol : Policy A) t, accepts pol t = true ↔ WithinAllowance pol t
  rejects : ∀ (pol : Policy A) t a k, ¬ Within pol t a k → accepts pol t = false
  /-- The rounding convention: floor of the ratio part, exactly the cross product. -/
  rounding : ∀ (w : Allowance) P C,
    P ≤ w.lines C ↔ P * w.ratio.den ≤ w.ratio.num * C + w.margin * w.ratio.den
  /-- Value-equal ratios and margins allow the same prose. -/
  byValue : ∀ (w v : Allowance), w.Equiv v → ∀ C, w.lines C = v.lines C
  zeroCode : ∀ (pol : Policy A) t a k, code pol.scope t a = 0 →
    (Within pol t a k ↔ prose pol.scope t a k ≤ (pol.allowance (a, k)).margin)
  /-- A missing entry, also for a new area, allows no prose at all. -/
  unlisted : ∀ (pol : Policy A) t a k, (∀ w, ((a, k), w) ∉ pol.entries) →
    accepts pol t = true → prose pol.scope t a k = 0
  /-- Prose added with its own code at the frozen ratio stays accepted. -/
  growth : ∀ (pol : Policy A) t (f : File), pol.scope.treat f.path = .source →
    (∀ k, let w := pol.allowance (pol.scope.area f.path, k)
      (f.lines.map (Line.prose · k)).sum * w.ratio.den ≤
        w.ratio.num * (f.lines.map Line.code).sum) →
    accepts pol t = true → accepts pol (t ++ [f]) = true
  /-- Uncounted files (generated, audits, outside) change nothing. -/
  uncounted : ∀ (pol : Policy A) t (f : File), (pol.scope.treat f.path).counted = false →
    accepts pol (t ++ [f]) = accepts pol t
  generatedPadding : ∀ (pol : Policy A) t (f : File), f.path ∈ pol.scope.generated →
    accepts pol (t ++ [f]) = accepts pol t
  auditsPadding : ∀ (pol : Policy A) t (f : File), InAudits f.path = true →
    accepts pol (t ++ [f]) = accepts pol t
  /-- Blank/comment/docstring/process-id lines add no code and cannot reverse rejection. -/
  codeFreePadding : ∀ (pol : Policy A) t (f : File), (∀ l ∈ f.lines, l.hasCode = false) →
    (∀ a, code pol.scope (t ++ [f]) a = code pol.scope t a) ∧
    (accepts pol t = false → accepts pol (t ++ [f]) = false)
  /-- A non-code segment never changes whether its line is code. -/
  segmentInert : ∀ (l : Line) (s : Segment), s.isCode = false →
    Line.hasCode (l ++ [s]) = l.hasCode ∧ Line.hasCode (s :: l) = l.hasCode
  shrinkFrozen : ∀ (pol : Policy A) p key, ((pol.shrink p).allowance key).le (pol.allowance key)
  shrinkProposed : ∀ (pol : Policy A) p key,
    ((pol.shrink p).allowance key).le (p.allowance key)
  /-- A proposal below the frozen policy is taken, up to value. -/
  shrinkExact : ∀ (pol : Policy A) p, (∀ key, (p.allowance key).le (pol.allowance key)) →
    ∀ key, ((pol.shrink p).allowance key).Equiv (p.allowance key)
  /-- No reset: the scope and every entry key survive. -/
  shrinkKeeps : ∀ (pol : Policy A) p,
    (pol.shrink p).scope = pol.scope ∧ (pol.shrink p).entries.map (·.1) = pol.entries.map (·.1)
  /-- A pointwise smaller policy over the same scope accepts less. -/
  tighten : ∀ (pol q : Policy A) t, q.scope = pol.scope →
    (∀ key, (q.allowance key).le (pol.allowance key)) → accepts q t = true → accepts pol t = true
  /-- Candidate policy bytes never authorize what the frozen policy rejects. -/
  noReplacement : ∀ (pol : Policy A) p t, accepts (pol.shrink p) t = true → accepts pol t = true

end ProseRatio

/-- Ratchet laws for every area type, open until pb2 proves them; policy values,
checker and CI remain outside this statement. -/
@[goal Solidity.Docs.prose_ratio_rule_sound "pb2-prose-ratio-rule"]
def proseRatioRuleSound : Prop := ∀ (A : Type) [DecidableEq A], ProseRatio.Laws A

end Solidity.Goals
