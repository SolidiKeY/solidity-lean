import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodedSyntax

/-!
# The statements the standard encoder requests

Every statement `abi.encode` elaborates over its hoisted arguments is `Encoded`
over them and over the selector, at the scope of the call (`standard_covered`).
This proves no decrease and no part of `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabControlProof HoistEncodeConditional HoistEncodeConditional.EncodingM
variable {C : Contract} {β γ : Type} {V : RawExpr → Prop}

/-- Every request of `x` satisfies `Φ` at the reader scope, and every result `Q`. -/
def Covered (Φ : RawStmt → Prop) (x : EncodingM C β) (Q : β → Prop) : Prop :=
  ∀ f sc st m, (∀ site s sc' st' m', x.reaches f sc st m site s sc' st' m' → sc' = sc ∧ Φ s) ∧
    ∀ v st' m', x.run f sc st m = .ok ((v, st'), m') → Q v

theorem Covered.lift {Φ : RawStmt → Prop} {x : ElabM β} {Q : β → Prop} (h : Obs x Q) :
    Covered Φ (EncodingM.lift x : EncodingM C β) Q :=
  fun _ sc st m => ⟨fun _ _ _ _ _ h => h.elim, h sc st m⟩

theorem Covered.pure {Φ : RawStmt → Prop} {v : β} {Q : β → Prop} (h : Q v) :
    Covered Φ (Pure.pure v : EncodingM C β) Q := .lift (obs_pure h)

theorem Covered.bind {Φ : RawStmt → Prop} {x : EncodingM C β} {next : β → EncodingM C γ}
    {P : β → Prop} {Q : γ → Prop} (hx : Covered Φ x P)
    (hf : ∀ v, P v → Covered Φ (next v) Q) : Covered Φ (x >>= next) Q := by
  intro f sc st m
  obtain ⟨sites, result⟩ := hx f sc st m
  refine ⟨fun site s sc' st' m' h => ?_, fun v st' m' h => ?_⟩
  · rcases h with h | ⟨a, sta, ma, run, h⟩
    · exact sites _ _ _ _ _ h
    · exact (hf a (result _ _ _ run) f sc sta ma).1 _ _ _ _ _ h
  · change (EncodingM.bind x next).run f sc st m = _ at h
    rw [run_bind] at h
    change (x.run f sc st m >>= fun r => (next r.1.1).run f sc r.1.2 r.2) = _ at h
    cases run : x.run f sc st m with
    | error e => rw [run] at h; cases h
    | ok r =>
      rw [run] at h
      exact (hf r.1.1 (result _ _ _ run) f sc r.1.2 r.2).2 _ _ _ h

theorem Covered.any {Φ : RawStmt → Prop} {x : ElabM β} {next : β → EncodingM C γ}
    {Q : γ → Prop} (hf : ∀ v, Covered Φ (next v) Q) :
    Covered Φ (EncodingM.lift x >>= next) Q :=
  .bind (P := fun _ => True) (.lift fun _ _ _ _ _ _ _ => trivial) fun v _ => hf v

theorem Covered.skip {Φ : RawStmt → Prop} {v : β} {next : β → EncodingM C γ}
    {Q : γ → Prop} (h : Covered Φ (next v) Q) : Covered Φ (Pure.pure v >>= next) Q :=
  .bind (P := (· = v)) (.pure rfl) fun _ e => e ▸ h

/-- A loop step that yields a good state. -/
theorem Covered.yield {Φ : RawStmt → Prop} {I : γ → Prop} {s : γ} (h : I s) :
    Covered Φ (Pure.pure (ForInStep.yield s) : EncodingM C (ForInStep γ))
      fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s' :=
  .pure fun s' e => by rcases e with e | e <;> cases e; exact h

theorem Covered.statements {Φ : RawStmt → Prop} {site : HoistEncodeConditional.Site} :
    ∀ {ss : List RawStmt}, (∀ s ∈ ss, Φ s) →
      Covered Φ (EncodingM.statements site ss : EncodingM C (SProg C)) fun _ => True
  | [], _ => .pure trivial
  | s :: ss, h => by
    refine .bind (P := fun _ => True) (fun f sc st m => ⟨?_, fun _ _ _ _ => trivial⟩) fun _ _ =>
      .bind (Covered.statements fun s hs => h s (List.mem_cons_of_mem _ hs))
        fun _ _ => .pure trivial
    rintro _ _ _ _ _ ⟨_, rfl, rfl, _, _⟩
    exact ⟨rfl, h _ List.mem_cons_self⟩

theorem Covered.forIn {Φ : RawStmt → Prop} {I : γ → Prop}
    {f : β → γ → EncodingM C (ForInStep γ)} : ∀ (xs : List β) (init : γ), I init →
      (∀ x ∈ xs, ∀ s, I s →
        Covered Φ (f x s) (fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s')) →
      Covered Φ (forIn xs init f) I
  | [], _, h, _ => .pure h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine .bind (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact .pure (hr s (.inr rfl))
    | yield s =>
      exact Covered.forIn xs s (hr s (.inl rfl))
        (fun y hy => step y (List.mem_cons_of_mem _ hy))

variable [FreshNames]

theorem Covered.bytes {site : HoistEncodeConditional.Site} {a : RawExpr} (h : V a) :
    Covered (Encoded V) (EncodingM.bytes site a : EncodingM C (SProg C × String))
      fun _ => True := by
  have fresh : Covered (Encoded V) (do
      let x := toString (← EncodingM.lift (freshCapture "mv"))
      Pure.pure (← EncodingM.statements site [.declMemory (.named "bytes") x (some a)], x) :
        EncodingM C (SProg C × String)) fun _ => True :=
    .any fun x => .bind (.statements (all_cons (.memory _ _ (.input h)) all_nil))
      fun _ _ => .pure trivial
  unfold EncodingM.bytes
  split
  · refine .any fun Γ => ?_
    split
    · exact .pure trivial
    · exact .skip fresh
  · exact .skip fresh

/-- The nested encoder requests `Encoded` statements over its arguments and selector. -/
theorem nested_covered (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (ha : ∀ a ∈ args, V a) (hs : ∀ e, sel = some e → V e) :
    Covered (Encoded V) (EncodingM.nested args marks sel : EncodingM C _) fun _ => True := by
  unfold EncodingM.nested
  refine .any fun Γ => ?_
  dsimp only
  split
  case isFalse => exact .pure trivial
  refine .bind (P := fun _ => True) (.pure trivial) fun _ _ => ?_
  refine .bind (P := fun s => ∀ m ∈ s.2, Word V m.2) (.forIn _ _ (fun _ h => nomatch h) ?_)
    fun s hms => ?_
  · rintro ⟨a, mark⟩ hm s hms
    have inp : Word V a := .input (ha a (List.of_mem_zip hm).1)
    have more (T : AbiTy) {v : RawExpr} (hv : Word V v) :
        ∀ m ∈ s.2 ++ [(T, v)], Word V m.2 := fun m h => by
      rcases List.mem_append.mp h with h | h
      · exact hms m h
      · cases List.mem_singleton.mp h; exact hv
    dsimp only
    split
    · exact .skip (.yield (more _ inp))
    split
    · exact .bind (.bytes (ha a (List.of_mem_zip hm).1)) fun _ _ =>
        .skip (.yield (more _ (.name _)))
    refine .any fun Δ => ?_
    split
    · split
      · exact .skip (.yield (more _ inp))
      · exact .any fun _ => .yield hms
    · split
      · exact .skip (.yield (more _ inp))
      · exact .any fun _ => .yield hms
    · exact .any fun _ => .skip (.yield (more _ inp))
    · exact .any fun _ => .yield hms
  · refine .any fun r => .any fun tot => .any fun q =>
      .bind (.lift (encodedSize hms)) fun out ho => ?_
    have body {sel' : List RawStmt} (h : AllEncoded V sel') : Covered (Encoded V) (do
        let W ← EncodingM.lift (abiTupleWriteGen (toString r) s.2 q)
        let P ← EncodingM.statements .nestedBody (out.1 ++
          [.decl (.named "uint") tot (some (out.2.addN (if sel.isSome = true then 4 else 0))),
            .declMemory (.named "bytes") (toString r) (some (.newArr (.named "bytes") (.name tot))),
            .decl (.named "uint") q (some (.num (if sel.isSome = true then 4 else 0)))] ++
          sel' ++ W)
        Pure.pure (some (s.1 ++ P, RawExpr.name (toString r))) :
          EncodingM C (Option (SProg C × RawExpr))) fun _ => True :=
      .bind (.lift (encodedWrite hms _ _)) fun W hW => .bind (.statements
        (all_append (all_append (all_append ho.1 (all_cons (.decl _ _ (ho.2.addN _))
          (all_cons (.memory _ _ (.newArr _ (.name _))) (all_cons (.decl _ _ (.num _)) all_nil))))
          h) hW)) fun _ _ => .pure trivial
    split
    · exact .skip (body all_nil)
    · rename_i e
      exact .any fun w => .skip (body (all_cons (.decl _ _ (.input (hs e rfl)))
        (bytes_encoded _ _ (.num _) (.name _))))

omit [FreshNames] in
theorem litBytes_encoded (r : String) {o : RawExpr} (w m : Nat) (h : Word V o) :
    AllEncoded V (abiLitBytes r o w m) := by
  intro s hs
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  exact .assign (.cell r (h.addN j)) (.num _)

omit [FreshNames] in
theorem write_encoded (r : String) {o : RawExpr} (x : String) (m : Nat) (h : Word V o) :
    AllEncoded V (abiWrite r o x m) := by
  unfold abiWrite
  split
  · exact litBytes_encoded r _ _ h
  · exact bytes_encoded r _ h (.name _)

omit [FreshNames] in
theorem flatStatic_encoded (r : String) (o : Nat) (k : AbiKind) (x : String) :
    AllEncoded V (abiStatic r o k x) := by
  unfold abiStatic abiEncodeStatic
  split
  · dsimp only; split <;> exact litBytes_encoded r _ _ (.num _)
  · split <;> exact bytes_encoded r _ (.num _) (.name _)

omit [FreshNames] in
theorem copy_encoded (r x j L : String) {o : RawExpr} (h : Word V o) :
    AllEncoded V (abiCopy r x j L o) :=
  all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) (.name _))
    (all_cons (.assign (.cell _ (h.add (.name _))) (.cell _ (.name _)))
      (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil))) all_nil)

omit [FreshNames] in
theorem foldl_word {f : RawExpr → β → RawExpr} (h : ∀ acc b, Word V acc → Word V (f acc b)) :
    ∀ (xs : List β) (acc : RawExpr), Word V acc → Word V (xs.foldl f acc)
  | [], _, ha => ha
  | x :: xs, _, ha => foldl_word h xs _ (h _ x ha)

/-- Capturing and writing one word. -/
theorem word_encoded (r : String) {p : RawExpr} (hp : Word V p) (k : AbiKind) (e : RawExpr)
    (he : Word V e) : Obs (do
      let w := toString (← freshCapture "se")
      Pure.pure (.decl (.named "uint") w (some (k.word e)) ::
        abiEncodeStaticE r p k (.name w))) (AllEncoded V) :=
  obs_any fun _ => obs_pure (all_cons (.word _ _ _ he) (static_encoded _ _ _ hp))

/-- The loop over an array's elements. -/
theorem elements_encoded (r L : String) {p a : RawExpr} (hp : Word V p) (ha : Word V a)
    (k : AbiKind) : Obs (do
      let j := toString (← freshCapture "se")
      let body ← (do
        let w := toString (← freshCapture "se")
        Pure.pure (.decl (.named "uint") w (some (k.word (.index a (.name j)))) ::
          abiEncodeStaticE r (.binop .add p (.binop .mul (.num 32) (.name j))) k (.name w)))
      Pure.pure [.decl (.named "uint") j (some (.num 0)),
        .whileLoop {} (.binop .lt (.name j) (.name L))
          (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])]) (AllEncoded V) :=
  obs_any fun _ => obs_bind
    (word_encoded r (.add hp (.mul (.num _) (.name _))) _ _ (.row _ ha))
    fun _ hb => obs_pure (all_cons (.decl _ _ (.num _)) (all_cons (.loop (.lt (.name _) (.name _))
      (all_append hb (all_cons (.assign (.name _) (.add (.name _) (.num _))) all_nil))) all_nil))

omit [FreshNames] in
/-- A literal's bytes. -/
theorem literal_encoded (r : String) {p : RawExpr} (hp : Word V p) (bs : List Nat) :
    AllEncoded V (bs.zipIdx.filterMap fun (b, j) =>
      if b == 0 then none else some (.assign (.index (.name r) (p.addN j)) (.num b))) := by
  intro s hs
  obtain ⟨⟨b, j⟩, _, hj⟩ := List.mem_filterMap.mp hs
  dsimp only at hj
  split at hj <;> cases hj
  exact .assign (.cell _ (hp.addN j)) (.num _)

/-- One step of the encoders' preparation loop, the same in both encoders. -/
local macro "parts_step" ha:ident : tactic => `(tactic| (
    rintro ⟨a, mark⟩ hm s hs
    have va : V a := $ha a (List.of_mem_zip hm).1
    have more (q : AbiKind × String × String × Option (List Nat) × RawExpr)
        (hq : q.2.2.2.2 = a) : ∀ m ∈ s.2 ++ [q], V m.2.2.2.2 := fun m h => by
      rcases List.mem_append.mp h with h | h
      · exact hs m h
      · cases List.mem_singleton.mp h; exact hq ▸ va
    dsimp only
    split
    all_goals first | refine .skip ?_ | refine .any fun k => ?_
    all_goals
      split
      · exact .bind (P := fun _ => False) (.lift obs_throw) fun _ h => h.elim
      refine .skip ?_
      split
      · exact .skip (.yield (more _ rfl))
      · exact .bind (.bytes va) fun _ _ => .any fun L => .bind (.statements
          (all_cons (.decl _ _ (.field _ (.name _))) all_nil)) fun _ _ =>
          .skip (.yield (more _ rfl))
      · exact .any fun L => .bind (.statements
          (all_cons (.decl _ _ (.field _ (.input va))) all_nil)) fun _ _ =>
          .skip (.yield (more _ rfl))
      · exact .skip (.yield (more _ rfl))
      · first
        | exact .skip (.yield (more _ rfl))
        | exact .any fun _ => .skip (.yield (more _ rfl))
      · refine .any fun Γ => ?_
        dsimp only
        split
        · exact .skip (.yield (more _ rfl))
        · exact .any fun w => .bind (.statements
            (all_cons (.word _ _ _ (.input va)) all_nil)) fun _ _ =>
            .skip (.yield (more _ rfl))))

/-- The standard encoder requests `Encoded` statements over its arguments and selector. -/
theorem standard_covered (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (sel : Option RawExpr) (ha : ∀ a ∈ args, V a) (hs : ∀ e, sel = some e → V e) :
    Covered (Encoded V) (EncodingM.standard strs args marks sel : EncodingM C _)
      fun _ => True := by
  unfold EncodingM.standard
  refine .bind (nested_covered args marks sel ha hs) fun r _ => ?_
  extract_lets P base parts len pad words finish start select
  suffices main : ∀ P selW, Covered (Encoded V) (start P selW) fun _ => True by
    dsimp only [select]
    clear_value start
    split
    · exact .pure trivial
    refine .skip ?_
    split
    · exact .skip (main _ _)
    · rename_i e
      split
      · exact .skip (main _ _)
      · exact .any fun w => .bind (.statements
          (all_cons (.decl _ _ (.input (hs e rfl))) all_nil)) fun _ _ => .skip (main _ _)
  intro P selW
  dsimp only [start]
  refine .bind (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (.forIn _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step ha
  · have hlen (L : String) (lit) : Word V (len L lit) := by
      dsimp only [len]; split
      · exact .num _
      · exact .name _
    have hpad {e : RawExpr} (h : Word V e) : Word V (pad e) := by
      dsimp only [pad]; split
      · exact .num _
      · exact h.pad
    have hwords (L : String) : Word V (words L) := .mul (.num _) (.name _)
    clear_value len pad
    clear select start ha hs
    refine .any fun r => .any fun tot => .any fun o => ?_
    have ho : Word V (.name (toString o)) := .name _
    have hw (p : RawExpr) (hp : Word V p) := word_encoded (toString r) hp
    have first (h : Nat) {total : RawExpr} (ht : Word V total) : AllEncoded V
        ([.decl (.named "uint") (toString tot) (some total), .declMemory (.named "bytes")
          (toString r) (some (.newArr (.named "bytes") (.name (toString tot))))] ++
          [.decl (.named "uint") (toString o) (some (.num (32 * h)))]) :=
      all_append (all_cons (.decl _ _ ht) (all_cons (.memory _ _ (.newArr _ (.name _))) all_nil))
        (all_cons (.decl _ _ (.num _)) all_nil)
    have sizes := first (s.2.map fun (k, _) => k.headWords).sum
      (foldl_word (V := V) (β := AbiKind × String × String × Option (List Nat) × RawExpr)
        (f := fun acc (k, _, L, lit, _) => match k with
          | .dyn => .binop .add acc ((pad (len L lit)).addN 32)
          | .arr _ => .binop .add acc ((words L).addN 32)
          | .tuple _ => acc
          | _ => acc) (fun acc q h => by
            obtain ⟨k, _, L, lit, _⟩ := q
            dsimp only; split
            · exact h.add ((hpad (hlen _ _)).addN _)
            · exact h.add ((hwords _).addN _)
            · exact h
            · exact h) s.2 (.num (base + 32 * (s.2.map fun (k, _) => k.headWords).sum)) (.num _))
    split
    all_goals
      refine .skip ?_
      refine .bind (P := fun s => AllEncoded V s.1) (.forIn _ _
        (by first | exact all_append sizes (write_encoded _ _ _ (.num _)) | exact sizes) ?_)
        fun _ h => .bind (.statements h) fun _ _ => .pure trivial
      rintro ⟨k, x, L, lit, a⟩ hq s hs
      have va : Word V a := .input (hparts _ hq)
      dsimp only
      split
      · refine .bind (P := AllEncoded V) (.lift ?_) fun T hT => .skip (.skip (.yield ?_))
        · split
          · exact obs_pure (literal_encoded _ (ho.addN _) _)
          · exact obs_any fun j => obs_pure (copy_encoded _ _ _ _ (ho.addN _))
        · refine all_append (all_append (all_append (all_append hs
            (bytes_encoded _ _ (.num _) (.name _))) ?_) hT)
            (all_cons (.assign ho (.add (ho.addN _) (hpad (hlen _ _)))) all_nil)
          split
          · exact litBytes_encoded _ _ _ (ho.addN _)
          · exact bytes_encoded _ _ (ho.addN _) (.name _)
      · refine .bind (P := AllEncoded V) (.lift (elements_encoded _ _ (ho.addN _) va _))
          fun T hT => .skip (.skip (.yield ?_))
        exact all_append (all_append (all_append (all_append hs
          (bytes_encoded _ _ (.num _) (.name _))) (bytes_encoded _ _ (ho.addN _) (.name _))) hT)
          (all_cons (.assign ho (.add (ho.addN _) (hwords _))) all_nil)
      · rw [Std.Range.forIn_eq_forIn_range']
        exact .bind (.forIn (I := AllEncoded V) _ _ hs fun j _ S hS => .bind (P := AllEncoded V)
          (.lift (hw _ (.num _) _ _ (.item _ va))) fun T hT =>
          .skip (.yield (all_append hS hT))) fun S hS => .skip (.skip (.yield hS))
      · exact .bind (.forIn (I := AllEncoded V) _ _ hs fun j _ S hS => .bind (P := AllEncoded V)
          (.lift (hw _ (.num _) _ _ (.field _ va))) fun T hT =>
          .skip (.yield (all_append hS hT))) fun S hS => .skip (.skip (.yield hS))
      · exact .skip (.skip (.yield (all_append hs (flatStatic_encoded _ _ _ _))))

/-! ### Packed and string encodings -/

open Packed (Plan)

omit [FreshNames] in
/-- `Covered` for the packed plan. -/
def Within (Φ : RawStmt → Prop) {β : Type} (p : Plan C β) (Q : β → Prop) : Prop :=
  match p with
  | .pure v => Q v
  | .effect x next => ∀ v, (∃ sc st m st' m', x sc st m = .ok ((v, st'), m')) →
      Within Φ (next v) Q
  | .stmt s next => Φ s ∧ ∀ v, Within Φ (next v) Q

omit [FreshNames] in
theorem Within.bind {Φ : RawStmt → Prop} {x : Plan C β} {next : β → Plan C γ}
    {P : β → Prop} {Q : γ → Prop} (hx : Within Φ x P)
    (hf : ∀ v, P v → Within Φ (next v) Q) : Within Φ (x >>= next) Q := by
  change Within Φ (Plan.bind x next) Q
  induction x with
  | pure v => exact hf v hx
  | effect y k ih => exact fun v h => ih v (hx v h)
  | stmt s k ih => exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

omit [FreshNames] in
theorem Within.pure {Φ : RawStmt → Prop} {v : β} {Q : β → Prop} (h : Q v) :
    Within Φ (Pure.pure v : Plan C β) Q := h

omit [FreshNames] in
theorem Within.lift {Φ : RawStmt → Prop} {x : ElabM β} {Q : β → Prop} (h : Obs x Q) :
    Within Φ (liftM x : Plan C β) Q :=
  fun v ⟨_, _, _, _, _, run⟩ => h _ _ _ v _ _ run

omit [FreshNames] in
theorem Within.any {Φ : RawStmt → Prop} {x : ElabM β} {next : β → Plan C γ}
    {Q : γ → Prop} (hf : ∀ v, Within Φ (next v) Q) : Within Φ (liftM x >>= next) Q :=
  .bind (P := fun _ => True) (.lift fun _ _ _ _ _ _ _ => trivial) fun v _ => hf v

omit [FreshNames] in
theorem Within.skip {Φ : RawStmt → Prop} {v : β} {next : β → Plan C γ}
    {Q : γ → Prop} (h : Within Φ (next v) Q) : Within Φ (Pure.pure v >>= next) Q := h

omit [FreshNames] in
theorem Within.yield {Φ : RawStmt → Prop} {I : γ → Prop} {s : γ} (h : I s) :
    Within Φ (Pure.pure (ForInStep.yield s) : Plan C (ForInStep γ))
      fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s' :=
  .pure fun s' e => by rcases e with e | e <;> cases e; exact h

omit [FreshNames] in
theorem Within.statements {Φ : RawStmt → Prop} :
    ∀ {ss : List RawStmt}, (∀ s ∈ ss, Φ s) → Within Φ (Packed.stmts C ss) fun _ => True
  | [], _ => trivial
  | _ :: _, h => .bind (P := fun _ => True) ⟨h _ List.mem_cons_self, fun _ => trivial⟩
      fun _ _ => .bind (Within.statements fun s hs => h s (List.mem_cons_of_mem _ hs))
        fun _ _ => trivial

omit [FreshNames] in
theorem Within.forIn {Φ : RawStmt → Prop} {I : γ → Prop}
    {f : β → γ → Plan C (ForInStep γ)} : ∀ (xs : List β) (init : γ), I init →
      (∀ x ∈ xs, ∀ s, I s →
        Within Φ (f x s) (fun r => ∀ s', r = .yield s' ∨ r = .done s' → I s')) →
      Within Φ (forIn xs init f) I
  | [], _, h, _ => h
  | x :: xs, init, h, step => by
    rw [List.forIn_cons]
    refine .bind (step x List.mem_cons_self init h) fun r hr => ?_
    cases r with
    | done s => exact hr s (.inr rfl)
    | yield s =>
      exact Within.forIn xs s (hr s (.inl rfl))
        (fun y hy => step y (List.mem_cons_of_mem _ hy))

theorem Within.bytes {a : RawExpr} (h : V a) :
    Within (Encoded V) (Packed.memBytes C a) fun _ => True := by
  unfold Packed.memBytes
  split
  · refine .any fun Γ => ?_
    split
    · trivial
    · exact .skip (.any fun x => .bind (.statements
        (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)
  · exact .skip (.any fun x => .bind (.statements
      (all_cons (.memory _ _ (.input h)) all_nil)) fun _ _ => trivial)

/-- The packed and string encoders request `Encoded` statements over their arguments. -/
theorem packed_covered (strs : Bool) (args : List RawExpr) (marks : List (Option AbiKind))
    (ha : ∀ a ∈ args, V a) :
    Within (Encoded V) (Packed.encode C strs args marks none) fun _ => True := by
  unfold Packed.encode
  extract_lets toBytes toStmts kind P base parts len pad words start select
  refine .skip ?_
  dsimp only [start]
  refine .bind (P := fun s => ∀ q ∈ s.2, V q.2.2.2.2) (.forIn _ _ (fun _ h => nomatch h) ?_)
    fun s hparts => ?_
  · parts_step ha
  · have hlen (L : String) (lit) : Word V (len L lit) := by
      dsimp only [len]; split
      · exact .num _
      · exact .name _
    have hwords (L : String) : Word V (words L) := .mul (.num _) (.name _)
    clear_value len
    refine .any fun r => .any fun tot => .any fun o => .skip ?_
    have ho : Word V (.name (toString o)) := .name _
    have hw (p : RawExpr) (hp : Word V p) := word_encoded (toString r) hp
    refine .bind (P := fun s => AllEncoded V s.1) (.forIn _ _ (all_append (all_cons (.decl _ _
      (foldl_word (fun acc q h => ?_) _ _ (.num _))) (all_cons (.memory _ _
      (.newArr _ (.name _))) all_nil)) (all_cons (.decl _ _ (.num _)) all_nil)) ?_)
      fun _ h => .bind (.statements h) fun _ _ => .pure trivial
    · obtain ⟨k, _, L, lit, _⟩ := q
      dsimp only; split
      · exact h.add (hlen _ _)
      · exact h.add (hwords _)
      · exact h
      · exact h.addN _
    rintro ⟨k, x, L, lit, a⟩ hq s hs
    have va : Word V a := .input (hparts _ hq)
    dsimp only
    split
    · refine .bind (P := AllEncoded V) (.lift ?_) fun T hT => .skip (.skip (.yield
        (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hlen _ _))) all_nil))))
      split
      · exact obs_pure (literal_encoded _ (ho.addN _) _)
      · exact obs_any fun j => obs_pure (copy_encoded _ _ _ _ (ho.addN _))
    · exact .bind (P := AllEncoded V) (.lift (elements_encoded _ _ (ho.addN _) va _))
        fun T hT => .skip (.skip (.yield
          (all_append (all_append hs hT) (all_cons (.assign ho (.add ho (hwords _))) all_nil))))
    · rw [Std.Range.forIn_eq_forIn_range']
      exact .bind (.forIn (I := AllEncoded V) _ _ hs fun j _ S hS => .bind (P := AllEncoded V)
        (.lift (hw _ (ho.addN _) _ _ (.item _ va))) fun T hT =>
        .skip (.yield (all_append hS hT))) fun S hS => .skip (.skip (.yield
          (all_append hS (all_cons (.assign ho (ho.addN _)) all_nil))))
    · exact .skip (.skip (.yield (all_append (all_append hs (write_encoded _ _ _ (ho.addN _)))
        (all_cons (.assign ho (ho.addN _)) all_nil))))

end Solidity.ElabAgree.HoistBuiltinDecreases
