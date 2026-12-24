import Solidity.Correctness.Elab.KnotStable.CallDecreases.Bounds

/-! What the successful function-value, memory and internal dispatch prefixes
generate, read off their runs. -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames]

attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnInternal
  FunDecl.sigTy? FunDecl.extTy? fnReachable fnTaken fnExternalEntry fnSelector?
  dispatchCaptures freshCapture extCallStmt fnTyOf? fnTyOfExpr extRecv?

omit [FreshNames] in
theorem Out.not_throw {β : Type} {sc : ElabScope} {e : String} {v : β}
    (h : Out sc (throw e : ElabM β) v) : False := by
  rcases h with ⟨_, _, _, _, h⟩; cases h

omit [FreshNames] in
theorem freshCapture_out {sc : ElabScope} {x : Var} {b : String}
    (h : Out sc (freshCapture b) x) : ∃ k, x = .fresh b k := by
  unfold freshCapture at h
  rcases h with ⟨st, m, _, _, h⟩
  cases h
  exact ⟨_, rfl⟩

omit [FreshNames] in
/-- A loop invariant, indexed by the elements already visited. -/
theorem out_forIn_prefix {α β : Type} {sc : ElabScope} (P : List α → β → Prop)
    {f : α → β → ElabM (ForInStep β)} {xs : List α}
    (step : ∀ seen a b r, a ∈ xs → P seen b → Out sc (f a b) r →
      ∃ next, r = .yield next ∧ P (seen ++ [a]) next)
    {seen : List α} {init out : β} (hinit : P seen init)
    (h : Out sc (forIn xs init f) out) : P (seen ++ xs) out := by
  induction xs generalizing seen init with
  | nil =>
    rw [List.forIn_nil] at h
    rw [Out.pure_value h, List.append_nil]
    exact hinit
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := h.bind
    obtain ⟨next, rfl, hn⟩ := step seen a init r (by simp) hinit hr
    simpa using ih (fun seen b c r hb => step seen b c r (by simp [hb])) hn h

/-- `extCallStmt` generates one external call on its own operands. -/
theorem extCallStmt_out {sc : ElabScope} {r : RawExpr} {g : String} {as : List RawExpr}
    {rs : List String} {res : Option (Var × PrimTy)} {s : RawStmt}
    (h : Out sc (extCallStmt r g as rs res) s) : GeneratedExtCall r g as s := by
  unfold extCallStmt at h
  obtain ⟨rets, _, h⟩ := h.bind
  rw [Out.pure_value h]
  split
  · exact .result _ _ _
  · exact .plain _

/-- Function-value selection returns the callee's own name, or a branch that
captures the callee and calls the capture, or one external call. -/
def ValueShape (h : RawExpr) (args : List RawExpr) (res : Option (Var × PrimTy)) :
    String ⊕ (List RawStmt × ECtx) → Prop
  | .inl g => h = .name g
  | .inr (ss, _) =>
    (∃ ty k, ss = [.decl (.named ty) (seName k) (some h), candidateCall res args (seName k)]) ∨
    (∃ r r' g s, h = .field r g ∧ (r' = r ∨ r' = .env .selfAddress) ∧
      GeneratedExtCall r' g args s ∧ ss = [s])

/-- Every successful selection has that shape. -/
theorem callValueSelect_out {sc : ElabScope} {h : RawExpr} {args : List RawExpr}
    {res : Option (Var × PrimTy)} {w : Nat} {new : Bool} {out}
    (ho : Out sc (callValueSelect C h args res w new) out) :
    ValueShape h args res out := by
  unfold callValueSelect at ho
  dsimp -zeta only at ho
  extract_lets finish branch at ho
  have hf (ss : List RawStmt) (hr : Out sc (finish ss) out) : ∃ Γ, out = .inr (ss, Γ) := by
    dsimp only [finish] at hr
    obtain ⟨st, _, hr⟩ := hr.bind
    cases new <;> rcases res with _ | ⟨x, q⟩ <;> dsimp only at hr
    all_goals first
      | exact ⟨_, Out.pure_value hr⟩
      | (obtain ⟨_, _, hr⟩ := hr.bind; exact ⟨_, Out.pure_value hr⟩)
  have hb (hr : Out sc (branch PUnit.unit) out) : ValueShape h args res out := by
    dsimp -zeta only [branch] at hr
    obtain ⟨Γe, _, hr⟩ := hr.bind
    split at hr
    · rename_i r' g hm
      split at hr
      · obtain ⟨rs, _, hr⟩ := hr.bind
        obtain ⟨s, hs, hr⟩ := hr.bind
        obtain ⟨Γ, rfl⟩ := hf _ hr
        have hm : ∃ r, h = .field r g ∧ (r' = r ∨ r' = .env .selfAddress) := by
          unfold extMember? at hm
          split at hm
          · split at hm
            · obtain ⟨r₁, h₁, h₂⟩ := Option.map_eq_some_iff.mp hm
              cases h₂
              refine ⟨_, rfl, ?_⟩
              unfold extRecv? at h₁
              split at h₁
              · cases h₁; exact .inr rfl
              · cases h₁; exact .inr rfl
              · split at h₁ <;> cases h₁
                exact .inl rfl
            · cases hm
          · cases hm
        obtain ⟨r, rfl, hrecv⟩ := hm
        exact .inr ⟨r, r', g, s, rfl, hrecv, extCallStmt_out hs, rfl⟩
      · obtain ⟨_, ht, _⟩ := hr.bind
        exact (Out.not_throw ht).elim
    · split at hr
      · rename_i ty _
        obtain ⟨y, hy, hr⟩ := hr.bind
        obtain ⟨k, rfl⟩ := freshCapture_out hy
        obtain ⟨Γ, rfl⟩ := hf _ hr
        exact .inl ⟨ty, k, by cases res <;> rfl⟩
      · obtain ⟨_, ht, _⟩ := hr.bind
        exact (Out.not_throw ht).elim
  split at ho
  · obtain ⟨_, _, ho⟩ := ho.bind
    obtain ⟨_, _, ho⟩ := ho.bind
    split at ho
    · rw [Out.pure_value ho]; rfl
    · exact hb ho
  · exact hb ho

/-- Candidates found by the shared scan are functions in scope, at most one
per function of the contract. -/
def Candidates (sc : ElabScope) (cands : List (String × Nat)) : Prop :=
  cands.length ≤ C.funs.length ∧ ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true

omit [FreshNames] in
/-- One step of either scan keeps its candidate or the list, or refuses. -/
theorem scan_step {sc : ElabScope} {b b' : Bool} {g e : String} {t : Nat}
    {cs : List (String × Nat)} {seen : List ((Name × FunDecl) × Nat)} {a} {r}
    (hi : cs.length ≤ seen.length ∧ ∀ c ∈ cs, sc.funs.any (·.1 == c.1) = true)
    (h : Out sc (if b = true then
        if sc.funs.any (·.1 == g) = true then pure (ForInStep.yield (cs ++ [(g, t)]))
        else if b' = true then (do throw e; pure (.yield cs)) else pure (.yield cs)
      else pure (.yield cs) : ElabM (ForInStep (List (String × Nat)))) r) :
    ∃ next, r = .yield next ∧ next.length ≤ (seen ++ [a]).length ∧
      ∀ c ∈ next, sc.funs.any (·.1 == c.1) = true := by
  have keep : cs.length ≤ (seen ++ [a]).length := by simp; omega
  split at h
  · split at h
    · rename_i hg
      refine ⟨_, Out.pure_value h, by simpa using hi.1, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hi.2 c hc
      · cases List.mem_singleton.mp hc; exact hg
    · split at h
      · obtain ⟨_, ht, _⟩ := h.bind
        exact (Out.not_throw ht).elim
      · exact ⟨_, Out.pure_value h, keep, hi.2⟩
  · exact ⟨_, Out.pure_value h, keep, hi.2⟩

omit [FreshNames] in
theorem internalCandidates_out {sc : ElabScope} {f ty : String} {cands : List (String × Nat)}
    (h : Out sc (internalDispatchCandidates C sc f ty) cands) : Candidates C sc cands := by
  unfold internalDispatchCandidates at h
  obtain ⟨r, hr, h⟩ := h.bind
  rw [Out.pure_value h]
  have := out_forIn_prefix (sc := sc) (seen := [])
    (fun (seen : List ((Name × FunDecl) × Nat)) cs => cs.length ≤ seen.length ∧
      ∀ c ∈ cs, sc.funs.any (·.1 == c.1) = true) ?_ ⟨Nat.le_refl _, by simp⟩ hr
  · simpa [Candidates] using this
  · rintro seen ⟨⟨g, d⟩, i⟩ cs r - hi hstep
    exact scan_step hi hstep

theorem internalPrefix_candidates {sc : ElabScope} {f ty : String} {ps rs : List String}
    {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {new : Bool} {d}
    (h : Out sc (internalDispatchPrefix C f ty ps rs args res w new) d) :
    Candidates C sc d.1 := by
  unfold internalDispatchPrefix at h
  dsimp only at h
  split at h
  · simp only [pure_bind] at h
    split at h
    · exact (Out.not_throw h).elim
    · obtain ⟨scope, hs, h⟩ := h.bind
      cases (show scope = sc by rcases hs with ⟨_, _, _, _, hs⟩; cases hs; rfl)
      obtain ⟨cands, hc, h⟩ := h.bind
      obtain ⟨⟨pre, tag, as⟩, _, h⟩ := h.bind
      obtain ⟨state, _, h⟩ := h.bind
      have := internalCandidates_out C hc
      dsimp only at h
      cases new <;> cases res <;> dsimp only at h
      all_goals first
        | (rw [Out.pure_value h]; exact this)
        | (obtain ⟨_, _, h⟩ := h.bind; rw [Out.pure_value h]; exact this)
  · exact (Out.not_throw h).elim

/-! ## Captures -/

/-- A generated capture of an operand that satisfies `E`. -/
def Capture (E : RawExpr → Prop) (s : RawStmt) : Prop :=
  ∃ e T y, E e ∧ (s = .decl T y (some e) ∨ s = .declMemory T y (some e) ∨
    s = .declStorage T y (some e))

variable {C}

omit [FreshNames] in
theorem trace_captures {late : Bool} {rows pre post as}
    (h : DispatchTrace C late rows pre post as) (E : RawExpr → Prop)
    (hr : ∀ row ∈ rows, E row.1) (hn : ∀ z, E (.name z)) :
    ∀ s ∈ pre ++ post, Capture E s := by
  induction h with
  | nil => simp
  | @direct rows pre post as a c y s _ hd ih =>
    intro t ht
    have ha : E a := hr (a, c) (by simp)
    have := ih (fun row h => hr row (by simp [h])) t
    simp only [List.mem_append, List.mem_singleton] at ht this
    rcases ht with (ht | rfl) | ht
    · exact this (.inl ht)
    · cases hd <;> first
        | exact ⟨a, _, _, ha, .inl rfl⟩
        | exact ⟨a, _, _, ha, .inr (.inl rfl)⟩
        | exact ⟨a, _, _, ha, .inr (.inr rfl)⟩
    · exact this (.inr ht)
  | @deferred rows pre post as a c y z T _ _ _ ih =>
    intro t ht
    have ha : E a := hr (a, c) (by simp)
    have := ih (fun row h => hr row (by simp [h])) t
    simp only [List.mem_append, List.mem_singleton] at ht this
    rcases ht with (ht | rfl) | ht | rfl
    · exact this (.inl ht)
    · exact ⟨a, _, _, ha, .inr (.inr rfl)⟩
    · exact this (.inr ht)
    · exact ⟨_, _, _, hn z, .inr (.inl rfl)⟩

omit [FreshNames] in
/-- Every capture reads the callee, an argument or an alias; the tag is the
callee or an alias. -/
theorem shape_captures {h : RawExpr} {ty : String} {ps : List String} {args : List RawExpr}
    {out} (hs : DispatchCaptureShape C h ty ps args out) (E : RawExpr → Prop)
    (hh : E h) (ha : ∀ a ∈ args, E a) (hn : ∀ z, E (.name z)) :
    (∀ s ∈ out.1, Capture E s) ∧ E out.2.1 := by
  obtain ⟨tagPre, argPre, post, htag, trace, hp⟩ := hs
  have ht := trace_captures trace E (fun row hr => ha _ (List.of_mem_zip hr).1) hn
  have htag : (∀ s ∈ tagPre, Capture E s) ∧ E out.2.1 := by
    unfold DispatchTag at htag
    split at htag
    · obtain ⟨t, rfl, ht⟩ := htag
      refine ⟨fun s hs => ?_, ht ▸ hn t⟩
      cases List.mem_singleton.mp hs
      exact ⟨h, _, _, hh, .inl rfl⟩
    · obtain ⟨rfl, ht⟩ := htag
      exact ⟨by simp, ht ▸ hh⟩
  refine ⟨fun s hs => ?_, htag.2⟩
  rw [hp, List.append_assoc] at hs
  rcases List.mem_append.mp hs with hs | hs
  · exact htag.1 s hs
  · exact ht s hs

variable (C)

/-- The complete successful memory prefix, with and without arguments. -/
theorem memoryPrefix_out {sc : ElabScope} {h : RawExpr} {ty : String} {args : List RawExpr}
    {d : MemoryDispatchInput} (ho : Out sc (memoryDispatchPrefix C h ty args) d)
    (E : RawExpr → Prop) (hh : E h) (ha : ∀ a ∈ args, E a) (hn : ∀ z, E (.name z)) :
    (∀ s ∈ d.pre, Capture E s) ∧ E d.tag ∧ DispatchNames d.actuals ∧
      d.actuals.length = args.length ∧ Candidates C sc d.cands := by
  unfold memoryDispatchPrefix at ho
  split at ho
  · rename_i ps r hparts
    dsimp -zeta only at ho
    extract_lets taken cands finish at ho
    have hf (T : RawTy) (hr : Out sc (finish T) d) :
        (∀ s ∈ d.pre, Capture E s) ∧ E d.tag ∧ DispatchNames d.actuals ∧
          d.actuals.length = args.length ∧ Candidates C sc d.cands := by
      dsimp only [finish] at hr
      split at hr
      · rename_i hlen
        have hlen : ps.length = args.length := by simpa only [beq_iff_eq] using hlen
        simp only [pure_bind] at hr
        split at hr
        · exact (Out.not_throw hr).elim
        · obtain ⟨scope, hs, hr⟩ := hr.bind
          cases (show scope = sc by rcases hs with ⟨_, _, _, _, hs⟩; cases hs; rfl)
          obtain ⟨cs, hc, hr⟩ := hr.bind
          have hc : Candidates C sc cs := by
            have := out_forIn_prefix (sc := sc) (seen := [])
              (fun (seen : List ((Name × FunDecl) × Nat)) cs => cs.length ≤ seen.length ∧
                ∀ c ∈ cs, sc.funs.any (·.1 == c.1) = true) ?_
              ⟨Nat.le_refl _, by simp [cands]⟩ hc
            · simpa [Candidates] using this
            · rintro seen ⟨⟨g, d⟩, i⟩ cs r - hi hstep
              exact scan_step hi hstep
          split at hr
          · rename_i he
            obtain ⟨t, _, hr⟩ := hr.bind
            obtain ⟨dst, _, hr⟩ := hr.bind
            rw [Out.pure_value hr]
            refine ⟨fun s hs => ?_, hn _, (fun _ ha => nomatch ha),
              by rw [List.isEmpty_iff.mp he], hc⟩
            cases List.mem_singleton.mp hs
            exact ⟨h, _, _, hh, .inl rfl⟩
          · obtain ⟨cap, hcap, hr⟩ := hr.bind
            obtain ⟨dst, _, hr⟩ := hr.bind
            rw [Out.pure_value hr]
            have shape := dispatchCaptures_shape C sc h ty ps args cap hcap
            have hb := shape.bounds
            have hs := shape_captures shape E hh ha hn
            exact ⟨hs.1, hs.2, hb.1, by simpa [hlen] using hb.2.1, hc⟩
      · exact (Out.not_throw hr).elim
    repeat' first
      | exact hf _ ho
      | exact (Out.not_throw ho).elim
      | (simp only [pure_bind] at ho)
      | split at ho
  · exact (Out.not_throw ho).elim

end Solidity.ElabKnotLaws.CallArm
