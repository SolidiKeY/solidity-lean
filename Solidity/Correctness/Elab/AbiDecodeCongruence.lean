import Solidity.Correctness.Elab.Congruence

/-! Callback agreement for the unchanged ABI decoder. This is a helper
agreement, not elaborator totality. -/
namespace Solidity.ElabAgree

open Solidity Semantics

/-- Successful binds expose their preceding result at the same scope. -/
theorem Out.bind {α β : Type} {sc : ElabScope} {a : ElabM α} {f : α → ElabM β}
    {b : β} (h : Out sc (a >>= f) b) : ∃ x, Out sc a x ∧ Out sc (f x) b := by
  rcases h with ⟨st, m, st', m', h⟩
  change (do let ((x, s), n) ← a sc st m; f x sc s n) = .ok ((b, st'), m') at h
  cases he : a sc st m with
  | error e => simp only [he] at h; cases h
  | ok v =>
    rcases v with ⟨⟨x, s⟩, n⟩
    simp only [he] at h
    exact ⟨x, ⟨st, m, s, n, he⟩, ⟨s, n, st', m', h⟩⟩

/-- A pure stage can only emit its own value. -/
theorem Out.pure_value {α : Type} {sc : ElabScope} {a b : α}
    (h : Out sc (pure a) b) : b = a := by
  rcases h with ⟨_, _, _, _, h⟩
  cases h
  rfl

/-- Positional evidence for a decoder's unchanged list computations. -/
inductive AbiDecodePairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : AbiDecodePairs R [] []
  | cons {a b as bs} : R a b → AbiDecodePairs R as bs → AbiDecodePairs R (a :: as) (b :: bs)

/-- A successful list loop relates every input to its corresponding output. -/
theorem Out.mapM {α β : Type} {sc : ElabScope} (f : α → ElabM β)
    {xs : List α} {ys : List β} (h : Out sc (xs.mapM f) ys) :
    AbiDecodePairs (fun x y => Out sc (f x) y) xs ys := by
  induction xs generalizing ys with
  | nil => rcases h with ⟨_, _, _, _, h⟩; cases h; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := h.bind
    obtain ⟨ys', hys, h⟩ := h.bind
    rcases h with ⟨_, _, _, _, h⟩
    cases h
    exact .cons hy (ih hys)

/-- A decoded member's emitted statements, described without a second word
producer. Its read and value are those of the unchanged `abiDecodeAt`. -/
def AbiDecodeWord (d : ByteSrc) (k : AbiKind) (o : RawExpr)
    (put : RawExpr → RawStmt) (ss : List RawStmt) : Prop :=
  ∃ w reads v, abiDecodeAt k.tyName d w o = some (reads, v) ∧ ss = reads ++ [put v]

private theorem decode_call_name {f g : String} {as bs : List RawExpr}
    (h : RawExpr.call f as = .call g bs) : f = g := by
  cases h
  rfl

local macro "decode_ordinary" : tactic => `(tactic| (
  intro base o L he
  cases he <;> first
  | contradiction
  | exact (‹∀ (f base' : String) (o' L' : RawExpr),
      RawExpr.call sliceViewName [.name base,o,L] = .call f [.name base',o',L'] → False›
      sliceViewName base o L rfl)
  | exact (‹∀ (f base' : String) (o' L' : RawExpr),
      sliceViewName = f → base = base' → o = o' → L = L' → False›
      sliceViewName base o L rfl rfl rfl rfl)
  | (cases decode_call_name ‹RawExpr.call _ _ = RawExpr.call _ _›
     exact ‹¬(sliceViewName == sliceViewName) = true› rfl)))

/-- Only this exact view shape bypasses hoisting; malformed views do not. -/
def AbiDecodeOrdinary (b : RawExpr) : Prop :=
  ∀ base o L, b ≠ .call sliceViewName [.name base, o, L]

variable (C : Contract) [FreshNames]

/-- The decoder's byte source is either its exact view or the result of its
memory callback at the expression returned by hoisting. -/
inductive AbiDecodeSource (sc : ElabScope)
    (H : RawExpr → ElabM (SProg C × RawExpr))
    (M : RawExpr → ElabM (SProg C × String)) (b : RawExpr) : ByteSrc → Prop
  | view (base : String) (o L : RawExpr)
      (h : b = .call sliceViewName [.name base, o, L]) :
      AbiDecodeSource sc H M b
        (ByteSrc.mk base (match (generalizing := false) o with | .num 0 => none | o => some o) (some L))
  | memory (P Q : SProg C) (b' : RawExpr) (d : String) (hv : AbiDecodeOrdinary b)
      (hh : Out sc (H b) (P, b')) (hm : Out sc (M b') (Q, d)) :
      AbiDecodeSource sc H M b (d : ByteSrc)

/-- Statement callback inputs described by existing helper outputs, never by
another statement producer. Fresh spellings are parameters of these shapes. -/
inductive AbiDecodeStmts (sc : ElabScope) (Te : RawExpr) (d : ByteSrc)
    (i : Nat) (enough : RawStmt) : List RawStmt → Prop
  | enum (ty w x : String) (ms : List Name) (reads : List RawStmt) (v : RawExpr)
      (ht : Te = .name ty) (hd : dynBytesTy ty = false)
      (he : lookupBy ty C.enums = some ms) (hr : abiDecodeAt "uint8" d w (.num (32*i)) = some (reads,v)) :
      AbiDecodeStmts sc Te d i enough ([enough] ++ reads ++
        [.require (.binop .lt (.name w) (.num ms.length)), .decl (.named ty) x (some (.call ty [.name w]))])
  | value (ty w x : String) (reads : List RawStmt) (v : RawExpr)
      (ht : Te = .name ty) (hd : dynBytesTy ty = false) (he : lookupBy ty C.enums = none)
      (hk : (valueKind? ty).isSome = true) (hr : abiDecodeAt ty d w (.num (32*i)) = some (reads,v)) :
      AbiDecodeStmts sc Te d i enough ([enough] ++ reads ++ [.decl (.named ty) x (some v)])
  | nested (t : AbiTy) (T : RawTy) (x : String) (ss : List RawStmt)
      (hk : decodeKind? C Te = none) (ht : abiDecodeTy? C Te = some (t,T))
      (hb : (((abiEnumBelow? Te).map (·.2)).getD []).all (fun (k, _) => (t.valKeys "").contains k) = true)
      (hd : t.dynamic = false)
      (hr : Out sc (abiReadGen C d t T (.num (32*i)) (fun v => .declMemory T x (some v))
        (((abiEnumBelow? Te).map (·.2)).getD [])) ss) :
      AbiDecodeStmts sc Te d i enough ([enough] ++ ss)
  | nestedDyn (t : AbiTy) (T : RawTy) (x at0 : String) (s1 ss : List RawStmt) (off : RawExpr)
      (hk : decodeKind? C Te = none) (ht : abiDecodeTy? C Te = some (t,T))
      (hb : (((abiEnumBelow? Te).map (·.2)).getD []).all (fun (k, _) => (t.valKeys "").contains k) = true)
      (hd : t.dynamic = true) (hw : Out sc (abiWordAt d (.uint 256) (.num (32*i))) (s1,off))
      (hr : Out sc (abiReadGen C d t T (.name at0) (fun v => .declMemory T x (some v))
        (((abiEnumBelow? Te).map (·.2)).getD [])) ss) :
      AbiDecodeStmts sc Te d i enough ([enough] ++ (s1 ++ [.decl (.named "uint") at0 (some off)] ++ ss))
  | struct (st : String) (ty x : String) (reads : List (List RawStmt))
      (hk : decodeKind? C Te = some (.tuple st)) (ht : Te = .name ty)
      (hr : AbiDecodePairs (fun ((g,kk),j) r => AbiDecodeWord d kk (.num (32*(i+j)))
        (fun v => .assign (.field (.name x) g) v) r) ((AbiKind.ofStruct st).getD []).zipIdx reads) :
      AbiDecodeStmts sc Te d i enough ([enough, .declMemory (.named ty) x none] ++ reads.flatten)
  | fixed (kk : AbiKind) (m : Nat) (ty x : String) (len : RawExpr) (reads : List (List RawStmt))
      (hk : decodeKind? C Te = some (.fixed kk m)) (ht : Te = .index (.name ty) len)
      (hr : AbiDecodePairs (fun j r => AbiDecodeWord d kk (.num (32*(i+j)))
        (fun v => .assign (.index (.name x) (.num j)) v) r) (List.range m) reads) :
      AbiDecodeStmts sc Te d i enough ([enough, .declMemory (.fixed (.named ty) m) x none] ++ reads.flatten)
  | array (kk : AbiKind) (ty x o L j : String) (body : List RawStmt)
      (hk : decodeKind? C Te = some (.arr kk)) (ht : Te = .name ty)
      (hr : AbiDecodeWord d kk (.binop .add ((RawExpr.name o).addN 32) (.binop .mul (.name j) (.num 32)))
        (fun v => .assign (.index (.name x) (.name j)) v) body) :
      AbiDecodeStmts sc Te d i enough ([enough] ++ abiAssemble d o (.num (32*i)) 32 ++
        abiBounds d (.name o) (.num 32) ++ abiAssemble d L (.name o) 32 ++
        abiSeqBounds d 32 (.name L) ((RawExpr.name o).addN 32) ++ [
          .declMemory (.array (.named (ty.dropRight 2))) x (some (.newArr (.array (.named (ty.dropRight 2))) (.name L))),
          .decl (.named "uint") j (some (.num 0)),
          .whileLoop {} (.binop .lt (.name j) (.name L))
            (body ++ [.assign (.name j) (.binop .add (.name j) (.num 1))])])

/-- Decoder callbacks preserve the complete run, including failures and memo.
The memory callback receives the expression returned by the preceding hoist.
Statement and byte decoding callbacks run in the original scope. -/
theorem abiDecodeWith_agree_callbacks
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (hp : ∀ b ty, args = [b, ty] →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)])))
    (hh : ∀ b ty i n, args = [b, ty, .num i, .num n] → Agree sc (H b) (K b))
    (hm : ∀ a ty i n, args = [a, ty, .num i, .num n] →
      ∀ P b, Out sc (H a) (P, b) → Agree sc (M b) (N b))
    (hs : ∀ ss, Agree sc (S ss) (T ss))
    (hd : ∀ b ty i n, args = [b, .name ty, .num i, .num n] →
      ∀ d, Agree sc (D ty d (32 * i) n) (E ty d (32 * i) n)) :
    Agree sc (abiDecodeWith C H M S D f args)
      (abiDecodeWith C K N T E f args) := by
  unfold abiDecodeWith
  agree_run
  all_goals subst_vars
  all_goals first
    | exact hp _ _ ‹_›
    | exact hh _ _ _ _ ‹_›
    | exact hm _ _ _ _ ‹_› _ _ ‹_›
    | exact hs _
    | exact hd _ _ _ _ ‹_› _

/-- Internal byte sources are linked through the preceding callback outputs.
Statement agreement is still supplied independently of the generated list. -/
theorem abiDecodeWith_source_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f : String) (b Te : RawExpr) (i n : Nat)
    (hh : AbiDecodeOrdinary b → Agree sc (H b) (K b))
    (hm : AbiDecodeOrdinary b → ∀ P b', Out sc (H b) (P,b') → Agree sc (M b') (N b'))
    (hs : ∀ ss, Agree sc (S ss) (T ss))
    (hd : ∀ ty d, Te = .name ty → dynBytesTy ty = true →
      AbiDecodeSource C sc H M b d → Agree sc (D ty d (32*i) n) (E ty d (32*i) n)) :
    Agree sc (abiDecodeWith C H M S D f [b,Te,.num i,.num n])
      (abiDecodeWith C K N T E f [b,Te,.num i,.num n]) := by
  unfold abiDecodeWith
  agree_run
  all_goals first
    | exact hs _
    | (apply hh; decode_ordinary)
    | (apply hm _ _ _ ‹_›; decode_ordinary)
    | (apply hd _ _ rfl ‹_›
       have hsrc := ‹Out sc _ (_, _, _)›
       cases b <;> dsimp only at hsrc <;> try (split at hsrc)
       all_goals try (split at hsrc)
       all_goals first
         | (obtain ⟨⟨P,b'⟩, hp, hrest⟩ := hsrc.bind
            obtain ⟨⟨Q,d⟩, hq, hret⟩ := hrest.bind
            have e := congrArg (fun p : SProg C × SProg C × ByteSrc => p.2.2) hret.pure_value
            dsimp only at e
            rw [e]
            exact .memory P Q b' d (by decode_ordinary) hp hq)
         | (rename_i g base o L heq hcond
            have hfn : g = sliceViewName := by simpa only [beq_iff_eq] using hcond
            subst g
            have e := congrArg (fun p : SProg C × SProg C × ByteSrc => p.2.2) hsrc.pure_value
            dsimp only at e
            rw [e]
            exact .view base o L heq))

/-- An exact calldata slice of bytes/string bypasses hoist, memory and
statement callbacks. Only the byte decoder at this view and head slot matters. -/
theorem abiDecodeWith_slice_bytes_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (f base ty : String) (o L : RawExpr) (i n : Nat)
    (hf : f ≠ "abi.decode") (ht : dynBytesTy ty = true)
    (hd : Agree sc
      (D ty (ByteSrc.mk base (match o with | .num 0 => none | o => some o) (some L)) (32 * i) n)
      (E ty (ByteSrc.mk base (match o with | .num 0 => none | o => some o) (some L)) (32 * i) n)) :
    Agree sc
      (abiDecodeWith C H M S D f [.call sliceViewName [.name base, o, L], .name ty, .num i, .num n])
      (abiDecodeWith C K N T E f [.call sliceViewName [.name base, o, L], .name ty, .num i, .num n]) := by
  have hfb : (f == "abi.decode") = false := by
    change decide (f = "abi.decode") = false
    exact decide_eq_false hf
  have hsv : (sliceViewName == sliceViewName) = true := rfl
  unfold abiDecodeWith
  simp only [hfb, Bool.false_eq_true, ↓reduceIte, ht, hsv, pure_bind]
  exact agree_bind hd (fun _ _ => agree_refl _ _)

/-- The public rewrite calls only the synthesized internal decoder request;
its malformed tuple refusal needs no callback agreement. -/
theorem abiDecodeWith_public_agree
    (H K : RawExpr → ElabM (SProg C × RawExpr))
    (M N : RawExpr → ElabM (SProg C × String))
    (S T : List RawStmt → ElabM (SProg C))
    (D E : String → ByteSrc → Nat → Nat → ElabM (SProg C × String))
    (sc : ElabScope) (b ty : RawExpr)
    (h : (ty matches .tuple _) = false →
      Agree sc (H (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))
        (K (.call abiDecodeName [b, ty, .num 0, .num (decodeHeadWords C ty)]))) :
    Agree sc (abiDecodeWith C H M S D "abi.decode" [b, ty])
      (abiDecodeWith C K N T E "abi.decode" [b, ty]) := by
  rw [ElabControlProof.decode_front_eq, ElabControlProof.decode_front_eq]
  cases ty <;> first | exact agree_refl _ _ | exact h rfl

end Solidity.ElabAgree
