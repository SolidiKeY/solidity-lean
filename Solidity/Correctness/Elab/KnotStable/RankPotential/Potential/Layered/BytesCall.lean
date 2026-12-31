import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Bytes

/-! Every successful `bytesPure` result satisfies `Pass C 3` (`bytesPure_pass`).
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N : Nat}

local macro "solve_call_layers " f:term : tactic => `(tactic|
  cases c : castName $f <;> cases d : hashName $f <;>
    simp only [c, d, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, if_false,
      if_true] at * <;>
    (simp only [gate]; repeat' split) <;> omega)

local macro "pass_on_success " next:term:max " at " h:ident : tactic => `(tactic|
  repeat' first
    | exact $next PUnit.unit $h
    | simp only [pure_bind] at $h:ident
    | split at $h:ident
    | cases $h:ident)

/-- The arguments of a call, converted: factor 3, and 2 more. -/
private def Nears (C : Contract) (as bs : List RawExpr) : Prop :=
  nests bs ≤ nests as ∧ bs.length ≤ as.length ∧ codecs bs ≤ codecs as ∧
    ∀ N, nests as ≤ N → layers C N bs ≤ 3 * layers C N as + 2

private theorem Nears.cons {a b : RawExpr} {as bs : List RawExpr} (h : Near C a b)
    (t : Nears C as bs) : Nears C (a :: as) (b :: bs) := by
  obtain ⟨n, l, k, w⟩ := t
  refine ⟨?_, by simp only [List.length_cons]; omega, ?_, fun N low => ?_⟩
  · have := (h.at (Nat.le_refl _)).1
    simp only [nests]; omega
  · have := h.1
    simp only [codecs_eqs]; omega
  · simp only [nests, layers] at *
    have := (h.at (N := N) (by omega)).2
    have := w N (by omega)
    omega

private theorem Nears.of {as bs : List RawExpr} (h : Args C 3 as bs) : Nears C as bs :=
  ⟨h.1, Nat.le_of_eq h.2.1, h.2.2.1, fun N low => Nat.le_add_right_of_le (h.2.2.2 N low)⟩

private theorem Nears.call {as bs : List RawExpr} (h : Nears C as bs) (f : String) :
    Pass C 3 (.call f as) (.call f bs) := by
  obtain ⟨n, l, k, w⟩ := h
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  have := seat_pos C f as.length
  have := seat_mono C f l
  simp only [nest, layer] at *
  have := w N (by omega)
  solve_call_layers f

/-- Arguments converted to the parameters' `bytesN` types. -/
private theorem converted_near [FreshNames] {α : Type} {Γ : ECtx} (width : α → Option Nat) :
    ∀ (ps : List α) (as outs converted : List RawExpr),
      (∀ a ∈ as, ∀ b, bytesPure C Γ a = .ok b → Pass C 3 a b) → as.mapM (bytesPure C Γ) = .ok outs →
      ((ps.zip as).zip outs).mapM (fun x => toBytesAt? C Γ (width x.1.1) x.1.2 x.2) = .ok converted →
      Nears C as converted
  | [], as, outs, converted, _, _, h => by
    cases h; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | _ :: _, [], outs, converted, _, _, h => by
    cases h; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | p :: ps, a :: as, outs, converted, ih, hs, h => by
    rw [List.mapM_cons] at hs
    obtain ⟨b, hb, hs⟩ := bind_ok hs
    obtain ⟨bs, hbs, hs⟩ := bind_ok hs
    cases hs
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := bind_ok h
    obtain ⟨cs, hcs, h⟩ := bind_ok h
    cases h
    exact .cons (toBytesAt_near (ih a List.mem_cons_self b hb) hc)
      (converted_near width ps as bs cs (fun x hx => ih x (List.mem_cons_of_mem _ hx)) hbs hcs)

private theorem marked_nests (mark : RawExpr → RawExpr → RawExpr)
    (hm : ∀ o a, nest (mark o a) = nest a ∧ codec (mark o a) = codec a) (as outs : List RawExpr) :
    nests ((as.zip outs).map fun x => match x.1, x.2 with
      | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun (o, a) => mark o a)
      | _, _ => mark x.1 x.2) ≤ nests outs ∧
    codecs ((as.zip outs).map fun x => match x.1, x.2 with
      | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun (o, a) => mark o a)
      | _, _ => mark x.1 x.2) ≤ codecs outs := by
  let marked : List RawExpr := (as.zip outs).map fun x => match x.1, x.2 with
    | .tuple os, .tuple vs => .tuple ((os.zip vs).map fun (o, a) => mark o a)
    | _, _ => mark x.1 x.2
  change nests marked ≤ nests outs ∧ codecs marked ≤ codecs outs
  have bound (a : RawExpr) (ha : a ∈ marked) : nest a ≤ nests outs ∧ codec a ≤ codecs outs := by
    obtain ⟨⟨o, v⟩, mem, rfl⟩ := List.mem_map.mp ha
    have vn := nests_le.mp (Nat.le_refl _) v (List.of_mem_zip mem).2
    have vc := codecs_le.mp (Nat.le_refl _) v (List.of_mem_zip mem).2
    dsimp only
    split
    · rename_i os vs
      simp only [codec_eqs] at vc
      simp only [nest, codec_eqs]
      have item (a : RawExpr) (ha : a ∈ (os.zip vs).map fun (o, v) => mark o v) :
          nest a ≤ nests vs ∧ codec a ≤ codecs vs := by
        obtain ⟨⟨o, v⟩, mem, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hn, hc⟩ := hm o v
        have member := (List.of_mem_zip mem).2
        rw [hn, hc]
        exact ⟨nests_le.mp (Nat.le_refl _) v member, codecs_le.mp (Nat.le_refl _) v member⟩
      exact ⟨Nat.le_trans (nests_le.mpr fun a ha => (item a ha).1) vn,
        Nat.le_trans (codecs_le.mpr fun a ha => (item a ha).2) vc⟩
    · obtain ⟨hn, hc⟩ := hm o v
      rw [hn, hc]
      exact ⟨vn, vc⟩
  exact ⟨nests_le.mpr fun a ha => (bound a ha).1, codecs_le.mpr fun a ha => (bound a ha).2⟩

/-- A conversion `bytesN(o)`, of any of its results. -/
private theorem fixed_pass {f : String} {n : Nat} (ty : bytesTy? f = some n) {o a : RawExpr}
    (h : Pass C 3 o a) (k : Nat) :
    Pass C 3 (.call f [o]) a ∧ (∀ m, Pass C 3 (.call f [o]) (widenBytes m n a)) ∧
    Pass C 3 (.call f [o]) (.call (tyName .uint (8 * n)) [.binop .shr a (.num k)]) ∧
    Pass C 3 (.call f [o]) (.call (tyName .uint (8 * n)) [a]) ∧
    Pass C 3 (.call f [o]) (.call ("#bytesPrefix" ++ toString n) [.call "bytes" [a]]) := by
  have own : codecRank f = 0 := Decidable.byContradiction fun e => by
    rw [(codec_untyped e).1] at ty; cases ty
  have hash : hashName f = true := by rw [hashName, own, ty]; simp
  have cast := cast_width .uint (.inr rfl) (8 * n)
  have dyn : castName "bytes" = true := by decide +kernel
  have cut := prefix_hash n
  have plain := bytes_plain ty
  refine ⟨?_, fun m => ?_, ?_, ?_, ?_⟩ <;>
    (have := h.codecs_le
     refine .of (by simp only [widenBytes, codec_eqs, codecs_eqs, opRank, Ranks.free own, cast_rank cast, cast_rank dyn,
       hash_rank cut]; omega) fun N low => ?_
     have := layer_facts C N a
     simp only [widenBytes, nest, nests, layer, layers, hash, plain, cast, dyn, cut, outer, Bool.or_true, Bool.true_or,
       Bool.false_eq_true, if_false, if_true, Nat.max_zero, Nat.zero_add] at *
     have := h.at (N := N) (by omega)
     cases c : castName ("#bytesPrefix" ++ toString n) <;>
       simp only [gate, Bool.false_eq_true, if_false, if_true] <;> repeat' split
     all_goals omega)

/-- A byte prefix of a prepared statement is kept, and its operand marked again. -/
private theorem prefix_pass {f : String} (cut : f.startsWith "#bytesPrefix" = true)
    {w v b : RawExpr} (hw : nest v = nest w ∧ codec v ≤ codec w ∧ ∀ N, layer C N v ≤ layer C N w)
    (h : Pass C 3 v b) : Pass C 3 (.call f [w]) (.call f [.call "bytes" [b]]) := by
  have hash := prefix_hash_of cut
  have dyn : castName "bytes" = true := by decide +kernel
  have := h.codecs_le
  refine .of (by simp only [codec_eqs, codecs_eqs, cast_rank dyn]; omega) fun N low => ?_
  have := layer_facts C N b
  have := hw.2.2 N
  simp only [nest, nests, layer, layers, hash, dyn, Bool.or_true, Bool.true_or, if_true, Nat.max_zero,
    Nat.zero_add] at *
  have := h.at (N := N) (by omega)
  cases c : castName f <;>
    simp only [gate, Bool.false_eq_true, if_false, if_true] <;> repeat' split
  all_goals omega

private theorem call_bytes_pass [FreshNames] (C : Contract) (Γ : ECtx) (f : String)
    (args : List RawExpr) (out : RawExpr) (hf : f ≠ "#array")
    (ih : ∀ a, a.nodes < (RawExpr.call f args).nodes → ∀ b,
      bytesPure C Γ a = .ok b → Pass C 3 a b)
    (h : bytesPure C Γ (.call f args) = .ok out) : Pass C 3 (.call f args) out := by
  have hargs (a : RawExpr) (ha : a ∈ args) := ih a (by
    have := RawExpr.nodes_lt_of_mem ha
    simp only [RawExpr.nodes]
    omega)
  rw [bytesPure_call C Γ f args hf] at h
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep at h
  have hbody (u : PUnit) (hh : body u = .ok out) : Pass C 3 (.call f args) out := by
    dsimp -zeta only [body] at hh
    obtain ⟨outs, hs, htail⟩ := bind_ok hh
    have l : Args C 3 args outs := pass_list args outs hargs hs
    extract_lets user abi dyn at htail
    have hplain : Pass C 3 (.call f args) (.call f outs) := l.call (by decide) f
    have huser (u : PUnit) (hu : user u = .ok out) : Pass C 3 (.call f args) out := by
      dsimp -zeta only [user] at hu
      split at hu
      · rename_i d hd
        extract_lets convert at hu
        split at hu
        · cases hu; exact hplain
        · simp only [pure_bind] at hu
          dsimp only [convert] at hu
          obtain ⟨converted, hc, hu⟩ := bind_ok hu
          cases hu
          exact (converted_near (fun p => lookupBy (p.1 ++ "#bytes") d.widths) d.params args outs
            converted hargs hs hc).call f
      · cases hu; exact hplain
    have habi (u : PUnit) (hb : abi u = .ok out) : Pass C 3 (.call f args) out := by
      dsimp -zeta only [abi] at hb
      split at hb
      · rename_i enc
        have hm (a b : RawExpr) : nest (mark a b) = nest b ∧ codec (mark a b) = codec b := by
          dsimp only [mark]
          split
          · simp only [nest, nests, codec_eqs, codecs_eqs, cast_rank (mark_cast _), mark_cast, Bool.true_or,
              if_true]; omega
          · exact ⟨rfl, rfl⟩
        have name : encodeBuiltin f = true := by
          simp only [Bool.and_eq_true] at enc
          exact enc.1
        cases hb
        exact (encoder_pass name ⟨Nat.le_trans (marked_nests mark hm args outs).1 l.1,
          Nat.le_trans (marked_nests mark hm args outs).2 l.2.2.1⟩).mono (by decide)
      · simp only [pure_bind] at hb
        exact huser PUnit.unit hb
    have hdyn (u : PUnit) (hd : dyn u = .ok out) : Pass C 3 (.call f args) out := by
      dsimp -zeta only [dyn] at hd
      split at hd
      · split at hd
        · cases hd
          obtain ⟨a, rfl⟩ : ∃ a, args = [a] := by
            have := l.2.1
            match args, this with
            | [a], _ => exact ⟨a, rfl⟩
          have := l.2.2.1
          refine .of (by simp only [codec_eqs, codecs_eqs] at *; omega) fun N low => ?_
          have := l.1
          have := seat_pos C f 1
          have := layer_facts C N out
          simp only [nest, nests, layer, layers, Nat.max_zero, List.length_cons, List.length_nil] at *
          have := l.2.2.2 N (by simp only [nests]; omega)
          simp only [layers, Nat.max_zero] at this
          solve_call_layers f
        · cases hd
      · simp only [pure_bind] at hd
        exact habi PUnit.unit hd
    split at htail
    · rename_i n ty
      split at htail
      · rename_i o a heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have one : Pass C 3 o a := by
          rw [List.mapM_cons] at hs
          obtain ⟨b, hb, hs⟩ := bind_ok hs
          cases hs
          exact hargs o List.mem_cons_self a hb
        have fixed (k : Nat) := fixed_pass ty one k
        extract_lets cast dynamic at htail
        have hcast (u : PUnit) (hc : cast u = .ok out) : Pass C 3 (.call f [o]) out := by
          dsimp only [cast] at hc
          split at hc
          · split at hc
            · cases hc; exact (fixed 0).1
            · split at hc
              · cases hc; exact (fixed 0).2.1 _
              · cases hc; exact (fixed _).2.2.1
          · cases hc; exact (fixed 0).2.2.2.1
        have hdynamic (u : PUnit) (hd : dynamic u = .ok out) : Pass C 3 (.call f [o]) out := by
          dsimp -zeta only [dynamic] at hd
          split at hd
          · cases hd; exact (fixed 0).2.2.2.2
          · simp only [pure_bind] at hd
            exact hcast PUnit.unit hd
        split at htail
        · obtain ⟨k, _, hk⟩ := bind_ok htail
          cases hk
          exact (num_pass _ _).mono (by decide)
        · simp only [pure_bind] at htail
          exact hdynamic PUnit.unit htail
      · cases htail
    · simp only [pure_bind] at htail
      exact hdyn PUnit.unit htail
  have herc (u : PUnit) (he : erc u = .ok out) : Pass C 3 (.call f args) out := by
    dsimp -zeta only [erc] at he
    pass_on_success hbody at he
  have hbytes (u : PUnit) (he : bytes u = .ok out) : Pass C 3 (.call f args) out := by
    dsimp -zeta only [bytes] at he
    pass_on_success herc at he
  have hstrings (u : PUnit) (he : strings u = .ok out) : Pass C 3 (.call f args) out := by
    dsimp -zeta only [strings] at he
    pass_on_success hbytes at he
  split at h
  · rename_i cut
    have cut : f.startsWith "#bytesPrefix" = true := by
      simp only [Bool.and_eq_true] at cut; exact cut.1
    have dyn : castName "bytes" = true := by decide +kernel
    have hprefix (u : PUnit) (hp : prefixStep u = .ok out) : Pass C 3 (.call f args) out := by
      dsimp -zeta only [prefixStep] at hp
      split at hp
      · extract_lets go at hp
        split at hp
        · simp only [pure_bind] at hp
          dsimp only [go] at hp
          split at hp <;> obtain ⟨b, eb, hb⟩ := bind_ok hp
          all_goals
            dsimp only [rebuild] at hb
            cases hb
            refine prefix_pass cut ?_ (ih _ ?_ b eb)
          · refine ⟨by simp only [nest, nests, dyn, Bool.true_or, if_true]; omega,
              by simp only [codec_eqs, codecs_eqs]; omega, fun N => ?_⟩
            simp only [layer, layers, nests, dyn, Bool.true_or, if_true, gate, Nat.max_zero, Nat.zero_add]
            split
            · rw [layer_low (by assumption)]; exact Nat.le_refl _
            · omega
          · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
          · exact ⟨rfl, Nat.le_refl _, fun _ => Nat.le_refl _⟩
          · simp only [RawExpr.nodes, RawExpr.nodesList]; omega
        · cases hp
      · cases hp
    split at h
    · split at h
      · simp only [pure_bind] at h
        exact hprefix PUnit.unit h
      · cases h
    · cases h
  · simp only [pure_bind] at h
    exact hstrings PUnit.unit h

/-- Successful byte-string preprocessing satisfies `Pass C 3` at the cutoffs in `Pass`. -/
theorem bytesPure_pass [FreshNames] (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (h : bytesPure C Γ e = .ok out) : Pass C 3 e out := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : bytesPure C Γ a = .ok b) :=
    bytesPure_pass C Γ a b hb
  have hP : 1 ≤ 3 := by decide
  cases e
  case num | name | bool | env =>
    obtain ⟨hnum, hname, hbool, henv⟩ := bytesPure_other C Γ
    simp only [hnum, hname, hbool, henv] at h
    cases h; exact (Pass.refl _).mono hP
  case call f args =>
    by_cases hf : f = "#array"
    · subst hf
      rw [bytesPure_call_array] at h; cases h; exact (Pass.refl _).mono hP
    · exact call_bytes_pass C Γ f args out hf ih h
  case index a b =>
    exact index_pass Γ a b out (fun a' => ih a (by simp only [RawExpr.nodes]; omega) a')
      (fun b' => ih b (by simp only [RawExpr.nodes]; omega) b') h
  case field a m =>
    have ha := ih a (by simp only [RawExpr.nodes]; omega)
    by_cases hm : m = "length"
    · subst hm
      rw [bytesPure_field_length] at h
      extract_lets go at h
      have hgo (u : PUnit) (h : go u = .ok out) : Pass C 3 (.field a "length") out := by
        dsimp only [go] at h
        obtain ⟨a', ea, h⟩ := bind_ok h
        cases h
        exact (ha a' ea).field hP _
      split at h
      · split at h
        · cases h
        · cases h; exact (num_pass _ _).mono hP
      · simp only [pure_bind] at h
        exact hgo PUnit.unit h
    · rw [bytesPure_field C Γ a m hm] at h
      obtain ⟨a', ea, h⟩ := bind_ok h
      cases h
      exact (ha a' ea).field hP m
  case binop op a b =>
    rw [bytesPure_binop] at h
    obtain ⟨a', ea, h⟩ := bind_ok h
    obtain ⟨b', eb, h⟩ := bind_ok h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ea
    have hb := ih b (by simp only [RawExpr.nodes]; omega) b' eb
    have plain (h : (pure (.binop op a' b') : Except String RawExpr) = .ok out) :
        Pass C 3 (.binop op a b) out := by
      cases h
      refine ha.binop hP hb op ?_
      rintro k rfl
      rw [(bytesPure_other C Γ).1] at eb; cases eb; rfl
    cases op <;> simp only [Bool.false_eq_true, if_false, if_true, pure_bind] at h <;> first
      | exact plain h
      | (obtain ⟨a'', ha', h⟩ := bind_ok h
         obtain ⟨b'', hb', h⟩ := bind_ok h
         cases h
         exact near_binop (toBytesAt_near ha ha') (toBytesAt_near hb hb') _ fun _ => rfl)
  case unop op a =>
    rw [bytesPure_unop] at h
    obtain ⟨a', ea, h⟩ := bind_ok h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ea
    have flip (k : Nat) : Pass C 3 (.unop op a) (.binop .subW (.num k) a') := by
      refine .of (by have := ha.codecs_le; simp only [codec_eqs, opRank]; omega) fun N low => ?_
      have := layer_facts C N a'
      simp only [nest, layer, outer, Bool.false_eq_true, if_false] at *
      have := ha.at (N := N) low
      simp only [gate]; repeat' split
      all_goals omega
    split at h
    · split at h
      · cases h; exact flip _
      · cases h; exact ha.unop hP op
    · cases h; exact ha.unop hP op
  case ternary c a b =>
    rw [bytesPure_ternary] at h
    obtain ⟨c', ec, h⟩ := bind_ok h
    obtain ⟨a', ea, h⟩ := bind_ok h
    obtain ⟨a'', ea', h⟩ := bind_ok h
    obtain ⟨b', eb, h⟩ := bind_ok h
    obtain ⟨b'', eb', h⟩ := bind_ok h
    cases h
    exact near_ternary (ih c (by simp only [RawExpr.nodes]; omega) c' ec)
      (toBytesAt_near (ih a (by simp only [RawExpr.nodes]; omega) a' ea) ea')
      (toBytesAt_near (ih b (by simp only [RawExpr.nodes]; omega) b' eb) eb')
  case assign l r | opAssign op l r =>
    first | rw [bytesPure_assign] at h | rw [bytesPure_opAssign] at h
    obtain ⟨l', el, h⟩ := bind_ok h
    obtain ⟨r', er, h⟩ := bind_ok h
    obtain ⟨r'', er', h⟩ := bind_ok h
    cases h
    have hl := ih l (by simp only [RawExpr.nodes]; omega) l' el
    have hr := toBytesAt_near (ih r (by simp only [RawExpr.nodes]; omega) r' er) er'
    first | exact near_assign hl hr | exact near_opAssign hl hr _
  case named f ns args | tuple args =>
    first | rw [bytesPure_named] at h | rw [bytesPure_tuple] at h
    obtain ⟨outs, mapped, eq⟩ := bind_ok h
    have smaller (a : RawExpr) (ha : a ∈ args) := RawExpr.nodes_lt_of_mem ha
    have converted : Args C 3 args outs :=
      pass_list args outs (fun a ha => ih a (by have := smaller a ha; simp only [RawExpr.nodes]; omega)) mapped
    cases eq
    first | exact converted.named hP _ _ | exact converted.tuple hP
  case incDec op a | newArr T a =>
    first | rw [bytesPure_incDec] at h | rw [bytesPure_newArr] at h
    obtain ⟨a', ea, h⟩ := bind_ok h
    cases h
    have ha := ih a (by simp only [RawExpr.nodes]; omega) a' ea
    first | exact ha.incDec hP _ | exact ha.newArr hP _
  case modular op a b k =>
    rw [bytesPure_modular] at h
    obtain ⟨a', ea, h⟩ := bind_ok h
    obtain ⟨b', eb, h⟩ := bind_ok h
    obtain ⟨k', ek, h⟩ := bind_ok h
    cases h
    exact (ih a (by simp only [RawExpr.nodes]; omega) a' ea).modular hP
      (ih b (by simp only [RawExpr.nodes]; omega) b' eb) (ih k (by simp only [RawExpr.nodes]; omega) k' ek) _
termination_by e.nodes

end Solidity.ElabKnotLaws.RankPotential
