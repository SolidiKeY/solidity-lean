import Solidity.Source.Typing


namespace Solidity.Source

abbrev Inferred (Γ : Ctx) (e : Syn .expr) := (τ : STy) × Typed Γ e τ

def STy.isMapping (τ : STy) : Bool := τ matches .mapping _ _

def STy.isPayableArg (σ : STy) : Bool :=
  match σ with | .address _ => true | .contract _ => true | _ => false

def STy.convLoc (σ : STy) : DataLoc :=
  match σ with | .bytes l => l | .string l => l | _ => .memory

def tryConst (Γ : Ctx) (e : Syn .expr) : Option (Inferred Γ e) :=
  match hc : e.const, ha : e.isAddressLit, hx : e.hexLen? with
  | Option.some _, false, Option.none => Option.some ⟨_, .const hc ha hx⟩
  | _, _, _ => Option.none

def inferBin (Γ : Ctx) (e a b : Syn .expr) (k : BinKind) (hb : e.binOp? = Option.some (k, a, b))
    (ra : Option (Inferred Γ a)) (rb : Option (Inferred Γ b)) : Option (Inferred Γ e) :=
  match k, hb, a.const, b.const with
  | .order, hb, Option.some _, Option.some _ =>
    match hqa : a.const, hqb : b.const with
    | Option.some _, Option.some _ => Option.some ⟨.bool, .compareConst hb (Or.inl rfl) hqa hqb⟩
    | _, _ => Option.none
  | .eq, hb, Option.some _, Option.some _ =>
    match hqa : a.const, hqb : b.const with
    | Option.some _, Option.some _ => Option.some ⟨.bool, .compareConst hb (Or.inr rfl) hqa hqb⟩
    | _, _ => Option.none
  | k, hb, _, _ =>
    match ra, rb with
    | Option.some ⟨τa, da⟩, Option.some ⟨τb, db⟩ =>
      match k, hb with
      | .arith, hb =>
        match hc : STy.common? Γ.isBase Γ.mapFree τa τb with
        | Option.some τ =>
          if hn : τ.isNumeric = true then
            if hz : (e.isDivMod && τb.isZeroConst) = false then
              Option.some ⟨τ, .arith hb da db hc hn hz⟩
            else Option.none
          else Option.none
        | Option.none => Option.none
      | .bit, hb =>
        match hc : STy.common? Γ.isBase Γ.mapFree τa τb with
        | Option.some τ =>
          if hn : τ.isBits = true then Option.some ⟨τ, .bit hb da db hc hn⟩ else Option.none
        | Option.none => Option.none
      | .shift, hb =>
        if h1 : τa.shiftTy.isBits = true then
          if h2 : τb.isAmount = true then
            if h3 : (a.const.isSome && b.const.isSome) = false then
              Option.some ⟨_, .shift hb da db h1 h2 h3⟩
            else Option.none
          else Option.none
        else Option.none
      | .exp, hb =>
        if h1 : τa.shiftTy.isInt = true then
          if h2 : τb.isAmount = true then
            if h3 : (a.const.isSome && b.const.isSome) = false then
              Option.some ⟨_, .exp hb da db h1 h2 h3⟩
            else Option.none
          else Option.none
        else Option.none
      | .order, hb =>
        match hc : STy.common? Γ.isBase Γ.mapFree τa τb with
        | Option.some τ =>
          if hn : τ.isOrdered = true then Option.some ⟨.bool, .order hb da db hc hn⟩ else Option.none
        | Option.none => Option.none
      | .eq, hb =>
        match hc : STy.common? Γ.isBase Γ.mapFree τa τb with
        | Option.some τ =>
          if hn : τ.hasEq = true then Option.some ⟨.bool, .eq hb da db hc hn⟩ else Option.none
        | Option.none => Option.none
      | .logic, hb =>
        match τa, da, τb, db with
        | .bool, da, .bool, db => Option.some ⟨.bool, .logic hb da db⟩
        | _, _, _, _ => Option.none
    | _, _ => Option.none

def tryMagic (Γ : Ctx) (g m : String) : Option (Inferred Γ (.member (.ident g) m)) :=
  match hr : Γ.resolve g with
  | Option.some (.builtin b) =>
    match hs : b.memberStatus m, ht : b.memberTy m with
    | Option.some (.admitted _), Option.some τ =>
      if hv : (b == .msg && m == "value" && !Γ.msgValue) = false then
        Option.some ⟨τ, .magic hr hs ht hv⟩
      else Option.none
    | _, _ => Option.none
  | _ => Option.none

def inferCall (Γ : Ctx) (f : String) (args : Syn (.list .expr)) (σs : List STy)
    (da : TypedArgs Γ args σs) : Option (Inferred Γ (.call (.ident f) (.positional args))) :=
  match hf : (Γ.functions f).filter (fun d' => match d'.fnSig Γ.env with
      | Option.some (ps', _) => argsFit Γ.isBase Γ.mapFree σs ps'
      | Option.none => false) with
  | [d] =>
    match hs : d.fnSig Γ.env with
    | Option.some (_, _) => Option.some ⟨_, .callInternal da hf hs⟩
    | Option.none => Option.none
  | _ => Option.none

def inferDecode (Γ : Ctx) (g : String) (x ts : Syn .expr) (rx : Unit → Option (Inferred Γ x)) :
    Option (Inferred Γ (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil))))) :=
  match hr : Γ.resolve g with
  | Option.some (.builtin .abi) =>
    match rx () with
    | Option.some ⟨σ, dx⟩ =>
      if hs : σ.decodeSrc = true then
        match hd : Γ.decodeTys ts with
        | Option.some τs =>
          if hok : τs.all (STy.decodable Γ.env) = true then Option.some ⟨_, .abiDecode hr dx hs hd hok⟩
          else Option.none
        | Option.none => Option.none
      else Option.none
    | Option.none => Option.none
  | _ => Option.none

/-- The conversion branch of `f(args)`: `T(x)` for a user type `T`, else `k`. Named
definitions so proofs can rewrite it without naming a compiler-generated matcher. -/
def inferConvAt (Γ : Ctx) (f : String) (args : Syn (.list .expr)) (σs : List STy) (da : TypedArgs Γ args σs)
    (k : Unit → Option (Inferred Γ (.call (.ident f) (.positional args)))) :
    (o : Option STy) → Γ.convTarget f = o → Option (Inferred Γ (.call (.ident f) (.positional args)))
  | Option.some τ, hct =>
    match args, σs, da with
    | .cons _ .nil, [σ], .cons dx .nil =>
      if he : σ.explicit Γ.isBase Γ.mapFree τ = true then pure ⟨τ, .convUser hct dx he⟩ else Option.none
    | _, _, _ => k ()
  | Option.none, _ => k ()

def inferConv (Γ : Ctx) (f : String) (args : Syn (.list .expr)) (σs : List STy) (da : TypedArgs Γ args σs)
    (k : Unit → Option (Inferred Γ (.call (.ident f) (.positional args)))) :
    Option (Inferred Γ (.call (.ident f) (.positional args))) :=
  inferConvAt Γ f args σs da k (Γ.convTarget f) rfl

theorem inferConvAt_none {Γ : Ctx} {f : String} {args : Syn (.list .expr)} {σs : List STy}
    {da : TypedArgs Γ args σs} {k : Unit → Option (Inferred Γ (.call (.ident f) (.positional args)))} :
    ∀ (o : Option STy) (e : Γ.convTarget f = o), o = Option.none → inferConvAt Γ f args σs da k o e = k ()
  | _, _, rfl => rfl

theorem inferConv_none {Γ : Ctx} {f : String} {args : Syn (.list .expr)} {σs : List STy}
    {da : TypedArgs Γ args σs} {k : Unit → Option (Inferred Γ (.call (.ident f) (.positional args)))}
    (h : Γ.convTarget f = Option.none) : inferConv Γ f args σs da k = k () :=
  inferConvAt_none _ rfl h

theorem inferConvAt_some {Γ : Ctx} {f : String} {a : Syn .expr} {σ τ : STy} {dx : Typed Γ a σ}
    {k : Unit → Option (Inferred Γ (.call (.ident f) (.positional (.cons a .nil))))} :
    ∀ (o : Option STy) (e : Γ.convTarget f = o) (h : o = Option.some τ),
      inferConvAt Γ f (.cons a .nil) [σ] (.cons dx .nil) k o e =
        if he : σ.explicit Γ.isBase Γ.mapFree τ = true then pure ⟨τ, .convUser (e.trans h) dx he⟩
        else Option.none
  | _, _, rfl => rfl

theorem inferConv_some {Γ : Ctx} {f : String} {a : Syn .expr} {σ τ : STy} {dx : Typed Γ a σ}
    {k : Unit → Option (Inferred Γ (.call (.ident f) (.positional (.cons a .nil))))}
    (h : Γ.convTarget f = Option.some τ) :
    inferConv Γ f (.cons a .nil) [σ] (.cons dx .nil) k =
      if he : σ.explicit Γ.isBase Γ.mapFree τ = true then pure ⟨τ, .convUser h dx he⟩ else Option.none :=
  inferConvAt_some _ rfl h

mutual

def Typed.inferN (n : Nat) (Γ : Ctx) (e : Syn .expr) : Option (Inferred Γ e) :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  (tryConst Γ e).orElse fun _ =>
  match e with
  | .lit (.num n) =>
    match hx : (Syn.lit (.num n) : Syn .expr).hexLen? with
    | Option.some _ => Option.some ⟨_, .litBytes hx⟩
    | Option.none =>
      match n with
      | .hex ds true => if h : ds.length = 40 then Option.some ⟨_, .litAddress h⟩ else Option.none
      | _ => Option.none
  | .lit (.bool b) => Option.some ⟨_, .bool b⟩
  | .lit (.str bs) => Option.some ⟨_, .str bs⟩
  | .lit (.hexStr bs) => Option.some ⟨_, .hexStr bs⟩
  | .lit (.unicodeStr bs) => Option.some ⟨_, .unicodeStr bs⟩
  | .ident x =>
    match hr : Γ.resolve x with
    | Option.some (.loc i) =>
      match ht : Γ.tys[i]? with
      | Option.some τ => Option.some ⟨τ, .loc hr ht⟩
      | Option.none => Option.none
    | Option.some (.decls [d]) =>
      match hv : d.varTy Γ.env with
      | Option.some τ => Option.some ⟨τ, .state hr hv⟩
      | Option.none => Option.none
    | Option.some (.builtin .this) =>
      if hx : x = "this" then
        match hs : Γ.scope with
        | Option.some c => Option.some ⟨.contract ⟨Option.none, c⟩, by subst hx; exact .this hr hs⟩
        | Option.none => Option.none
      else Option.none
    | _ => Option.none
  | .tuple (.some a) .nil => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ a
    pure ⟨τ, .paren d⟩
  | .tuple (.some a) s => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ a
    let ⟨τs, ds⟩ ← TypedSlots.inferN n Γ s
    match τs, ds with
    | [], _ => Option.none
    | σ :: σs, ds => pure ⟨_, .tuple d ds (List.cons_ne_nil σ σs)⟩
  | .unaryPrefix .neg a => do
    match ← Typed.inferN n Γ a with
    | ⟨.int t, d⟩ => if h : t.signed = true then pure ⟨_, .neg d h⟩ else Option.none
    | ⟨.fixed _, d⟩ => pure ⟨_, .negFixed d⟩
    | _ => Option.none
  | .unaryPrefix .not a => do
    match ← Typed.inferN n Γ a with
    | ⟨.bool, d⟩ => pure ⟨_, .not d⟩
    | _ => Option.none
  | .unaryPrefix .bitNot a => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ a
    if h : τ.isBits = true then pure ⟨τ, .bitNot d h⟩ else Option.none
  | .unaryPrefix .inc a => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    if h : τ.isNumeric = true then pure ⟨τ, .incDec (Or.inl rfl) l h⟩ else Option.none
  | .unaryPrefix .dec a => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    if h : τ.isNumeric = true then pure ⟨τ, .incDec (Or.inr rfl) l h⟩ else Option.none
  | .unaryPrefix .delete a => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    if h : τ.isMapping = false then
      if hp : Γ.deleteRefused τ a = false then pure ⟨_, .delete l h hp⟩
      else Option.none
    else Option.none
  | .unarySuffix _ a => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    if h : τ.isNumeric = true then pure ⟨τ, .incDecSuffix l h⟩ else Option.none
  | .mulDivMod op a b => inferBin Γ (.mulDivMod op a b) a b .arith rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .addSub op a b => inferBin Γ (.addSub op a b) a b .arith rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .bitAnd a b => inferBin Γ (.bitAnd a b) a b .bit rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .bitOr a b => inferBin Γ (.bitOr a b) a b .bit rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .bitXor a b => inferBin Γ (.bitXor a b) a b .bit rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .shift op a b => inferBin Γ (.shift op a b) a b .shift rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .exp a b => inferBin Γ (.exp a b) a b .exp rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .order op a b => inferBin Γ (.order op a b) a b .order rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .equality op a b => inferBin Γ (.equality op a b) a b .eq rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .and a b => inferBin Γ (.and a b) a b .logic rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .or a b => inferBin Γ (.or a b) a b .logic rfl (Typed.inferN n Γ a) (Typed.inferN n Γ b)
  | .cond c a b => do
    match ← Typed.inferN n Γ c with
    | ⟨.bool, dc⟩ =>
      let ⟨τa, da⟩ ← Typed.inferN n Γ a
      let ⟨τb, db⟩ ← Typed.inferN n Γ b
      match hc : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile with
      | Option.some τ => pure ⟨τ, .cond dc da db hc⟩
      | Option.none => Option.none
    | _ => Option.none
  | .assign .assign a b => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    let ⟨σ, d⟩ ← Typed.inferN n Γ b
    if h : σ.implicit Γ.isBase Γ.mapFree τ = true then
      if hm : Γ.assignRefused τ a = false then pure ⟨τ, .assign l d h hm⟩ else Option.none
    else if hc : σ.copiesTo τ = true then
      if hl : Γ.namesLocal a = false then pure ⟨τ, .assignCopy l d hc hl⟩ else Option.none
    else Option.none
  | .assign op a b => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    let ⟨σ, d⟩ ← Typed.inferN n Γ b
    if h : op.fits Γ.isBase Γ.mapFree σ τ = true then pure ⟨τ, .compound l d h⟩ else Option.none
  | .index a (.some i) => do
    let ⟨τ, da⟩ ← Typed.inferN n Γ a
    let ⟨σ, di⟩ ← Typed.inferN n Γ i
    match τ, da with
    | .array _ _ n, da =>
      if h1 : σ.isIndex = true then
        if h2 : inBounds σ n = true then pure ⟨_, .indexArray da di h1 h2⟩ else Option.none
      else Option.none
    | .mapping τk _, da =>
      if h : σ.implicit Γ.isBase Γ.mapFree τk = true then pure ⟨_, .indexMapping da di h⟩ else Option.none
    | .bytes l, da =>
      if h1 : σ.isIndex = true then
        if h2 : inBounds σ Option.none = true then
          pure ⟨_, .indexBytes (τ := .bytes l) da rfl di h1 h2⟩
        else Option.none
      else Option.none
    | .fixedBytes n hn, da =>
      if h1 : σ.isIndex = true then
        if h2 : inBounds σ (Option.some n) = true then
          pure ⟨_, .indexBytes (τ := .fixedBytes n hn) da rfl di h1 h2⟩
        else Option.none
      else Option.none
    | _, _ => Option.none
  | .member a x =>
    ((match a with
      | .ident g => tryMagic Γ g x
      | _ => Option.none : Option (Inferred Γ (.member a x)))).orElse fun _ => do
    let ⟨τ, da⟩ ← Typed.inferN n Γ a
    match hl : τ.lengthTy with
    | Option.some ρ =>
      if hx : x = "length" then pure ⟨ρ, by subst hx; exact .length da hl⟩ else Option.none
    | Option.none =>
      match τ, da with
      | .address _, da =>
        if hb : x = "balance" then pure ⟨_, by subst hb; exact .balance da⟩ else Option.none
      | .struct _ dn, da =>
        match hf : Γ.env.fieldAt dn _ x with
        | Option.some (_, τ) => pure ⟨τ, .member da hf⟩
        | Option.none => Option.none
      | _, _ => Option.none
  | .call (.elemType el h) (.positional (.cons x .nil)) => do
    let ⟨σ, d⟩ ← Typed.inferN n Γ x
    if he : σ.explicit Γ.isBase Γ.mapFree (el.ty σ.convLoc) = true then pure ⟨_, .convElem d rfl he⟩
    else Option.none
  | .slice a o o' => do
    let ⟨τ, da⟩ ← Typed.inferN n Γ a
    if hτ : τ.sliceable = true then
      match o, o' with
      | .some s, .some e => do
        let ⟨σ, ds⟩ ← Typed.inferN n Γ s
        let ⟨ρ, de⟩ ← Typed.inferN n Γ e
        if h1 : σ.isIndex = true then
          if h2 : ρ.isIndex = true then pure ⟨_, .slice da hτ ds h1 de h2⟩ else Option.none
        else Option.none
      | .some s, .none => do
        let ⟨σ, ds⟩ ← Typed.inferN n Γ s
        if h1 : σ.isIndex = true then pure ⟨_, .sliceFrom da hτ ds h1⟩ else Option.none
      | .none, .some e => do
        let ⟨ρ, de⟩ ← Typed.inferN n Γ e
        if h2 : ρ.isIndex = true then pure ⟨_, .sliceTo da hτ de h2⟩ else Option.none
      | .none, .none => pure ⟨_, .sliceAll da hτ⟩
    else Option.none
  | .payableConv (.positional (.cons x .nil)) => do
    let ⟨σ, d⟩ ← Typed.inferN n Γ x
    if hp : σ.isPayableArg = true then
      pure ⟨_, .payable d hp⟩
    else Option.none
  | .call (.new t) (.positional (.cons x .nil)) =>
    match ht : t.ty Γ.env Γ.scope .memory with
    | Option.some τ =>
      if hτ : τ.newable = true then do
        let ⟨σ, d⟩ ← Typed.inferN n Γ x
        if hl : σ.isIndex = true then pure ⟨_, .newArray ht hτ d hl⟩ else Option.none
      else Option.none
    | Option.none => Option.none
  | .inlineArray x xs => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ x
    let ⟨τs, ds⟩ ← TypedArgs.inferN n Γ xs
    match hc : STy.commonOf Γ.isBase Γ.mapFree τ τs with
    | Option.some σ =>
      if hσ : σ.oneWord = true then
        if hf : argsFit Γ.isBase Γ.mapFree (τ :: τs) (List.replicate (τs.length + 1) σ) = true then
          pure ⟨_, .inlineArray d ds hc hσ hf⟩
        else Option.none
      else Option.none
    | Option.none => Option.none
  | .call (.ident f) (.positional args) => do
    let ⟨σs, da⟩ ← TypedArgs.inferN n Γ args
    inferConv Γ f args σs da fun _ =>
      match hs : Γ.structOf f with
      | Option.some dn =>
        match hfs : Γ.env.structFields dn .memory with
        | Option.some fs =>
          if hfit : argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true then
            pure ⟨_, .structNew hs hfs da hfit⟩
          else Option.none
        | Option.none => Option.none
      | Option.none =>
        match hr : Γ.resolve f with
        | Option.some (.builtin b) =>
          match hst : b.status, hτ : b.callTy Γ.isBase Γ.mapFree σs with
          | .admitted _, Option.some τ => pure ⟨τ, .builtinCall hr hst da hτ⟩
          | _, _ => Option.none
        | _ => inferCall Γ f args σs da
  | .call (.member c f) (.positional args) => do
    let dec : Option (Inferred Γ (.call (.member c f) (.positional args))) :=
      match c, f, args with
      | .ident g, "decode", .cons x (.cons ts .nil) => inferDecode Γ g x ts (fun _ => Typed.inferN n Γ x)
      | _, _, _ => Option.none
    dec.orElse fun _ => do
    let ⟨σs, da⟩ ← TypedArgs.inferN n Γ args
    let abi : Option (Inferred Γ (.call (.member c f) (.positional args))) :=
      match c with
      | .ident g =>
        match hr : Γ.resolve g, hk : AbiKind.ofMember f with
        | Option.some (.builtin .abi), Option.some k =>
          if hok : k.argsOK Γ.isBase Γ.mapFree σs = true then Option.some ⟨_, .abiEncode hr hk da hok⟩
          else Option.none
        | _, _ => Option.none
      | _ => Option.none
    abi.orElse fun _ => do
    let ⟨τc, dc⟩ ← Typed.inferN n Γ c
    match τc, dc, args, σs, da with
    | .address true, dc, .cons _ .nil, [σ], .cons dv .nil =>
      if hv : σ.implicit Γ.isBase Γ.mapFree (.int IntTy.u256) = true then
        if ht : f = "transfer" then pure ⟨_, by subst ht; exact .transfer dc dv hv⟩
        else if hs : f = "send" then pure ⟨_, by subst hs; exact .send dc dv hv⟩
        else Option.none
      else Option.none
    | .contract dn, dc, _, σs, da =>
      match ho : extOverloads Γ.env Γ.isBase Γ.mapFree dn f σs with
      | [d] =>
        match hs : d.fnSig Γ.env with
        | Option.some (_, _) => pure ⟨_, .extCall dc da ho hs⟩
        | Option.none => Option.none
      | _ => Option.none
    | _, _, _, _, _ => Option.none
  | .call (.callOptions (.member c f) (.namedArg "value" v) .nil) (.positional args) => do
    let ⟨τc, dc⟩ ← Typed.inferN n Γ c
    let ⟨σ, dv⟩ ← Typed.inferN n Γ v
    let ⟨σs, da⟩ ← TypedArgs.inferN n Γ args
    match τc, dc with
    | .contract dn, dc =>
      if hv : σ.implicit Γ.isBase Γ.mapFree (.int IntTy.u256) = true then
        match ho : extOverloads Γ.env Γ.isBase Γ.mapFree dn f σs with
        | [d] =>
          match hs : d.fnSig Γ.env, hm : d.fnMut with
          | Option.some (_, _), Option.some .payable => pure ⟨_, .extCallValue dc dv hv da ho hs hm⟩
          | _, _ => Option.none
        | _ => Option.none
      else Option.none
    | _, _ => Option.none
  | _ => Option.none
termination_by structural n

def LVal.inferN (n : Nat) (Γ : Ctx) (e : Syn .expr) : Option ((τ : STy) × LVal Γ e τ) :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  match e with
  | .ident x =>
    match hr : Γ.resolve x with
    | Option.some (.loc i) =>
      match ht : Γ.tys[i]? with
      | Option.some τ => Option.some ⟨τ, .loc hr ht⟩
      | Option.none => Option.none
    | Option.some (.decls [d]) =>
      match hv : d.varTy Γ.env with
      | Option.some τ => if hm : d.mutable = true then Option.some ⟨τ, .state hr hv hm⟩ else Option.none
      | Option.none => Option.none
    | _ => Option.none
  | .tuple (.some a) .nil => do
    let ⟨τ, l⟩ ← LVal.inferN n Γ a
    pure ⟨τ, .paren l⟩
  | .index a (.some i) => do
    let ⟨τ, da⟩ ← Typed.inferN n Γ a
    let ⟨σ, di⟩ ← Typed.inferN n Γ i
    match τ, da with
    | .array l _ n, da =>
      if hl : l = .calldata then Option.none else
      if h1 : σ.isIndex = true then
        if h2 : inBounds σ n = true then pure ⟨_, .indexArray da hl di h1 h2⟩ else Option.none
      else Option.none
    | .mapping τk _, da =>
      if h : σ.implicit Γ.isBase Γ.mapFree τk = true then pure ⟨_, .indexMapping da di h⟩ else Option.none
    | .bytes l, da =>
      if hl : l = .calldata then Option.none else
      if h1 : σ.isIndex = true then pure ⟨_, .indexBytes da hl di h1⟩ else Option.none
    | _, _ => Option.none
  | .member a x => do
    let ⟨τ, da⟩ ← Typed.inferN n Γ a
    match τ, da with
    | .struct l dn, da =>
      if hl : l = .calldata then Option.none else
      match hf : Γ.env.fieldAt dn l x with
      | Option.some (_, τ) => pure ⟨τ, .member da hl hf⟩
      | Option.none => Option.none
    | _, _ => Option.none
  | _ => Option.none
termination_by structural n

def TypedArgs.inferN (n : Nat) (Γ : Ctx) (es : Syn (.list .expr)) :
    Option ((τs : List STy) × TypedArgs Γ es τs) :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  match es with
  | .nil => Option.some ⟨[], .nil⟩
  | .cons e es => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ e
    let ⟨τs, ds⟩ ← TypedArgs.inferN n Γ es
    pure ⟨τ :: τs, .cons d ds⟩
termination_by structural n

def TypedSlots.inferN (n : Nat) (Γ : Ctx) (s : Syn (.list (.opt .expr))) :
    Option ((τs : List STy) × TypedSlots Γ s τs) :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  match s with
  | .nil => Option.some ⟨[], .nil⟩
  | .cons (.some e) es => do
    let ⟨τ, d⟩ ← Typed.inferN n Γ e
    let ⟨τs, ds⟩ ← TypedSlots.inferN n Γ es
    pure ⟨τ :: τs, .cons d ds⟩
  | .cons .none _ => Option.none
termination_by structural n

end

def Typed.infer (Γ : Ctx) (e : Syn .expr) : Option (Inferred Γ e) := Typed.inferN (e.nodes.length + 1) Γ e

def LVal.infer (Γ : Ctx) (e : Syn .expr) : Option ((τ : STy) × LVal Γ e τ) :=
  LVal.inferN (e.nodes.length + 1) Γ e

def TypedArgs.infer (Γ : Ctx) (es : Syn (.list .expr)) : Option ((τs : List STy) × TypedArgs Γ es τs) :=
  TypedArgs.inferN (es.nodes.length + 1) Γ es

def TypedSlots.infer (Γ : Ctx) (s : Syn (.list (.opt .expr))) :
    Option ((τs : List STy) × TypedSlots Γ s τs) :=
  TypedSlots.inferN (s.nodes.length + 1) Γ s

def OptCond.infer (Γ : Ctx) (c : Syn (.opt .expr)) : Option (OptCond Γ c) :=
  match c with
  | .none => Option.some .none
  | .some e =>
    match Typed.infer Γ e with
    | Option.some ⟨.bool, d⟩ => Option.some (.some d)
    | _ => Option.none

def OptExpr.infer (Γ : Ctx) (c : Syn (.opt .expr)) : Option (OptExpr Γ c) :=
  match c with
  | .none => Option.some .none
  | .some e => (Typed.infer Γ e).map fun ⟨_, d⟩ => .some d

abbrev StmtInferred (C : Ctx) {k : SCtx} (L : List (String × STy)) (s : Syn (.stmt k)) :=
  (L' : List (String × STy)) × StmtD C L s L'

def StmtD.inferSimple (C : Ctx) {k : SCtx} (L : List (String × STy)) (i : Syn .simple) :
    Option (StmtInferred C (k := k) L (.simpleStmt i)) :=
  match i with
  | .exprStmt e =>
    match e with
    | .ident x =>
      if hx : x = "_" then
        if hm : C.inModifier = true then Option.some ⟨L, by subst hx; exact .placeholder hm⟩
        else (Typed.infer (C.at L) (.ident x)).bind fun ⟨_, d⟩ =>
          if hu : (C.inModifier && (Syn.ident x : Syn .expr).isUnderscore) = false then
            Option.some ⟨L, .expr d hu⟩
          else Option.none
      else (Typed.infer (C.at L) (.ident x)).bind fun ⟨_, d⟩ =>
        if hu : (C.inModifier && (Syn.ident x : Syn .expr).isUnderscore) = false then
          Option.some ⟨L, .expr d hu⟩
        else Option.none
    | e => (Typed.infer (C.at L) e).bind fun ⟨_, d⟩ =>
      if hu : (C.inModifier && e.isUnderscore) = false then Option.some ⟨L, .expr d hu⟩
      else Option.none
  | .declVar (.varDecl t l x) .none =>
    match ht : t.ty C.env C.scope (l.getD .memory) with
    | Option.some τ =>
      if hl : locOK τ l false = true then Option.some ⟨_, .declVar ht hl⟩ else Option.none
    | Option.none => Option.none
  | .declVar (.varDecl t l x) (.some e) =>
    match ht : t.ty C.env C.scope (l.getD .memory) with
    | Option.some τ =>
      if hl : locOK τ l true = true then
        (Typed.infer (C.at L) e).bind fun ⟨σ, d⟩ =>
          if h : σ.implicit C.isBase C.mapFree τ = true then Option.some ⟨_, .declInit ht hl d h⟩
          else Option.none
      else Option.none
    | Option.none => Option.none
  | .declTuple h d ds e =>
    match hs : C.tupleSlots h d ds with
    | Option.some slots =>
      (Typed.infer (C.at L) e).bind fun ⟨σ, de⟩ =>
        match σ, de with
        | .tuple σs, de =>
          if hf : slotsFit C.isBase C.mapFree (slots.map (Option.map Prod.snd)) σs = true then
            Option.some ⟨_, .declTuple hs de hf⟩
          else Option.none
        | _, _ => Option.none
    | Option.none => Option.none

def StmtD.inferSingle (C : Ctx) {k : SCtx} (L : List (String × STy)) (e : Syn .expr) :
    Option (StmtInferred C (k := k) L (.returnStmt (.some e))) :=
  match hR : C.rets with
  | [τ] => (Typed.infer (C.at L) e).bind fun ⟨σ, d⟩ =>
    if h : σ.implicit C.isBase C.mapFree τ = true then Option.some ⟨L, .retVal hR d h⟩ else Option.none
  | _ => Option.none

def StmtD.inferReturn (C : Ctx) {k : SCtx} (L : List (String × STy)) (e : Syn .expr) :
    Option (StmtInferred C (k := k) L (.returnStmt (.some e))) :=
  match e with
  | .tuple (.some a) s =>
    ((match Typed.infer (C.at L) a, TypedSlots.infer (C.at L) s with
      | Option.some ⟨σ, d⟩, Option.some ⟨σ' :: σs, ds⟩ =>
        if h : argsFit C.isBase C.mapFree (σ :: σ' :: σs) C.rets = true then
          Option.some ⟨L, .retTuple d ds (List.cons_ne_nil σ' σs) h⟩
        else Option.none
      | _, _ => Option.none : Option (StmtInferred C (k := k) L (.returnStmt (.some (.tuple (.some a) s))))
      )).orElse fun _ => StmtD.inferSingle C L _
  | e => StmtD.inferSingle C L e

mutual

def StmtD.inferN (n : Nat) (C : Ctx) {k : SCtx} (L : List (String × STy)) (s : Syn (.stmt k)) :
    Option (StmtInferred C L s) :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  match k, s with
  | _, .simpleStmt i => StmtD.inferSimple C L i
  | _, .blockStmt (.block b) => (ItemsD.inferN n C L b).map fun ⟨_, d⟩ => ⟨L, .block d⟩
  | _, .ifStmt c s .none =>
    match Typed.infer (C.at L) c with
    | Option.some ⟨.bool, dc⟩ =>
      if hd : s.isDecl = false then
        (StmtD.inferN n C L s).map fun ⟨_, ds⟩ => ⟨L, .ifThen dc hd ds⟩
      else Option.none
    | _ => Option.none
  | _, .ifStmt c s (.some t) =>
    match Typed.infer (C.at L) c with
    | Option.some ⟨.bool, dc⟩ =>
      if hd : s.isDecl = false then
        if ht : t.isDecl = false then
          (StmtD.inferN n C L s).bind fun ⟨_, ds⟩ =>
            (StmtD.inferN n C L t).map fun ⟨_, dt⟩ => ⟨L, .ifElse dc hd ht ds dt⟩
        else Option.none
      else Option.none
    | _ => Option.none
  | _, .whileStmt c s =>
    match Typed.infer (C.at L) c with
    | Option.some ⟨.bool, dc⟩ =>
      if hd : s.isDecl = false then
        (StmtD.inferN n C L s).map fun ⟨_, ds⟩ => ⟨L, .whileLoop dc hd ds⟩
      else Option.none
    | _ => Option.none
  | _, .doWhile s c =>
    match Typed.infer (C.at L) c with
    | Option.some ⟨.bool, dc⟩ =>
      if hd : s.isDecl = false then
        (StmtD.inferN n C L s).map fun ⟨_, ds⟩ => ⟨L, .doWhile hd ds dc⟩
      else Option.none
    | _ => Option.none
  | _, .forStmt .none c post s =>
    match OptCond.infer (C.at L) c, OptExpr.infer (C.at L) post with
    | Option.some dc, Option.some dp =>
      if hd : s.isDecl = false then
        (StmtD.inferN n C L s).map fun ⟨_, ds⟩ => ⟨L, .forLoop dc dp hd ds⟩
      else Option.none
    | _, _ => Option.none
  | _, .forStmt (.some i) c post s =>
    (StmtD.inferSimple C (k := ⟨true, _⟩) L i).bind fun ⟨L₁, di⟩ =>
    match OptCond.infer (C.at L₁) c, OptExpr.infer (C.at L₁) post with
    | Option.some dc, Option.some dp =>
      if hd : s.isDecl = false then
        (StmtD.inferN n C L₁ s).map fun ⟨_, ds⟩ => ⟨L, .forInit di dc dp hd ds⟩
      else Option.none
    | _, _ => Option.none
  | _, .breakStmt => Option.some ⟨L, .brk⟩
  | _, .continueStmt => Option.some ⟨L, .cont⟩
  | _, .returnStmt .none =>
    match hR : C.rets with
    | [] => Option.some ⟨L, .ret hR⟩
    | _ => Option.none
  | _, .returnStmt (.some e) => StmtD.inferReturn C L e
  | _, .emit (.ident ev) (.positional args) =>
    (TypedArgs.infer (C.at L) args).bind fun ⟨σs, da⟩ =>
    match hf : ((C.at L).declsOf .event ev).filter (·.fitsParams C.env C.isBase C.mapFree σs) with
    | [_] => Option.some ⟨L, .emit da hf⟩
    | _ => Option.none
  | _, .revert (.ident er) (.positional args) =>
    (TypedArgs.infer (C.at L) args).bind fun ⟨σs, da⟩ =>
    match hf : ((C.at L).declsOf .error er).filter (·.fitsParams C.env C.isBase C.mapFree σs) with
    | [_] => Option.some ⟨L, .revertError da hf⟩
    | _ => Option.none
  | _, .tryStmt (.call (.member c f) (.positional args)) rets (.block okb) (.catchPlain (.block cb)) .nil =>
    match Typed.infer (C.at L) c, TypedArgs.infer (C.at L) args with
    | Option.some ⟨.contract dn, dc⟩, Option.some ⟨σs, da⟩ =>
      match ho : extOverloads C.env C.isBase C.mapFree dn f σs with
      | [d] =>
        match hs : d.fnSig C.env with
        | Option.some (ps, rs) =>
          if hf : argsFit C.isBase C.mapFree σs ps = true then
            match ht : rets.tys C.env C.scope .memory with
            | Option.some tys =>
              if hsame : (tys.isEmpty || STy.sameList tys rs) = true then
                (ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb).bind fun ⟨_, dok⟩ =>
                (ItemsD.inferN n C (catchLocals Option.none L) cb).map fun ⟨_, dcb⟩ =>
                  ⟨L, .tryCall dc da ho hs hf ht hsame dok (.plain cb) dcb⟩
              else Option.none
            | Option.none => Option.none
          else Option.none
        | Option.none => Option.none
      | _ => Option.none
    | _, _ => Option.none
  | _, .tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
      (.catchSig Option.none (.param (.elem .bytes) (Option.some .memory) y) .nil (.block cb)) .nil =>
    match Typed.infer (C.at L) c, TypedArgs.infer (C.at L) args with
    | Option.some ⟨.contract dn, dc⟩, Option.some ⟨σs, da⟩ =>
      match ho : extOverloads C.env C.isBase C.mapFree dn f σs with
      | [d] =>
        match hs : d.fnSig C.env with
        | Option.some (ps, rs) =>
          if hf : argsFit C.isBase C.mapFree σs ps = true then
            match ht : rets.tys C.env C.scope .memory with
            | Option.some tys =>
              if hsame : (tys.isEmpty || STy.sameList tys rs) = true then
                (ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb).bind fun ⟨_, dok⟩ =>
                (ItemsD.inferN n C (catchLocals (Option.some (y.getD "")) L) cb).map fun ⟨_, dcb⟩ =>
                  ⟨L, .tryCall dc da ho hs hf ht hsame dok (.bytes y cb) dcb⟩
              else Option.none
            | Option.none => Option.none
          else Option.none
        | Option.none => Option.none
      | _ => Option.none
    | _, _ => Option.none
  | _, .tryStmt (.call (.member c f) (.positional args)) rets (.block okb)
      (.catchSig (Option.some "Error") (.param (.elem .string) (Option.some .memory) name) .nil (.block cb)) .nil =>
    (TypedArgs.infer (C.at L) ((C.at L).libraryArgs c args)).bind fun ⟨sigmas, da⟩ =>
    match ho : (C.at L).libraryOverloads c f sigmas with
    | [d] =>
      match hs : d.fnSig C.env with
      | Option.some (ps, rs) =>
        if hf : argsFit C.isBase C.mapFree sigmas ps = true then
          if hb : libraryBoundary ps rs = true then
            match ht : rets.tys C.env C.scope .memory with
            | Option.some tys =>
              if same : (tys.isEmpty || STy.sameList tys rs) = true then
                (ItemsD.inferN n C ((tryLocals rets.paramNames rs).reverse ++ L) okb).bind fun ⟨_, success⟩ =>
                (ItemsD.inferN n C ((name.getD "", .string .memory) :: L) cb).map fun ⟨_, failure⟩ =>
                  ⟨L, .tryLibrary da ho hs hf hb ht same success failure⟩
              else Option.none
            | Option.none => Option.none
          else Option.none
        else Option.none
      | Option.none => Option.none
    | _ => Option.none
  | _, .assembly false _ body =>
    if hb : isRethrow body = true then
      match hv : rethrowVar? body with
      | Option.some d =>
        match hr : (C.at L).resolve d with
        | Option.some (.loc i) =>
          match ht : (L.map Prod.snd)[i]? with
          | Option.some (.bytes .memory) => Option.some ⟨L, .rethrow hb hr ht hv⟩
          | _ => Option.none
        | _ => Option.none
      | Option.none => Option.none
    else Option.none
  | _, _ => Option.none
termination_by structural n

def ItemsD.inferN (n : Nat) (C : Ctx) {k : SCtx} (L : List (String × STy)) (b : Syn (.list (.item k))) :
    Option ((L' : List (String × STy)) × ItemsD C L b L') :=
  match n with
  | 0 => Option.none
  | n + 1 =>
  match k, b with
  | _, .nil => Option.some ⟨L, .nil⟩
  | _, .cons (.stmtItem s) rest =>
    (StmtD.inferN n C L s).bind fun ⟨L₁, ds⟩ =>
      (ItemsD.inferN n C L₁ rest).map fun ⟨L₂, dr⟩ => ⟨L₂, .stmt ds dr⟩
  | _, .cons (.uncheckedItem (.block b)) rest =>
    (ItemsD.inferN n C L b).bind fun ⟨_, db⟩ =>
      (ItemsD.inferN n C L rest).map fun ⟨L₂, dr⟩ => ⟨L₂, .unchecked db dr⟩
termination_by structural n

end

def StmtD.infer (C : Ctx) {k : SCtx} (L : List (String × STy)) (s : Syn (.stmt k)) :
    Option (StmtInferred C L s) :=
  StmtD.inferN (s.nodes.length + 1) C L s

def ItemsD.infer (C : Ctx) {k : SCtx} (L : List (String × STy)) (b : Syn (.list (.item k))) :
    Option ((L' : List (String × STy)) × ItemsD C L b L') :=
  ItemsD.inferN (b.nodes.length + 1) C L b

private def Syn.isEmptyPush {c : Cat} (s : Syn c) : Bool :=
  match c, s with
  | _, .call (.member _ "push") (.positional .nil) => true
  | _, .tuple (.some e) .nil => e.isEmptyPush
  | _, _ => false
termination_by structural s

/-- An increment or decrement expression cannot receive the result of a push. -/
def Syn.pushAssignmentTargetOK {c : Cat} (s : Syn c) : Bool :=
  match c, s with
  | _, .unaryPrefix .inc _ | _, .unaryPrefix .dec _ | _, .unarySuffix _ _ => false
  | _, .tuple (.some e) .nil => e.pushAssignmentTargetOK
  | _, _ => true
termination_by structural s

private def Ctx.memberCallOKV2 (C : Ctx) (receiver : Syn .expr) (f : String)
    (args : Syn (.list .expr)) : Bool :=
  match Typed.infer C receiver with
  | none => true
  | some ⟨ty, _⟩ =>
      let librarySelf := match ty with
        | .contract dn => dn.scope.isNone && C.scope == some dn.name && C.inLibrary
        | _ => false
      if librarySelf then false
      else
        match TypedArgs.infer C args with
        | some ⟨sigmas, _⟩ => !C.nativeLibraryMemberFits ty f sigmas ||
            (C.libraryOverloads receiver f (ty :: sigmas)).isEmpty
        | none => true

private def Ctx.calleeOKV2 (C : Ctx) (callee : Syn .expr) (args : Syn .callArgs) : Bool :=
  match callee, args with
  | .member receiver f, .positional argv
  | .callOptions (.member receiver f) _ _, .positional argv => C.memberCallOKV2 receiver f argv
  | _, _ => true

-- Constant comparisons use mobile types. For a fraction the decimal scaling
-- stops when it is exact, reaches 80 places, or would exceed the word bound.
private def Q.comparisonMobileV2 (q : Q) : Option STy := do
  if q.isInt then return .int (← q.mobileInt?)
  let negative := decide (q.num < 0)
  let limit := if negative then 2 ^ 255 else 2 ^ 256 - 1
  let scaled (digits : Nat) := q.num.natAbs * 10 ^ digits
  let digits := ((List.range 80).find? fun n =>
    scaled n % q.den == 0 || decide (limit * q.den < scaled (n + 1))).getD 80
  if limit * q.den < scaled digits then Option.none
  else
    let truncated : Int := (scaled digits / q.den : Nat)
    let t ← (Q.ofInt (if negative then -truncated else truncated)).mobileInt?
    if h : digits ≤ 80 then
      pure (.fixed ⟨negative, t.bits, digits, t.valid.1, t.valid.2.1, t.valid.2.2, h⟩)
    else Option.none

private def STy.comparisonImplicitV2 : STy → STy → Bool
  | .int a, .int b => a.signed == b.signed && decide (a.bits ≤ b.bits)
  | .int a, .fixed b => b.intImplicit a.lo a.hi
  | .fixed a, .fixed b => a.solcImplicit b
  | _, _ => false

private def Syn.constantComparisonOKV2 (a b : Syn .expr) : Bool :=
  match a.const, b.const with
  | Option.some x, Option.some y =>
    match x.comparisonMobileV2, y.comparisonMobileV2 with
    | Option.some σ, Option.some τ => σ.comparisonImplicitV2 τ || τ.comparisonImplicitV2 σ
    | _, _ => false
  | _, _ => true

private def Syn.shiftAmountOKV2 (amount : Syn .expr) : Bool :=
  match amount.const with
  | Option.some y => (STy.rational y).isIndex
  | Option.none => true

private def Syn.constantLeftShiftOKV2 (base amount : Syn .expr) : Bool :=
  match base.const, amount.const with
  | Option.some x, Option.some y => x.num == 0 || decide (Q.bitLen x.toInt.natAbs + y.toInt.toNat ≤ Q.maxBits)
  | _, _ => true

private def Q.powerMagnitudeOKV2 (q : Q) : Bool :=
  decide ((q.toInt.natAbs : Int) ≤ IntTy.u256.hi)

private def Syn.powerAmountOKV2 (base amount : Syn .expr) : Bool :=
  match amount.const with
  | Option.none => true
  | Option.some y =>
    match base.const with
    | Option.none => (STy.rational y).isIndex
    | Option.some x =>
      -- A nonzero rational base can fold a negative exponent by taking a reciprocal.
      y.isInt && y.powerMagnitudeOKV2 &&
        (decide (0 ≤ y.toInt) || x.num != 0)

private def Ctx.enumConversionOKV2 (C : Ctx) (name : String) (arg : Syn .expr) : Bool :=
  match C.convTarget name with
  | Option.some (.enum d) =>
    match arg.const with
    | Option.some q =>
      match C.env.declOf .enum d with
      | Option.some ⟨.enum, _, _, _, .enum _ _ rest⟩ =>
        q.isInt && decide (0 ≤ q.toInt ∧ q.toInt.toNat < rest.length + 1)
      | _ => false
    | Option.none => true
  | _ => true

private def Syn.admissionAtV2 (C : Ctx) : {c : Cat} → Syn c → Bool
  | _, .call callee args =>
    C.calleeOKV2 callee args &&
      match callee, args with
      | .ident name, .positional (.cons arg .nil) => C.enumConversionOKV2 name arg
      | _, _ => true
  | _, .assign op lhs rhs =>
    (!rhs.isEmptyPush || lhs.pushAssignmentTargetOK) &&
      (op.kind? != Option.some .shift || rhs.shiftAmountOKV2)
  | _, .order _ a b | _, .equality _ a b => a.constantComparisonOKV2 b
  | _, .shift op a b => b.shiftAmountOKV2 &&
      match op with
      | .shl => a.constantLeftShiftOKV2 b
      | .sar | .shr => true
  | _, .exp a b => a.powerAmountOKV2 b
  | _, _ => true

private def Syn.admissionWithFuelV2 (checkAt : {c : Cat} → Syn c → Bool) :
    Nat → {c : Cat} → Syn c → Bool
  | 0, _, _ => false
  | n + 1, _, s =>
      -- Reject an invalid operand before a parent check can fold it.
      s.children.all (fun child => child.2.admissionWithFuelV2 checkAt n) && checkAt s

private def Syn.powerMagnitudeAtV2 : {c : Cat} → Syn c → Bool
  | _, .exp _ amount => amount.const.all Q.powerMagnitudeOKV2
  | _, _ => true

private def Syn.powerMagnitudesOKV2 {c : Cat} (s : Syn c) : Bool :=
  s.admissionWithFuelV2 Syn.powerMagnitudeAtV2 (s.nodes.length + 1)

/-- Library call, push assignment, numeric literal and enum conversion admission
    on expression syntax. The node count bounds the depth of the syntax tree. -/
def Syn.expressionAdmissionOKV2 (C : Ctx) {c : Cat} (s : Syn c) : Bool :=
  s.admissionWithFuelV2 (Syn.admissionAtV2 C) (s.nodes.length + 1)

/-- Expression admission retains the v1 typing witness and checks the expression
    syntax with `Syn.expressionAdmissionOKV2`. It is separate from `TypedV2.infer`
    in `Solidity/Source/InferV2`. -/
def Typed.inferV2 (C : Ctx) (e : Syn .expr) : Option (Inferred C e) :=
  if e.expressionAdmissionOKV2 C then Typed.infer C e else none

theorem Typed.inferV2_eq_v1 {C : Ctx} {e : Syn .expr}
    (ok : e.expressionAdmissionOKV2 C = true) :
    Typed.inferV2 C e = Typed.infer C e := by
  simp only [inferV2, ok, if_true]

theorem Typed.inferV2_some_iff {C : Ctx} {e : Syn .expr} {r : Inferred C e} :
    Typed.inferV2 C e = some r ↔ e.expressionAdmissionOKV2 C = true ∧ Typed.infer C e = some r := by
  cases h : e.expressionAdmissionOKV2 C <;> simp [inferV2, h]

mutual
private def StmtD.checkWitnessV2 {C : Ctx} {k : SCtx} {L L' : List (String × STy)} {s : Syn (.stmt k)}
    (d : StmtD C L s L') : Bool :=
  match d with
  | .expr (e := e) .. | .declInit (e := e) .. | .declTuple (e := e) .. | .retVal (e := e) .. =>
      e.expressionAdmissionOKV2 (C.at L)
  | .retTuple (e := a) (s := rest) .. =>
      a.expressionAdmissionOKV2 (C.at L) && rest.expressionAdmissionOKV2 (C.at L)
  | .emit (args := args) .. | .revertError (args := args) .. =>
      args.expressionAdmissionOKV2 (C.at L)
  | .block body => body.checkWitnessV2
  | .ifThen (c := c) _ _ body | .whileLoop (c := c) _ _ body | .doWhile (c := c) _ body _ =>
      c.expressionAdmissionOKV2 (C.at L) && body.checkWitnessV2
  | .ifElse (c := c) _ _ _ yes no =>
      c.expressionAdmissionOKV2 (C.at L) && yes.checkWitnessV2 && no.checkWitnessV2
  | .forLoop (c := c) (post := post) _ _ _ body =>
      c.expressionAdmissionOKV2 (C.at L) && post.expressionAdmissionOKV2 (C.at L) && body.checkWitnessV2
  | .forInit (L₁ := initLocals) (c := c) (post := post) init _ _ _ body =>
      init.checkWitnessV2 && c.expressionAdmissionOKV2 (C.at initLocals) &&
        post.expressionAdmissionOKV2 (C.at initLocals) && body.checkWitnessV2
  | .tryCall (c := receiver) (f := f) (args := args) _ _ _ _ _ _ _ success _ failure =>
      (Syn.call (.member receiver f) (.positional args)).expressionAdmissionOKV2 (C.at L) &&
        success.checkWitnessV2 && failure.checkWitnessV2
  | .tryLibrary (c := receiver) (f := f) (args := args) (sigmas := sigmas)
      _ _ _ _ _ _ _ success failure =>
      (C.at L).libraryTargetOKV2 receiver f sigmas &&
        (Syn.call (.member receiver f) (.positional args)).expressionAdmissionOKV2 (C.at L) &&
        success.checkWitnessV2 && failure.checkWitnessV2
  | .placeholder _ | .declVar _ _ | .brk | .cont | .ret _ | .rethrow _ _ _ _ => true
termination_by structural d

private def ItemsD.checkWitnessV2 {C : Ctx} {k : SCtx} {L L' : List (String × STy)}
    {s : Syn (.list (.item k))} (d : ItemsD C L s L') : Bool :=
  match d with
  | .nil => true
  | .stmt first rest => first.checkWitnessV2 && rest.checkWitnessV2
  | .unchecked body rest => body.checkWitnessV2 && rest.checkWitnessV2
termination_by structural d
end

def StmtD.admissionOKV2 {C : Ctx} {k : SCtx} {L L' : List (String × STy)} {s : Syn (.stmt k)}
    (d : StmtD C L s L') : Bool :=
  s.powerMagnitudesOKV2 && d.checkWitnessV2

def ItemsD.admissionOKV2 {C : Ctx} {k : SCtx} {L L' : List (String × STy)}
    {s : Syn (.list (.item k))} (d : ItemsD C L s L') : Bool :=
  s.powerMagnitudesOKV2 && d.checkWitnessV2

/-- Statement admission retains the v1 typing witness and uses its local types
    for expression checks inside nested blocks. -/
def StmtD.inferV2 (C : Ctx) {k : SCtx} (L : List (String × STy)) (s : Syn (.stmt k)) :
    Option (StmtInferred C L s) :=
  -- v1 may fold a power before producing the witness needed for the local checks.
  if s.powerMagnitudesOKV2 then (StmtD.infer C L s).filter fun r => r.2.checkWitnessV2
  else none

theorem StmtD.inferV2_some_iff {C : Ctx} {k : SCtx} {L : List (String × STy)} {s : Syn (.stmt k)}
    {r : StmtInferred C L s} :
    StmtD.inferV2 C L s = some r ↔ StmtD.infer C L s = some r ∧ r.2.admissionOKV2 = true := by
  cases h : s.powerMagnitudesOKV2 <;> simp [inferV2, admissionOKV2, h, Option.filter_eq_some_iff]

section AdmissionControls

private def admissionCtx : Ctx :=
  { env := ⟨[⟨.enum, "E", none, true, .enum "E" "A" ["B"]⟩]⟩
    scope := none
    locals := [("x", .int IntTy.u256)] }

private def numeral (n : Nat) : Syn .expr := .lit (.num (.dec n 0 0))
private def negative (n : Nat) : Syn .expr := .unaryPrefix .neg (numeral n)
private def quotient (n d : Nat) : Syn .expr := .mulDivMod .div (numeral n) (numeral d)

private def acceptsV2 (e : Syn .expr) : Bool := (Typed.inferV2 admissionCtx e).isSome

private theorem comparisonAdmissionControls :
    acceptsV2 (.equality .eq (quotient 5 2) (numeral 2)) = false ∧
    acceptsV2 (.order .lt (negative 1) (numeral 1)) = false ∧
    acceptsV2 (.order .lt (negative 129) (numeral 2)) = false ∧
    acceptsV2 (.order .gt (.exp (numeral 2) (numeral 256)) (numeral 1)) = false ∧
    acceptsV2 (.order .lt (numeral 1) (numeral 256)) = true ∧
    acceptsV2 (.order .lt (quotient 5 2) (quotient 7 2)) = true ∧
    acceptsV2 (.equality .eq (quotient 1001 2) (numeral 2)) = true := by
  decide +kernel

private theorem amountAdmissionControls :
    let tooLarge := Syn.exp (numeral 2) (numeral 256)
    let largest := numeral (2 ^ 256 - 1)
    let x := Syn.ident "x"
    acceptsV2 (.shift .shl x tooLarge) = false ∧
    acceptsV2 (.shift .sar x tooLarge) = false ∧
    acceptsV2 (.assign .shl x tooLarge) = false ∧
    acceptsV2 (.exp x tooLarge) = false ∧
    acceptsV2 (.shift .shl (numeral 0) tooLarge) = false ∧
    acceptsV2 (.shift .sar (numeral 1) tooLarge) = false ∧
    acceptsV2 (.exp (numeral 1) tooLarge) = false ∧
    acceptsV2 (.equality .eq (.exp (numeral 1) tooLarge) (numeral 1)) = false ∧
    acceptsV2 (.shift .shl x largest) = true ∧
    acceptsV2 (.shift .sar x largest) = true ∧
    acceptsV2 (.assign .shl x largest) = true ∧
    acceptsV2 (.exp x largest) = true := by
  decide +kernel

private theorem constantFoldAdmissionControls :
    acceptsV2 (.shift .shl (numeral 1) (numeral 4095)) = true ∧
    acceptsV2 (.shift .shl (numeral 1) (numeral 4096)) = false ∧
    acceptsV2 (.shift .shl (numeral 2) (numeral 4095)) = false ∧
    acceptsV2 (.shift .sar (.shift .shl (numeral 1) (numeral 4096)) (numeral 4096)) = false ∧
    acceptsV2 (.exp (numeral 0) (negative 1)) = false ∧
    acceptsV2 (.exp (numeral 0) (numeral 0)) = true ∧
    acceptsV2 (.exp (numeral 2) (negative 1)) = true := by
  decide +kernel

private theorem divisionAdmissionControls :
    let x := Syn.ident "x"
    acceptsV2 (.mulDivMod .div x (numeral 0)) = false ∧
    acceptsV2 (.mulDivMod .mod x (numeral 0)) = false ∧
    acceptsV2 (quotient 1 0) = false ∧
    acceptsV2 (.mulDivMod .mod (numeral 1) (numeral 0)) = false ∧
    acceptsV2 (.mulDivMod .div x (numeral 1)) = true ∧
    acceptsV2 (.mulDivMod .mod x (numeral 1)) = true := by
  decide +kernel

private def enumCast (arg : Syn .expr) : Syn .expr :=
  .call (.ident "E") (.positional (.cons arg .nil))

private theorem enumAdmissionControls :
    (Typed.infer admissionCtx (enumCast (numeral 2))).isSome = true ∧
    acceptsV2 (enumCast (numeral 2)) = false ∧
    acceptsV2 (enumCast (negative 1)) = false ∧
    acceptsV2 (enumCast (numeral 0)) = true ∧
    acceptsV2 (enumCast (numeral 1)) = true ∧
    acceptsV2 (enumCast (.ident "x")) = true := by
  decide +kernel

private theorem statementAdmissionControls :
    let ctx := { admissionCtx with rets := [.int IntTy.u256] }
    let ret (value : Syn .expr) : Syn (.stmt .body) := .returnStmt (.some value)
    (StmtD.inferV2 ctx [] (ret (.exp (numeral 1) (.exp (numeral 2) (numeral 256))))).isSome = false ∧
    (StmtD.inferV2 ctx [] (ret (.exp (numeral 1) (numeral 2)))).isSome = true := by
  decide +kernel

end AdmissionControls

end Solidity.Source
