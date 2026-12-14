import Solidity.Source.Machine
import Solidity.Source.FailurePrimitives
import Solidity.Source.LibrarySemantics


namespace Solidity.Source

open Solidity.Roadmap (Address Word Bytes Event Outcome Pipeline Strategy Fixed Move)
open EM

variable {E : Env}


def decChars (n : Nat) : List Char := Nat.toDigits 10 n

def STy.elemAbiName : STy → List Char
  | .int t => (if t.signed then "int".toList else "uint".toList) ++ decChars t.bits
  | .bool => "bool".toList
  | .address _ | .contract _ => "address".toList
  | .fixedBytes n _ => "bytes".toList ++ decChars n
  | .fixed f => (if f.signed then "fixed".toList else "ufixed".toList) ++ decChars f.bits ++ 'x' :: decChars f.digits
  | .enum _ => "uint8".toList
  | .bytes _ => "bytes".toList
  | .string _ => "string".toList
  | .fn true _ _ _ => "function".toList
  | _ => "tuple".toList

def STy.abiName (D : Layout) : STy → List Char
  | .udvt d => (D.underlying d).elemAbiName
  | .array _ τ n => τ.abiName D ++ '[' :: ((n.map decChars).getD []) ++ [']']
  | τ => τ.elemAbiName

def commaJoin : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: xs => x ++ ',' :: commaJoin xs

def sigOf (D : Layout) (name : String) (ps : List STy) : List Char :=
  name.toList ++ '(' :: commaJoin (ps.map (STy.abiName D)) ++ [')']

def asciiBytes (cs : List Char) : Bytes := cs.map fun c => c.toNat.toUInt8

def Glob.selector (G : Glob E) (sig : List Char) : Bytes :=
  (wordBytes (G.fixed.hash (asciiBytes sig))).take 4

def bytesOfRV {Γ : RCtx} (F : Fr) (n : Nat) {τ : STy} : RVal E.layout τ → EM E Γ Bytes
  | .strLit bs => pure bs
  | .val (.memRef _ a) => heapBytes a
  | .val (.storRef _ p) => do
    match ← loadMem F n (.bytes .memory) p with
    | .bytes bs => pure bs
    | _ => halt (.stuck "bytes in storage")
  | .val (.cdRef _ off len) => pure ((F.cd.drop off).take len)
  | _ => halt (.stuck "not a byte array")

def STy.packedWidth : STy → Nat
  | .int t => t.bits / 8
  | .fixed f => f.bits / 8
  | .bool | .enum _ => 1
  | .address _ | .contract _ => 20
  | .fixedBytes n _ => n
  | _ => 32

def encodeOne {Γ : RCtx} (F : Fr) (n : Nat) (packed : Bool) {τ : STy} (v : RVal E.layout τ) :
    EM E Γ (Bool × Bytes) := do
  match τ, v with
  | .rational q, _ | .hexConst q _, _ =>
    let w := intWord q.toInt
    match q.mobileInt? with
    | some t => pure (false, if packed then natBytes (t.bits / 8) (wrapBits false t.bits q.toInt).toNat else wordBytes w)
    | none => pure (false, wordBytes w)
  | .stringLit _, v | .bytes _, v | .string _, v => pure (true, ← bytesOfRV F n v)
  | τ, .val x =>
    match x.word with
    | some w =>
      if packed then
        match τ with
        | .fixedBytes k _ => pure (false, (wordBytes w).take k)
        | τ => pure (false, (wordBytes w).drop (32 - τ.packedWidth))
      else pure (false, wordBytes w)
    | none => halt (.stuck "not ABI-encodable")
  | _, _ => halt (.stuck "not ABI-encodable")

def encodeParts {Γ : RCtx} (F : Fr) (n : Nat) (packed : Bool) : {τs : List STy} → RVals E.layout τs →
    EM E Γ (List (Bool × Bytes))
  | _, .nil => pure []
  | _, .cons v vs => do pure ((← encodeOne F n packed v) :: (← encodeParts F n packed vs))

def abiLayout (parts : List (Bool × Bytes)) : Bytes :=
  let headLen := 32 * parts.length
  let rec go : List (Bool × Bytes) → Nat → Bytes × Bytes
    | [], _ => ([], [])
    | (false, w) :: ps, off => let (h, t) := go ps off; (w ++ h, t)
    | (true, bs) :: ps, off =>
      let tail := wordBytes (toWord bs.length) ++ pad32 bs
      let (h, t) := go ps (off + tail.length)
      (wordBytes (toWord off) ++ h, tail ++ t)
  let (h, t) := go parts headLen
  h ++ t

def encodeVals {Γ : RCtx} (F : Fr) (n : Nat) (packed : Bool) {τs : List STy} (vs : RVals E.layout τs) :
    EM E Γ Bytes := do
  let parts ← encodeParts F n packed vs
  if packed then pure (parts.foldr (fun p acc => p.2 ++ acc) []) else pure (abiLayout parts)

def wordAt (data : Bytes) (i : Nat) : Nat := beValue (fitBytes 32 (data.drop (32 * i)))

def decodeElemWord (D : Layout) (w : Nat) : (τ : STy) → R (Val D τ)
  | .int t =>
    match readInt t (toWord w) with
    | some v => mkInt t v
    | none => .error (.revert [])
  | .bool => if w = 0 then pure (.bool false) else if w = 1 then pure (.bool true) else .error (.revert [])
  | .address _ => if h : w < 2 ^ 160 then pure (.address ⟨w, h⟩) else .error (.revert [])
  | .contract _ => if h : w < 2 ^ 160 then pure (.contract ⟨w, h⟩) else .error (.revert [])
  | .fixedBytes n h =>
    let bs := natBytes 32 w
    if bs.drop n = List.replicate (32 - n) 0 then pure (mkBytes (n := n) (h := h) bs) else .error (.revert [])
  | .enum d => if h : w < D.enumSize d then pure (.enum ⟨w, h⟩) else .error (.revert [])
  | .fixed f =>
    match readInt ⟨f.signed, f.bits, by have := f.valid; omega⟩ (toWord w) with
    | some v => mkFix f v
    | none => .error (.revert [])
  | _ => stuck "dynamic ABI decoding is not modelled"

def decodeWord (D : Layout) (w : Nat) (τ : STy) : R (Val D τ) :=
  match τ with
  | .udvt d => do pure (.udvt (← decodeElemWord D w (D.underlying d)))
  | τ => decodeElemWord D w τ

def decodeVals (D : Layout) (data : Bytes) : (τs : List STy) → Nat → R (Vals D τs)
  | [], _ => pure .nil
  | τ :: τs, i => do pure (.cons (← decodeWord D (wordAt data i) τ) (← decodeVals D data τs (i + 1)))

def STy.isValueTy (τ : STy) : Bool := τ.oneWord

def tailBytes {Γ : RCtx} (data : Bytes) (i : Nat) : EM E Γ Bytes := do
  let off := wordAt data i
  if data.length < off + 32 then halt (.revert [])
  else
    let len := wordAt (data.drop off) 0
    if 2 ^ 64 ≤ len then lift (panic .alloc)
    else if off + 32 + len ≤ data.length then pure ((data.drop (off + 32)).take len) else halt (.revert [])

def cdTail (data : Bytes) (i stride : Nat) : R (Nat × Nat) :=
  let off := wordAt data i
  if data.length < off + 32 then .error (.revert [])
  else
    let len := wordAt (data.drop off) 0
    if 2 ^ 64 ≤ len then .error (.revert [])
    else if off + 32 + stride * len ≤ data.length then pure (4 + off + 32, len) else .error (.revert [])

def errorStringBytes (data : Bytes) : Option Bytes :=
  if data.take 4 == errorSelector then
    match cdTail (data.drop 4) 0 1 with
    | .ok (offset, length) => some ((data.drop offset).take length)
    | .error _ => none
  else none

theorem errorStringBytes_wrongSelector (data : List UInt8)
    (wrong : data.take 4 ≠ errorSelector) : errorStringBytes data = none := by
  simp only [errorStringBytes, beq_iff_eq, wrong, if_false]

theorem errorStringBytes_of_decode (data : List UInt8) (offset length : Nat)
    (selector : data.take 4 = errorSelector)
    (decoded : cdTail (data.drop 4) 0 1 = .ok (offset, length)) :
    errorStringBytes data = some ((data.drop offset).take length) := by
  simp only [errorStringBytes, selector, beq_self_eq_true, if_true, decoded]

def STy.cdElement (τ : STy) : Bool :=
  τ.isValueTy || match τ with
    | .bytes .calldata | .string .calldata => true
    | .array .calldata σ none => σ.cdElement
    | .array .calldata σ (some _) => σ.cdElement && (0 < τ.cdStaticWords)
    | _ => false

def cdNested (F : Fr) (base index stride : Nat) : R (Nat × Nat) := do
  let (offset,length) ← cdTail (F.cd.drop base) index stride
  pure (base+offset-4,length)

def cdArg (D : Layout) (data : Bytes) (i stride : Nat) {τ : STy} (h : τ.loc? = some .calldata) :
    R (Val D τ) := do
  let (o, len) ← cdTail data i stride
  pure (.cdRef h o len)

def decodeArg {Γ : RCtx} (data : Bytes) (i : Nat) (τ : STy) : EM E Γ (Val E.layout τ) :=
  match τ with
  | .bytes l =>
    match l with
    | .memory => do allocRef (Data.bytes (D := E.layout) (l := .memory) (← tailBytes data i))
    | .calldata => lift (cdArg E.layout data i 1 rfl)
    | _ => lift (decodeWord E.layout (wordAt data i) _)
  | .string l =>
    match l with
    | .memory => do allocRef (Data.string (D := E.layout) (l := .memory) (← tailBytes data i))
    | .calldata => lift (cdArg E.layout data i 1 rfl)
    | _ => lift (decodeWord E.layout (wordAt data i) _)
  | .array l σ len =>
    match l, len with
    | .memory, none =>
      if σ.isValueTy then do
        let off := wordAt data i
        if data.length < off + 32 then halt (.revert [])
        else
        let len := wordAt (data.drop off) 0
        if 2 ^ 64 ≤ len then lift (panic .alloc)
        else if off + 32 + 32 * len ≤ data.length then
          let xs ← (List.range len).mapM fun j => lift (decodeWord E.layout (wordAt (data.drop (off + 32)) j) σ)
          allocRef (Data.array (D := E.layout) (l := .memory) (n := none) xs.length (fun _ h => nomatch h)
            (fun k => .val (xs.get k)))
        else halt (.revert [])
      else halt (.stuck "dynamic ABI decoding of this type is not modelled")
    | .calldata, none =>
      if σ.cdElement then lift (cdArg E.layout data i σ.cdHeadBytes rfl)
      else halt (.stuck "calldata arrays of this type are not modelled")
    | _, _ => lift (decodeWord E.layout (wordAt data i) _)
  | τ => lift (decodeWord E.layout (wordAt data i) τ)

def decodeArgs {Γ : RCtx} (data : Bytes) : (τs : List STy) → Nat → EM E Γ (Vals E.layout τs)
  | [], _ => pure .nil
  | τ :: τs, i => do pure (.cons (← decodeArg data i τ) (← decodeArgs data τs (i + 1)))

def mkRet {D : Layout} : (rs : List STy) → RVals D rs → RVal D (STy.ret rs)
  | [_], .cons v .nil => v
  | [], vs => .tuple vs
  | _ :: _ :: _, vs => .tuple vs

def unRet {D : Layout} : (rs : List STy) → RVal D (STy.ret rs) → R (RVals D rs)
  | [_], v => pure (.cons v .nil)
  | [], _ => pure .nil
  | _ :: _ :: _, .tuple vs => pure vs
  | _ :: _ :: _, _ => stuck "return tuple"

def abiDecodeData {Γ : RCtx} (data : Bytes) (τs : List STy) : EM E Γ (RVal E.layout (STy.ret τs)) :=
  if data.length < 32 * τs.length then halt (.revert [])
  else do
    let vs ← decodeArgs data τs 0
    pure (mkRet τs vs.toR)

def cdWordAt (F : Fr) (off : Nat) : Nat := beValue (fitBytes 32 (F.cd.drop off))

def cdElems {Γ : RCtx} {σ : STy} (go : Nat → EM E Γ (Val E.layout σ)) (stride : Nat) :
    Nat → (m : Nat) → EM E Γ (Fin m → Data E.layout σ)
  | _, 0 => pure Fin.elim0
  | off, m + 1 => do
    let x ← go off
    let f ← cdElems go stride (off + stride) m
    pure (finCons (.val x) f)

def cdStaticToMem {Γ : RCtx} (F : Fr) : (σ : STy) → Nat → EM E Γ (Val E.layout σ)
  | .array .memory e (some m), off =>
    if 0 < e.cdStaticWords then do
      let xs ← cdElems (cdStaticToMem F e) e.cdHeadBytes off m
      allocRef (Data.array (D := E.layout) (l := .memory) (n := some m) m (fun _ h => by cases h; rfl) xs)
    else halt (.stuck "calldata conversion")
  | σ, off => lift (decodeWord E.layout (cdWordAt F off) σ)

def cdToMem {Γ : RCtx} (F : Fr) (τ : STy) (off len : Nat) : EM E Γ (RVal E.layout τ) :=
  if h : τ.loc? = some .calldata then return .val (.cdRef h off len) else
  match τ with
  | .bytes .memory => do
    return .val (← allocRef (Data.bytes (D := E.layout) (l := .memory) ((F.cd.drop off).take len)))
  | .string .memory => do
    return .val (← allocRef (Data.string (D := E.layout) (l := .memory) ((F.cd.drop off).take len)))
  | .array .memory (.array .memory e (some m)) none => do
    let xs ← cdElems (cdStaticToMem F (.array .memory e (some m)))
      (STy.array .memory e (some m)).cdHeadBytes off len
    return .val (← allocRef (Data.array (D := E.layout) (l := .memory) (n := none) len
      (fun _ h => nomatch h) xs))
  | .array .memory σ none => do
    let xs ← (List.range len).mapM fun j => lift (decodeWord E.layout (cdWordAt F (off + 32 * j)) σ)
    return .val (← allocRef (Data.array (D := E.layout) (l := .memory) (n := none) xs.length
      (fun _ h => nomatch h) (fun k => .val (xs.get k))))
  | .array .memory σ (some m) => do
    let xs ← cdElems (cdStaticToMem F σ) σ.cdHeadBytes off m
    return .val (← allocRef (Data.array (D := E.layout) (l := .memory) (n := some m) m
      (fun _ h => by cases h; rfl) xs))
  | _ => halt (.stuck "calldata conversion")

def sliceR {D : Layout} {τ : STy} (a : Val D τ) (s e : Nat) (toEnd : Bool) : R (Val D τ) :=
  match a with
  | .cdRef h off len =>
    let e := if toEnd then len else e
    let stride := τ.cdStride
    if e < s then .error (.revert [])
    else if len < e then .error (.revert [])
    else pure (.cdRef h (off+stride*s) (e-s))
  | _ => stuck "slice of a non-calldata value"

def cdByte {D : Layout} (F : Fr) (off len k : Nat) : R (Val D (.fixedBytes 1 (by decide))) :=
  if k < len then pure (Val.fixedBytes (n := 1) (h := by decide) [(F.cd.drop (off + k)).headD 0] rfl)
  else panic .index


def convRV {Γ : RCtx} (F : Fr) (n : Nat) {σ : STy} (τ : STy) (v : RVal E.layout σ) :
    EM E Γ (RVal E.layout τ) := do
  if h : σ = τ then return h ▸ v
  match σ, τ, v with
  | .rational q, τ, _ => return .val (← lift (constVal q τ))
  | .hexConst q _, .fixedBytes k hk, _ => return .val (mkBytes (n := k) (h := hk) (natBytes k q.toInt.toNat))
  | .hexConst q _, τ, _ => return .val (← lift (constVal q τ))
  | .stringLit bs, .bytes .memory, _ => return .val (← allocRef (Data.bytes (D := E.layout) (l := .memory) bs))
  | .stringLit bs, .string .memory, _ => return .val (← allocRef (Data.string (D := E.layout) (l := .memory) bs))
  | .stringLit bs, .fixedBytes k hk, _ => return .val (mkBytes (n := k) (h := hk) bs)
  | _, τ, .val (.storRef _ p) =>
    if τ.loc? = some .memory then return .val (← allocRef (← loadMem F n τ p))
    else return .val (← storRef τ p)
  | _, τ, .val (.memRef _ a) =>
    if h : τ.loc? = some .memory then return .val (.memRef h a) else halt (.stuck "memory to non-memory")
  | _, τ, .val (.cdRef _ off len) => cdToMem F τ off len
  | _, τ, .val x => return .val (← lift (convVal τ x))
  | _, _, _ => halt (.stuck "implicit conversion")

def Vals.nthRep {D : Layout} {σ : STy} : {m : Nat} → Vals D (List.replicate m σ) → Fin m → Val D σ
  | 0, _, i => i.elim0
  | _ + 1, .cons v _, ⟨0, _⟩ => v
  | _ + 1, .cons _ vs, ⟨i + 1, h⟩ => Vals.nthRep vs ⟨i, Nat.lt_of_succ_lt_succ h⟩

def inlineData {D : Layout} {σ : STy} {m : Nat} (vs : Vals D (List.replicate m σ)) :
    Data D (.array .memory σ (some m)) :=
  .array m (fun _ h => (Option.some.inj h).symm) (fun i => .val (vs.nthRep i))

def newData {D : Layout} (τ : STy) (len : Nat) : R (Data D τ) :=
  match τ with
  | .bytes _ => pure (.bytes (List.replicate len 0))
  | .string _ => pure (.string (List.replicate len 0))
  | .array _ σ none =>
    match Val.default D σ with
    | some z => pure (.array len (fun _ h => nomatch h) (fun _ => .val z))
    | none => stuck "new of this element type"
  | _ => stuck "new of this type"

def RVal.untuple {D : Layout} {σs : List STy} : RVal D (.tuple σs) → R (RVals D σs)
  | .tuple vs => pure vs
  | _ => stuck "not a tuple"

def pushVals {Γ' : RCtx} (F : Fr) (n : Nat) : (slots : List (Option STy)) → {σs : List STy} →
    RVals E.layout σs → {Γ : RCtx} → Locals E.layout Γ → EM E Γ' (Locals E.layout (pushTys slots Γ))
  | [], _, .nil, _, l => pure l
  | Option.none :: ss, _, .cons _ vs, _, l => pushVals F n ss vs l
  | Option.some τ :: ss, _, .cons v vs, _, l => do
    let x ← getV (← convRV F n τ v)
    pushVals F n ss vs (.cons x l)
  | _, _, _, _, _ => halt (.stuck "tuple declaration arity")

def convExplicitRV {Γ : RCtx} (F : Fr) (n : Nat) {σ : STy} (τ : STy) (v : RVal E.layout σ) :
    EM E Γ (RVal E.layout τ) := do
  match σ, v with
  | .rational q, _ => return .val (← lift (constExplicit q τ))
  | .hexConst q _, _ =>
    match τ with
    | .fixedBytes k hk => return .val (mkBytes (n := k) (h := hk) (natBytes k q.toInt.toNat))
    | τ => return .val (← lift (constExplicit q τ))
  | _, .val (.memRef _ a) =>
    match τ with
    | .fixedBytes k hk => return .val (mkBytes (n := k) (h := hk) (← heapBytes a))
    | τ => if h : τ.loc? = some .memory then return .val (.memRef h a) else convRV F n τ v
  | _, .val (.storRef _ p) =>
    match τ with
    | .fixedBytes k hk => return .val (mkBytes (n := k) (h := hk) (← bytesOfRV F n v))
    | τ => if h : τ.loc? = some .storage then return .val (.storRef h p) else convRV F n τ v
  | _, .val (.cdRef _ off len) =>
    match τ with
    | .fixedBytes k hk => return .val (mkBytes (n := k) (h := hk) ((F.cd.drop off).take len))
    | τ => convRV F n τ v
  | _, .val x =>
    if τ.byRef then convRV F n τ v else return .val (← lift (convExplicitVal τ x))
  | _, _ => convRV F n τ v

def RVals.vals {D : Layout} {τs : List STy} (vs : RVals D τs) : R (Vals D τs) := vs.toVals


inductive Loc (D : Layout) (Γ : RCtx) : STy → Type where
  | local {τ : STy} (i : Idx Γ τ) : Loc D Γ τ
  | stor {τ : STy} (p : SPath) : Loc D Γ τ
  | mem {τ : STy} (a i : Nat) : Loc D Γ τ
  | memByte (a i : Nat) : Loc D Γ (.fixedBytes 1 (by decide))
  | cd {τ : STy} (off : Nat) : Loc D Γ τ
  | cdBytes (base index : Nat) : Loc D Γ (.bytes .calldata)
  | cdString (base index : Nat) : Loc D Γ (.string .calldata)
  | cdArray {σ : STy} (base index : Nat) : Loc D Γ (.array .calldata σ none)
  | cdFixedArray {σ : STy} (length offset : Nat) : Loc D Γ (.array .calldata σ (some length))

def memElem {Γ : RCtx} (a i : Nat) (τ : STy) : EM E Γ (Val E.layout τ) := do
  match ← heapObj a with
  | ⟨_, .array len _ xs⟩ =>
    if h : i < len then
      let ⟨σ, x⟩ : Σ σ, Data E.layout σ := ⟨_, xs ⟨i, h⟩⟩
      if e : σ = τ then lift (e ▸ x).asVal else halt (.stuck "element type")
    else panicM
  | ⟨_, .struct fs⟩ => lift ((← lift (fs.nth i τ)).asVal)
  | _ => halt (.stuck "not an aggregate")
where
  panicM {α : Type} : EM E Γ α := lift (panic .index)

def readLoc {Γ : RCtx} (F : Fr) {τ : STy} : Loc E.layout Γ τ → EM E Γ (Val E.layout τ)
  | .local i => do return (← locals).get i
  | .stor p => if τ.byRef then storRef τ p else readAt F p τ
  | .mem a i => memElem a i τ
  | .memByte a i => do
    let bs ← heapBytes a
    match bs[i]? with
    | some b => return Val.fixedBytes (n := 1) (h := by decide) [b] rfl
    | none => lift (panic .index)
  | .cd off => lift (decodeWord E.layout (cdWordAt F off) τ)
  | .cdBytes base index => do
    let (offset,length) ← lift (cdNested F base index 1)
    pure (.cdRef rfl offset length)
  | .cdString base index => do
    let (offset,length) ← lift (cdNested F base index 1)
    pure (.cdRef rfl offset length)
  | .cdArray (σ := σ) base index => do
    let (offset,length) ← lift (cdNested F base index σ.cdHeadBytes)
    pure (.cdRef rfl offset length)
  | .cdFixedArray length offset => pure (.cdRef rfl offset length)

def memSet {Γ : RCtx} (a i : Nat) {τ : STy} (v : Val E.layout τ) : EM E Γ Unit := do
  match ← heapObj a with
  | ⟨_, .array (l := l') (τ := ρ) (n := k') len hl xs⟩ =>
    if h : i < len then
      if e : τ = ρ then
        heapPut a ⟨.array l' ρ k', .array len hl (fun j => if j.val = i then e ▸ Data.val v else xs j)⟩
      else halt (.stuck "element type")
    else lift (panic .index)
  | ⟨_, .struct (l := l') (d := d') fs⟩ => heapPut a ⟨.struct l' d', .struct (← lift (fs.setNth i (Data.val v)))⟩
  | _ => halt (.stuck "not an aggregate")

def writeLoc {Γ : RCtx} (F : Fr) (n : Nat) {τ : STy} (loc : Loc E.layout Γ τ) (v : Val E.layout τ) :
    EM E Γ Unit :=
  match loc with
  | .local i => do setLocals ((← locals).set i v)
  | .stor p => if τ.byRef then storeVal F n τ p v else writeAt F p v
  | .mem a i => memSet a i v
  | .memByte a i => do
    let b := match v with | .fixedBytes bs _ => bs.headD 0
    match ← heapObj a with
    | ⟨_, .bytes (l := l') bs⟩ =>
      if i < bs.length then heapPut a ⟨.bytes l', .bytes (bs.set i b)⟩ else lift (panic .index)
    | ⟨_, .string (l := l') bs⟩ =>
      if i < bs.length then heapPut a ⟨.string l', .string (bs.set i b)⟩ else lift (panic .index)
    | _ => halt (.stuck "not bytes")
  | .cd _ => halt (.stuck "calldata is read only")
  | .cdBytes _ _ => halt (.stuck "calldata is read only")
  | .cdString _ _ => halt (.stuck "calldata is read only")
  | .cdArray _ _ => halt (.stuck "calldata is read only")
  | .cdFixedArray _ _ => halt (.stuck "calldata is read only")

def deleteLoc {Γ : RCtx} (F : Fr) (n : Nat) {τ : STy} (loc : Loc E.layout Γ τ) : EM E Γ Unit :=
  match loc with
  | .stor p => if τ.byRef then deleteStor F n τ p else setCell F p none
  | loc => do writeLoc F n loc (← zeroVal n τ)


def lengthOf {Γ : RCtx} (F : Fr) {τ : STy} (v : Val E.layout τ) : EM E Γ Nat :=
  match τ, v with
  | .array _ _ (some m), _ => pure m
  | _, .storRef _ p => readLen F p
  | _, .cdRef _ _ len => pure len
  | _, .memRef _ a => do
    match ← heapObj a with
    | ⟨_, .array len _ _⟩ => pure len
    | ⟨_, .bytes bs⟩ | ⟨_, .string bs⟩ => pure bs.length
    | _ => halt (.stuck "length")
  | .fixedBytes k _, _ => pure k
  | _, _ => halt (.stuck "length")

def cdIndexLoc {D : Layout} {Γ : RCtx} (off i : Nat) : (σ : STy) → Loc D Γ σ
  | .bytes .calldata => .cdBytes off i
  | .string .calldata => .cdString off i
  | .array .calldata _ none => .cdArray off i
  | .array .calldata σ (some length) =>
    if 0 < (STy.array .calldata σ (some length)).cdStaticWords then
      .cdFixedArray length (off+(STy.array .calldata σ (some length)).cdHeadBytes*i)
    else .cd (off+32*i)
  | _ => .cd (off + 32 * i)

def indexLoc {Γ : RCtx} (F : Fr) {l : DataLoc} {σ : STy} {k : Option Nat}
    (a : Val E.layout (.array l σ k)) (i : Nat) : EM E Γ (Loc E.layout Γ σ) := do
  let len ← lengthOf F a
  if i < len then
    match a with
    | .storRef _ p => pure (.stor (p.go (.index i)))
    | .memRef _ addr => pure (.mem addr i)
    | .cdRef _ off _ =>
      if σ.isValueTy then pure (.cd (off + 32 * i)) else pure (cdIndexLoc off i σ)
  else lift (panic .index)

def keyStep {Γ : RCtx} (F : Fr) (n : Nat) {τ : STy} (k : RVal E.layout τ) : EM E Γ Step := do
  match τ, k with
  | .bytes _, k | .string _, k | .stringLit _, k => pure (.key (← bytesOfRV F n k))
  | _, .val x =>
    match x.word with
    | some w => pure (.key (wordBytes w))
    | none => halt (.stuck "mapping key")
  | _, _ => halt (.stuck "mapping key")

def indexNat {Γ : RCtx} {σ : STy} (v : RVal E.layout σ) : EM E Γ Nat := lift v.amount

abbrev L0 (E : Env) : Locals E.layout [] := .nil


inductive Out (D : Layout) (Γ Γ' : RCtx) where
  | normal (l : Locals D Γ')
  | brk (l : Locals D Γ)
  | cont (l : Locals D Γ)
  | ret (l : Locals D Γ)

structure Ph (E : Env) where
  body : RBody E
  rest : List (RModInv E body.locals)
  orig : Locals E.layout body.locals

def Out.up {D : Layout} {Γ₁ Γ₂ : RCtx} (Γ₀ : RCtx) : Out D Γ₁ Γ₂ → R (Out D Γ₀ Γ₂)
  | .normal l => pure (.normal l)
  | .brk l => do pure (.brk (← l.restore Γ₀))
  | .cont l => do pure (.cont (← l.restore Γ₀))
  | .ret l => do pure (.ret (← l.restore Γ₀))

def Out.close {D : Layout} {Γ Γ' : RCtx} : Out D Γ Γ' → R (Out D Γ Γ)
  | .normal l => do pure (.normal (← l.restore Γ))
  | .brk l => pure (.brk l)
  | .cont l => pure (.cont l)
  | .ret l => pure (.ret l)


def Env.fnIn (E : Env) (s : String) (x : String) (ps : List STy) : List Decl :=
  (E.declared (some s) x).filter fun d =>
    d.kind == .function && match d.fnSig E with
      | some (ps', _) => STy.sameList ps ps'
      | none => false

def Glob.dispatchFn (G : Glob E) (c : String) (d : Decl) : Decl :=
  match d.fnSig E with
  | some (ps, _) =>
    let chain := (E.linearize c).getD [c]
    if d.scope.isSome && chain.any (some · == d.scope) then
      ((chain.findSome? fun s => (E.fnIn s d.name ps).find? fun d' => (G.prog.body d').isSome)).getD d
    else d
  | none => d

def Glob.dispatchMod (G : Glob E) (c : String) (m : Decl) : Decl :=
  let chain := (E.linearize c).getD [c]
  if m.scope.isSome && chain.any (some · == m.scope) then
    (chain.findSome? fun s => (E.declared (some s) m.name).find? fun d' =>
      d'.kind == .modifier && (G.prog.body d').isSome).getD m
  else m

def Decl.specialPayable (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .receive, _, _ => true
  | .fallback, _, .fallback _ _ m _ _ _ _ => m == some .payable
  | _, _, _ => false

def Env.exposed (E : Env) (c : String) : List Decl :=
  ((E.linearize c).getD [c]).flatMap fun s =>
    E.decls.filter fun d => d.scope == some s && d.kind == .function &&
      (d.fnVis == some .external || d.fnVis == some .pub)

def Env.special (E : Env) (c : String) (k : DeclKind) : Option Decl :=
  ((E.linearize c).getD [c]).findSome? fun s => E.decls.find? fun d => d.scope == some s && d.kind == k

def Val.bytesOf {D : Layout} {τ : STy} : Val D τ → List UInt8
  | .fixedBytes bs _ => bs
  | _ => []

def copyInto {Γ : RCtx} (F : Fr) (n : Nat) (τ : STy) (p : SPath) {σ : STy} (v : RVal E.layout σ) :
    EM E Γ Unit :=
  match v with
  | .strLit bs => storeData F n τ p (Data.bytes (D := E.layout) (l := .memory) bs)
  | .val (.cdRef _ off len) => do
    storeVal F n τ p (← getV (← cdToMem F (σ.withLoc .memory) off len))
  | .val x => storeVal F n τ p x
  | _ => halt (.stuck "copy source")


def getterSig : STy → List STy × STy
  | .mapping k v => let (ps, r) := getterSig v; (k :: ps, r)
  | .array _ τ _ => let (ps, r) := getterSig τ; (.int IntTy.u256 :: ps, r)
  | τ => ([], τ)

def Decl.isPublicVar (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .stateVar, _, .stateVar _ (some .pub) _ _ _ _ _ => true
  | _, _, _ => false

def Env.getters (E : Env) (c : String) : List (Decl × List STy × STy) :=
  ((E.linearize c).getD [c]).flatMap fun s =>
    (E.decls.filter fun d => d.scope == some s && d.isPublicVar).filterMap fun d =>
      (d.varTy E).map fun τ => (d, (getterSig τ).1, (getterSig τ).2)

def getterPath {Γ : RCtx} (F : Fr) (n : Nat) (data : Bytes) : STy → SPath → Nat → EM E Γ (SPath × STy)
  | .mapping k v, p, i => do
    let key ← lift (decodeWord E.layout (wordAt data i) k)
    getterPath F n data v (p.go (← keyStep F n (τ := k) (.val key))) (i + 1)
  | .array _ τ len, p, i => do
    let w := wordAt data i
    let size ← match len with
      | some m => pure m
      | none => readLen F p
    if w < size then getterPath F n data τ (p.go (.index w)) (i + 1) else lift (panic .index)
  | τ, p, _ => pure (p, τ)

def Glob.pickFn (G : Glob E) (F : Fr) (input : Bytes) : Option Decl :=
  (E.exposed F.contract).find? fun d => (G.prog.body (G.dispatchFn F.contract d)).isSome && match d.fnSig E with
    | some (ps, _) => G.selector (sigOf E.layout d.name ps) == input.take 4
    | none => false

def Glob.pickGetter (G : Glob E) (F : Fr) (input : Bytes) : Option (Decl × List STy × STy) :=
  (E.getters F.contract).find? fun (d, ps, _) =>
    !input.isEmpty && G.selector (sigOf E.layout d.name ps) == input.take 4

def Glob.contractAt (G : Glob E) (k : Nat) : Option String := G.prog.contracts[k]?

def zeroVals {Γ : RCtx} (n : Nat) : (τs : List STy) → EM E Γ (Vals E.layout τs)
  | [] => pure .nil
  | τ :: τs => do pure (.cons (← zeroVal n τ) (← zeroVals n τs))

def retVals {D : Layout} {Γ : RCtx} (l : Locals D Γ) (base : Nat) : (rs : List STy) → R (RVals D rs)
  | [] => pure .nil
  | r :: rs => do pure (.cons (.val (← l.getAt (base + rs.length) r)) (← retVals l base rs))

def instanceAt {Γ : RCtx} (G : Glob E) (a : Address) : EM E Γ (Option String) := do
  match ((← st).ex.world.accounts a).code with
  | some k => pure (G.contractAt k)
  | none => pure none

def emitEvent {Γ : RCtx} (e : Event)
    (plan : FailureExecution.RuntimePlan := none) : EM E Γ Unit :=
  match plan with
  | none => modSt fun s => { s with events := s.events ++ [e] }
  | some _ => do
    FailureExecution.check plan
    modSt fun s => { s with events := s.events ++ [e] }
    modSt fun s => { s with resource := s.resource.advanceEvent }
    FailureExecution.check plan

def credit {Γ : RCtx} (a : Address) (v : Word) : EM E Γ Unit := do
  let b := ((← st).ex.world.accounts a).balance
  if _h : b + v.val < 2 ^ 256 then
    modSt fun s => { s with ex := s.ex.apply (.account a fun x => x.withBalance (b + v.val)) }
  else halt (.revert [])

def debit {Γ : RCtx} (a : Address) (v : Word) : EM E Γ Bool := do
  let b := ((← st).ex.world.accounts a).balance
  if _h : v.val ≤ b then
    modSt fun s => { s with ex := s.ex.apply (.account a fun x => x.withBalance (b - v.val)) }
    pure true
  else pure false

def mark {Γ : RCtx} : EM E Γ (Nat × Nat × Heap E.layout) := do
  let s ← st
  pure (s.ex.journal.length, s.logs.length, s.heap)

def rollbackTo {Γ : RCtx} (m : Nat × Nat × Heap E.layout) : EM E Γ Unit :=
  modSt fun s => { s with ex := s.ex.undoN (s.ex.journal.length - m.1), logs := s.logs.drop (s.logs.length - m.2.1) }

def reraise {Γ : RCtx} : Outcome → EM E Γ Bytes
  | .success d => pure d
  | .revert d => halt (.revert d)

def extReturn {Γ : RCtx} (rs : List STy) (out : Outcome) : EM E Γ (RVal E.layout (STy.ret rs)) := do
  let data ← reraise out
  if data.length < 32 * rs.length then halt (.revert [])
  return mkRet rs ((← lift (decodeVals E.layout data rs 0)).toR)

def zeroInner {Γ' : RCtx} (n : Nat) : (k : Nat) → {Γ : RCtx} → Locals E.layout Γ → EM E Γ' (Locals E.layout Γ)
  | 0, _, l => pure l
  | _ + 1, _, .nil => pure .nil
  | k + 1, _, .cons (τ := τ) _ r => do pure (.cons (← zeroVal n τ) (← zeroInner n k r))

def AssignOp.binOp : AssignOp → BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .bitAnd => .bitAnd | .bitOr => .bitOr | .bitXor => .bitXor
  | .shl => .shl | .sar => .sar | .shr => .shr | .assign => .add

def fieldsOf {Γ : RCtx} {D : Layout} : {ps : List STy} → Vals D ps → (τs : List STy) → EM E Γ (DataList D τs)
  | _, .nil, [] => pure .nil
  | _, .nil, _ :: _ => halt (.stuck "member count")
  | _, .cons _ _, [] => halt (.stuck "member count")
  | _, .cons (τ := σ) v vs, τ :: τs => do
    if h : σ = τ then pure (.cons (.val (h ▸ v)) (← fieldsOf vs τs)) else halt (.stuck "member type")

def ret32 {Γ : RCtx} (τ : STy) (bs : Bytes) : EM E Γ (RVal E.layout τ) :=
  match τ with
  | .fixedBytes k hk => pure (.val (mkBytes (n := k) (h := hk) bs))
  | _ => halt (.stuck "digest type")

def setRets {D : Layout} {Γ : RCtx} (l : Locals D Γ) (base : Nat) : {rs : List STy} → Vals D rs → R (Locals D Γ)
  | _, .nil => pure l
  | _, .cons (τs := τs) v vs => do setRets (← l.setAt (base + τs.length) v) base vs



mutual

def evalE (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τ : STy} (e : RExpr E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  let run : EM E Γ (RVal E.layout τ) :=
    match e with
    | .const q => pure (.const q)
    | .bytesLit nl len => pure (.hex nl.value len)
    | .addressLit ds =>
      let v := ds.foldl (fun acc d => acc * 16 + d.val) 0
      pure (.val (.address ⟨v % 2 ^ 160, Nat.mod_lt _ (by decide)⟩))
    | .bool b => pure (.val (.bool b))
    | .str bs => pure (.strLit bs)
    | .local i => do return .val ((← locals).get i)
    | .state (τ := τ) d _ =>
      if d.isConst then do
        match G.prog.consts d with
        | some ri =>
          let (v, _) ← sub (L0 E) (evalE (plan := plan) (calldataKnown := calldataKnown) G F n ri.e)
          if h : ri.τ = τ then return h ▸ v else halt (.stuck "constant type")
        | none => halt (.stuck "constant without a value")
      else if τ.byRef then do return .val (← storRef τ d.path)
      else do return .val (← readAt F d.path τ)
    | .this _ => pure (.val (.contract F.this))
    | .tuple es => do return .tuple (← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n es)
    | .conv (τ := τ) a _ => do convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
    | .convExplicit (τ := τ) a _ => do convExplicitRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
    | .unary op a => do
      let x ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
      return .val (← lift (unaryVal F.checked op x))
    | .incDec inc pre l => do
      let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n l
      let old ← readLoc F loc
      let new ← lift (incDecVal F.checked inc old)
      writeLoc F n loc new
      return .val (if pre then new else old)
    | .delete l => do
      deleteLoc F n (← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n l)
      return RVal.unit
    | .binary op a b => do
      if op = .and || op = .or then
        let x ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
        match x.key with
        | some kx =>
          if (op = .and && kx = 0) || (op = .or && kx = 1) then return .val x
          else return .val (← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n b))
        | none => halt (.stuck "logical operand")
      else
        let (x, y) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n a b
        return .val (← lift (binVal F.checked op (← getV x) (← getV y)))
    | .compare op a b => do
      let (x, y) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n a b
      return .val (.bool (← lift (cmpVal op (← getV x) (← getV y))))
    | .compareConst op qa qb => do return .val (.bool (← lift (cmpConst op qa qb)))
    | .shiftLike op a b _ => do
      let (x, k) ← evalPair (plan := plan) (calldataKnown := calldataKnown) G F n a b
      return .val (← lift (shiftVal F.checked op (← lift k.amount) (← getV x)))
    | .cond c a b => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n c) with
      | .bool true => evalE (plan := plan) (calldataKnown := calldataKnown) G F n a
      | _ => evalE (plan := plan) (calldataKnown := calldataKnown) G F n b
    | .assign l rhs => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n rhs
      let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n l
      let x ← getV v
      writeLoc F n loc x
      return .val x
    | .compound (τ := τ) op l rhs _ => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n rhs
      let loc ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n l
      let old ← readLoc F loc
      let new ← match op.kind? with
        | some .shift =>
          lift (shiftVal F.checked (if op = .shl then .shl else if op = .sar then .sar else .shr) (← lift v.amount) old)
        | _ => do
          let y ← getV (← convRV F n τ v)
          lift (binVal F.checked (AssignOp.binOp op) old y)
      writeLoc F n loc new
      return .val new
    | .indexArray (τ := τ) a i _ => do
      let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n i)
      let loc ← indexLoc F av k
      return .val (← readLoc F loc)
    | .indexMapping (τv := τv) a k => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .storRef _ p =>
        let s ← keyStep F n (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n k)
        return .val (← readLoc F (Loc.stor (τ := τv) (p.go s)))
      | _ => halt (.stuck "mapping not in storage")
    | .indexBytes a i _ => do
      let av ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n i)
      match av with
      | .val (.fixedBytes bs _) =>
        match bs[k]? with
        | some b => return .val (Val.fixedBytes (n := 1) (h := by decide) [b] rfl)
        | none => lift (panic .index)
      | .val (.memRef _ addr) => return .val (← readLoc F (Loc.memByte addr k))
      | .val (.storRef _ p) =>
        if k < (← readLen F p) then return .val (← readAt F (p.go (.index k)) (.fixedBytes 1 (by decide)))
        else lift (panic .index)
      | .val (.cdRef _ off len) => return .val (← lift (cdByte F off len k))
      | _ => halt (.stuck "byte index")
    | .length (ρ := ρ) a _ => do
      let k ← lengthOf F (← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a))
      match ρ with
      | .int t => return .val (intWrap t k)
      | _ => halt (.stuck "length type")
    | .payable a => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .address x | .contract x => return .val (.address x)
      | _ => halt (.stuck "payable")
    | .call (rs := rs) d _ args => do
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      let (r, _) ← sub (L0 E) (callInternal (plan := plan) (calldataKnown := calldataKnown) G F n d vs rs)
      return r
    | .magic (τ := τ) b m _ =>
      match b, m, τ with
      | .msg, "sender", .address _ => pure (.val (.address F.sender))
      | .msg, "value", .int t => do return .val (← lift (mkInt t F.value.val))
      | .block, "timestamp", .int t => do return .val (← lift (mkInt t G.timestamp.val))
      | _, _, _ => halt (.stuck "magic member")
    | .balance a => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .address x =>
        let s ← st
        let w := match (s.ex.world.accounts x).code with
          | some _ => Monetary.wordView (s.ex.world.accounts x).balance
          | none => G.fixed.ledger G.balance0 s.events x
        return .val (intWrap IntTy.u256 w.val)
    | .builtin (τ := τ) b args _ => evalBuiltin (plan := plan) (calldataKnown := calldataKnown) G F n b args τ
    | .member (τ := τ) a i _ => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .storRef _ p => return .val (← readLoc F (Loc.stor (τ := τ) (p.go (.field i))))
      | .memRef _ addr => return .val (← readLoc F (Loc.mem (τ := τ) addr i))
      | _ => halt (.stuck "member of calldata")
    | .structNew (dn := dn) _ args => do
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      let fs ← fieldsOf vs (E.layout.fields dn)
      return .val (← allocRef (Data.struct (l := .memory) (d := dn) fs))
    | .extCall (rs := rs) target d _ value args => do
      let a ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n target) with
        | .contract x => pure x
      let v ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n value) with
        | .int x _ => pure x
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      let ps := match d.fnSig E with | some (ps, _) => ps | none => []
      let input := G.selector (sigOf E.layout d.name ps) ++ (← encodeVals F n false vs.toR)
      if (← instanceAt G a).isNone && !G.hasCode (← st).events a then halt (.revert [])
      let (out, _) ← sub (L0 E) (callAddr (plan := plan) G F n a ⟨v.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ input
        (d.fnMut == some .view || d.fnMut == some .pure))
      extReturn rs out
    | .transfer a v => do
      match ← pay (plan := plan) (calldataKnown := calldataKnown) G F n a v with
      | .success _ => return RVal.unit
      | .revert d => halt (.revert d)
    | .send a v => do
      match ← pay (plan := plan) (calldataKnown := calldataKnown) G F n a v with
      | .success _ => return .val (.bool true)
      | .revert _ => return .val (.bool false)
    | .abiEncode k args => do
      let vs ← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      let data ← match k, vs with
        | .encode, vs => encodeVals F n false vs
        | .encodePacked, vs => encodeVals F n true vs
        | .encodeWithSelector, .cons s vs => do
          let sel := (← getV (← convRV F n (.fixedBytes 4 (by decide)) s)).bytesOf
          pure (sel ++ (← encodeVals F n false vs))
        | .encodeWithSignature, .cons s vs => do
          let sig ← bytesOfRV F n s
          pure ((wordBytes (G.fixed.hash sig)).take 4 ++ (← encodeVals F n false vs))
        | _, _ => halt (.stuck "abi arguments")
      return .val (← allocRef (Data.bytes (l := .memory) data))
    | .assignCopy (τ := τ) l rhs _ => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n rhs
      match ← evalLoc (plan := plan) (calldataKnown := calldataKnown) G F n l with
      | .stor p =>
        copyInto F n τ p v
        return .val (← storRef τ p)
      | _ => halt (.stuck "copy target")
    | .abiDecode (τs := τs) data _ _ => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n data
      abiDecodeData (← bytesOfRV F n v) τs
    | .inlineArray args _ => do
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      return .val (← allocRef (inlineData vs))
    | .newArray (τ := τ) _ len _ => do
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n len)
      if 2 ^ 64 ≤ k then lift (panic .alloc)
      else return .val (← allocRef (← lift (newData τ k)))
    | .slice a _ s _ e _ toEnd => do
      let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
      let si ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n s)
      let ei ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e)
      return .val (← lift (sliceR av si ei toEnd))
  withLibraryCalldata calldataKnown τ run
termination_by structural n

def evalPair (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {σ τ : STy} (a : RExpr E Γ σ) (b : RExpr E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVal E.layout σ × RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match G.pipeline with
    | .legacy => do
      let y ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n b
      let x ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a
      pure (x, y)
    | .viaIR => do
      let x ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a
      let y ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n b
      pure (x, y)
termination_by structural n

def evalArgs (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τs : List STy} (es : RArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVals E.layout τs) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match es with
    | .nil => pure .nil
    | .cons e es => do
      let v ← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e
      pure (.cons v (← evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n es))
termination_by structural n

def evalConvArgs (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τs : List STy} (es : RConvArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (Vals E.layout τs) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match es with
    | .nil => pure .nil
    | .cons (τ := τ) e _ es => do
      let v ← getV (← convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e))
      pure (.cons v (← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n es))
termination_by structural n

def evalLoc (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τ : STy} (l : RLVal E Γ τ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (Loc E.layout Γ τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match l with
    | .local i => pure (.local i)
    | .state d _ _ => pure (.stor d.path)
    | .indexArray a _ i _ => do
      let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n i)
      indexLoc F av k
    | .indexMapping a k => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .storRef _ p => pure (.stor (p.go (← keyStep F n (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n k))))
      | _ => halt (.stuck "mapping not in storage")
    | .indexBytes a _ i _ => do
      let av ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a)
      let k ← indexNat (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n i)
      match av with
      | .memRef _ addr => pure (.memByte addr k)
      | .storRef _ p =>
        if k < (← readLen F p) then pure (.stor (p.go (.index k))) else lift (panic .index)
      | _ => halt (.stuck "byte index")
    | .member a _ i _ => do
      match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .storRef _ p => pure (.stor (p.go (.field i)))
      | .memRef _ addr => pure (.mem addr i)
      | _ => halt (.stuck "member")
termination_by structural n

def evalBuiltin (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {σs : List STy} (b : Builtin)
    (args : RArgs E Γ σs) (τ : STy) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ (RVal E.layout τ) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let vs ← if (b = .addmod || b = .mulmod) && G.pipeline = .legacy then evalArgsRev (plan := plan) (calldataKnown := calldataKnown) G F n args
      else evalArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
    let res : EM E Γ (RVal E.layout τ) := do
      if h : τ = .tuple [] then return h ▸ RVal.unit else halt (.stuck "builtin result")
    let none' : EM E Γ (RVal E.layout τ) := halt (.stuck "builtin")
    let hashArg : EM E Γ Bytes := match vs with
      | .cons x _ => do bytesOfRV F n (← convRV F n (.bytes .memory) x)
      | .nil => halt (.stuck "builtin")
    match b with
    | .require =>
      match vs with
      | .cons c rest => do
        match ← getV c with
        | .bool true => res
        | _ =>
          match rest with
          | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
          | _ => halt (.revert [])
      | .nil => none'
    | .assert =>
      match vs with
      | .cons c _ => do
        match ← getV c with
        | .bool true => res
        | _ => lift (panic .assert)
      | .nil => none'
    | .revert =>
      match vs with
      | .nil => halt (.revert [])
      | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
    | .keccak256 => do ret32 τ (wordBytes (G.fixed.hash (← hashArg)))
    | .sha256 => do ret32 τ ((G.fixed.evm.precompile .sha256 (← hashArg)).getD [])
    | .ripemd160 => do ret32 τ (((G.fixed.evm.precompile .ripemd160 (← hashArg)).getD []).drop 12)
    | .addmod | .mulmod =>
      match vs with
      | .nil => none'
      | .cons x r1 =>
      match r1 with
      | .nil => none'
      | .cons y r2 =>
      match r2 with
      | .nil => none'
      | .cons k _ => do
        let u := fun {σ : STy} (v : RVal E.layout σ) => do
          match ← getV (← convRV F n (.int IntTy.u256) v) with
          | .int i _ => pure i
        let (a, c, m) ← match G.pipeline with
          | .legacy => do let m ← u k; let c ← u y; let a ← u x; pure (a, c, m)
          | .viaIR => do let a ← u x; let c ← u y; let m ← u k; pure (a, c, m)
        if m = 0 then lift (panic .divZero)
        else
          let r := if b = .addmod then (a + c) % m else (a * c) % m
          match τ with
          | .int t => return .val (intWrap t r)
          | _ => halt (.stuck "addmod type")
    | .ecrecover =>
      match vs with
      | .nil => none'
      | .cons h r1 =>
      match r1 with
      | .nil => none'
      | .cons v r2 =>
      match r2 with
      | .nil => none'
      | .cons r r3 =>
      match r3 with
      | .nil => none'
      | .cons s _ => do
        let w := fun {σ : STy} (x : RVal E.layout σ) (ρ : STy) => do
          match (← getV (← convRV F n ρ x)).word with
          | some w => pure (wordBytes w)
          | none => halt (.stuck "ecrecover argument")
        let input := (← w h STy.bytes32) ++ (← w v (.int IntTy.u8)) ++ (← w r STy.bytes32) ++ (← w s STy.bytes32)
        let out := (G.fixed.evm.precompile .ecrecover input).getD []
        match τ with
        | .address _ => return .val (.address ⟨beValue out % 2 ^ 160, Nat.mod_lt _ (by decide)⟩)
        | _ => halt (.stuck "ecrecover type")
    | _ => none'
termination_by structural n

def evalArgsRev (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} {τs : List STy} (es : RArgs E Γ τs) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVals E.layout τs) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
    match es with
    | .nil => pure .nil
    | .cons e es => do
      let vs ← evalArgsRev (plan := plan) (calldataKnown := calldataKnown) G F n es
      pure (.cons (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e) vs)
termination_by structural n

def pay (G : Glob E) (F : Fr) (n : Nat) {Γ : RCtx} (a : RExpr E Γ (.address true))
    (v : RExpr E Γ (.int IntTy.u256)) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E Γ Outcome :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let x ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n a) with
      | .address x => pure x
    let w ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n v) with
      | .int i _ => pure i
    let (out, _) ← sub (L0 E) (callAddr (plan := plan) G F n x ⟨w.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ [] false)
    pure out
termination_by structural n

def execS (G : Glob E) (F : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {R : List STy} {M : Bool}
    {k : SCtx} {Γ Γ' : RCtx} (s : RStmt E R M k Γ Γ') (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E [] (Out E.layout Γ Γ') :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  match s with
  | .expr e => do
    let (_, l') ← sub l (evalE (plan := plan) (calldataKnown := calldataKnown) G F n e)
    pure (.normal l')
  | .placeholder _ => do
    match ph with
    | none => halt (.stuck "placeholder outside a modifier")
    | some ph =>
      let ⟨Γf, lf⟩ := (← st).fnLocals
      if h : Γf = ph.body.locals then
        let cur : Locals E.layout ph.body.locals := h ▸ lf
        let lin ← match G.pipeline with
          | .legacy => pure cur
          | .viaIR => zeroInner n ph.body.rs.length ph.orig
        let lout ← runMods (plan := plan) (calldataKnown := calldataKnown) G F n ph.body ph.rest lin
        modSt fun s => { s with fnLocals := ⟨_, lout⟩ }
        pure (.normal l)
      else halt (.stuck "placeholder frame")
  | .declVar τ => do
    let (v, l') ← sub l (zeroVal (E := E) n τ)
    pure (.normal (.cons v l'))
  | .declInit (τ := τ) e _ => do
    let (v, l') ← sub l (do getV (← convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e)))
    pure (.normal (.cons v l'))
  | .declTuple slots e _ => do
    let (vs, l') ← sub l (do lift (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e).untuple)
    let (l'', _) ← sub l' (pushVals F n slots vs l')
    pure (.normal l'')
  | .block b => do
    let out ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph b l
    lift out.close
  | .ifThen c t => do
    let (cv, l1) ← sub l (evalE (plan := plan) (calldataKnown := calldataKnown) G F n c)
    match ← getV cv with
    | .bool true => do lift (← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph t l1).close
    | _ => pure (.normal l1)
  | .ifElse c t f => do
    let (cv, l1) ← sub l (evalE (plan := plan) (calldataKnown := calldataKnown) G F n c)
    match ← getV cv with
    | .bool true => do lift (← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph t l1).close
    | _ => do lift (← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph f l1).close
  | .whileLoop (l := lp) c body => do
    let (cv, l1) ← sub l (evalE (plan := plan) (calldataKnown := calldataKnown) G F n c)
    match ← getV cv with
    | .bool true =>
      match ← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph body l1 with
      | .normal l2 => execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph (.whileLoop (l := lp) c body) (← lift (l2.restore _))
      | .cont l2 => execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph (.whileLoop (l := lp) c body) l2
      | .brk l2 => pure (.normal l2)
      | .ret l2 => pure (.ret l2)
    | _ => pure (.normal l1)
  | .doWhile (l := lp) body c => do
    let l1 ← match ← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph body l with
      | .normal l2 => lift (l2.restore _)
      | .cont l2 => pure l2
      | .brk l2 => return .normal l2
      | .ret l2 => return .ret l2
    let (cv, l3) ← sub l1 (evalE (plan := plan) (calldataKnown := calldataKnown) G F n c)
    match ← getV cv with
    | .bool true => execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph (.doWhile (l := lp) body c) l3
    | _ => pure (.normal l3)
  | .forLoop init c post body => do
    match ← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph init l with
    | .normal l1 =>
      match ← forIter (plan := plan) (calldataKnown := calldataKnown) G F n nps ph c post body l1 with
      | .normal l2 => pure (.normal (← lift (l2.restore _)))
      | .ret l2 => pure (.ret (← lift (l2.restore _)))
      | _ => halt (.stuck "for loop")
    | _ => halt (.stuck "for initializer")
  | .skip => pure (.normal l)
  | .brk => pure (.brk l)
  | .cont => pure (.cont l)
  | .ret _ => pure (.ret l)
  | .retVal (τ := τ) hR e _ => do
    let (v, l1) ← sub l (do getV (← convRV F n τ (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n e)))
    let base := Γ.length - (nps + R.length)
    pure (.ret (← lift (l1.setAt base v)))
  | .retTuple es => do
    let (vs, l1) ← sub l (evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n es)
    pure (.ret (← lift (setRets l1 (Γ.length - (nps + R.length)) vs)))
  | .emit (ps := ps) ev _ args => do
    let (vs, l1) ← sub l (evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args)
    let data ← encodeVals F n false vs.toR
    if F.static then halt (.revert [])
    modSt fun s => { s with logs := (F.this, G.selector (sigOf E.layout ev.name ps) ++ data) :: s.logs }
    pure (.normal l1)
  | .revertError (ps := ps) er _ args => do
    let (vs, _) ← sub l (evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args)
    let data ← encodeVals F n false vs.toR
    halt (.revert (G.selector (sigOf E.layout er.name ps) ++ data))
  | .rethrow i => do
    match l.get i with
    | .memRef _ a => halt (.revert (← heapBytes a))
    | _ => halt (.stuck "rethrow")
  | .tryLibrary (rs := rs) d _ _ args ok cat => do
    let (argv, l1) ← sub l (evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args)
    let result ← callLibrary (plan := plan) G F n d argv rs
    match result with
    | .ok values => do
      let o ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph ok (values.onto l1)
      lift (← lift (o.up Γ)).close
    | .error data =>
      match errorStringBytes data with
      | none => halt (.revert data)
      | some message => do
        let text ← allocRef (Data.string (D := E.layout) (l := .memory) message)
        let o ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph cat (.cons text l1)
        lift (← lift (o.up Γ)).close
  | .tryCall (rs := rs) target d _ args ok cbind cat => do
    let (out, l1) ← sub l (do
      let a ← match ← getV (← evalE (plan := plan) (calldataKnown := calldataKnown) G F n target) with
        | .contract x => pure x
      let vs ← evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n args
      let ps := match d.fnSig E with | some (ps, _) => ps | none => []
      let input := G.selector (sigOf E.layout d.name ps) ++ (← encodeVals F n false vs.toR)
      if (← instanceAt G a).isNone && !G.hasCode (← st).events a then halt (.revert [])
      let (out, _) ← sub (L0 E) (callAddr (plan := plan) G F n a ⟨0, by decide⟩ input
        (d.fnMut == some .view || d.fnMut == some .pure))
      pure out)
    match out with
    | .success data => do
      if data.length < 32 * rs.length then halt (.revert [])
      let vs ← lift (decodeVals E.layout data rs 0)
      let o ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph ok (vs.onto l1)
      lift (← lift (o.up Γ)).close
    | .revert data =>
      match cbind, cat with
      | true, cat => do
        let r ← allocRef (Data.bytes (D := E.layout) (l := .memory) data)
        let o ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph cat (.cons r l1)
        lift (← lift (o.up Γ)).close
      | false, cat => do
        let o ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph cat l1
        lift o.close
termination_by structural n

def forIter (G : Glob E) (F : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {R : List STy} {M : Bool}
    {u : Bool} {Γ₁ Γ₂ : RCtx} (c : ROptBool E Γ₁) (post : ROptExpr E Γ₁)
    (body : RStmt E R M ⟨true, u⟩ Γ₁ Γ₂) (l : Locals E.layout Γ₁) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E [] (Out E.layout Γ₁ Γ₁) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let (go, l1) ← match c with
      | .none => pure (true, l)
      | .some ce => do
        let (cv, l1) ← sub l (evalE (plan := plan) (calldataKnown := calldataKnown) G F n ce)
        match ← getV cv with
        | .bool b => pure (b, l1)
    if !go then return .normal l1
    let l2 ← match ← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph body l1 with
      | .normal l2 => lift (l2.restore _)
      | .cont l2 => pure l2
      | .brk l2 => return .normal l2
      | .ret l2 => return .ret l2
    let l3 ← match post with
      | .none => pure l2
      | .some pe => do pure (← sub l2 (evalE (plan := plan) (calldataKnown := calldataKnown) G F n pe)).2
    forIter (plan := plan) (calldataKnown := calldataKnown) G F n nps ph c post body l3
termination_by structural n

def execItems (G : Glob E) (F : Fr) (n : Nat) (nps : Nat) (ph : Option (Ph E)) {R : List STy} {M : Bool}
    {k : SCtx} {Γ Γ' : RCtx} (b : RItems E R M k Γ Γ') (l : Locals E.layout Γ) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E [] (Out E.layout Γ Γ') :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  match b with
  | .nil => pure (.normal l)
  | .stmt s rest => do
    match ← execS (plan := plan) (calldataKnown := calldataKnown) G F n nps ph s l with
    | .normal l1 => lift ((← execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph rest l1).up _)
    | .brk l1 => pure (.brk l1)
    | .cont l1 => pure (.cont l1)
    | .ret l1 => pure (.ret l1)
  | .unchecked inner rest => do
    match ← execItems (plan := plan) (calldataKnown := calldataKnown) G { F with checked := false } n nps ph inner l with
    | .normal l1 => execItems (plan := plan) (calldataKnown := calldataKnown) G F n nps ph rest (← lift (l1.restore _))
    | .brk l1 => pure (.brk l1)
    | .cont l1 => pure (.cont l1)
    | .ret l1 => pure (.ret l1)
termination_by structural n

def runMods (G : Glob E) (F : Fr) (n : Nat) (b : RBody E) (mods : List (RModInv E b.locals))
    (l : Locals E.layout b.locals) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E [] (Locals E.layout b.locals) :=
  match n with
  | 0 => halt .timeout
  | n + 1 =>
  match mods with
  | [] => do
    match ← execItems (plan := plan) (calldataKnown := calldataKnown) G F n b.ps.length none b.items l with
    | .normal l' => lift (l'.restore _)
    | .ret l' => pure l'
    | _ => halt (.stuck "break outside a loop")
  | m :: rest => do
    let (vs, l1) ← sub l (evalConvArgs (plan := plan) (calldataKnown := calldataKnown) G F n m.args)
    match G.prog.body (G.dispatchMod F.contract m.modifier) with
    | none => halt (.stuck "modifier without a body")
    | some mb =>
      let ml := vs.onto (L0 E)
      if h : m.ps.reverseAux [] = mb.locals then
        let saved := (← st).fnLocals
        modSt fun s => { s with fnLocals := ⟨_, l1⟩ }
        let r ← attempt (execItems (plan := plan) (calldataKnown := calldataKnown) G F n mb.ps.length (some ⟨b, rest, l1⟩) mb.items (h ▸ ml))
        let ⟨Γf, lf⟩ := (← st).fnLocals
        modSt fun s => { s with fnLocals := saved }
        if let .error hl := r then halt hl
        if e : Γf = b.locals then pure (e ▸ lf) else halt (.stuck "modifier frame")
      else halt (.stuck "modifier parameters")
termination_by structural n

def callInternal (G : Glob E) (F : Fr) (n : Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps)
    (rs : List STy) (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) : EM E [] (RVal E.layout (STy.ret rs)) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    match G.prog.body (G.dispatchFn F.contract d) with
    | none => halt (.stuck "function without a body")
    | some b =>
      let rv ← zeroVals n rs
      let l0 := rv.onto (vs.onto (L0 E))
      if h : rs.reverseAux (ps.reverseAux []) = b.locals then
        let l' ← runMods (plan := plan) (calldataKnown := calldataKnown) G { F with checked := true } n b b.mods (h ▸ l0)
        let out ← lift (retVals l' 0 rs)
        pure (mkRet rs out)
      else halt (.stuck "call frame")
termination_by structural n

def callLibrary (G : Glob E) (F : Fr) (n : Nat) (d : Decl) {ps : List STy}
    (values : Vals E.layout ps) (rs : List STy) (plan : FailureExecution.RuntimePlan := none) :
    EM E [] (Except Bytes (Vals E.layout rs)) :=
  match n with
  | 0 => halt .timeout
  | n + 1 => FailureExecution.preflight plan do
    if F.depth ≥ 1024 then return .error []
    if !libraryBoundary ps rs then halt (.stuck "unsupported library ABI boundary")
    let known := ps.all STy.isValue
    let input ← if known then do
        let encoded ← encodeVals F n false values.toR
        pure (G.selector (sigOf E.layout d.name ps) ++ encoded)
      else pure []
    let saved ← mark
    modSt fun state => { state with heap := Heap.empty }
    let action := callInternal (plan := plan) (calldataKnown := known) G
      { F with cd := input, depth := F.depth + 1 } n d values rs
    let result ← attempt (match plan with
      | none => action
      | some _ => FailureExecution.frame plan action)
    modSt fun state => { state with heap := saved.2.2 }
    match result with
    | .ok value => do
      let raw ← lift (unRet rs value)
      let values ← lift raw.toVals
      FailureExecution.preflight plan (pure (.ok values))
    | .error (.revert data) => do
      rollbackTo saved
      FailureExecution.preflight plan (pure (.error data))
    | .error other => halt other
termination_by structural n

def callAddr (G : Glob E) (F : Fr) (n : Nat) (a : Address) (v : Word) (input : Bytes) (static : Bool) (plan : FailureExecution.RuntimePlan := none) :
    EM E [] Outcome :=
  match n with
  | 0 => halt .timeout
  | n + 1 => FailureExecution.preflight plan do
    if F.static && v.val ≠ 0 then return (← halt (.revert []))
    if F.depth ≥ 1024 then return .revert []
    match ← instanceAt G a with
    | some c =>
      let m ← mark
      let ok ← if a = F.this then pure (decide (v.val ≤ ((← st).ex.world.accounts a).balance))
        else do
          match (← st).ex.transfer F.this a v with
          | some ex' => modSt fun s => { s with ex := ex' }; pure true
          | none => pure false
      if !ok then return .revert []
      enterInstance (plan := plan) G n a F.this v input (static || F.static) c (F.depth + 1) m
    | none =>
      let m ← mark
      if v.val ≠ 0 then
        if !(← debit F.this v) then return .revert []
      emitEvent (plan := plan) (.call a v input (static || F.static))
      let o ← envLoop (plan := plan) G n (F.depth + 1) (static || F.static)
      match o with
      | .revert _ => do rollbackTo m; pure o
      | .success _ => pure o
termination_by structural n

def enterInstance (G : Glob E) (n : Nat) (a sender : Address) (v : Word) (input : Bytes) (static : Bool)
    (c : String) (depth : Nat) (m : Nat × Nat × Heap E.layout) (plan : FailureExecution.RuntimePlan := none) : EM E [] Outcome :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    let F' : Fr := { this := a, sender := sender, value := v, static := static, contract := c, depth := depth, cd := input }
    modSt fun s => { s with heap := Heap.empty }
    let action := dispatch (plan := plan) G F' n input
    let r ← attempt (match plan with
      | none => action
      | some _ => FailureExecution.frame plan action)
    modSt fun s => { s with heap := m.2.2 }
    match r with
    | .ok data => FailureExecution.preflight plan (pure (.success data))
    | .error (.revert data) => do
      rollbackTo m
      FailureExecution.preflight plan (pure (.revert data))
    | .error h => halt h
termination_by structural n

def envLoop (G : Glob E) (n : Nat) (depth : Nat) (pstatic : Bool) (plan : FailureExecution.RuntimePlan := none) : EM E [] Outcome :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    match G.callee (← st).events with
    | .answer o => do
      emitEvent (plan := plan) (.answer o none)
      pure o
    | .credit t v => do
      emitEvent (plan := plan) (.credit t v)
      if (← instanceAt G t).isSome then credit t v
      envLoop (plan := plan) G n depth pstatic
    | .reenter t sender v input static => do
      emitEvent (plan := plan) (.reenter t sender v input static)
      let o ← if depth ≥ 1024 || (pstatic && v.val ≠ 0) then pure (.revert []) else match ← instanceAt G t with
        | some c => do
          let m ← mark
          credit t v
          enterInstance (plan := plan) G n t sender v input (static || pstatic) c (depth + 1) m
        | none => pure (.revert [])
      emitEvent (plan := plan) (.reentered o)
      envLoop (plan := plan) G n depth pstatic
termination_by structural n

def dispatch (G : Glob E) (F : Fr) (n : Nat) (input : Bytes) (plan : FailureExecution.RuntimePlan := none) : EM E [] Bytes :=
  match n with
  | 0 => halt .timeout
  | n + 1 => do
    match G.pickFn F input, input.isEmpty with
    | some d, false =>
      match d.fnSig E with
      | some (ps, rs) =>
        if F.value.val ≠ 0 && d.fnMut != some .payable then halt (.revert [])
        if input.length < 4 + 32 * ps.length then halt (.revert [])
        let vs ← decodeArgs (input.drop 4) ps 0
        let (r, _) ← sub (L0 E) (callInternal (plan := plan) G F n d vs rs)
        encodeVals F n false (← lift (unRet rs r))
      | none => halt (.stuck "signature")
    | _, _ =>
    match G.pickGetter F input with
    | some (d, ps, r) =>
      if F.value.val ≠ 0 then halt (.revert [])
      if input.length < 4 + 32 * ps.length then halt (.revert [])
      if !((r :: ps).all STy.isValueTy) then halt (.stuck "getter of this type is not modelled")
      match d.varTy E, G.prog.consts d with
      | _, some ri => do
        let (v, _) ← sub (L0 E) (evalE (plan := plan) G F n ri.e)
        if h : ri.τ = r then encodeVals F n false (.cons (h ▸ v) .nil) else halt (.stuck "getter type")
      | some τ, none => do
        let (p, ρ) ← getterPath F n (input.drop 4) τ d.path 0
        let v ← readAt F p ρ
        encodeVals F n false (.cons (.val v) .nil)
      | none, none => halt (.stuck "getter type")
    | none =>
      let special := if input.isEmpty then (E.special F.contract .receive).orElse fun _ => E.special F.contract .fallback
        else E.special F.contract .fallback
      match special with
      | some d =>
        if F.value.val ≠ 0 && !d.specialPayable then halt (.revert [])
        match G.prog.body d with
        | some b =>
          if h : b.locals = [] then
            let _ ← runMods (plan := plan) G F n b b.mods (h ▸ L0 E)
            pure []
          else if h' : b.locals = [.bytes .memory, .bytes .calldata] then
            let out ← zeroVals n [.bytes .memory]
            let cd : Vals E.layout [.bytes .calldata] := .cons (.cdRef rfl 0 input.length) .nil
            let l' ← runMods (plan := plan) G F n b b.mods (h' ▸ out.onto (cd.onto (L0 E)))
            match ← lift (retVals l' 0 [.bytes .memory]) with
            | .cons r .nil => bytesOfRV F n r
          else halt (.stuck "fallback with this signature is not modelled")
        | none => halt (.stuck "special function without a body")
      | none => halt (.revert [])
termination_by structural n

end

end Solidity.Source
