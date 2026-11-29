import Solidity.Source.Const


namespace Solidity.Source

structure DeclName where
  scope : Option String
  name : String
  deriving DecidableEq, Repr

inductive STy where
  | int (t : IntTy)
  | bool
  | address (payable : Bool)
  | fixedBytes (n : Nat) (h : 1 ≤ n ∧ n ≤ 32)
  | fixed (t : FixTy)
  | enum (d : DeclName)
  | udvt (d : DeclName)
  | contract (d : DeclName)
  | bytes (loc : DataLoc)
  | string (loc : DataLoc)
  | array (loc : DataLoc) (elem : STy) (len : Option Nat)
  | struct (loc : DataLoc) (d : DeclName)
  | mapping (key value : STy)
  | fn (external : Bool) (params rets : List STy) (mutability : Option Mutability)
  | rational (q : Q)
  | hexConst (q : Q) (len : Nat)
  | stringLit (bytes : List UInt8)
  | tuple (ts : List STy)
  deriving Repr

def STy.oneWord : STy → Bool
  | .int _ | .bool | .address _ | .fixedBytes _ _ | .fixed _ | .enum _ | .udvt _ | .contract _ => true
  | _ => false


def IntTy.u256 : IntTy := ⟨false, 256, by decide⟩
def IntTy.u160 : IntTy := ⟨false, 160, by decide⟩
def IntTy.u8 : IntTy := ⟨false, 8, by decide⟩

def IntTy.implicit (t t' : IntTy) : Bool :=
  (t.signed == t'.signed && decide (t.bits ≤ t'.bits)) ||
    (!t.signed && t'.signed && decide (t.bits < t'.bits))

theorem two_pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem two_pow_pos (a : Nat) : 0 < 2 ^ a := Nat.pow_pos (by decide)

theorem implicit_int_range {t t' : IntTy} (h : t.implicit t' = true) : t'.lo ≤ t.lo ∧ t.hi ≤ t'.hi := by
  obtain ⟨s, b, hb⟩ := t
  obtain ⟨s', b', hb'⟩ := t'
  simp only [IntTy.implicit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  simp only [IntTy.lo, IntTy.hi]
  rcases h with ⟨rfl, hle⟩ | ⟨⟨rfl, rfl⟩, hlt⟩
  · cases s
    · simp only [Bool.false_eq_true, if_false]
      have := two_pow_le hle
      have := two_pow_pos b
      omega
    · simp only [if_true]
      have := two_pow_le (Nat.sub_le_sub_right hle 1)
      have := two_pow_pos (b - 1)
      omega
  · simp only [Bool.false_eq_true, if_false, if_true]
    have h1 : b ≤ b' - 1 := by omega
    have := two_pow_le h1
    have := two_pow_pos (b' - 1)
    have := two_pow_pos b
    omega

namespace FixTy

def maxInt (t : FixTy) : Int := t.hi / t.scale
def minInt (t : FixTy) : Int := -((-t.lo) / t.scale)

def subsumes (t t' : FixTy) : Bool :=
  decide (t.digits ≤ t'.digits) &&
    decide (t'.lo ≤ t.lo * 10 ^ (t'.digits - t.digits)) && decide (t.lo * 10 ^ (t'.digits - t.digits) ≤ t'.hi) &&
    decide (t'.lo ≤ t.hi * 10 ^ (t'.digits - t.digits)) && decide (t.hi * 10 ^ (t'.digits - t.digits) ≤ t'.hi)

def solcImplicit (t t' : FixTy) : Bool :=
  decide (t.digits ≤ t'.digits) && decide (t.bits ≤ t'.bits) &&
    decide (t.maxInt ≤ t'.maxInt) && decide (t'.minInt ≤ t.minInt)

def implicitOK (t t' : FixTy) : Bool := t.solcImplicit t' && t.subsumes t'

def intImplicit (t : FixTy) (lo hi : Int) : Bool := decide (t.minInt ≤ lo) && decide (hi ≤ t.maxInt)

theorem subsumes_inRange {t t' : FixTy} (h : t.subsumes t' = true) {v : Int}
    (hv : t.lo ≤ v ∧ v ≤ t.hi) :
    t'.lo ≤ v * 10 ^ (t'.digits - t.digits) ∧ v * 10 ^ (t'.digits - t.digits) ≤ t'.hi := by
  simp only [subsumes, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : (0 : Int) ≤ 10 ^ (t'.digits - t.digits) := Int.le_of_lt (Int.pow_pos (by decide))
  have h1 := Int.mul_le_mul_of_nonneg_right hv.1 hc
  have h2 := Int.mul_le_mul_of_nonneg_right hv.2 hc
  omega

end FixTy


def Elem.ty (loc : DataLoc) : Elem → STy
  | .address => .address false
  | .addressPayable => .address true
  | .bool => .bool
  | .string => .string loc
  | .bytes => .bytes loc
  | .int s b h => .int ⟨s, b, h⟩
  | .fixedBytes n h => .fixedBytes n h
  | .fixed s none => .fixed ⟨s, 128, 18, by decide⟩
  | .fixed s (Option.some d) => .fixed ⟨s, d.bits, d.digits, d.valid⟩

def STy.isValue : STy → Bool
  | .int _ | .bool | .address _ | .fixedBytes _ _ | .fixed _ | .enum _ | .udvt _ | .contract _
  | .fn _ _ _ _ => true
  | _ => false


example (τ : STy) : τ.oneWord = (match τ with
  | .fn _ _ _ _ => false
  | _ => τ.isValue) := by
  cases τ <;> rfl

mutual

def STy.same : STy → STy → Bool
  | .int t, .int t' => t == t'
  | .bool, .bool => true
  | .address p, .address p' => p == p'
  | .fixedBytes n _, .fixedBytes m _ => n == m
  | .fixed f, .fixed f' => f == f'
  | .enum d, .enum d' | .udvt d, .udvt d' | .contract d, .contract d' => d == d'
  | .bytes l, .bytes l' | .string l, .string l' => l == l'
  | .array l τ n, .array l' τ' n' => l == l' && STy.same τ τ' && n == n'
  | .struct l d, .struct l' d' => l == l' && d == d'
  | .mapping k v, .mapping k' v' => STy.same k k' && STy.same v v'
  | .fn e ps rs m, .fn e' ps' rs' m' => e == e' && STy.sameList ps ps' && STy.sameList rs rs' && m == m'
  | .rational q, .rational q' => q == q'
  | .hexConst q n, .hexConst q' n' => q == q' && n == n'
  | .stringLit s, .stringLit s' => s == s'
  | .tuple ts, .tuple ts' => STy.sameList ts ts'
  | _, _ => false

def STy.sameList : List STy → List STy → Bool
  | [], [] => true
  | τ :: τs, τ' :: τs' => STy.same τ τ' && STy.sameList τs τs'
  | _, _ => false

end

def STy.withLoc (l : DataLoc) : STy → STy
  | .bytes _ => .bytes l
  | .string _ => .string l
  | .array _ τ n => .array l (τ.withLoc l) n
  | .struct _ d => .struct l d
  | τ => τ

def DataLoc.implicit (l l' : DataLoc) : Bool := l' == .memory || l == l'

def STy.noMapping (mapFree : DeclName → Bool) : STy → Bool
  | .mapping _ _ => false
  | .array _ σ _ => σ.noMapping mapFree
  | .struct _ d => mapFree d
  | _ => true

def STy.implicit (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) : STy → STy → Bool
  | .int t, .int t' => t.implicit t'
  | .bool, .bool => true
  | .address p, .address p' => p || !p'
  | .fixedBytes n _, .fixedBytes m _ => decide (n ≤ m)
  | .fixed t, .fixed t' => t.implicitOK t'
  | .int t, .fixed f => f.intImplicit t.lo t.hi
  | .enum d, .enum d' | .udvt d, .udvt d' => d == d'
  | .contract d, .contract d' => isBase d d'
  | .bytes l, .bytes l' | .string l, .string l' => l.implicit l'
  | .array l τ n, .array l' τ' n' =>
    (τ.withLoc l').same τ' && n == n' && l.implicit l' && (l == l' || τ.noMapping mapFree)
  | .struct l d, .struct l' d' => d == d' && l.implicit l' && (l == l' || mapFree d)
  | .mapping k v, .mapping k' v' => k.same k' && v.same v'
  | .fn e ps rs m, .fn e' ps' rs' m' => e == e' && STy.sameList ps ps' && STy.sameList rs rs' && m == m'
  | .rational q, .int t => decide (q.FitsInt t)
  | .rational q, .fixed f => (q.toFixed? f).isSome
  | .rational q, .fixedBytes _ _ => q.num == 0
  | .hexConst q _, .int t => decide (q.FitsInt t)
  | .hexConst q _, .fixed f => (q.toFixed? f).isSome
  | .hexConst q n, .fixedBytes m _ => n == m || q.num == 0
  | .stringLit _, .bytes .memory | .stringLit _, .string .memory => true
  | .stringLit s, .fixedBytes n _ => decide (s.length ≤ n)
  | _, _ => false

def STy.explicit (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) (s t : STy) : Bool :=
  s.implicit isBase mapFree t ||
  match s, t with
  | .int a, .int b => a.signed == b.signed || a.bits == b.bits
  | .int a, .fixedBytes n _ | .fixedBytes n _, .int a => !a.signed && a.bits == 8 * n
  | .int a, .address p | .address p, .int a => !p && !a.signed && a.bits == 160
  | .fixedBytes n _, .address false | .address _, .fixedBytes n _ => n == 20
  | .fixedBytes _ _, .fixedBytes _ _ => true
  | .address _, .address false => true
  | .contract _, .address false | .address _, .contract _ => true
  | .int _, .enum _ | .enum _, .int _ => true
  | .fixed _, .fixed _ | .fixed _, .int _ => true
  | .int a, .fixed f => a.signed == f.signed && a.bits == f.bits
  | .fixed f, .fixedBytes n _ | .fixedBytes n _, .fixed f => f.bits == 8 * n
  | .bytes l, .string l' | .string l, .bytes l' => l == l'
  | .bytes _, .fixedBytes _ _ => true
  | .rational q, .int a => (q.toIntExplicit? a).isSome
  | .rational q, .fixed f => (q.toFixedExplicit? f).isSome
  | .rational q, .address false => decide (q.FitsInt IntTy.u160)
  | .rational q, .enum _ => q.isInt && decide (0 ≤ q.toInt)
  | .hexConst q _, .int a => (q.toIntExplicit? a).isSome
  | .hexConst q _, .fixed f => (q.toFixedExplicit? f).isSome
  | .hexConst q _, .address false => decide (q.FitsInt IntTy.u160)
  | .hexConst q _, .enum _ => q.isInt && decide (0 ≤ q.toInt)
  | _, _ => false

theorem STy.implicit_rational_int (B : DeclName → DeclName → Bool) {M : DeclName → Bool} (q : Q) (t : IntTy) :
    STy.implicit B M (.rational q) (.int t) = decide (q.FitsInt t) := rfl

theorem STy.implicit_hexConst_int (B : DeclName → DeclName → Bool) {M : DeclName → Bool} (q : Q) (n : Nat) (t : IntTy) :
    STy.implicit B M (.hexConst q n) (.int t) = decide (q.FitsInt t) := rfl

theorem STy.explicit_of_implicit {isBase : DeclName → DeclName → Bool} {mapFree : DeclName → Bool} {s t : STy}
    (h : s.implicit isBase mapFree t = true) : s.explicit isBase mapFree t = true := by
  simp only [STy.explicit, h, Bool.true_or]

theorem Q.FitsInt.implicit {q : Q} {t t' : IntTy} (hq : q.FitsInt t) (h : t.implicit t' = true) :
    q.FitsInt t' := by
  have hr := implicit_int_range h
  exact ⟨hq.1, Int.le_trans hr.1 hq.2.1, Int.le_trans hq.2.2 hr.2⟩

end Solidity.Source
