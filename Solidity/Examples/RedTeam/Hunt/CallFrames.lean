import Solidity.Calculus.CallFrames.Reads
import Solidity.Calculus.FunContract

/-!
# Call-frame hunt: callees that write or read outside a checked frame

**Claim.** `Solidity/Calculus/CallFrames/Check.lean`: `assigns A body` accepts only a callee that
writes the locations `A`, and `reads R body` only one that writes nothing and reads `R`.

**Writes: no escape found.** Points 1 to 6 below attack `assigns`. Each program that would write
outside its frame is refused, and for some accepted ones a location outside is proved unchanged,
from any state, through `assigns_sound`, the general result. The refusals are of the programs
written here, not of all programs.

1. A storage parameter that aliases a root: `Alias`. 2. Wildcards: `Wildcard`. 3. An index
written: `Index`. 4. Nested and recursive calls: `Nested`. 5. `delete`, `push`, `pop`: `Arrays`.
6. Payments and external calls, refused for every frame: `Payments`.

**Reads (point 7).** Storage reads are found (`Reads.checked`), and `log.length`, which
`reads log[0]` allows without naming it, is harmless (`Reads.length_framed`). Two dependencies
are missed.

* **Finding A.** `reads ;` accepts `r = address(this).balance;` (`Reads.balance_accepted`), whose
  result is the balance (`Reads.balance_missed`). *Culprit:* `readsV` accepts every `.simple`
  value, so every environment key, and a `LocSet` has no word for one. `reads_sound` stays true:
  it varies the storage only; its docstring, "depends on `R` only", says more. A callee that
  passes `assigns` keeps the balance (`Kept`), so a call of one does not change the result.
  *Suggested fix:* say so, or let a clause name the balance.
* **Finding B.** `framed [total] (some [])` accepts `total = fee;` (`Reads.copy_accepted`), and two
  storages that agree on `total` leave different totals (`Reads.copy_missed`). `balances[fee] = 1;`
  passes likewise under `framed [balances[*]] (some [])` (also `Reads.copy_accepted`). *Culprit:* the write arms of `Stmt.flow` compare neither the value of an `assign`
  nor the index of a target with `R`. The docstring of `framed` promises reads only where `A` is
  empty, but names just the old value of `total += v;` as not compared. `reads_sound` stays true,
  as `reads` has `A` empty. *Suggested fix:* compare them, or say that they are not compared.
-/

namespace Solidity.HuntCallFrames

open Solidity.CallFrames
open Semantics (Selector)

def Vault : Contract := contract!{
  struct Account { uint funds; uint limit; }
  uint total;
  uint fee;
  uint[] log;
  uint[] spare;
  Account[] accts;
  mapping(address => uint) balances;
  mapping(address => mapping(address => uint)) allow;
  function credit(address a, uint w) { balances[a] = w; }
  function relay(address a, uint w) { credit(a, w); }
  function crossed(address a, uint w) { credit(a, w); credit(w, a); }
  function add(uint[] storage q, uint w) { q.push(w); }
  function pick(uint k) returns (Account storage r) { r = accts[k]; }
  function pay(address a, uint w) { payable(a).transfer(w); }
  function walk(address a, address b, uint n) {
    if (n > 0) { balances[a] = n; walk(b, a, n - 1); }
  }
}

local instance : InContract := ⟨Vault⟩

variable {ps : Ctx}

/-! ## The check and what it promises, for the program of a modality -/

/-- Whether the program of a box or diamond passes `assignable A`; `none` for other formulas. -/
def passes (A : LocSet Vault ps) : Fml Vault ps → Option Bool
  | .modal _ P _ _ => some (assigns (rs := []) A P)
  | _ => none

/-- Every run of the program that ends, from a state with `H`, leaves `r` as it was. -/
def Leaves {U : Ty} (r : SRef Vault U) (H : State Vault ps → Prop) :
    Fml Vault ps → Prop
  | .modal _ P _ _ => ∀ (σ : State Vault ps) o, H σ → Prog.run σ P = .ok o →
      o.st.storage.find r = σ.storage.find r
  | _ => False

/-- Every run of the program that ends leaves the length of the array `r` as it was. -/
def LeavesLength {U : Ty} (r : SRef Vault U) : Fml Vault ps → Prop
  | .modal _ P _ _ => ∀ (σ : State Vault ps) o, Prog.run σ P = .ok o →
      (o.st.storage.find r).map size = (σ.storage.find r).map size
  | _ => False

theorem Leaves.of {A : LocSet Vault ps} {φ : Fml Vault ps} {U : Ty} {r : SRef Vault U}
    {H : State Vault ps → Prop} (hc : passes A φ = some true)
    (h : ∀ σ, H σ → Outside (A.shapes σ) r) : Leaves r H φ := by
  cases φ with
  | modal _ P _ _ => exact fun σ _ hH hr =>
      (assigns_sound (ret := .none (Γ := [])) (Option.some.inj hc) rfl σ hr).storage.find r (h σ hH)
  | _ => cases hc

/-- `address i, uint v`, the innermost first; an address is a number. -/
abbrev Two : Ctx := [.val .uint, .val .uint]

/-- `uint[] storage p, uint v`, the innermost first. -/
abbrev Arr : Ctx := [.val .uint, .alias (.array (.prim .uint))]

/-- A state variable. -/
def var (r : Name) {T : Ty} (h : Vault.rootType r = some T := by rfl) :
    (T : Ty) × LocPat Vault ps T := ⟨T, .root r h⟩

def i : Simple Vault Two .uint := .local (.there .here)
def v : Simple Vault Two .uint := .local .here

/-- `balances[k]`, `allow[*][k]`, `log[k]`, `log[*]`. -/
def balance (k : Simple Vault ps .uint) : (T : Ty) × LocPat Vault ps T :=
  ⟨_, .index .map (.root "balances" rfl) k⟩
def allowAny (k : Simple Vault ps .uint) : (T : Ty) × LocPat Vault ps T :=
  ⟨_, .index .map (.all .map (.root "allow" rfl)) k⟩
def logAt (k : Simple Vault ps .uint) : (T : Ty) × LocPat Vault ps T :=
  ⟨_, .index (.arr .dyn) (.root "log" rfl) k⟩
def logAny : (T : Ty) × LocPat Vault ps T := ⟨_, .all (.arr .dyn) (.root "log" rfl)⟩

/-- `accts[k].funds` and `accts[*].funds`. -/
def funds (k : Simple Vault ps .uint) : (T : Ty) × LocPat Vault ps T :=
  ⟨_, .field (.index (.arr .dyn) (.root "accts" rfl) k) "funds" rfl⟩
def fundsAny : (T : Ty) × LocPat Vault ps T :=
  ⟨_, .field (.all (.arr .dyn) (.root "accts" rfl)) "funds" rfl⟩

def feeR : SRef Vault (.prim .uint) := ⟨"fee", rfl, .nil⟩
def totalR : SRef Vault (.prim .uint) := ⟨"total", rfl, .nil⟩
def spareR : SRef Vault (.ref (.array (.prim .uint))) := ⟨"spare", rfl, .nil⟩
def logR : SRef Vault (.ref (.array (.prim .uint))) := ⟨"log", rfl, .nil⟩
def balanceR (a : PrimTy.uint.Denote) : SRef Vault (.prim .uint) :=
  ⟨"balances", rfl, .key (K := .uint) a .nil⟩
def allowR (a b : PrimTy.uint.Denote) : SRef Vault (.prim .uint) :=
  ⟨"allow", rfl, .key (K := .uint) a (.key (K := .uint) b .nil)⟩
def limitR (a : PrimTy.uint.Denote) : SRef Vault (.prim .uint) :=
  ⟨"accts", rfl, .at a (.field (f := "limit") rfl .nil)⟩
def fundsR (a : PrimTy.uint.Denote) : SRef Vault (.prim .uint) :=
  ⟨"accts", rfl, .at a (.field (f := "funds") rfl .nil)⟩

/-- `balances[c]` is outside `balances[k]` where `c` is not the value `k` has on entry. -/
theorem balance_outside {σ : State Vault ps} {k : Simple Vault ps .uint}
    {c : PrimTy.uint.Denote} (h : k.evalT σ ≠ c) :
    Outside (LocSet.shapes σ [balance k]) (balanceR c) := fun s hs => by
  cases List.mem_singleton.1 hs
  refine .inr ?_
  simp only [balanceR, Path.labels_key]
  exact .inl fun hit => h (by cases hit _ rfl; rfl)

/-! ## 1. A storage parameter that aliases a root outside the frame: harmless -/

/-- `p`, the storage parameter. -/
def Alias.p : (T : Ty) × LocPat Vault Arr T := ⟨_, .alias (.there .here)⟩

/-- What `p` is bound to. -/
def Alias.bound (σ : State Vault Arr) : Option (SRef Vault (.ref (.array (.prim .uint)))) :=
  TEnv.get (.there .here) σ.env

/-- `p.push(v);` needs `p`: a root does not stand for a parameter that may alias it, nor `p` for a
root, for the array `p` is rebound to, or for a second parameter. -/
theorem Alias.checked :
    passes [p] (cdlIn![uint[] storage p, uint v]{ [ p.push(v); ] true }) = some true ∧
    passes [var "log"] (cdlIn![uint[] storage p, uint v]{ [ p.push(v); ] true }) = some false ∧
    passes [p] (cdlIn![uint[] storage p, uint v]{ [ log.push(v); ] true }) = some false ∧
    passes [p] (cdlIn![uint[] storage p, uint v]{ [ p = log; p.push(v); ] true }) = some false ∧
    passes [⟨_, .alias (.there .here)⟩]
      (cdlIn![uint[] storage p, uint[] storage q]{ [ q.push(1); ] true }) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `spare` is kept where `p` names a location of another root. -/
theorem Alias.keeps : Leaves spareR (fun σ => ∀ q, bound σ = some q → q.root ≠ "spare")
    (cdlIn![uint[] storage p, uint v]{ [ p.push(v); ] true }) := by
  refine .of checked.1 fun σ h s hs => ?_
  obtain ⟨y, hy, hs⟩ := List.mem_filterMap.1 hs
  cases List.mem_singleton.1 hy
  obtain ⟨b, hb, rfl⟩ := Sym.shape_some.1 hs
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact .inl (h q hq)

/-- Where `p` is `spare`, the frame says so: `spare` is not outside `assignable p`. -/
theorem Alias.in_frame (σ : State Vault Arr) (h : bound σ = some spareR) :
    ¬ Outside (LocSet.shapes σ [p]) spareR := fun ho => by
  have hs : (⟨"spare", spareR.path.labels.map some ++ []⟩ : CallFrames.Shape) ∈
      LocSet.shapes σ [p] := List.mem_filterMap.2 ⟨_, .head _, Sym.shape_some.2
      ⟨_, Option.map_eq_some_iff.2 ⟨_, h, rfl⟩, rfl⟩⟩
  refine (ho _ hs).elim (fun h => h rfl) ?_
  rw [show spareR.path.labels = [] from Path.labels_nil]
  exact id

/-- A call is checked at its argument: `add(log, v);` writes `log`. The parameter `p`
is not taken to be disjoint from `spare`, nor two parameters from each other. -/
theorem Alias.call :
    passes [var "log"] (cdlIn![uint i, uint v]{ [ add(log, v); ] true }) = some true ∧
    passes [var "spare"] (cdlIn![uint i, uint v]{ [ add(log, v); ] true }) = some false ∧
    LocSet.disjoint [p] [var "spare"] = false ∧
    LocSet.disjoint (C := Vault) (Γ := [.alias (.array (.prim .uint)),
      .alias (.array (.prim .uint))]) [⟨_, .alias .here⟩] [⟨_, .alias (.there .here)⟩] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. A wildcard over a nested mapping or an array of structs: harmless -/

/-- `allow[*][v]` allows `allow[i][v]` and not `allow[v][i]`; `accts[*].funds` allows no `limit`,
no whole element and no push. -/
theorem Wildcard.checked :
    passes [allowAny v] (cdlIn![uint i, uint v]{ [ allow[i][v] = 1; ] true }) = some true ∧
    passes [allowAny v] (cdlIn![uint i, uint v]{ [ allow[v][i] = 1; ] true }) = some false ∧
    passes [fundsAny] (cdlIn![uint i, uint v]{ [ accts[total].funds = v; ] true }) = some true ∧
    passes [fundsAny] (cdlIn![uint i, uint v]{ [ accts[i].limit = v; ] true }) = some false ∧
    passes [fundsAny] (cdlIn![uint i, uint v]{ [ delete accts[i]; ] true }) = some false ∧
    passes [fundsAny] (cdlIn![uint i, uint v]{ [ accts.push(); ] true }) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `allow[a][c]` is kept, whatever `a`, where `c` is not `v`. -/
theorem Wildcard.allow_keeps (a c : PrimTy.uint.Denote) :
    Leaves (allowR a c) (fun σ => v.evalT σ ≠ c)
      (cdlIn![uint i, uint v]{ [ allow[i][v] = 1; ] true }) := by
  refine .of checked.1 fun σ h s hs => ?_
  cases List.mem_singleton.1 hs
  refine .inr ?_
  simp only [allowR, Path.labels_key]
  exact .inr (.inl fun hit => h (by cases hit _ rfl; rfl))

/-- Every `limit` is kept past a write at an unknown index. -/
theorem Wildcard.limit_keeps (a : PrimTy.uint.Denote) : Leaves (limitR a) (fun _ => True)
    (cdlIn![uint i, uint v]{ [ accts[total].funds = v; ] true }) := by
  refine .of checked.2.2.1 fun σ _ s hs => ?_
  cases List.mem_singleton.1 hs
  refine .inr ?_
  simp only [limitR, Path.labels_at, Path.labels_field]
  exact .inr (.inl fun hit => absurd (Selector.field.inj (hit _ rfl)) (by decide))

/-! ## 3. An index evaluated before and after a write to it: harmless -/

/-- A key of the frame is read on entry. A write after the index changed is refused; a storage
local keeps the index it was bound at; an index read from storage is not known to be `i`. -/
theorem Index.checked :
    passes [balance i] (cdlIn![uint i, uint v]{ [ balances[i] = v; i = v; ] true }) = some true ∧
    passes [balance i] (cdlIn![uint i, uint v]{ [ i = v; balances[i] = v; ] true }) = some false ∧
    passes [balance i] (cdlIn![uint i, uint v]{ [ i++; balances[i] = v; ] true }) = some false ∧
    passes [balance i]
      (cdlIn![uint i, uint v]{ [ uint k = i; i = v; balances[k] = v; ] true }) = some true ∧
    passes [funds i] (cdlIn![uint i, uint v]{
      [ Account storage q = accts[i]; i = v; q.funds = v; ] true }) = some true ∧
    passes [funds v] (cdlIn![uint i, uint v]{
      [ Account storage q = accts[i]; i = v; q.funds = v; ] true }) = some false ∧
    passes [var "total", balance i] (cdlIn![uint i, uint v]{
      [ total = i; balances[total] = v; ] true }) = some false ∧
    passes [balance i] (cdlIn![uint i, uint v]{
      [ while (v > 0) { balances[i] = v; i = v; v -= 1; }; ] true }) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `balances[c]` is kept where `c` is not the `i` of the entry, although `i` is `v` at the end. -/
theorem Index.keeps (c : PrimTy.uint.Denote) :
    Leaves (balanceR c) (fun σ => i.evalT σ ≠ c)
      (cdlIn![uint i, uint v]{ [ balances[i] = v; i = v; ] true }) :=
  .of Index.checked.1 fun _ h => balance_outside h

/-- `accts[c].funds` is kept where `c` is not the `i` of the entry: `c` may be `v`. -/
theorem Index.local_keeps (c : PrimTy.uint.Denote) :
    Leaves (fundsR c) (fun σ => i.evalT σ ≠ c) (cdlIn![uint i, uint v]{
      [ Account storage q = accts[i]; i = v; q.funds = v; ] true }) := by
  refine .of checked.2.2.2.2.1 fun σ h s hs => ?_
  cases List.mem_singleton.1 hs
  refine .inr ?_
  simp only [fundsR, Path.labels_at]
  exact .inl fun hit => h (by cases hit _ rfl; rfl)

/-! ## 4. A write through a nested or recursive call: harmless -/

/-- A write two calls deep is compared at the caller's arguments, and one through the storage
location a call returns at that location. -/
theorem Nested.checked :
    passes [balance i] (cdlIn![uint i, uint v]{ [ relay(i, v); ] true }) = some true ∧
    passes [balance i] (cdlIn![uint i, uint v]{ [ relay(v, i); ] true }) = some false ∧
    passes [balance i] (cdlIn![uint i, uint v]{ [ crossed(i, v); ] true }) = some false ∧
    passes [funds i] (cdlIn![uint i, uint v]{
      [ Account storage q = pick(i); q.funds = v; ] true }) = some true ∧
    passes [funds v] (cdlIn![uint i, uint v]{
      [ Account storage q = pick(i); q.funds = v; ] true }) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `walk(i, v, 2);` writes `balances[i]`, and `balances[v]` one frame deeper only: the second
write is found. -/
theorem Nested.recursive_refused :
    passes [balance i] (cdlIn![uint i, uint v]{ [ walk(i, v, 2); ] true }) = some false := rfl

/-- The locations both frames write. -/
def Nested.both : List (Sym Vault Two) := LocSet.syms [balance i, balance v]

/-- The parameters of `walk`: `a`, `b`, `n`. -/
abbrev Nested.Walk : Ctx := [.val .uint, .val .uint, .val .uint]

/-- One frame of `walk`, as the elaborator writes it. -/
def Nested.walkStep (n : Nat) (deeper : Unit → Prog Vault Walk Walk) : Prog Vault Walk Walk :=
  .cons (.block (.cons (.ite
    (.binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl)))
    (.cons (.assign (.index .map (.loc (.root "balances" rfl))
        (.simple (.local (.there (.there .here))))) (.val (.simple (.local .here))))
      (.cons (.callRec "walk" n (.snoc (.snoc (.snoc .nil .uint (.fresh "se" 1)
          (.simple (.local (.there .here)))) .uint (.fresh "se" 2)
          (.simple (.local (.there (.there .here))))) .uint (.fresh "se" 3)
          (.binop .sub rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))))
        (rs := []) .none deeper) .nil))
    .nil) .nil)) .nil

/-- The check of a body of `walk` entered with `a` in `x`, `b` in `y`, `n` in `k`. -/
def Nested.walked (P : Prog Vault Walk Walk) (x y : Simple Vault Two .uint)
    (k : Option (Simple Vault Two .uint)) : Option (AbsEnv Vault Two Walk) :=
  Prog.flow both none P (k, some y, some x, ())

/-- One frame passes where the one below does, the two addresses swapped. -/
theorem Nested.frame_checked (n : Nat) (deeper : Unit → Prog Vault Walk Walk)
    (x y : Simple Vault Two .uint) (k : Option (Simple Vault Two .uint))
    (hx : (both.any fun d => d.covers ⟨.root "balances", [.key .uint x]⟩) = true)
    (h : (walked (deeper ()) y x none).isSome = true) :
    (walked (walkStep n deeper) x y k).isSome = true := by
  obtain ⟨γ, h⟩ := Option.isSome_iff_exists.1 h
  change (Option.bind (Option.map _ (Option.bind (Option.bind (Option.bind (CallFrames.check
    (both.any fun d => d.covers ⟨.root "balances", [.key .uint x]⟩) (some _)) _) _) _)) _).isSome =
      true
  rw [hx]
  change (Option.bind (Option.map _ (Option.bind (Option.bind (Option.bind (Option.map _
    (walked (deeper ()) y x none)) _) _) _)) _).isSome = true
  rw [h]
  rfl

/-- The body of `walk` passes at every depth. -/
theorem Nested.walk_checked (n : Nat) (k : Option (Simple Vault Two .uint)) :
    (walked (recUnroll Prog.recBase walkStep n) i v k).isSome = true ∧
    (walked (recUnroll Prog.recBase walkStep n) v i k).isSome = true := by
  induction n generalizing k with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact ⟨frame_checked n _ i v k rfl (ih none).2, frame_checked n _ v i k rfl (ih none).1⟩

theorem Nested.call_checked (n : Nat) (args : Args Vault Two Walk)
    (ha : absArgs (AbsEnv.self Vault Two) args = (some (.lit 2 rfl), some v, some i, ())) :
    assigns (rs := []) (ps := Two) [balance i, balance v] (.cons (.callRec "walk" n args (rs := [])
      .none fun _ => recUnroll Prog.recBase walkStep n) .nil) = true := by
  obtain ⟨γ, h⟩ := Option.isSome_iff_exists.1 (walk_checked n (some (.lit 2 rfl))).1
  unfold walked at h
  change (Option.bind (Option.map _ (Prog.flow both none (recUnroll Prog.recBase walkStep n)
    (absArgs (AbsEnv.self Vault Two) args))) _).isSome = true
  rw [ha, h]
  rfl

/-- With both entries in the frame the call passes, at the 1024 frames the elaborator unrolls. -/
theorem Nested.recursive_checked :
    passes [balance i, balance v] (cdlIn![uint i, uint v]{ [ walk(i, v, 2); ] true }) = some true :=
  congrArg some (call_checked 1024 _ rfl)

/-- `balances[c]` is kept by `walk` where `c` is neither address. -/
theorem Nested.recursive_keeps (c : PrimTy.uint.Denote) :
    Leaves (balanceR c) (fun σ => i.evalT σ ≠ c ∧ v.evalT σ ≠ c)
      (cdlIn![uint i, uint v]{ [ walk(i, v, 2); ] true }) := by
  refine .of recursive_checked fun σ h s hs => ?_
  rcases List.mem_cons.1 hs with rfl | hs
  · exact balance_outside h.1 _ (.head _)
  · exact balance_outside h.2 s hs

/-! ## 5. `delete`, `push`, `pop` and the array length: harmless -/

/-- What changes the length needs the array itself: neither its elements `log[*]` nor its
neighbour do. `delete log[i]` needs the entry only. -/
theorem Arrays.checked :
    passes [var "log"] (cdlIn![uint i, uint v]{
      [ log.push(v); log.pop(); delete log[i]; delete log; ] true }) = some true ∧
    passes [logAny, var "spare"] (cdlIn![uint i, uint v]{ [ log.push(v); ] true }) = some false ∧
    passes [logAny, var "spare"] (cdlIn![uint i, uint v]{ [ log.pop(); ] true }) = some false ∧
    passes [logAny, var "spare"] (cdlIn![uint i, uint v]{ [ delete log; ] true }) = some false ∧
    passes [logAny, var "spare"] (cdlIn![uint i, uint v]{ [ log = spare; ] true }) = some false ∧
    passes [logAt i] (cdlIn![uint i, uint v]{ [ delete log[i]; ] true }) = some true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Arrays.neighbour_keeps : Leaves spareR (fun _ => True) (cdlIn![uint i, uint v]{
    [ log.push(v); log.pop(); delete log[i]; delete log; ] true }) := by
  refine .of checked.1 fun σ _ s hs => ?_
  cases List.mem_singleton.1 hs
  exact .inl (show ("log" : Name) ≠ "spare" by decide)

/-- `delete log[i];` keeps `log.length`. -/
theorem Arrays.delete_entry_length :
    LeavesLength logR (cdlIn![uint i, uint v]{ [ delete log[i]; ] true }) := by
  refine fun σ _ hr => (assigns_sound (A := [logAt i]) (ret := .none (Γ := [])) rfl rfl σ
    hr).storage.size _ fun s hs hc => ?_
  cases List.mem_singleton.1 hs
  have hc := hc.2
  rw [show logR.path.labels = [] from Path.labels_nil] at hc
  exact hc

/-! ## 6. An external call or a transfer inside the callee: refused, whatever the frame -/

theorem Payments.refused (A : LocSet Vault Two) :
    passes A (cdlIn![uint i, uint v]{ [ payable(i).transfer(v); ] true }) = some false ∧
    passes A (cdlIn![uint i, uint v]{ [ bool b = payable(i).send(v); ] true }) = some false ∧
    passes A (cdlIn![uint i, uint v]{
      [ (bool b, ) = payable(i).call{value: v}(""); ] true }) = some false ∧
    passes A
      (cdlIn![uint i, uint v]{ [ try this.credit(i, v) { } catch { }; ] true }) = some false ∧
    passes A (cdlIn![uint i, uint v]{ [ pay(i, v); ] true }) = some false ∧
    passes A (cdlIn![uint i, uint v]{ [ if (false) { pay(i, v); }; ] true }) = some false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 7. A read clause that misses a location the result depends on -/

/-- A function body with a return variable `r`, over no parameter. -/
abbrev Reads.Body := Prog Vault ([.val .uint] ++ []) [.val .uint]

/-- `fee`, two literals and `log.length`. -/
def Reads.fee {Γ : Ctx} : Val Vault Γ .uint := .read (.root "fee" rfl)
def Reads.zero {Γ : Ctx} : Simple Vault Γ .uint := .lit 0 rfl
def Reads.one {Γ : Ctx} : Simple Vault Γ .uint := .lit 1 rfl
def Reads.len : Val Vault ([.val .uint] ++ []) .uint := .len (.loc (.root "log" rfl)) rfl

/-- `r = e;` -/
def Reads.ret (e : Val Vault ([.val .uint] ++ []) .uint) : Body := .cons (.assignLocal .here e) .nil

/-- The body passes `reads R`. -/
def Reads.reading (R : LocSet Vault []) (P : Body) : Bool := reads R P

/-- Harmless: a storage read is found in a value, in a condition and in an index. -/
theorem Reads.checked :
    reading [var "total"] (ret fee) = false ∧
    reading [var "total"]
      (.cons (.require (.binop .gt rfl rfl fee (.simple zero))) .nil) = false ∧
    reading [⟨_, .all .map (.root "balances" rfl)⟩]
      (ret (.read (.index .map (.loc (.root "balances" rfl)) fee))) = false ∧
    reading [var "fee"] (ret fee) = true := ⟨rfl, rfl, rfl, rfl⟩

/-- `reads log[0];` allows `log.length`, which it does not name. -/
theorem Reads.length_allowed : reading [logAt zero] (ret len) = true := rfl

/-- Harmless: a callee that `reads log[0];` is taken to be kept by `assignable log[1];`, which
keeps the length. -/
theorem Reads.length_framed (x : Var) (σ : State Vault []) {st' : Storage Vault}
    (h : FramedBy (LocSet.shapes σ [logAt one]) σ.storage st') :
    let r : CallRet [] [.val .uint] _ := .rets (.snoc .nil .uint x)
    Prog.run (r.enterT (σ.withStorage st')).st (ret len) =
      (Prog.run (r.enterT σ).st (ret len)).map (swap st') :=
  (reads_framed (R := [logAt zero]) (ret := .rets (Γ := []) (.snoc .nil .uint x)) rfl rfl σ
    (LocSet.disjoint_sound (L := [logAt one]) rfl σ) h).2

/-- What the body returns, entered as a call with one return variable enters it. -/
def Reads.returned (σ : State Vault []) (P : Body) : Option PrimTy.uint.Denote :=
  match Prog.run ((CallRet.rets (Γ := []) (.snoc .nil .uint (.user "r"))).enterT σ).st P with
  | .ok o => some o.st.env.1
  | .error _ => none

/-- `r = address(this).balance;` -/
def Reads.balanceOfThis : Body := ret (.simple (.env .selfBalance rfl))

/-- **Finding A.** The empty clause `reads ;` accepts the body. -/
theorem Reads.balance_accepted : reading [] balanceOfThis = true := rfl

/-- **Finding A.** Two states that differ in the balance alone, so with one storage, one
transaction and one environment, give two results. -/
theorem Reads.balance_missed (σ : State Vault []) (b : PrimTy.uint.Denote) :
    returned { σ with selfBalance := b } balanceOfThis = some b := rfl

/-- `total = fee;` -/
def Reads.copy : Prog Vault ([] ++ []) [] := .cons (.assign (.root "total" rfl) (.val fee)) .nil

def Reads.word : Option (SVal (.prim .uint)) → Option Int
  | some (.prim w) => some w.val
  | none => none

/-- `total` after `total = fee;` from the storage `st`. -/
def Reads.totalAfter (st : Storage Vault) : Option Int :=
  match Prog.run ((State.init Vault).withStorage st) copy with
  | .ok o => word (o.st.storage.find totalR)
  | .error _ => none

/-- **Finding B.** `assignable total; reads ;` checked in one call of `framed` accepts
`total = fee;`: the value assigned is not compared with `reads`. `reads` alone refuses it. Nor is
the index `fee` of a target compared. -/
theorem Reads.copy_accepted : framed (rs := []) (ps := []) [var "total"] (some []) copy = true ∧
    reads (rs := []) (ps := []) [] copy = false ∧
    framed (rs := []) (ps := []) [⟨_, .all .map (.root "balances" rfl)⟩] (some [])
      (.cons (.assign (.index .map (.loc (.root "balances" rfl)) fee) (.val (.simple one))) .nil) =
        true := ⟨rfl, rfl, rfl⟩

/-- **Finding B.** Two storages that agree on `total`, all the two clauses name, leave `0` and `5`
in `total`. -/
theorem Reads.copy_missed : ∃ st', AgreeOn (LocSet.shapes (State.init Vault) [var "total"])
      (Storage.init Vault) st' ∧
    totalAfter (Storage.init Vault) = some 0 ∧ totalAfter st' = some 5 := by
  have h : ((Storage.init Vault).write feeR (.prim (PrimTy.ofLit .uint 5 rfl))).bind totalAfter =
      some 5 := by decide +kernel
  obtain ⟨st', hw, h5⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨st', .ofFrame (LocSet.disjoint_sound (L := [var "fee"]) rfl (State.init Vault))
    (.write ⟨_, .head _, rfl, trivial⟩ hw), by decide +kernel, h5⟩

open Lean Elab Command in
-- Every theorem of this file uses the three standard axioms at most.
run_elab do
  for (target, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      let dependencies ← collectAxioms target
      unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
        throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCallFrames
