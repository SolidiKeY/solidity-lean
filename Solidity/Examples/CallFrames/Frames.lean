import Solidity.Calculus.CallFrames.Frame
import Solidity.Calculus.WalkSyntax

/-!
# Storage frames, used

What the storage operations of a small contract keep: a transfer between two
entries keeps every third one and the other variables, and the operations on an
array keep the rest of the storage, a write of an entry also the length.
-/

namespace Solidity.Examples.CallFrames.Frames

open Solidity.CallFrames
open Semantics (Selector)

/-- Balances and a log. -/
def Ledger : Contract := contract!{
  uint total;
  uint[] log;
  mapping(address => uint) balances;
}

/-- `total`. -/
def total : SRef Ledger (.prim .uint) := ⟨"total", rfl, .nil⟩

/-- `log`. -/
def log : SRef Ledger (.ref (.array (.prim .uint))) := ⟨"log", rfl, .nil⟩

/-- `log[i]`. -/
def logAt (i : PrimTy.uint.Denote) : SRef Ledger (.prim .uint) := ⟨"log", rfl, .at i .nil⟩

/-- `balances[a]`. -/
def balance (a : PrimTy.uint.Denote) : SRef Ledger (.prim .uint) :=
  ⟨"balances", rfl, .key (K := .uint) a .nil⟩

/-- The location `balances[a]`. -/
def entry (a : PrimTy.uint.Denote) : CallFrames.Shape := ⟨"balances", [some (.key ⟨.uint, a⟩)]⟩

/-- The location `log`. -/
def logs : CallFrames.Shape := ⟨"log", []⟩

variable {st st₁ st₂ : Storage Ledger}

theorem balance_labels (a : PrimTy.uint.Denote) :
    (balance a).path.labels = [.key ⟨.uint, a⟩] := by
  simp only [balance, Path.labels_key, Path.labels_nil]

theorem entry_covers (a : PrimTy.uint.Denote) : (entry a).Covers (balance a) := by
  refine ⟨rfl, ?_⟩
  rw [balance_labels]
  exact ⟨fun _ h => by cases h; rfl, trivial⟩

theorem entry_apart {a c : PrimTy.uint.Denote} (h : a ≠ c) : (entry a).Apart (balance c) := by
  refine .inr ?_
  rw [balance_labels]
  exact .inl fun hit => h (by cases hit _ rfl; rfl)

/-- `balances[a] = v; balances[b] = w;` writes those two entries only. -/
theorem transfer_framed {a b : PrimTy.uint.Denote} {v w : SVal (.prim .uint)}
    (h₁ : st.write (balance a) v = some st₁) (h₂ : st₁.write (balance b) w = some st₂) :
    FramedBy [entry a, entry b] st st₂ :=
  (FramedBy.write ⟨_, .head _, entry_covers a⟩ h₁).trans
    (.write ⟨_, .tail _ (.head _), entry_covers b⟩ h₂)

/-- So it keeps the balance of a third party, and `total`. -/
theorem transfer_keeps {a b c : PrimTy.uint.Denote} {v w : SVal (.prim .uint)}
    (h₁ : st.write (balance a) v = some st₁) (h₂ : st₁.write (balance b) w = some st₂)
    (ha : a ≠ c) (hb : b ≠ c) :
    st₂.find (balance c) = st.find (balance c) ∧ st₂.find total = st.find total := by
  have h := transfer_framed h₁ h₂
  refine ⟨h.find _ fun s hs => ?_, h.find _ fun s hs => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with rfl | rfl
  · exact entry_apart ha
  · exact entry_apart hb
  · exact .inl (show ("balances" : Name) ≠ "total" by decide)
  · exact .inl (show ("balances" : Name) ≠ "total" by decide)

/-- `log[i] = v;` keeps `log.length`. -/
theorem write_keeps_length {i : PrimTy.uint.Denote} {v : SVal (.prim .uint)}
    (h : st.write (logAt i) v = some st₁) : (st₁.find log).map size = (st.find log).map size := by
  have hc : (⟨"log", [some (.idx i)]⟩ : CallFrames.Shape).Covers (logAt i) := by
    refine ⟨rfl, ?_⟩
    simp only [logAt, Path.labels_at, Path.labels_nil]
    exact ⟨fun _ h => by cases h; rfl, trivial⟩
  refine (FramedBy.write ⟨_, .head [], hc⟩ h).size _ fun s hs hc => ?_
  cases List.mem_singleton.1 hs
  have hc := hc.2
  simp only [log, Path.labels_nil] at hc
  exact hc

/-- `log` covered, every balance is apart. -/
theorem balance_outside (a : PrimTy.uint.Denote) : Outside [logs] (balance a) := fun s hs => by
  cases List.mem_singleton.1 hs
  exact .inl (show ("log" : Name) ≠ "balances" by decide)

/-- `log.push(e);`, `log.pop();` and `delete log;` keep every balance. -/
theorem push_keeps {val : SVal (.prim .uint) → Option (SVal (.prim .uint))}
    (a : PrimTy.uint.Denote) (h : st.push log val = some st₁) :
    st₁.find (balance a) = st.find (balance a) :=
  (FramedBy.push ⟨logs, .head _, rfl, trivial⟩ h).find _ (balance_outside a)

theorem pop_keeps {keep : Bool} (a : PrimTy.uint.Denote) (h : st.pop keep log = some st₁) :
    st₁.find (balance a) = st.find (balance a) :=
  (FramedBy.pop ⟨logs, .head _, rfl, trivial⟩ h).find _ (balance_outside a)

theorem delete_keeps (a : PrimTy.uint.Denote) (h : st.delete log = some st₁) :
    st₁.find (balance a) = st.find (balance a) :=
  (FramedBy.delete ⟨logs, .head _, rfl, trivial⟩ h).find _ (balance_outside a)

/-- `log.push() = v;` appends a slot and writes it: both stay in `log`. -/
theorem pushPlace_framed {n i : PrimTy.uint.Denote} {v : SVal (.prim .uint)}
    (h₁ : st.pushPlace log = some (st₁, n)) (h₂ : st₁.write (logAt i) v = some st₂) :
    FramedBy [logs] st st₂ :=
  (FramedBy.pushPlace ⟨logs, .head _, rfl, trivial⟩ h₁).trans
    (.write ⟨logs, .head _, rfl, trivial⟩ h₂)

/-- A write the comparison of patterns allows is framed: `balances[a] = v;`
against `assignable balances[*];`. -/
theorem checked_write {Γ : Ctx} {σ : State Ledger Γ} {d w : Sym Ledger Γ} {s : CallFrames.Shape}
    {r : SRef Ledger (.prim .uint)} {v : SVal (.prim .uint)} (hc : d.covers w = true)
    (hs : w.shape σ = some s) (hf : s.Fits r) (h : σ.storage.write r v = some st₁) :
    ∃ s', d.shape σ = some s' ∧ FramedBy [s'] σ.storage st₁ := by
  obtain ⟨s', hs', hr⟩ := Sym.covers_sound hc hs hf
  exact ⟨s', hs', .write ⟨s', .head _, hr⟩ h⟩

/-- A read of a location the comparison says meets the frame is not kept by it. -/
theorem met_not_outside {Γ : Ctx} {σ : State Ledger Γ} {d w : Sym Ledger Γ}
    {s : CallFrames.Shape} {r : SRef Ledger (.prim .uint)} (hm : d.meets w = true)
    (hs : w.shape σ = some s) (hf : s.Fits r) :
    ∃ s', d.shape σ = some s' ∧ ¬ Outside [s'] r := by
  obtain ⟨s', hs', hr⟩ := Sym.meets_sound hm hs hf
  exact ⟨s', hs', fun h => hr (h s' (.head _))⟩

end Solidity.Examples.CallFrames.Frames
