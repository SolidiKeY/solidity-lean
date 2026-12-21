import Solidity.Hashes
/-! SHA-256 over `ByteArray` with `UInt32` words, for hashing megabytes in the
interpreter. It agrees with `Solidity.Hashes.sha256` on the test vectors in
Examples/GoalPins/Probe.lean (deleted; no longer checked) (no proof); it is not used by the reference route. -/
namespace Solidity.GoalPins.Sha256

/-- Round constants: `Solidity.Hashes.shaK` as words. -/
def k : Array UInt32 := (Solidity.Hashes.shaK.map UInt32.ofNat).toArray

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Compress the 64-byte block at `off` of `data` into `h`. -/
def block (h : Array UInt32) (data : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    let b j := (data.get! (off + 4 * i + j)).toUInt32
    w := w.push ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for t in [0:64] do
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      k[t]! + w[t]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- SHA-256 of `msg`, its 32 bytes as numbers below `256`. -/
def hash (msg : ByteArray) : List Nat := Id.run do
  let len := msg.size
  let mut data := msg.push 0x80
  while data.size % 64 != 56 do
    data := data.push 0
  for i in [0:8] do
    data := data.push ((8 * len) >>> (8 * (7 - i))).toUInt8
  let mut h : Array UInt32 := (Solidity.Hashes.shaH0.map UInt32.ofNat).toArray
  for i in [0:data.size / 64] do
    h := block h data (64 * i)
  h.toList.flatMap fun x => [24, 16, 8, 0].map fun s => (x >>> s).toNat % 256

/-- The same digest from a list of bytes (values are taken modulo `256`). -/
def hashList (msg : List Nat) : List Nat :=
  hash ⟨(msg.map UInt8.ofNat).toArray⟩

end Solidity.GoalPins.Sha256
