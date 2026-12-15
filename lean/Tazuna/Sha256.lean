import Tazuna.Linter

/-! SHA-256 (FIPS 180-4), for keys that name a whole text: the answer cache's keys and the IR's content digests. -/

namespace Tazuna.Sha256

def k : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def init : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The working variables are arguments rather than mutable
locals, so the compiled loop keeps them unboxed instead of allocating a tuple of them per round. -/
def rounds (w : Vector UInt32 64) (i : Nat) (a b c d e f g h : UInt32) : Vector UInt32 8 :=
  if hi : i < 64 then
    let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + k[i] + w[i]
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    rounds w (i + 1) (t1 + t2) a b c (d + t1) e f g
  else #v[a, b, c, d, e, f, g, h]
termination_by 64 - i

def compress (h : Vector UInt32 8) (b : ByteArray) (off : Nat) (hb : off + 64 ≤ b.size) : Vector UInt32 8 := Id.run do
  let mut w : Vector UInt32 64 := Vector.replicate 64 0
  for hi : i in [0:16] do
    have : i < 16 := hi.upper
    let j := off + 4 * i
    w := w.set i ((b[j]'(by omega)).toUInt32 <<< 24 ||| (b[j + 1]'(by omega)).toUInt32 <<< 16 |||
      (b[j + 2]'(by omega)).toUInt32 <<< 8 ||| (b[j + 3]'(by omega)).toUInt32)
  for hi : i in [16:64] do
    have : 16 ≤ i := hi.lower
    have : i < 64 := hi.upper
    let w15 := w[i - 15]
    let w2 := w[i - 2]
    let s0 := rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10)
    w := w.set i (w[i - 16] + s0 + w[i - 7] + s1)
  let r := rounds w 0 h[0] h[1] h[2] h[3] h[4] h[5] h[6] h[7]
  return Vector.ofFn fun j => h[j] + r[j]

def tail (b : ByteArray) (off : Nat) : ByteArray := Id.run do
  let mut t := b.extract off b.size
  t := t.push 0x80
  while t.size % 64 != 56 do
    t := t.push 0
  let bits := b.size * 8
  for i in [0:8] do
    t := t.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  return t

def hexDigits : Vector Char 16 := #v['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def digest (b : ByteArray) : Vector UInt32 8 := Id.run do
  let full := b.size / 64
  let mut h := init
  for hi : i in [0:full] do
    have : i < full := hi.upper
    h := compress h b (64 * i) (by omega)
  let t := tail b (64 * full)
  for hi : i in [0:t.size / 64] do
    have : i < t.size / 64 := hi.upper
    h := compress h t (64 * i) (by omega)
  return h

/-- A word's 8 hex digits, the most significant first. -/
def wordHex (x : UInt32) : List Char :=
  (List.range 8).map fun i => hexDigits[(x >>> (4 * (7 - i).toUInt32)).toNat % 16]'(Nat.mod_lt _ (by decide))

def hex (b : ByteArray) : String := String.ofList ((digest b).toList.flatMap wordHex)

/-- A digest's text has no space, so a text can take it as one word. -/
theorem space_not_mem_hex (b : ByteArray) : ' ' ∉ (hex b).toList := by
  simp only [hex, String.toList_ofList, List.mem_flatMap, wordHex, List.mem_map, not_exists, not_and]
  intro _ _ _ _ h
  have hd : ∀ i : Fin 16, hexDigits[i] ≠ ' ' := by decide
  exact hd ⟨_, Nat.mod_lt _ (by decide)⟩ h

-- The FIPS 180-4 examples; the 56-byte one makes the padding take a block of its own. Then messages of several
-- blocks: one block exactly, whose padding is a block of its own; 112 bytes, two blocks before the padding's; and the
-- FIPS 180-2 million `a`s, 15,625 blocks.
#guard hex "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (String.ofList (List.replicate 64 'a')).toUTF8 ==
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard hex ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrst" ++
  "nopqrstu").toUTF8 == "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
#guard hex (ByteArray.mk (Array.replicate 1000000 97)) ==
  "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"

end Tazuna.Sha256
