import Tazuna.Linter

/-! SHA-256 (FIPS 180-4), for keys that name a whole text: the answer cache's keys and the IR's content digests. -/

namespace Tazuna.Sha256

/-- The eight words of a hash, and of the working variables within a block. -/
structure Hash where
  (a b c d e f g h : UInt32)

def init : Hash :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The working variables before a round, and the sixteen words of the message schedule from that round's. -/
structure Round extends Hash where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)

/-- The round of the constant `k`. Inlined, so a block's rounds hold their words in registers. -/
@[inline] def Round.step (r : Round) (k : UInt32) : Round :=
  let t1 := r.h + (rotr r.e 6 ^^^ rotr r.e 11 ^^^ rotr r.e 25) + ((r.e &&& r.f) ^^^ (~~~r.e &&& r.g)) + k + r.w0
  let t2 := (rotr r.a 2 ^^^ rotr r.a 13 ^^^ rotr r.a 22) + ((r.a &&& r.b) ^^^ (r.a &&& r.c) ^^^ (r.b &&& r.c))
  let s0 := rotr r.w1 7 ^^^ rotr r.w1 18 ^^^ (r.w1 >>> 3)
  let s1 := rotr r.w14 17 ^^^ rotr r.w14 19 ^^^ (r.w14 >>> 10)
  { a := t1 + t2, b := r.a, c := r.b, d := r.c, e := r.d + t1, f := r.e, g := r.f, h := r.g
    w0 := r.w1, w1 := r.w2, w2 := r.w3, w3 := r.w4, w4 := r.w5, w5 := r.w6, w6 := r.w7, w7 := r.w8, w8 := r.w9
    w9 := r.w10, w10 := r.w11, w11 := r.w12, w12 := r.w13, w13 := r.w14, w14 := r.w15, w15 := r.w0 + s0 + r.w9 + s1 }

@[inline] def word (b : ByteArray) (i : Nat) (h : i + 3 < b.size) : UInt32 :=
  b[i].toUInt32 <<< 24 ||| b[i + 1].toUInt32 <<< 16 ||| b[i + 2].toUInt32 <<< 8 ||| b[i + 3].toUInt32

def compress (h : Hash) (b : ByteArray) (o : Nat) (hb : o + 64 ≤ b.size) : Hash :=
  let r : Round := { h with
    w0 := word b o (by omega), w1 := word b (o + 4) (by omega), w2 := word b (o + 8) (by omega)
    w3 := word b (o + 12) (by omega), w4 := word b (o + 16) (by omega), w5 := word b (o + 20) (by omega)
    w6 := word b (o + 24) (by omega), w7 := word b (o + 28) (by omega), w8 := word b (o + 32) (by omega)
    w9 := word b (o + 36) (by omega), w10 := word b (o + 40) (by omega), w11 := word b (o + 44) (by omega)
    w12 := word b (o + 48) (by omega), w13 := word b (o + 52) (by omega), w14 := word b (o + 56) (by omega)
    w15 := word b (o + 60) (by omega) }
  let r := r.step 0x428a2f98 |>.step 0x71374491 |>.step 0xb5c0fbcf |>.step 0xe9b5dba5
    |>.step 0x3956c25b |>.step 0x59f111f1 |>.step 0x923f82a4 |>.step 0xab1c5ed5
    |>.step 0xd807aa98 |>.step 0x12835b01 |>.step 0x243185be |>.step 0x550c7dc3
    |>.step 0x72be5d74 |>.step 0x80deb1fe |>.step 0x9bdc06a7 |>.step 0xc19bf174
    |>.step 0xe49b69c1 |>.step 0xefbe4786 |>.step 0x0fc19dc6 |>.step 0x240ca1cc
    |>.step 0x2de92c6f |>.step 0x4a7484aa |>.step 0x5cb0a9dc |>.step 0x76f988da
    |>.step 0x983e5152 |>.step 0xa831c66d |>.step 0xb00327c8 |>.step 0xbf597fc7
    |>.step 0xc6e00bf3 |>.step 0xd5a79147 |>.step 0x06ca6351 |>.step 0x14292967
    |>.step 0x27b70a85 |>.step 0x2e1b2138 |>.step 0x4d2c6dfc |>.step 0x53380d13
    |>.step 0x650a7354 |>.step 0x766a0abb |>.step 0x81c2c92e |>.step 0x92722c85
    |>.step 0xa2bfe8a1 |>.step 0xa81a664b |>.step 0xc24b8b70 |>.step 0xc76c51a3
    |>.step 0xd192e819 |>.step 0xd6990624 |>.step 0xf40e3585 |>.step 0x106aa070
    |>.step 0x19a4c116 |>.step 0x1e376c08 |>.step 0x2748774c |>.step 0x34b0bcb5
    |>.step 0x391c0cb3 |>.step 0x4ed8aa4a |>.step 0x5b9cca4f |>.step 0x682e6ff3
    |>.step 0x748f82ee |>.step 0x78a5636f |>.step 0x84c87814 |>.step 0x8cc70208
    |>.step 0x90befffa |>.step 0xa4506ceb |>.step 0xbef9a3f7 |>.step 0xc67178f2
  ⟨h.a + r.a, h.b + r.b, h.c + r.c, h.d + r.d, h.e + r.e, h.f + r.f, h.g + r.g, h.h + r.h⟩

def tail (b : ByteArray) (off : Nat) : ByteArray := Id.run do
  let mut t := b.extract off b.size
  t := t.push 0x80
  while t.size % 64 != 56 do
    t := t.push 0
  let bits := b.size * 8
  for i in [0:8] do
    t := t.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  return t

def Hash.words (h : Hash) : List UInt32 := [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h]

def hexDigits : Vector Char 16 := #v['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def digest (b : ByteArray) : Hash := Id.run do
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

def hex (b : ByteArray) : String := String.ofList ((digest b).words.flatMap wordHex)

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
