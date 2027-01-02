import Tazuna.Smt.Script
import Tazuna.Sha256

/-! What a question is, in bytes: the graph of its formulas, which parts of it are said, and which of these share a
label. No name of the spec is in it, nor where anything stands, so a question whose formulas are the same is the same
question. -/

namespace Tazuna.Keep

open Tazuna.Smt

/-- A sort is written once, and by its number from then on. -/
structure Bytes where
  bytes : ByteArray := .empty
  sorts : Std.HashMap Srt Nat := ∅

namespace Bytes

def byte (b : Bytes) (n : UInt8) : Bytes := { b with bytes := b.bytes.push n }

/-- Seven bits a byte, the least first, and the last below 128. -/
def nat (b : Bytes) (n : Nat) : Bytes := { b with bytes := go b.bytes n }
where
  go (bs : ByteArray) (n : Nat) : ByteArray :=
    if n < 128 then bs.push n.toUInt8 else go (bs.push ((n % 128) + 128).toUInt8) (n / 128)
  termination_by n

def int (b : Bytes) (i : Int) : Bytes := b.nat (match i with | .ofNat n => 2 * n | .negSucc n => 2 * n + 1)

def text (b : Bytes) (s : String) : Bytes :=
  let b := b.nat s.utf8ByteSize
  { b with bytes := b.bytes ++ s.toUTF8 }

def list {α : Type} (b : Bytes) (xs : List α) (write : Bytes → α → Bytes) : Bytes := xs.foldl write (b.nat xs.length)

mutual

def srtWhole (b : Bytes) : Srt → Bytes
  | .int => b.byte 0
  | .bool => b.byte 1
  | .str => b.byte 2
  | .dt cs => altsWhole (b.byte 3) cs

def altsWhole (b : Bytes) : Alts → Bytes
  | .one fs => srtsWhole (b.byte 0) fs
  | .more fs r => altsWhole (srtsWhole (b.byte 1) fs) r

def srtsWhole (b : Bytes) : Srts → Bytes
  | .nil => b.byte 0
  | .cons s r => srtsWhole (srtWhole (b.byte 1) s) r

end

def srt (b : Bytes) (s : Srt) : Bytes := match b.sorts[s]? with
  | some n => b.nat (n + 1)
  | none => srtWhole { b.nat 0 with sorts := b.sorts.insert s b.sorts.size } s

def fsym (b : Bytes) : FSym → Bytes
  | .fn n dom cod => (((b.byte 0).text n).list dom srt).srt cod
  | .keys n outer key => (((b.byte 1).text n).list outer srt).srt key

def op (b : Bytes) : SOp Alts → Bytes
  | .add => b.byte 0 | .sub => b.byte 1 | .mul => b.byte 2 | .div => b.byte 3 | .mod => b.byte 4
  | .le => b.byte 5 | .lt => b.byte 6 | .eq => b.byte 7 | .and => b.byte 8 | .or => b.byte 9
  | .not => b.byte 10 | .imp => b.byte 11 | .ite => b.byte 12 | .strLen => b.byte 13 | .strApp => b.byte 14
  | .mk d k => ((b.byte 15).srt (.dt d)).nat k
  | .fld d k j => (((b.byte 16).srt (.dt d)).nat k).nat j
  | .tst d k => ((b.byte 17).srt (.dt d)).nat k

/-- `pool` is left out: it is a name that nothing reads. -/
def node (b : Bytes) : Node → Bytes
  | .bnd l s => ((b.byte 0).nat l).srt s
  | .int n => (b.byte 1).int n
  | .bool x => (b.byte 2).nat x.toNat
  | .txt s => (b.byte 3).text s.1
  | .at f as => ((b.byte 4).fsym f).list as nat
  | .app o as => ((b.byte 5).op o).list as nat
  | .quant q l s _ i => ((((b.byte 6).byte (match q with | .all => 0 | .ex => 1 | .that => 2)).nat l).srt s).nat i
  | .fold g l s _ c a =>
      (((((b.byte 7).byte (match g with | .sum => 0 | .least => 1)).nat l).srt s).nat c).nat a

def said {L : Type} [BEq L] {T : (L → Bool) → Interp → Asn → Prop} (b : Bytes) (s : Said T) : Bytes :=
  let ns := s.work.graph.nodes
  let labels := s.labels
  (ns.foldl node (b.nat ns.size)).list s.said fun b (i, l) => (b.nat i).nat (l.elim 0 (labels.idxOf · + 1))

end Bytes

/-- `under` says who answers, and within which limits. -/
def key {L : Type} [BEq L] {T : (L → Bool) → Interp → Asn → Prop} (under : String) (s : Said T) : String :=
  Sha256.hex (((({} : Bytes).text under).said s).bytes)

end Tazuna.Keep
