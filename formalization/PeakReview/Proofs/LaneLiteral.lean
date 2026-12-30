module

public meta import Lean.Elab.Term

/-! A compact notation for natural number *input data*. Eight base-64 digits, low
digit first, give one pair of 24-bit endpoints in a 64-bit field. This elaborator
only emits natural number literals. Its output is checked as an arbitrary natural
number by the lemmas on packed cells. It does not construct proofs. -/

public meta section
open Lean Elab Term

namespace StatePeaks.Proof.Mesh.Lanes.Literal

def digit (v : Nat) : Nat :=
  if 48 ≤ v && v ≤ 57 then v-48
  else if 65 ≤ v && v ≤ 90 then v-55
  else if 97 ≤ v && v ≤ 122 then v-61
  else if v == 45 then 62 else 63

def field (a : ByteArray) (i : Nat) : Nat := Id.run do
  let mut k := 0
  for j in [0:8] do
    k := k + (digit (a[8*i+j]!).toNat <<< (6*j))
  return k

def build (a : ByteArray) (i n : Nat) : Nat :=
  if _hn : n = 0 then 0
  else if _ht : n = 1 then field a i
  else
    let m := n/2
    build a i m + (build a (i+m) (n-m) <<< (64*m))
termination_by n
decreasing_by all_goals omega

elab "lane64" s:str : term => do
  let a := s.getString.toUTF8
  if a.size % 8 != 0 then throwErrorAt s "eight digits needed per field"
  return mkRawNatLit (build a 0 (a.size/8))

