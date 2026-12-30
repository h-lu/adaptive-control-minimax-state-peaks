module

public import PeakReview.Proofs.ScheduleCell

/-! Expose the natural operations directly to the kernel in the low test. The equality is definitional. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

namespace FastBox

namespace Direct

def plus (x y : Fr) : Fr :=
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.p x.d),Nat.add (Nat.mul x.n y.d) (Nat.mul y.n x.d),
    Nat.mul x.d y.d,Nat.mul_pos x.pos y.pos⟩
def minus (x y : Fr) : Fr :=
  ⟨Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d),Nat.add (Nat.mul x.n y.d) (Nat.mul y.p x.d),
    Nat.mul x.d y.d,Nat.mul_pos x.pos y.pos⟩
def times (x y : Fr) : Fr :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n),Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p),
    Nat.mul x.d y.d,Nat.mul_pos x.pos y.pos⟩
def over (x y : Fr) : Fr :=
  if h : y.n < y.p then
    ⟨Nat.mul x.p y.d,Nat.mul x.n y.d,Nat.mul x.d (Nat.sub y.p y.n),
      Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else if h : y.p < y.n then
    ⟨Nat.mul x.n y.d,Nat.mul x.p y.d,Nat.mul x.d (Nat.sub y.n y.p),
      Nat.mul_pos x.pos (Nat.sub_pos_of_lt h)⟩
  else 0
def leQ (x y : Fr) := Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d) ≤
    Nat.add (Nat.mul x.n y.d) (Nat.mul y.p x.d)
def ltQ (x y : Fr) := Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d) <
    Nat.add (Nat.mul x.n y.d) (Nat.mul y.p x.d)
instance (x y : Fr) : Decidable (leQ x y) := Nat.decLe _ _
instance (x y : Fr) : Decidable (ltQ x y) := Nat.decLt _ _
def lower (x y : Fr) := if leQ x y then x else y
def upper (x y : Fr) := if leQ x y then y else x

local infixl:65 " ⊞ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " ⊠ " => times
local infixl:70 " ⊘ " => over
local infix:50 " ≼ " => leQ
local infix:50 " ≺ " => ltQ

def quad (x y a : Fr) : Fr :=
  let u := if y.p = y.n then a else lower a (x ⊘ (2 ⊠ y))
  u ⊠ (x ⊟ y ⊠ u)

def phi (x : Fr) : Fr := 1 ⊞ x ⊞ (upper 0 (x ⊟ 1) ⊠ upper 0 (x ⊟ 1)) ⊘ 4

def ends (x y l g v budget : Fr) : Fr :=
  let value := fun z => z ⊠ x ⊞ y ⊘ upper 1 (z ⊞ v)
  lower budget (upper (value (upper l (lower g (1 ⊟ v)))) (value g))

structure Lower where
  ext : Bool
  c : Rect 5

namespace Lower

variable (B : Lower)

def D : Fr := if B.ext then 4 ⊘ 3 else 617 ⊘ 500
def q : Fr := if B.ext then 3 ⊘ 4 else 81 ⊘ 100
def T := 2 ⊞ 2 ⊠ B.D
def C := 2 ⊞ 2 ⊠ B.q
def cap := 1 ⊞ B.D ⊠ B.T
def R := B.D ⊠ B.cap
def m := (B.c 0).lo
def M := (B.c 0).hi
def n := (B.c 1).lo
def N := (B.c 1).hi
def s₀ := (B.c 2).lo
def S₀ := (B.c 2).hi
def t₀ := (B.c 3).lo
def H₀ := (B.c 3).hi
def a := (B.c 4).lo
def A := (B.c 4).hi
def u := lower B.q (upper 0 (B.m ⊟ B.D) ⊘ (B.D ⊠ B.D))
def v := lower B.q (upper 0 (B.n ⊟ B.D) ⊘ (B.D ⊠ B.D))
def L := ends B.M B.N B.a 1 B.u (B.cap ⊟ 1)
def ξ := upper 0 (B.m ⊞ B.n ⊟ 2 ⊠ B.D ⊟ (1 ⊟ B.a) ⊠ (B.R ⊟ B.m) ⊘ B.a)
def G := if 0 ≺ B.ξ then (B.R ⊟ B.n) ⊘ (B.R ⊟ B.n ⊞ B.ξ) else 1
def J := ends B.N B.M 0 B.G B.v (B.cap ⊟ 1)
def I := 1 ⊞ B.L ⊟ 2 ⊠ B.a ⊠ B.m
def S := lower B.S₀ B.I
def H := lower B.H₀ (1 ⊞ B.J)
def goal := B.C ⊘ B.A ⊟ B.q
def s := upper B.s₀ (B.goal ⊟ B.H)
def t := upper B.t₀ (B.goal ⊟ B.S)
def w := lower B.q (upper 0 (B.s ⊟ 1) ⊘ B.D)
def k₀ := lower (lower B.H (B.T ⊟ B.a ⊠ B.s)) (lower (B.H ⊘ (B.a ⊞ B.u)) (B.H ⊘ (B.a ⊞ B.w)))
def k := if 0 ≺ B.n then lower B.k₀ (lower (B.H ⊠ (1 ⊞ B.M) ⊘ B.n) (B.H ⊠ (1 ⊞ B.L ⊟ B.s) ⊘ (2 ⊠ B.n))) else B.k₀
def r₀ := if 0 ≺ B.t then lower (2 ⊠ B.A) ((B.q ⊞ B.T) ⊘ B.t) else 2 ⊠ B.A
def r := if 0 ≺ B.t ∧ 0 ≺ B.m ∧ 0 ≺ B.n then
    lower B.r₀ (B.q ⊘ B.t ⊞ (1 ⊞ B.J ⊟ B.t) ⊠ (1 ⊘ B.n ⊞ B.S ⊘ (B.t ⊠ B.m)) ⊘ 2) else B.r₀
def c₀ := 2 ⊠ B.a ⊟ 1 ⊟ B.r
def raw := B.k ⊟ lower (B.c₀ ⊠ B.s) (B.c₀ ⊠ B.S)
def offset := B.H ⊠ B.I ⊘ (2 ⊠ B.n)
def slope := B.r ⊞ B.H ⊘ (2 ⊠ B.n)
def extra := upper 0 (B.r ⊘ B.a ⊟ 1) ⊠ upper 0 (B.k ⊟ B.a ⊠ B.s)
def slab := B.slope ⊠ B.S ⊞ B.offset ⊞ B.extra
def val := if 0 ≺ B.c₀ then lower (lower B.raw B.slab)
    ((B.slope ⊠ B.k ⊞ B.c₀ ⊠ B.offset) ⊘ (B.slope ⊞ B.c₀)) else lower B.raw B.slab
def bound := 1 ⊘ 5 ⊞ (1 ⊞ B.L ⊟ B.s) ⊠ B.H ⊘ (2 ⊠ B.n)
def last := quad (203 ⊘ 250 ⊞ B.bound ⊞ 53 ⊘ 100 ⊠ B.S) (B.m ⊠ B.t ⊘ B.N) 1

def accept : Option LowClose :=
  if B.ext = false ∧ 6 ⊘ 5 ≼ lower B.m B.n ∧ upper B.M B.N ≼ 5 ⊘ 4 ∧ 49 ⊘ 50 ≼ B.a ∧ 33 ⊘ 10 ≼ B.t₀
    then some .corner
  else if B.S ≺ B.s₀ ∨ B.H ≺ B.t₀ ∨ B.S ⊞ B.H ≼ B.goal then some .domain
  else if B.k ⊞ B.S ≼ B.goal then some .sum
  else if B.raw ≼ B.goal then some .slope
  else if B.k ⊞ (1 ⊟ 2 ⊠ B.a) ⊠ B.s ⊞ B.r ⊠ B.k ⊘ B.a ≼ B.goal then some .kink
  else if B.n ≼ 0 then none
  else if B.slab ≼ B.goal then some .slab
  else if B.val ≼ B.goal then some .crossing
  else if B.ext = false ∨ B.goal ⊞ 1 ⊘ 5 ≺ B.val then none
  else if lower B.m B.s ≼ 0 ∨ 7 ⊘ 5 ≺ B.S ∨ B.t ≺ 3 ∨ 4 ≺ B.H ∨ B.m ⊠ B.t ≺ B.S ⊠ B.N ∨
      (8 ⊘ 25) ⊠ lower B.m B.n ≺ 1 ⊞ B.J ⊟ B.t ∨ B.a ≺ B.r ∨ B.goal ≺ B.slab ⊟ (2 ⊠ B.a ⊟ 1) ⊠ B.s
    then none
  else if 2233 ⊘ 500 ≺ B.bound then none
  else if 7 ⊘ 2 ≺ B.last then none
  else some .correction

end Lower

def bottom (ext : Bool) (c : Rect 5) := (Lower.mk ext c).accept.isSome

set_option maxHeartbeats 1000000 in
theorem bottom_eq (e : Bool) : bottom e = loTest e := by rfl

def small : FastBox.Task 5 := ⟨bottom false,lowAxes,bot false⟩
def extended : FastBox.Task 5 := ⟨bottom true,lowAxes,bot true⟩

theorem low_both (hl : small.ok) (he : extended.ok) : Claim.lowTrees := by
  apply finishLow
  · change covered (bottom false) lowAxes (bot false) at hl
    rwa [bottom_eq] at hl
  · change covered (bottom true) lowAxes (bot true) at he
    rwa [bottom_eq] at he

