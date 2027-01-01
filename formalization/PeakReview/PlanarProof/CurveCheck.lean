module

public import PeakReview.CorrectionProof.Cover

/-! The two low roots share the original tests and the
tests for the variable second magnitude. -/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof
open FastBox CorrectionProof

namespace Curve
open Direct

local infixl:65 " ⊞ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " ⊠ " => times
local infixl:70 " ⊘ " => over
local infix:50 " ≼ " => leQ
local infix:50 " ≺ " => ltQ

def endpoint (b d c I q J t x g : Fr) : Bool :=
  decide (d ⊠ (c ⊠ x ⊠ x ⊞ b ⊠ I ⊠ x) ⊞ (d ⊠ c ⊟ I) ⊠
    (d ⊠ q ⊞ (1 ⊞ J ⊟ x) ⊠ (x ⊞ t)) ≼ g ⊠ d ⊠ (b ⊠ d ⊞ x))

def band (a f q J z y g l u : Fr) : Bool :=
  decide ((a ⊠ l ⊞ f) ⊠ l ⊞ (q ⊞ (J ⊟ l) ⊠ (l ⊞ z)) ⊠ y ≼ g ⊠ l ∧
          (a ⊠ u ⊞ f) ⊠ u ⊞ (q ⊞ (J ⊟ u) ⊠ (u ⊞ z)) ⊠ y ≼ g ⊠ u)

def vertexTest (a d c q J z s l u g : Fr) : Bool :=
  let x := upper l (lower u ((a ⊠ d ⊞ 1 ⊞ J ⊟ z) ⊘ 2))
  decide (c ⊠ (a ⊠ d ⊠ x ⊞ (d ⊠ q ⊞ (1 ⊞ J ⊟ x) ⊠ (x ⊞ z))) ≼
    (g ⊞ (2 ⊠ a ⊟ 1) ⊠ s) ⊠ a ⊠ d)

def speed (B : Direct.Lower) : Fr :=
  lower (lower 1 (1 ⊘ (B.a ⊞ B.u)))
    (lower ((1 ⊞ B.M) ⊘ B.n) ((1 ⊞ B.L ⊟ B.s) ⊘ (2 ⊠ B.n)))

def selected (tag : ℕ) (B : Direct.Lower) : Bool :=
  let b := 2 ⊠ B.a ⊟ 1
  let d := 2 ⊠ B.n
  let c := speed B
  let z := d ⊠ B.S ⊘ (2 ⊠ B.m)
  let side := fun y => band (d ⊠ c) (0 ⊟ b ⊠ d ⊠ y) (d ⊠ B.q)
    (1 ⊞ B.J) z y (B.goal ⊠ d) B.t B.H
  decide (0 ≺ B.m ∧ 0 ≺ B.n) &&
    (bif Nat.beq tag 6 then
       decide (0 ≺ B.c₀ ∧ B.I ≼ d ⊠ c) &&
         endpoint b d c B.I B.q B.J z B.t B.goal &&
         endpoint b d c B.I B.q B.J z B.H B.goal
     else bif Nat.beq tag 7 then vertexTest B.a d c B.q B.J z B.s B.t B.H B.goal
     else decide (0 ≺ B.t) &&
       (bif Nat.beq tag 8 then side B.s && side B.S
        else band (B.I ⊞ B.S) (d ⊠ B.extra) (d ⊠ B.q) (1 ⊞ B.J) z B.S (B.goal ⊠ d) B.t B.H))

def test (ext : Bool) (tag : ℕ) (c : Rect 5) : Bool :=
  bif Nat.beq tag 5 then Direct.bottom ext c else selected tag ⟨ext,c⟩

end Curve

def curveJob (ext : Bool) : Job 4 := ⟨Curve.test ext, bot ext⟩

end StatePeaks.Proof.PlanarProof
