module

public import PeakReview.Proofs.DirectionBook

/-! Enumerating the relevant cases by dominance and by the order of directions on rays of the same sign. Ties belong to the weak side of each comparison. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual

namespace Directions

open Quad
local infixl:71 " ⋄ " => Quad.prod


def config (i j : ℕ) : Case :=
  ⟨decide (i/8=2),posBit i 2,posBit i 1,posBit i 0,
   posBit j 5,posBit j 4,posBit j 3,posBit j 2,posBit j 1,posBit j 0⟩

def possible (same p q larger : Bool) : Bool :=
  bif same then ((p == q) || (p == larger)) else larger

def allowed (c : Case) : Bool :=
  possible (c.plusV == c.plusZ) c.majorV c.majorZ c.orderD &&
  possible (c.plusX == c.plusZ) c.majorX c.majorZ c.orderE &&
  possible (c.plusX == c.plusV) c.majorX c.majorV c.orderY &&
  (!(c.plusZ == c.plusV && c.plusV == c.plusX) || c.orderD != c.orderY ||
    c.orderD == c.orderE)

def orderedPair (p q : ℝ) (same : Bool) := bif same then decide (q ≤ p) else true

def which (i : ℕ) (z v x : ℝ) : Case :=
  let p := posBit i 2
  let q := posBit i 1
  let r := posBit i 0
  ⟨decide (i/8=2),p,q,r,decide (1/2 ≤ z),decide (1/2 ≤ v),decide (1/2 ≤ x),
    orderedPair v z (q == p),orderedPair x z (r == p),orderedPair x v (r == q)⟩

theorem possible_pair (p q : ℝ) (s : Bool) :
    possible s (decide (1/2 ≤ p)) (decide (1/2 ≤ q)) (orderedPair p q s) := by
  cases s
  · rfl
  simp only [possible,orderedPair,Bool.cond_true,Bool.or_eq_true,beq_iff_eq,decide_eq_decide]
  grind

theorem allowed_which (i : ℕ) (z v x : ℝ) : allowed (which i z v x) := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨possible_pair ..,possible_pair ..⟩,possible_pair ..⟩,?_⟩
  simp only [which,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp]
  by_cases h₁ : posBit i 2 = posBit i 1
  · by_cases h₂ : posBit i 1 = posBit i 0
    · simp [h₁,h₂,orderedPair,decide_eq_decide];grind
    simp [h₂]
  simp [h₁]

def encode (c : Case) :=
  let f := fun b : Bool => bif b then 0 else 1
  32*f c.majorZ + 16*f c.majorV + 8*f c.majorX + 4*f c.orderD + 2*f c.orderE + f c.orderY

theorem bits (c : Case) : encode c < 64 ∧
    (posBit (encode c) 5 = c.majorZ ∧ posBit (encode c) 4 = c.majorV ∧
    posBit (encode c) 3 = c.majorX ∧ posBit (encode c) 2 = c.orderD ∧
    posBit (encode c) 1 = c.orderE ∧ posBit (encode c) 0 = c.orderY) := by
  obtain ⟨_,_,_,_,j,k,l,p,q,r⟩ := c
  dsimp only [encode]
  cases j <;> cases k <;> cases l <;> cases p <;> cases q <;> cases r <;> decide

theorem specified (i : ℕ) (z v x : ℝ) : ∃ j : Fin 64, config i j.val = which i z v x := by
  let c := which i z v x
  obtain ⟨hb,h₁,h₂,h₃,h₄,h₅,h₆⟩ := bits c
  refine ⟨⟨encode c,hb⟩,?_⟩
  simp only [config,h₁,h₂,h₃,h₄,h₅,h₆];rfl

