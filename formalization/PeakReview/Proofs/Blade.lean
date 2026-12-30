module

public import PeakReview.Proofs.CrossBound
public import PeakReview.Proofs.ThirdState

/-! Factoring the augmented cross products in a centered transition. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

def lift (p : Point) (a : ℝ) : Vec 3 := ![p 0,p 1,a]
def blade (z : Point) (k : ℝ) : Vec 3 := ![k*z 0,k*z 1,k]
def det (p u d : Point) := cross (p-u) d / 2
def width (z : Point) := |z 0|+|z 1|

theorem lift_box (hp : p ∈ box 2 1) (ha : |α| ≤ 1) : lift p α ∈ box 3 1 := by
  intro j
  fin_cases j
  · exact hp 0
  · exact hp 1
  exact ha

theorem lift_plus (p d : Point) (α r : ℝ) : lift p α+lift d r = lift (p+d) (α+r) := by
  ext j
  fin_cases j <;> rfl

theorem lift_minus (p d : Point) (α r : ℝ) : lift p α-lift d r = lift (p-d) (α-r) := by
  ext j
  fin_cases j <;> rfl

theorem blades (z p u d : Point) (X : ℝ) :
    halfCross (lift p (X-p ⬝ᵥ z) - lift u (X-u ⬝ᵥ z)) (lift d (-(d ⬝ᵥ z))) =
    blade z (det p u d) := by
  ext j
  fin_cases j <;> simp [blade,det,cross,halfCross,lift,dotProduct,Fin.sum_univ_two] <;> ring

theorem blade_dot (z : Point) (k : ℝ) (u : Point) (X : ℝ) :
    blade z k ⬝ᵥ lift u (X-u ⬝ᵥ z) = k*X := by
  simp [dotProduct,blade,lift,Fin.sum_univ_three,Fin.sum_univ_two];ring

theorem blade_le (k : ℝ) (ha : |α| ≤ width z) :
    |k*α| ≤ |blade z k 0|+|blade z k 1| := by
  change |k*α| ≤ |k*z 0|+|k*z 1|
  rw [abs_mul,abs_mul,abs_mul,←mul_add]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

structure Trial (p d u z : Point) (X m : ℝ) : Prop where
  plus : p+d ∈ box 2 1
  minus : p-d ∈ box 2 1
  last : u ∈ box 2 1
  pair : |X+m-p ⬝ᵥ z|+|d ⬝ᵥ z| ≤ 1
  res : |X+m-u ⬝ᵥ z| ≤ 1
  center : ∀ β : ℝ, |β| ≤ 1 → |2*m-(p-β • d) ⬝ᵥ z| ≤ width z

structure Second (q v z : Point) (Y l : ℝ) : Prop where
  left : q ∈ box 2 1
  right : v ∈ box 2 1
  res : |Y+l-q ⬝ᵥ z| ≤ 1
  res' : |Y+l-v ⬝ᵥ z| ≤ 1
  center : |2*l-q ⬝ᵥ z| ≤ width z

theorem Trial.flip (h : Trial p d u z X m) : Trial p (-d) u z X m := by
  refine ⟨by rw [←sub_eq_add_neg];exact h.minus,by rw [sub_neg_eq_add];exact h.plus,h.last,
    by rw [neg_dotProduct,abs_neg];exact h.pair,h.res,?_⟩
  intro β hb
  rw [smul_neg,←neg_smul]
  exact h.center _ (by rwa [abs_neg])

