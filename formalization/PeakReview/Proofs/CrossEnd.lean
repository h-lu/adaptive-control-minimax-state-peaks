module

public import PeakReview.Proofs.Midpoint

/-! Coordinate estimates at the two endpoints of the augmented disturbance difference. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Cross

variable {α β g h r p u q v d b : ℝ}

def term (α β g h r p u q v d b : ℝ) :=
  r*(p*q-u*v)+(g+h)*u*b-2*g*p*b-(2*α-r*β)*q*d+(α+(1-r)*β)*v*d

def cost (α β g h r p u q v d b : ℝ) :=
  |term α β g h r p u q v d b| + |r*(p-u)-(α-β)*d| + |r*(q-v)-(g-h)*b|

theorem together (hp : |p| ≤ 1) (hu : |u| ≤ 1) : |p+u|+|p-u| ≤ 2 := by
  rw [←abs_pair]
  rw [show p+u+(p-u)=2*p by ring,show p+u-(p-u)=2*u by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith

theorem square (hp : |p| ≤ 1) (hu : |u| ≤ 1) (hq : |q| ≤ 1) (hv : |v| ≤ 1) :
    |p*q-u*v|+|p-u|+|q-v| ≤ 4 := by
  have he : |p*q-u*v| ≤ |p+u|+|q+v| := by
    rw [show p*q-u*v=(p+u)*q-u*(q+v) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq) (mul_le_of_le_one_left (abs_nonneg _) hu)
  linarith [together hp hu,together hq hv]

theorem product (hu : |u| ≤ 1) (p d : ℝ) : |p*u*d| ≤ |p| * |d| := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hu) (abs_nonneg _)

theorem tail (hp : |p|+|d| ≤ 1) (hu : |u| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1)
    (b : ℝ) : |(g+h)*u*b-2*g*p*b|+|(g-h)*b| ≤ (4-2* |d|)* |b| := by
  have ht : |2*g*p*b| ≤ 2* |p| * |b| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) hg) (abs_nonneg _)) (abs_nonneg _)
  rw [abs_mul (g-h)]
  linarith [abs_sub ((g+h)*u*b) (2*g*p*b),product hu (g+h) b,
    mul_le_mul_of_nonneg_right (together hg hh) (abs_nonneg b),
    mul_le_mul_of_nonneg_right hp (abs_nonneg b)]

theorem first (ha : |α| ≤ 1) (hb : |β| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1)
    (hp : |p|+|d| ≤ 1) (hu : |u| ≤ 1) (hq : |q| ≤ 1) (hv : |v| ≤ 1) (b : ℝ) :
    cost α β g h 0 p u q v d b ≤ 4+(4-2* |d|)* |b| := by
  let W := (g+h)*u*b-2*g*p*b
  have he : |term α β g h 0 p u q v d b| ≤ |W|+2* |d|+|α+β| * |d| := by
    rw [show term α β g h 0 p u q v d b = W-2*α*q*d+(α+β)*v*d by unfold term W;ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_))
      (product hv _ _))
    apply (product hq _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ha) (abs_nonneg _)
  simp only [cost,zero_mul,zero_sub,abs_neg]
  rw [abs_mul (α-β)]
  have hw : |W|+|(g-h)*b| ≤ (4-2* |d|)* |b| := tail hp hu hg hh b
  linarith [mul_le_mul_of_nonneg_right (together ha hb) (abs_nonneg d),abs_nonneg p]

theorem last (hb : |β| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1)
    (hp : |p|+|d| ≤ 1) (hu : |u| ≤ 1) (hq : |q| ≤ 1) (hv : |v| ≤ 1) (b : ℝ) :
    cost 0 β g h 1 p u q v d b ≤ 4+(4-2* |d|)* |b| := by
  let A := p+β*d
  have ha : |A| ≤ 1 := by
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans hp)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb
  unfold cost
  rw [show term 0 β g h 1 p u q v d b = A*q-u*v+((g+h)*u*b-2*g*p*b) by unfold A term;ring,
    show 1*(p-u)-(0-β)*d=A-u by unfold A;ring,one_mul]
  linarith [abs_add_le (A*q-u*v) ((g+h)*u*b-2*g*p*b),square ha hu hq hv,abs_sub (q-v) ((g-h)*b),
    tail hp hu hg hh b]

