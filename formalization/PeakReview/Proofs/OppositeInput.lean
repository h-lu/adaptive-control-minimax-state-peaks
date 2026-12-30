module

public import PeakReview.Proofs.OrientedIssue

/-! The preceding coordinates must have opposite signs. Two bounds on the first response result. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

def T (d : Pair) := -d.t
def J (d : Pair) := max (d.a*d.Z) (d.b*d.T)
def ρ (d : Pair) := |d.r|

theorem same_side {a b x y v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hy : 0 ≤ y) (hh : y ≤ x) (hh' : x-y ≤ 1)
    (hr : a*x+b*y ≤ 1) (hv : v ≤ 1+x+y-2*(a*x+b*y)) (hu : a+b ≤ 2) :
    (a+b)*v ≤ 2 := by
  have hl := add_nonneg ha hb
  have hm : (a+b)*y ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hh ha]
  rcases le_total (a+b) 1 with h|h
  · have h₁ : v ≤ 2+2*(1-(a+b))*y := by linarith [mul_le_mul_of_nonneg_left hh ha]
    linarith [mul_le_mul_of_nonneg_left h₁ hl,
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h)]
  have h₂ : v ≤ 1+(3-2*(a+b))*(x-y) := by
    linarith [le_mul_of_one_le_left hy h,
      mul_le_of_le_one_left (sub_nonneg.mpr hh) hb']
  rcases le_total 0 (3-2*(a+b)) with hp|hp
  · have h₃ : v ≤ 4-2*(a+b) := by linarith [mul_le_of_le_one_right hp hh']
    linarith [mul_le_mul_of_nonneg_left h₃ hl,sq_nonneg (a+b-1)]
  exact (mul_le_of_le_one_right hl (by
    linarith [mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hh)])).trans hu

namespace Concern

theorem opposite (H : d.Concern l) : d.t < 0 := by
  by_contra! ht
  have h₁ := H.span
  rw [abs_of_nonneg ht] at h₁
  have hr : d.a*d.Z+d.b*d.t ≤ 1 := (abs_le.mp H.toGood.r₁).2
  have hx : d.X ≤ 1+d.Z+d.t-2*(d.a*d.Z+d.b*d.t) := by
    have hm := mul_le_mul_of_nonneg_right (abs_le.mp H.m).2 ht
    have hw := (abs_le.mp H.w).2
    have he := le_abs_self d.r
    unfold E at hm
    unfold r at hw he;unfold X
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp H.h).2 H.zp.le]
  apply H.largeX.not_ge
  rcases le_total d.t d.Z with he|he
  · exact same_side H.a H.b H.toGood.b₁ ht he (by linarith) hr hx H.U₂.le
  rw [U,add_comm d.a]
  exact same_side H.b H.a H.toGood.a₁ H.zp.le he (by linarith) (by linarith)
    (by linarith) (by rw [add_comm];exact H.U₂.le)

theorem Tp (H : d.Concern l) : 0 < d.T := neg_pos.mpr H.opposite

theorem range (H : d.Concern l) : d.Z-1 < d.T ∧ d.T < d.Z+1 := by
  simpa only [T,abs_of_neg H.opposite] using H.span

theorem max_eq (H : d.Concern l) : d.M = max d.Z d.T := by
  rw [M,abs_of_pos H.zp,abs_of_neg H.opposite];rfl

theorem basic (H : d.Concern l) : d.X ≤ (1-d.a)*d.Z+d.E*d.T+d.w := by
  have hm := mul_le_mul_of_nonpos_right (abs_le.mp H.m).1 H.opposite.le
  unfold X T
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp H.h).2 H.zp.le]

theorem ceiling (H : d.Concern l) : d.X ≤ 1+d.Z+d.T-2*d.J := by
  have hh := H.basic
  have hw := (abs_le.mp H.w).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |d.r|)
  unfold E at hh
  have he : d.r = d.a*d.Z-d.b*d.T := by unfold r T;ring
  unfold J
  rw [he] at h₁ h₂ hw
  rcases le_total (d.a*d.Z) (d.b*d.T) with h|h
  · rw [max_eq_right h];linarith
  rw [max_eq_left h];linarith

