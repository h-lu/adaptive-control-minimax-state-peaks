module

public import PeakReview.Proofs.EightSlabs

/-! The joint determinant cut. A zero lower endpoint causes no division, and the product form remains valid. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {X V D E Y : ℝ} {m y d : ℤ}

theorem lower_area_le (hv : 0 < R) (hz : 0 < S) (ho : ordered I)
    (hd : measured (absI I) R S D) (hd' : D ≤ 1) :
    M₀/(R*S)*(absI I).lo ≤ 2 := by
  have h₁ : (absI I).lo ≤ (absI I).hi := by
    have := of_decide_eq_true ho;dsimp only [absI];omega
  apply (mul_le_mul_of_nonneg_left (Int.cast_le.mpr h₁) (by positivity : 0 ≤ M₀/(R*S))).trans
  linarith only [hd.2.2.hi,hd']

theorem both_axis (u : E7.Last) (h : k ≤ u.both f j m)
    (hj : 0 ≤ j) (hm : 0 ≤ m) (hd : 0 ≤ u.S.one.det.lo)
    (he : 0 ≤ u.two.det.hi) (hy : 0 ≤ u.yhi) :
    (k-1)*u.S.one.det.lo ≤ u.two.det.hi*j+u.yhi*m := by
  rcases eq_or_lt_of_le hd with hh|hh
  · rw [← hh,mul_zero]
    exact add_nonneg (mul_nonneg he hj) (mul_nonneg hy hm)
  rw [Last.both,ite_eq_left hh] at h
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (h.trans (min_le_right ..)) 1) hd).trans
    (outward _ _ hh).2.2.1.le

theorem area_product (he : p ≤ E+1/4096) (he₁ : 0 ≤ E) (he₂ : E ≤ 1)
    (hj : 0 ≤ q) (hj₁ : q ≤ 1) (hj₂ : q ≤ a + 1/100000) :
    p*q ≤ E*a + 1/3800 := by
  linarith only [mul_le_mul_of_nonneg_right he hj,
    mul_le_mul_of_nonneg_left hj₂ he₁,he₂,hj₁]

theorem scaled_both (hx : 0 < X) (hv : 0 < V) (hz : 0 < R)
    (ht : (k-1)*d ≤ f*j+y*m) :
    (M₀/(V*R)*d)*((k:ℝ)/X-1/X) ≤
    (M₀/(X*R)*f)*(j/V) + (M₀/(X*V)*y)*(m/R) := by
  have h : ((k:ℝ)-1)*d ≤ (f:ℝ)*j+y*(m:ℝ) := by exact_mod_cast ht
  field_simp;linarith only [h]

theorem combine_area (hd : D ≤ p+1/4096) (hp : p ≤ 2)
    (hu : 0 ≤ q) (hu' : q ≤ 1) (hx : 524288 ≤ X)
    (he : p*(q-1/X) ≤ r+s)
    (hr : r ≤ E*a + 1/3800) (hs : s ≤ Y*b + 1/3800) :
    D*q ≤ E*a+Y*b+1/1024 := by
  have hx' : 0 < X := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hd hu
  have h₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1/X)
  linarith only [h₁,h₂,hu',he,hr,hs,oneOver hx]

