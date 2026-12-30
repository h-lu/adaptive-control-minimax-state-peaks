module

public import PeakReview.Proofs.AreaBounds

/-! Upper cuts with a possibly zero denominator. Multiplication before normalization keeps this case exact and does not require a positive support value. -/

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


variable {y m : ℤ} {d z C : ℝ}

theorem eliminate_axis (hI : 0 ≤ I.hi) (hK : 0 ≤ K.lo) (hm : 0 ≤ m)
    (hb : 0 ≤ k) (hy : 0 ≤ y)
    (hc : 0 < K.lo → f ≤ roundUp (m*I.hi+k*y) K.lo) :
    (f-1)*K.lo ≤ m*I.hi+k*y := by
  rcases eq_or_lt_of_le hK with hh|hh
  · rw [← hh,mul_zero]
    exact add_nonneg (mul_nonneg hm hI) (mul_nonneg hb hy)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (hc hh) 1) hK).trans
    (outward _ _ hh).2.2.1.le

theorem lift_cut (hR : 0 < R) (hS : 0 < S) (h : (f-1)*K.lo ≤ m*I.hi+k*y) :
    ((f:ℝ)/R-1/R)*((K.lo:ℝ)/S) ≤ (m/S)*((I.hi:ℝ)/R)+(k/M₀)*(M₀/(R*S)*y) := by
  have hc : ((f:ℝ)-1)*K.lo ≤ m*(I.hi:ℝ)+k*(y:ℝ) := by exact_mod_cast h
  field_simp
  linarith only [hc]

theorem lift_height (hR : 524288 ≤ R) (hS : 0 < S) (hq : q ≤ 1) (hK : Axis K S q)
    (hc : C ≤ f/R + 1/8192) (h₂ : C ≤ 2) :
    q*C ≤ ((f:ℝ)/R - 1/R)*((K.lo:ℝ)/S) + 1/3000 := by
  have h₁ := hK.upper hS
  have h₃ : C ≤ f/R-1/R+1/8192+1/524288 := by linarith only [hc,oneOver hR]
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h₁)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (hK.lo0 hS)
  linarith only [h₄,h₅,hK.low,h₁,hq]

theorem charge_area (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : Charge k b) (h : M₀/(R*S)*y ≤ d+1/4096) :
    (k/M₀)*(M₀/(R*S)*y) ≤ b*d+1/3000 := by
  have h₀ : 0 ≤ k/M₀ := div_nonneg (nonneg hb.actual) (by norm_num)
  have h₁ : k/M₀ ≤ 1 := by
    have hh : (k:ℝ) ≤ M₀ := by exact_mod_cast hb.bound
    linarith
  have hl := mul_le_mul_of_nonneg_left h h₀
  have hu := mul_le_mul_of_nonneg_right hb.cap hd
  linarith only [hl,hu,h₁,hd']

theorem height_area (hR : 0 < R) (hS : 0 < S) (hp : p ≤ 1) (hI : Axis I R p)
    (hm : 0 ≤ m) (hz : (m:ℝ)/S ≤ z+1/100000) :
    (m/S)*((I.hi:ℝ)/R) ≤ z*p+1/100000 := by
  have h₁ := mul_le_mul_of_nonneg_left hI.high (div_nonneg (nonneg hm) hS.le)
  have h₂ := mul_le_mul_of_nonneg_right hz (hI.p0 hR)
  linarith only [h₁,h₂,hp]

set_option maxHeartbeats 500000 in
theorem slab_axis (hR : 524288 ≤ R) (hS : 0 < S) (hp : p ≤ 1) (hq : q ≤ 1)
    (hI : Axis I R p) (hK : Axis K S q)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ y) (h : M₀/(R*S)*y ≤ d+1/4096)
    (hb : Charge k b) (hm : 0 ≤ m) (hz : (m:ℝ)/S ≤ z+1/100000)
    (hc : C ≤ f/R + 1/8192) (h₂ : C ≤ 2)
    (ht : 0 < K.lo → f ≤ roundUp (m*I.hi+k*y) K.lo) :
    q*C ≤ z*p+b*d+1/1024 := by
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have h₁ := eliminate_axis hI.hi hK.lo hm hb.actual hy ht
  have h₃ := lift_height hR hS hq hK hc h₂
  have h₄ := charge_area hd hd' hb h
  have h₅ := height_area hr hS hp hI hm hz
  linarith only [lift_cut hr hS h₁,h₃,h₄,h₅]

