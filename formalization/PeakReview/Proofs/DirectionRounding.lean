module

public import PeakReview.Proofs.DirectionValues

/-! One-sided estimates for the actual lattice arithmetic, including negative numerators. -/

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


theorem upErr (k : ℤ) (h : 0 < j) : (roundUp k j : ℝ) ≤ (k:ℝ)/j + 1 := by
  rw [← sub_le_iff_le_add,le_div_iff₀ (num h)]
  exact_mod_cast (outward k j h).2.2.1.le

theorem downErr (k : ℤ) (h : 0 < j) : (k:ℝ)/j ≤ ((k/j:ℤ):ℝ) + 1 := by
  rw [div_le_iff₀ (num h)]
  exact_mod_cast (outward k j h).2.1.le

theorem upScale (k : ℤ) : (roundUp k N₀ : ℝ) ≤ (k:ℝ)/M₀ + 1 := by
  simpa only [tScale,Int.cast_ofNat] using upErr k (show 0 < N₀ by decide)
theorem downScale (k : ℤ) : (k:ℝ)/M₀ ≤ ((k/N₀:ℤ):ℝ) + 1 := by
  simpa only [tScale,Int.cast_ofNat] using downErr k (show 0 < N₀ by decide)

theorem upTwo (k : ℤ) : (roundUp k 2 : ℝ) ≤ (k:ℝ)/2 + 1 := by
  simpa using upErr k (show (0:ℤ) < 2 by decide)
theorem downTwo (k : ℤ) : (k:ℝ)/2 ≤ ((k/2:ℤ):ℝ) + 1 := by
  simpa using downErr k (show (0:ℤ) < 2 by decide)

theorem oneOver (h : 524288 ≤ R) : 1/R ≤ (1:ℝ)/524288 :=
  one_div_le_one_div_of_le (by norm_num) h

theorem norm_floor (k : ℤ) (h : 524288 ≤ R) :
    (k:ℝ)/(M₀*R) ≤ ((k/N₀:ℤ):ℝ)/R + 1/524288 := by
  rw [← div_div]
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) h
  exact (div_le_div_of_nonneg_right (downScale k) hp.le).trans
    (by rw [add_div];exact add_le_add_right (oneOver h) _)

theorem Action.loss (ha : Action A a) (hx : Axis I R p) (hR : 0 < R) (hp : p ≤ 1) :
    a*p ≤ (A.lo:ℝ)*I.lo/(M₀*R) + 1/5000 := by
  have hz := div_nonneg (nonneg ha.lo) (by norm_num : (0:ℝ) ≤ M₀)
  have hk := mul_le_mul_of_nonneg_right ha.tight (hx.p0 hR)
  have hh := mul_le_mul_of_nonneg_left hx.low hz
  rw [← div_mul_div_comm]
  linarith only [hk,hh,ha.weaker,ha.a1,hp]

theorem Action.ceiling (ha : Action A a) (hx : Axis I R p) :
    (A.hi:ℝ)*I.hi/(M₀*R) ≤ a*p := by
  rw [← div_mul_div_comm,ha.val,mul_div_cancel_left₀ _ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hx.high ha.a0

