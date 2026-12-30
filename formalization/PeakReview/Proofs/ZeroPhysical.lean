module

public import PeakReview.Proofs.ZeroInterval

/-! Identify the limiting loss and radius with the actual switch when only the dominant coordinate is observed. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Zero

variable {v : Chart} {r x y : ℝ}

theorem k_eq (hz : b.Z (side b) = 0) : (chart b).k = 0 := by
  simp [chart,hz]

theorem total (h : b.valid) (hz : b.Z (side b) = 0) (i : Fin 2) :
    |resp b i| ≤ 1+(chart b).p := by
  rw [resp_abs h]
  simpa only [Chart.total,k_eq hz,add_zero] using totals h i

theorem exact_radius (h : b.valid) (hz : b.Z (side b) = 0) (i : Fin 2) :
    b.R i = width (chart b) (resp b i) := by
  rw [←(measure h i).2]
  exact radius (bounds h) (k_eq hz) (total h hz i)

theorem exact_loss (h : b.valid) (hz : b.Z (side b) = 0) :
    shrink (chart b) = zeroLoss b := by
  have he := abs_diff h
  rw [diff_zero (k_eq hz)] at he
  rw [shrink,he,X_eq h,Y_abs h,zeroLoss]
  change (1/‖b.Z‖ * |b.d ⬝ᵥ b.Z|) * |b.V (main b)| + |b.d (side b)| * |b.V (side b)| =
    |b.d ⬝ᵥ b.Z| * |b.V (main b)|/‖b.Z‖ + |b.d (side b)| * |b.V (side b)|
  ring

theorem loss (h : b.valid) (hz : b.Z (side b) = 0) : zeroLoss b ≤ b.distance := by
  rw [←exact_loss h hz,←distance h]
  exact distance_bound (bounds h) (k_eq hz) (total h hz _) (center_image h)

theorem radius_formula (h : b.valid) (hz : b.Z (side b) = 0) (i : Fin 2) :
    b.R i = (chart b).p*|b.V (main b)| *
      min 1 ((1+(chart b).p-(chart b).p*|b.V i|)/(2*(chart b).p)) + |b.V (side b)| := by
  rw [exact_radius h hz,width,resp_abs h,Y_abs h];rfl

theorem radius_form (h : b.valid) (hz : b.Z (side b) = 0) (i : Fin 2) :
    width (chart b) ((chart b).data.response i) = b.R (col b i) := by
  rw [exact_radius h hz,width,width,response h i,resp_abs h,abs_of_nonneg
    (mul_nonneg (pos h).le (abs_nonneg _))]

