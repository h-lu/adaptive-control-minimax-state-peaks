module

public import PeakReview.Proofs.SlabFeasible

/-! Tight upper caps with a zero coefficient carrying no division constraint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Slab

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point} {A B C J N M ε X Y low : ℝ}

theorem box_bound (h₀ : |f 0| ≤ A) (h₁ : |f 1| ≤ B) (L : Point) :
    |f ⬝ᵥ L| ≤ A*|L 0|+B*|L 1| := by
  rw [dotProduct,Fin.sum_univ_two]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))

theorem measured (hh : |f (other i)| ≤ B) (hf : |f ⬝ᵥ z-C| ≤ e) (L : Point) :
    |(f ⬝ᵥ L)*z i-C*L i| ≤ B*|cross L z|+e*|L i| := by
  rw [show (f ⬝ᵥ L)*z i-C*L i = (f ⬝ᵥ L)*z i-(f ⬝ᵥ z)*L i+ (f ⬝ᵥ z-C)*L i by ring]
  apply (abs_add_le _ _).trans
  rw [dot_index,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

theorem abs_index (X : ℝ) (z L : Point) (i) (C : ℝ) :
    |X*z i-C*L i| = |X*|z i|-C*L i*sign (z i)| := by
  rw [show X*|z i|-C*L i*sign (z i) = (X*z i-C*L i)*sign (z i) by
    rw [sub_mul, mul_assoc X, mul_comm (z i),show sign (z i)*z i = |z i| from outward_mul _]]
  rw [abs_mul,show |sign (z i)| = 1 from outward_abs _,mul_one]

theorem axis_upper (h : |X*z i-C*L i| ≤ B*|cross L z|+e*|L i|) (hx : X ≤ M) :
    X ≤ axisSupport L z C e B M i := by
  unfold axisSupport
  split
  · exact hx
  next hn =>
    rw [abs_index,abs_le] at h
    exact le_min hx ((le_div_iff₀ (abs_pos.mpr hn)).mpr (by linarith only [h.2]))

theorem axis_down (L z : Point) (C e B M : ℝ) (i) : axisSupport L z C e B M i ≤ M := by
  unfold axisSupport;split
  · exact le_rfl
  exact min_le_left _ _

theorem axis_recover (h : |X*z i-C*L i| ≤ B*|cross L z|+e*|L i|)
    (hX : X ≤ Y) (hY : Y ≤ axisSupport L z C e B M i) :
    |Y*z i-C*L i| ≤ B*|cross L z|+e*|L i| := by
  unfold axisSupport at hY
  split at hY
  next he => simpa only [he,mul_zero] using h
  next hn =>
    have hh := (le_div_iff₀ (abs_pos.mpr hn)).mp (le_min_iff.mp hY).2
    rw [abs_index,abs_le] at h ⊢
    exact ⟨by linarith only [h.1,mul_le_mul_of_nonneg_right hX (abs_nonneg (z i))],
      by linarith only [hh]⟩

