module

public import PeakReview.Proofs.TripleTrigger

/-! The unequal-triple constants from one polynomial on S ≥ 12, using b = 10/11 throughout. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Triple

variable {e H J : ℝ} {d p y w : Vec 3}

def width : ℝ := 10/11
def usable (S : ℝ) := S - width*(16-S)
def scale (S : ℝ) := width * ((S-1)/(S-4))
def gain (S : ℝ) := width * (1+3/(S-9))

theorem width_pos : 0 < width := by norm_num [width]

theorem skew_numbers {S : ℝ} (h : 12 ≤ S) (h' : S ≤ 16) (hq : 0 < q) :
    1 ≤ scale S ∧ 1 ≤ gain S ∧ 0 < usable S ∧
    16+q+q*q ≤ scale S * (gain S*(usable S+q+q*q)) := by
  have h4 : 0 < S-4 := by linarith
  have h9 : 0 < S-9 := by linarith
  have hs : 1 ≤ scale S := by unfold scale width;field_simp;linarith
  have hg : 1 ≤ gain S := by unfold gain width;field_simp;linarith
  have hu : 0 < usable S := by unfold usable width;linarith
  have h0 : 0 ≤ S-12 := by linarith
  have hp : 0 ≤ 2100*(S-12)^3 + 23604*(S-12)^2 + 60744*(S-12) + 96096 := by positivity
  have hb : 16 ≤ scale S * (gain S * usable S) := by
    unfold scale gain usable width
    field_simp
    linarith
  refine ⟨hs,hg,hu,?_⟩
  rw [show scale S * (gain S*(usable S+q+q*q)) =
    scale S*(gain S*usable S) + scale S*gain S*q + scale S*gain S*(q*q) by ring]
  have hc := one_le_mul_of_one_le_of_one_le hs hg
  exact add_le_add (add_le_add hb (le_mul_of_one_le_left hq.le hc))
    (le_mul_of_one_le_left (by positivity) hc)

theorem skew_gain (h : Skew s) :
    gain (total s) ≤ width * (1+s 2/s 1) := by
  apply mul_le_mul_of_nonneg_left _ width_pos.le
  apply add_le_add_right
  exact div_le_div₀ (by linarith [h.low]) (by linarith [h.low]) (h.pos 1)
    (by linarith [h.sum,h.low,h.gap])

theorem skew_radius (h : Skew s) : width + 1/(s 0+s 1+s 2) ≤ 1 := by
  have h' : 11 < s 0+s 1+s 2 := by linarith [h.lower,h.sum]
  have hp : 0 < s 0+s 1+s 2 := by linarith
  unfold width
  field_simp
  linarith

