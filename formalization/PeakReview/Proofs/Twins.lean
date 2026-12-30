module

public import PeakReview.Proofs.DominantCase

/-! Three independent generators for two equal large first coordinates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Twin

def state₁ (a : ℝ) : Vec 4 := ![a,a,1,1]
def ratio (a : ℝ) := 1 - 1/a
def offset (a : ℝ) := 1/(2*a)
def diff (a : ℝ) : Vec 4 := ![ratio a,-ratio a,0,0]
def left (a : ℝ) : Vec 4 := ![-offset a,-offset a,1,0]
def right (a : ℝ) : Vec 4 := ![-offset a,-offset a,0,1]

theorem ratio_bounds (ha : 3 < a) : 2/3 ≤ ratio a ∧ ratio a ≤ 1 := by
  have hp : 0 < a := by linarith
  unfold ratio
  exact ⟨by field_simp;linarith,sub_le_self _ (by positivity)⟩

theorem offset_id (a : ℝ) : offset a + offset a + ratio a = 1 := by
  unfold offset ratio
  rw [div_mul_eq_div_div]
  ring

theorem total_eq (a : ℝ) : total (state₁ a) = 2*a+2 := by
  simp [total,state₁,Fin.sum_univ_four];ring

theorem eval_diff (a : ℝ) (z : Vec 4) : diff a ⬝ᵥ z = ratio a*(z 0-z 1) := by
  simp [diff,dotProduct,Fin.sum_univ_four];ring

theorem eval_left (a : ℝ) (z : Vec 4) :
    left a ⬝ᵥ z = z 2-offset a*(z 0+z 1) := by
  simp [left,dotProduct,Fin.sum_univ_four];ring

theorem eval_right (a : ℝ) (z : Vec 4) :
    right a ⬝ᵥ z = z 3-offset a*(z 0+z 1) := by
  simp [right,dotProduct,Fin.sum_univ_four];ring

theorem twin_plate (ha : 3 < a) : plate (state₁ a) (diff a) (left a) (right a) := by
  intro f d e hf hd he
  have hp : 0 < a := by linarith
  have hr : 0 < ratio a := by linarith [(ratio_bounds ha).1]
  have ht : 0 < offset a := by unfold offset;positivity
  constructor
  · have hl : |d * (-offset a) + e * (-offset a)| ≤ offset a + offset a := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos ht]
      exact add_le_add (mul_le_of_le_one_left ht.le hd) (mul_le_of_le_one_left ht.le he)
    have hf' : |f*ratio a| ≤ ratio a := by
      rw [abs_mul,abs_of_pos hr];exact mul_le_of_le_one_left hr.le hf
    intro i
    fin_cases i
    · change |d * (-offset a) + e * (-offset a) + f * ratio a| ≤ 1
      exact (abs_add_le _ _).trans ((add_le_add hl hf').trans_eq (offset_id _))
    · change |d * (-offset a) + e * (-offset a) + f * -ratio a| ≤ 1
      rw [mul_neg f,←sub_eq_add_neg]
      exact (abs_sub _ _).trans ((add_le_add hl hf').trans_eq (offset_id _))
    · simpa [left,right,diff] using hd
    · simpa [left,right,diff] using he
  have h₀ : 1-offset a*(a+a) = 0 := by unfold offset;field_simp;ring
  simp only [add_dotProduct,smul_dotProduct,eval_left,eval_right,eval_diff]
  change d • (1-offset a*(a+a))+e • (1-offset a*(a+a))+f • (ratio a*(a-a)) = (0:ℝ)
  simp [h₀]

theorem plate_turn (ha : 3 < a) : plate (state₁ a) (right a) (diff a) (left a) := by
  intro f d e hf hd he
  rw [show d • diff a + e • left a + f • right a = e • left a + f • right a + d • diff a by abel]
  exact twin_plate ha _ _ _ hd he hf

theorem max_one (ha : 3 < a) : state₁ a 1 = ‖state₁ a‖ := by
  have ha' : 0 < a := by linarith
  refine le_antisymm ((le_abs_self _).trans (abs_coord _ _))
    ((norm_iff ha'.le).mpr ?_)
  intro i;fin_cases i <;> simp [state₁,abs_of_pos ha'] <;> linarith

