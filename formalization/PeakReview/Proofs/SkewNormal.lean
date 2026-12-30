module

public import PeakReview.Proofs.SkewNumbers

/-! A common normal to two three-dimensional columns, and its weighted spread. -/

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

theorem normal_aux (y w : Vec 3) (h : y 0 ≠ 0) :
    ∃ d : Vec 3, d ≠ 0 ∧ d ⬝ᵥ y = 0 ∧ d ⬝ᵥ w = 0 := by
  by_cases he : y 0*w 1-y 1*w 0 = 0
  · refine ⟨![y 1,-y 0,0],?_,?_,?_⟩
    · intro h'
      have h₀ : -y 0 = 0 := congrFun h' 1
      exact h (neg_eq_zero.mp h₀)
    · simp [dotProduct,Fin.sum_univ_three];ring
    simp [dotProduct,Fin.sum_univ_three];linarith
  refine ⟨![y 1*w 2-y 2*w 1,y 2*w 0-y 0*w 2,y 0*w 1-y 1*w 0],
    fun hh => he (congrFun hh 2),?_,?_⟩ <;> simp [dotProduct,Fin.sum_univ_three] <;> ring

theorem normal3 (y w : Vec 3) (h : y 0 ≠ 0) (hb : 0 ≤ b) :
    ∃ d : Vec 3, ‖d‖ = b ∧ d ⬝ᵥ y = 0 ∧ d ⬝ᵥ w = 0 := by
  obtain ⟨p,hp,hy,hw⟩ := normal_aux y w h
  have hn := norm_pos_iff.mpr hp
  refine ⟨(b/‖p‖) • p,?_,by rw [smul_dotProduct,hy,smul_zero],
    by rw [smul_dotProduct,hw,smul_zero]⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hb hn.le),div_mul_cancel₀ _ hn.ne']

theorem weighted_spread {r : ℝ} {t : Vec 3}
    (ht : ∀ i, 3 ≤ t i) (hs : ∑ i, t i = r-1)
    (hd : ‖d‖ = b) (ho : d ⬝ᵥ t = 0) (hh : ∀ i j, |d i-d j| ≤ H) :
    b*(r-1) ≤ H*(r-4) := by
  obtain ⟨i,hi⟩ := norm_attained (by decide) d
  have hp : 0 ≤ H := (abs_nonneg _).trans (hh i i)
  have he : ∑ j, (d i-d j)*t j = d i*(r-1) := by
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hs]
    rw [←dotProduct,ho,sub_zero]
  have ht' : 0 ≤ r-1 := hs ▸ Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => (by linarith [ht j] : 0 ≤ t j))
  rw [←hd,←hi,←abs_of_nonneg ht',←abs_mul,←he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_self,zero_mul,abs_zero,zero_add]
  have hl : ∑ j ∈ Finset.univ.erase i, t j ≤ r-4 := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
    linarith [ht i]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hj : 0 ≤ t j := by linarith [ht j]
  rw [abs_mul,abs_of_nonneg hj]
  exact mul_le_mul_of_nonneg_right (hh i j) hj

theorem skew_normal (h : Skew s) (y : Vec 3) :
    ∃ d ∈ central s width, d ⬝ᵥ y = 0 ∧ ∃ i j : Fin 3, scale (total s) ≤ |d i-d j| := by
  obtain ⟨d,hd,ho,hy⟩ := normal3 (front3 s) y (show front3 s 0 ≠ 0 from h.big.ne') width_pos.le
  obtain ⟨i,j,he⟩ := span3 d
  refine ⟨d,⟨(norm_iff width_pos.le).mp hd.le,ho⟩,hy,i,j,?_⟩
  have hs : ∑ j, front3 s j = total s-1 := by
    rw [Fin.sum_univ_three,h.sum,add_sub_cancel_right];rfl
  have ht (j) : 3 ≤ front3 s j := by
    fin_cases j <;> simp [front3] <;> linarith [h.low,h.h12,h.h01]
  rw [scale,←mul_div_assoc,div_le_iff₀ (by linarith [h.lower] : 0 < total s - 4)]
  exact weighted_spread ht hs hd ho he

