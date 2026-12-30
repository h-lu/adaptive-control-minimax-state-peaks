module

public import PeakReview.Proofs.TripleProject

/-! Cyclic differences in an equal three-coordinate section, without sorting the projected response. -/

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

def equal (a : ℝ) : Vec 4 := ![a,a,a,1]
def cyc (y : Vec 3) : Vec 3 := ![y 1-y 2,y 2-y 0,y 0-y 1]
def test (i : Fin 3) : Vec 3 := (3 : ℝ) • axis i - (1 : Vec 3)

theorem equal_front (a : ℝ) : front3 (equal a) = a • (1 : Vec 3) := by
  ext i;fin_cases i <;> simp [front3,equal]

theorem equal_total (a : ℝ) : total (equal a) = 3*a+1 := by
  simp [total,equal,Fin.sum_univ_four];ring

theorem cyc_center (y : Vec 3) : cyc y ⬝ᵥ (1 : Vec 3) = 0 := by
  simp [cyc,dotProduct,Fin.sum_univ_three]

theorem cyc_normal (y : Vec 3) : cyc y ⬝ᵥ y = 0 := by
  simp [cyc,dotProduct,Fin.sum_univ_three];ring

theorem test_eval (y : Vec 3) (i : Fin 3) :
    test i ⬝ᵥ y = 3*y i - ∑ j, y j := by
  rw [test,sub_dotProduct,smul_dotProduct,dotProduct_comm (axis i),dot_axis,dot_one]
  rfl

theorem test_cyc (y : Vec 3) (k : Fin 3) : ∃ i j, test k ⬝ᵥ y = cyc y i - cyc y j := by
  rw [test_eval,Fin.sum_univ_three]
  fin_cases k
  · exact ⟨2,1,by simp [cyc];ring⟩
  · exact ⟨0,2,by simp [cyc];ring⟩
  exact ⟨1,0,by simp [cyc];ring⟩

theorem span3 (c : Vec 3) : ∃ i j, ∀ k l, |c k-c l| ≤ |c i-c j| := by
  obtain ⟨⟨i,j⟩,_,he⟩ := Finset.univ.exists_max_image
    (fun t : Fin 3 × Fin 3 => |c t.1-c t.2|) Finset.univ_nonempty
  exact ⟨i,j,fun k l => he (k,l) (Finset.mem_univ _)⟩

theorem centered_span {c : Vec 3} (hc : c ⬝ᵥ (1 : Vec 3) = 0)
    (hh : ∀ i j, |c i-c j| ≤ H) : 3 * ‖c‖ ≤ 2 * H := by
  obtain ⟨i,hi⟩ := norm_attained (by decide) c
  have hs : ∑ j, c j = 0 := by rwa [dotProduct_comm,dot_one] at hc
  have he : ∑ j, (c i-c j) = 3*c i := by rw [Finset.sum_sub_distrib,hs];simp
  have hb := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hh i j)
  rw [←hi,←abs_of_pos (by norm_num : (0:ℝ)<3),←abs_mul,←he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),sub_self,abs_zero,zero_add]
  simpa [Finset.card_erase_of_mem,Finset.sum_const,two_smul,two_mul] using hb

theorem cyc_centered {t : ℝ} (y : Vec 3) (a : ℝ) (hb : |t| * ‖cyc y‖ ≤ b) (hb' : 0 ≤ b) :
    t • cyc y ∈ central (equal a) b := by
  refine ⟨(norm_iff hb').mp (by rwa [norm_smul,Real.norm_eq_abs]),?_⟩
  rw [equal_front,smul_dotProduct,dotProduct_smul,cyc_center,smul_zero,smul_zero]

theorem cyc_wide (y : Vec 3) (a : ℝ) (hb : 0 ≤ b) :
    ∃ p ∈ central (equal a) b, |p ⬝ᵥ y| = b * ‖cyc y‖ := by
  obtain ⟨i,hi⟩ := norm_attained (by decide) (cyc y)
  have hb' : ‖cyc (axis i)‖ ≤ 1 := by
    rw [norm_iff zero_le_one]
    intro j;fin_cases i <;> fin_cases j <;> norm_num [cyc,axis]
  have he : cyc (axis i) ⬝ᵥ y = -cyc y i := by
    fin_cases i <;> simp [cyc,dotProduct,axis,Fin.sum_univ_three] <;> ring
  refine ⟨b • cyc (axis i),cyc_centered _ _ (by rw [abs_of_nonneg hb];exact mul_le_of_le_one_right hb hb') hb,?_⟩
  rw [smul_dotProduct,smul_eq_mul,he,abs_mul,abs_neg,hi,abs_of_nonneg hb]


theorem equal_score (a : ℝ) (hH : 0 < H) (h : 16+q+q*q ≤ (7/9)^2 * (4*H))
    {k : Fin 3} (hk : 4*H ≤ |test k ⬝ᵥ y|) : projected (equal a) (7/9) q y := by
  let c := cyc y
  obtain ⟨i,j,hmax⟩ := span3 c
  have ht : 4*H ≤ |c i - c j| := by
    obtain ⟨l,m,he⟩ := test_cyc y k
    rw [he] at hk
    exact hk.trans (hmax l m)
  have hp : 0 < ‖c‖ := by
    by_contra! hh
    linarith [abs_sub (c i) (c j),abs_coord c i,abs_coord c j]
  have h0 : 3*‖c‖ ≤ 2*|c i - c j| := centered_span (cyc_center y) hmax
  let b := (7/9 : ℝ)
  have hb : 0 < b := by norm_num [b]
  let d := (b/‖c‖) • c
  have hd : d ∈ central (equal a) b := cyc_centered _ _
    (by rw [abs_of_pos (div_pos hb hp),div_mul_cancel₀ _ hp.ne']) hb.le
  have he : |d i-d j| = b/‖c‖ * |c i-c j| := by
    rw [←abs_of_pos (div_pos hb hp),←abs_mul,mul_sub]
    rfl
  obtain ⟨p,hp',hw⟩ := cyc_wide y a hb.le
  refine ⟨d,hd,by rw [smul_dotProduct,cyc_normal,smul_zero],p,hp',i,j,?_,?_⟩
  · rw [he,div_mul_eq_mul_div,le_div_iff₀ hp]
    unfold b;linarith
  rw [he,hw]
  have heq : b/‖c‖ * |c i-c j| * (b * ‖cyc y‖) = b^2 * |c i-c j| := by
    change b/‖c‖ * _ * (b * ‖c‖) = _
    field_simp
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))

