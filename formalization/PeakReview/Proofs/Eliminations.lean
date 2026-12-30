module

public import PeakReview.Proofs.PlaneTools

/-! Exact elimination in two coordinates by determinant identities. -/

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

theorem cross_flip (v z : Point) : cross v z = -cross z v := by unfold cross;ring

theorem dot_cross (f L v z : Point) :
    (f ⬝ᵥ L)*cross v z - (f ⬝ᵥ v)*cross L z = -(f ⬝ᵥ z)*cross L v := by
  simp only [dotProduct,Fin.sum_univ_two,cross]
  ring

theorem dot_index (f L v : Point) (i) :
    |(f ⬝ᵥ L)*v i-(f ⬝ᵥ v)*L i| = |f (other i)| * |cross L v| := by
  rw [←abs_mul]
  fin_cases i
  · rw [←abs_neg (_ * cross L v)]
    congr 1
    simp [dotProduct,Fin.sum_univ_two,cross,other];ring
  congr 1
  simp [dotProduct,Fin.sum_univ_two,cross,other];ring

theorem basic (h : |X*J-Y*N| ≤ m) (hY : |Y| ≤ A) :
    |X| * |J| ≤ A*|N|+m := by
  rw [←abs_mul,←sub_add_cancel (X*J) (Y*N)]
  apply (abs_add_le _ _).trans
  rw [abs_mul (Y),add_comm _ m]
  exact add_le_add h (mul_le_mul_of_nonneg_right hY (abs_nonneg _))

theorem sign_cut (hε : |ε| = 1) (hJ : J ≠ 0) (h : |X*J-Y*N| ≤ m)
    (hl : low ≤ Y) (hs : ε*N/J ≤ 0) : ε*X ≤ (m-low*|N|)/|J| := by
  have hp : 0 < |J| := abs_pos.mpr hJ
  have hh : |ε*X-ε*N/J*Y| ≤ m/|J| := by
    rw [show ε*X-ε*N/J*Y=ε*(X*J-Y*N)/J by field_simp,abs_div,abs_mul,hε,one_mul]
    exact div_le_div_of_nonneg_right h hp.le
  have hn : ε*N/J = -(|N|/|J|) := by
    conv => lhs;rw [←neg_neg (ε*N/J),←abs_of_nonpos hs,abs_div,abs_mul,hε,one_mul]
  have hb := le_trans (le_abs_self _) hh
  have ht := mul_le_mul_of_nonpos_left hl hs
  rw [hn] at hb ht
  rw [sub_div,mul_div_assoc]
  linarith

theorem eliminations : Claim.eliminations := by
  intro L v z f A B m h low ε hε h₀ h₁ hz hv hl
  have hu : |(f ⬝ᵥ L)*cross v z-(f ⬝ᵥ v)*cross L z| ≤ m*|cross L v| := by
    rw [dot_cross,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw hj hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact sign_cut hε hj ((dot_index f L v 0).le.trans
        (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))) hl hs
    · exact sign_cut hε hj ((dot_index f L v 1).le.trans
        (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))) hl hs
    exact sign_cut hε hj hu hl hs
  · intro hne
    rw [le_div_iff₀ (abs_pos.mpr hne),mul_comm _ h,mul_comm _ m]
    exact basic hu hv
  · rw [←abs_mul,show f 0*cross v z = (f ⬝ᵥ v)*z 1-(f ⬝ᵥ z)*v 1 by
      simp only [dotProduct,Fin.sum_univ_two,cross];ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  rw [←abs_mul,show f 1*cross v z = (f ⬝ᵥ z)*v 0-(f ⬝ᵥ v)*z 0 by
    simp only [dotProduct,Fin.sum_univ_two,cross];ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hz (abs_nonneg _))

