module

public import PeakReview.Proofs.Eliminations

/-! Feasibility on one objective line from elimination for each pair of strips. -/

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

theorem scaled_overlap {A B : ℝ} (hJ : J ≠ 0) (hN : N ≠ 0)
    (h : |X*N-Y*J| ≤ A*|N|+B*|J|) :
    X/J-A/|J| ≤ Y/N+B/|N| := by
  have he : |X/J-Y/N| ≤ A/|J|+B/|N| := by
    rw [show X/J-Y/N = (X*N-Y*J)/(J*N) by field_simp,abs_div,abs_mul,
      div_le_iff₀ (mul_pos (abs_pos.mpr hJ) (abs_pos.mpr hN))]
    rw [add_mul,←mul_assoc,div_mul_cancel₀ _ (abs_pos.mpr hJ).ne',mul_comm |J|,←mul_assoc,
      div_mul_cancel₀ _ (abs_pos.mpr hN).ne']
    exact h
  linarith [(abs_le.mp he).2]

theorem intervals {I : Type} [Fintype I] (a c e : I → ℝ)
    (ha : ∃ i, a i ≠ 0)
    (hh : ∀ i j, |c i*a j-c j*a i| ≤ e i*|a j|+e j*|a i|) :
    ∃ t : ℝ, ∀ i, |t*a i-c i| ≤ e i := by
  let U := Finset.univ.filter fun i => a i ≠ 0
  let low := fun i => c i/a i-e i/|a i|
  obtain ⟨i,hi⟩ := ha
  have hu : U.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hm⟩ := U.exists_max_image low hu
  have hn := (Finset.mem_filter.mp hj).2
  refine ⟨low j,fun k => ?_⟩
  by_cases hk : a k = 0
  · have h := hh k j
    rw [hk,mul_zero,sub_zero,abs_mul,abs_zero,mul_zero,add_zero] at h
    rw [hk,mul_zero,zero_sub,abs_neg]
    exact le_of_mul_le_mul_right h (abs_pos.mpr hn)
  have hl : c k/a k-e k/|a k| ≤ low j := hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have hu' : low j ≤ c k/a k+e k/|a k| := scaled_overlap hn hk (hh j k)
  have he : |low j-c k/a k| ≤ e k/|a k| := abs_le.mpr (by constructor <;> linarith)
  rw [le_div_iff₀ (abs_pos.mpr hk),←abs_mul,sub_mul,div_mul_cancel₀ _ hk] at he
  exact he

def normal (L : Point) : Point := ![-L 1,L 0]

theorem normal_dot (L z : Point) : normal L ⬝ᵥ z = cross L z := by
  simp [normal,dotProduct,Fin.sum_univ_two,cross];ring

theorem dual_point (hn : L ≠ 0) : ∃ p : Point, p ⬝ᵥ L = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, L i ≠ 0 := by
    by_contra! h;exact hn (funext h)
  refine ⟨(L i)⁻¹ • axis i,?_⟩
  rw [smul_dotProduct,dotProduct_comm,dot_axis,smul_eq_mul,inv_mul_cancel₀ hi]

theorem on_line {I : Type} [Fintype I] (a : I → Point) (c e : I → ℝ)
    (ha : ∃ i, cross L (a i) ≠ 0)
    (hh : ∀ i j, |c i*cross L (a j)-c j*cross L (a i)-X*cross (a i) (a j)| ≤
      e i*|cross L (a j)|+e j*|cross L (a i)|) :
    ∃ f, (∀ i, |f ⬝ᵥ a i-c i| ≤ e i) ∧ f ⬝ᵥ L = X := by
  have hn : L ≠ 0 := by
    obtain ⟨i,hi⟩ := ha
    rintro rfl
    exact hi (by simp [cross])
  obtain ⟨p,hp⟩ := dual_point hn
  have hh' (i j) : |(c i-X*(p ⬝ᵥ a i))*cross L (a j)-(c j-X*(p ⬝ᵥ a j))*cross L (a i)| ≤
      e i*|cross L (a j)|+e j*|cross L (a i)| := by
    have he := dot_cross p L (a i) (a j)
    rw [hp] at he
    refine le_of_eq_of_le ?_ (hh i j)
    congr 1
    linear_combination X*he
  obtain ⟨t,ht⟩ := intervals (fun i => cross L (a i)) (fun i => c i-X*(p ⬝ᵥ a i)) e ha hh'
  refine ⟨X • p+t • normal L,?_,?_⟩
  · intro i
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,normal_dot,
      show X*(p ⬝ᵥ a i)+t*cross L (a i)-c i = t*cross L (a i)-(c i-X*(p ⬝ᵥ a i)) by ring]
    exact ht i
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,normal_dot,hp]
  unfold cross;ring

