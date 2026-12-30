module

public import PeakReview.Proofs.CenterBlock

/-! The trace identity and the second reflection in the physical coordinates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

variable {S T U : Set Point} {M : Plant 2} {w o : Point}

variable {F : ℕ → Rows 2} {A : Plant 2} {Z : ℕ → Point}

theorem trace (i : Fin 2) (d e f x : Point) :
    |d i * (e ⬝ᵥ x) + d (other i) * (f ⬝ᵥ x) - (e i+f (other i)) * (d ⬝ᵥ x)| =
    |cross f d * x i - cross e d * x (other i)| := by
  fin_cases i
  · congr 1
    simp [other,cross,dotProduct,Fin.sum_univ_two];ring
  rw [←abs_neg (cross f d * x _ - cross e d * x _)]
  congr 1
  simp [other,cross,dotProduct,Fin.sum_univ_two];ring

theorem charge (hd : d ∈ box 2 D) (he : e ∈ box 2 D) (hf : f ∈ box 2 D)
    (hc : |cross f d * x i-cross e d * x (other i)| ≤ R)
    (hw : |y i-e ⬝ᵥ x|+|d ⬝ᵥ x| ≤ 1)
    (hv : |y (other i)-f ⬝ᵥ x| ≤ 1) : |d ⬝ᵥ y| ≤ R+3*D := by
  let j := other i
  let g := d i*(e ⬝ᵥ x) + d j*(f ⬝ᵥ x)
  let t := (e i+f j)*(d ⬝ᵥ x)
  have ht : |t| ≤ (D+D)* |d ⬝ᵥ x| := by
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (he i) (hf j))) (abs_nonneg _)
  have hg : |g| ≤ R+(D+D)* |d ⬝ᵥ x| := by
    have h : |g-t| ≤ R := (trace i d e f x).le.trans hc
    linarith [abs_sub_abs_le_abs_sub g t]
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd i)
  have hl : |d i*(y i-e ⬝ᵥ x)| ≤ D*(1-|d ⬝ᵥ x|) := by
    rw [abs_mul]
    exact mul_le_mul (hd _) (by linarith) (abs_nonneg _) hD
  have hr : |d j*(y j-f ⬝ᵥ x)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (hd _)
  rw [show d ⬝ᵥ y = g+d i*(y i-e ⬝ᵥ x)+d j*(y j-f ⬝ᵥ x) by rw [dot i];unfold g j;ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hg hl)) hr).trans
  linarith [mul_le_of_le_one_right hD (show |d ⬝ᵥ x| ≤ 1 by linarith [abs_nonneg (y i-e ⬝ᵥ x)])]

theorem half_eval (he : u ⬝ᵥ x = 2*m-p ⬝ᵥ x) :
    half p u ⬝ᵥ x = p ⬝ᵥ x-m := by
  rw [half,smul_dotProduct,smul_eq_mul,sub_dotProduct,he];ring

theorem Chain.bound (h : Chain D F z x y) (hb : parallelBox M (F 0))
    (hp : p+d ∈ F 2 i) (hm : p-d ∈ F 2 i) (hq : q ∈ F 2 (other i)) :
    |d ⬝ᵥ y| ≤ 3* |M.det|+3*D := by
  have h₁ := h.next i
  have h₂ := h.next (other i)
  have hp₁ := center_mem h₁.convex (h₁.prior hp) (h₁.prior hm)
  have hq₁ := h₂.prior hq
  obtain ⟨u,hu,heu⟩ := reflect_mem h₁.compact h₁.convex hp₁ x
  obtain ⟨v,hv,hev⟩ := reflect_mem h₂.compact h₂.convex hq₁ x
  apply charge (h.pair hp hm) (h.half_box hp₁ hu) (h.half_box hq₁ hv) (h.move hb hp hm hq hu hv).1
  · rw [half_eval heu,sub_sub_eq_add_sub]
    exact h₁.pair hp hm
  rw [half_eval hev,sub_sub_eq_add_sub]
  exact h₂.strip _ hq

