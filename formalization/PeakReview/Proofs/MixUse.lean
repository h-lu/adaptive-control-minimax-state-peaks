module

public import PeakReview.Proofs.MixSelection

/-! Returning the mixed inequality to physical units. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Cuts

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point}

theorem pair_linear (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Point) :
    |planePair a b ⬝ᵥ x| ≤ a*|x 0|+b*|x 1| :=
  Slab.box_bound (Slab.dir_first ha _).le (Slab.dir_other _ hb).le _

theorem projected (hp : pairIn (centeredCut F x y e 0) p (planePair a b))
    (hl : f ∈ centeredCut F x y e 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |planePair a b ⬝ᵥ y| ≤
      a*(|dev F 0 p x|-|planePair a b ⬝ᵥ x|)+b*|dev F 1 f x|+(a+b)*e := by
  refine (pair_linear ha hb y).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pair_magnitude hp) ha,
    mul_le_mul_of_nonneg_left (cut_magnitude hl) hb]

theorem physical_peak (hD : 0 < D) (h : |d ⬝ᵥ (D⁻¹ • x)| ≤ 2+2*(1/D)) :
    |D*(d ⬝ᵥ x)| ≤ P D-1 := by
  rw [dotProduct_smul,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hD,inv_mul_le_iff₀ hD] at h
  rw [mul_add,mul_left_comm D 2,mul_one_div_cancel hD.ne'] at h
  rw [abs_mul,abs_of_pos hD,P]
  linarith only [mul_le_mul_of_nonneg_left h hD.le]

theorem mixUse : Claim.mixUse := by
  intro D z v x p l a b F h hg
  obtain ⟨hD,_,_,_,_,ha,hb,hp,hl⟩ := h
  apply physical_peak (by linarith)
  refine (projected hp hl ha hb).trans ?_
  change a*(|dev F 0 p v|-|planePair a b ⬝ᵥ v|)+b*|dev F 1 l v| ≤ 2+(2-a-b)*(1/D) at hg
  linarith only [hg]

