module

public import PeakReview.Proofs.SliceValues

/-! The extra pair of rows tightens the translated slice and the reflected separation. -/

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

theorem dir_first (ha : 0 ≤ a) (b : ℝ) : |planePair a b 0| = a := abs_of_nonneg ha
theorem dir_other (a : ℝ) (hb : 0 ≤ b) : |planePair a b 1| = b := by
  change |-b| = b
  rw [abs_neg,abs_of_nonneg hb]

theorem tightened (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : pairIn (single z v i) p (planePair a b)) :
    p ∈ sliced z (v i) (1-a) (1-b) (1-|planePair a b ⬝ᵥ z|) := by
  have h₀ := Cuts.pair_cap hp (fun _ hh => hh.1) 0
  have h₁ := Cuts.pair_cap hp (fun _ hh => hh.1) 1
  rw [dir_first ha] at h₀
  rw [dir_other _ hb] at h₁
  exact ⟨le_sub_iff_add_le.mpr h₀,le_sub_iff_add_le.mpr h₁,
    le_sub_iff_add_le.mpr (Cuts.offset hp (fun _ hh => hh.2))⟩

theorem response (hf : f ∈ sliced z C A B e) :
    |C| ≤ e+A*|z 0|+B*|z 1| := by
  have hh := box_bound hf.1 hf.2.1 z
  have hs := abs_sub_comm C (f ⬝ᵥ z)
  rw [←sub_add_cancel C (f ⬝ᵥ z),add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (hs.le.trans hf.2.2) hh)

theorem bias_abs (L z : Point) (x a b g : ℝ) :
    biasBound L z |x| a b g = biasBound L z x a b g := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp only [abs_of_nonpos h,biasBound,neg_neg];exact max_comm _ _

theorem half_abs (L z : Point) (x a b g : ℝ) :
    halfBound L z |x| a b g = halfBound L z x a b g := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp only [abs_of_nonpos h,halfBound,neg_neg,max_comm]

theorem bias (hp : p ∈ sliced z (v i) (1-a) (1-b) (1-g)) (hn : (single z v i).Nonempty) (L : Point) :
    |dev (single z v) i p L| ≤ biasBound L z |v i| a b g := by
  rw [bias_abs,dev,single_mid hn,abs_le']
  exact ⟨le_max_of_le_left (by linarith only [support hp L]),
    le_max_of_le_right (by linarith only [lower_support hp L])⟩

theorem half (hp : p ∈ sliced z (v i) (1-a) (1-b) (1-g)) (hf : f ∈ single z v i) (L : Point) :
    |(p-f) ⬝ᵥ L|/2 ≤ halfBound L z |v i| a b g := by
  rw [single_eq] at hf
  rw [half_abs,halfBound]
  dsimp only
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),sub_dotProduct,abs_le']
  exact ⟨le_max_of_le_left (by linarith only [support hp L,lower_support hf L]),
    le_max_of_le_right (by linarith only [lower_support hp L,support hf L])⟩

theorem paired_values (hf : f ∈ single z v i) (hp : p ∈ single z v i) (L : Point) :
    |(p-f) ⬝ᵥ L|/2 ≤ measuredRad L z |v i| := by
  rw [←single_rad (show (single z v i).Nonempty from ⟨_,hf⟩)]
  rw [single_eq] at hf hp ⊢
  rw [rad,bottom ⟨_,hf⟩,sub_neg_eq_add,sub_dotProduct,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),abs_le']
  change _ ≤ supportAt L z (v i) 1 1 1 + _ ∧ _ ≤ supportAt L z (v i) 1 1 1 + _
  constructor
  · linarith only [support hp L,lower_support hf L]
  linarith only [lower_support hp L,support hf L]

