module

public import PeakReview.Proofs.CutWidth
public import PeakReview.Proofs.SinglePair

/-! Bounds from the central slice and from the smaller slice of a surviving pair. -/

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

theorem shrink (ha : |a|+s ≤ r) (hb : |b| ≤ r) : |(a-b)/2| ≤ r-s/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ha,hb,abs_sub a b]

theorem central_diff (hp : p ∈ sliced z c (1-a) (1-b) (1-g)) (hf : f ∈ single z v i)
    (he : c = v i) : (1/2 : ℝ) • (p-f) ∈ sliced z 0 (1-a/2) (1-b/2) (1-g/2) := by
  subst c
  simp only [sliced,Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    smul_dotProduct,sub_dotProduct,sub_zero,one_div,inv_mul_eq_div]
  refine ⟨shrink (le_sub_iff_add_le.mp hp.1) (hf.1 0),shrink (le_sub_iff_add_le.mp hp.2.1)
    (hf.1 1),?_⟩
  rw [←sub_sub_sub_cancel_right (p ⬝ᵥ z) (f ⬝ᵥ z) (v i)]
  exact shrink (le_sub_iff_add_le.mp hp.2.2) hf.2

theorem cap_rad (hn : (single z v i).Nonempty) (hc : IsCompact (single z v i)) (L : Point) :
    measuredRad L z |v i| ≤ supportAt L z 0 1 1 1 := by
  rw [←Slab.single_rad hn]
  obtain ⟨p,d,hp,hm,he⟩ := (rad_greatest hn hc L).1
  rw [he]
  have hh : pairIn (single z v i) p d := ⟨hp,hm⟩
  have hb (j) : |d j| ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (pair_cap hh (fun _ h => h.1) j)
  refine Slab.central ⟨hb 0,hb 1,?_⟩ _
  rw [sub_zero]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (offset hh (fun _ h => h.2))

theorem reflected_bound (hf : good 1 F) (hs : subsetRows F (single z v)) (hp : p ∈ F i)
    (ht : p ∈ sliced z (v i) (1-a) (1-b) (1-g)) (L : Point) :
    |dev F i p L| ≤ halfBound L z |v i| a b g ∧
    |dev F i p L| ≤ supportAt L z 0 (1-a/2) (1-b/2) (1-g/2) := by
  obtain ⟨f,hf',he⟩ := mirror hf hp L
  rw [he]
  refine ⟨Slab.half ht (hs _ hf') L,?_⟩
  have hh := Slab.central (central_diff ht (hs _ hf') rfl) L
  rwa [smul_dotProduct,smul_eq_mul,one_div,inv_mul_eq_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at hh

theorem single_good (h : populated (single z v)) : good 1 (single z v) :=
  update_good (prior_good _ zero_le_one) h

theorem shrink_radius (hf : good 1 F) (hs : subsetRows F (single z v)) (L : Point) (i) :
    rad (evals (F i) L) ≤ measuredRad L z |v i| := by
  have h := single_good (z := z) (v := v) (fun j => ((hf j).1).mono (hs j))
  rw [←Slab.single_rad (h i).1]
  exact radius_sub (hf i).1 (hf i).2.1 (h i).2.1 (hs i) _

