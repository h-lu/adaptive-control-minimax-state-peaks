module

public import PeakReview.Proofs.CenterTools

/-! A pair of rows across a centered observation and the opposite endpoint. -/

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

theorem midpoint (hc : Convex ℝ S) (hp : pairIn S p d) : p ∈ S := by
  have h := hc hp.1 hp.2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2 : ℝ) • (p+d)+(1/2 : ℝ) • (p-d) = p by module] at h
  exact h

theorem moved (hp : pairIn S p d) (hs : S ⊆ T) : pairIn T p d := ⟨hs hp.1,hs hp.2⟩

theorem offset (hp : pairIn S p d) (hs : ∀ f ∈ S, |f ⬝ᵥ x-c| ≤ e) :
    |p ⬝ᵥ x-c| + |d ⬝ᵥ x| ≤ e := by
  have h₁ := hs _ hp.1
  have h₂ := hs _ hp.2
  rw [add_dotProduct,add_sub_right_comm] at h₁
  rw [sub_dotProduct,sub_right_comm] at h₂
  exact abs_pair.mp ⟨h₁,h₂⟩

theorem pair_dev (hf : good D F) (hp : pairIn (F i) p d) (x : Point) :
    |dev F i p x| + |d ⬝ᵥ x| ≤ rad (evals (F i) x) :=
  offset hp (fun _ hh => mid_bound (hf i).2.1 hh x)

theorem pair_cap (hp : pairIn S p d) (hs : S ⊆ box 2 D) (j) : |p j|+|d j| ≤ D :=
  abs_pair.mp ⟨hs hp.1 j,hs hp.2 j⟩

theorem cut_pair (hp : pairIn (centeredCut F x y e i) p d) :
    pairIn (F i) p d ∧ |dev F i p x-y i|+|d ⬝ᵥ x| ≤ e := by
  have h₁ := hp.1.2
  have h₂ := hp.2.2
  rw [dev,add_dotProduct,add_sub_right_comm,add_sub_right_comm] at h₁
  rw [dev,sub_dotProduct,sub_right_comm _ (d ⬝ᵥ x),sub_right_comm _ (d ⬝ᵥ x)] at h₂
  exact ⟨⟨hp.1.1,hp.2.1⟩,abs_pair.mp ⟨h₁,h₂⟩⟩

theorem cut_radius (hp : pairIn (centeredCut F x y e i) p d) : |d ⬝ᵥ x| ≤ e :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (cut_pair hp).2

theorem pick_opposite (hn : S.Nonempty) (hc : IsCompact S) (x p : Point) :
    ∃ u, opposite S x p u := by
  unfold opposite
  split
  · exact (eval_compact hc x).sInf_mem (eval_ne hn x)
  exact (eval_compact hc x).sSup_mem (eval_ne hn x)

