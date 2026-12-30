module

public import PeakReview.Proofs.TermBound

/-! Half-difference widths after each of the two centered observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p : Point} {i j : Fin 2} {K : Policy 2}

namespace Terminal

open Cuts

variable {h : Later} {d : ℕ} {I : Family} {q g e m w σ : ℝ} {L f v δ : Point} {S : Set Point} {F : Rows 2}

theorem pair_width (hp : pairIn S p δ)
    (hb : ∀ f ∈ S, ∀ u ∈ S, |(f-u) ⬝ᵥ z|/2 ≤ w) :
    |δ ⬝ᵥ z| ≤ w := by
  have he := hb _ hp.1 _ hp.2
  rw [sub_dotProduct,add_dotProduct,sub_dotProduct,
    show p ⬝ᵥ z+δ ⬝ᵥ z-(p ⬝ᵥ z-δ ⬝ᵥ z)=2*(δ ⬝ᵥ z) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [he]

theorem half_width (hp : pairIn S p δ) (hu : u ∈ S)
    (hb : ∀ f ∈ S, ∀ u ∈ S, |(f-u) ⬝ᵥ z|/2 ≤ w) :
    |(p-u) ⬝ᵥ z|/2 ≤ w-|δ ⬝ᵥ z|/2 := by
  have h₀ := hb _ hp.1 _ hu
  have h₁ := hb _ hp.2 _ hu
  rw [sub_dotProduct,add_dotProduct,add_sub_right_comm] at h₀
  rw [sub_dotProduct,sub_dotProduct,sub_right_comm] at h₁
  have he := abs_pair.mp ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h₀,
    (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h₁⟩
  rw [sub_dotProduct];linarith only [he]

theorem Data.width_z (H : Data d h) (i) :
    ∀ f ∈ h.active i, ∀ u ∈ h.active i, |(f-u) ⬝ᵥ h.z|/2 ≤ widthZ h i :=
  fun _ hf _ hu => by
    rw [widthZ,add_comm]
    exact two_rows H.start (H.first i hf) (H.first i hu) (radius_cap H.start _ _)

theorem Data.width_v (H : Data d h) (i) :
    ∀ f ∈ h.next i, ∀ u ∈ h.next i, |(f-u) ⬝ᵥ h.v|/2 ≤ widthV h i :=
  fun _ hf _ hu => by
    rw [widthV,add_comm]
    exact two_rows H.active (H.second i hf) (H.second i hu) le_rfl

theorem Data.single_radius (H : Data d h) (hd : d ≠ 2) (i) (L : Point) :
    rad (evals (h.active i) L) = measuredRad L h.z |h.v i| := by
  have hn := (H.active i).1
  rw [(H.single hd).2] at hn ⊢
  exact Slab.single_rad hn L

theorem laterWidths : Claim.laterWidths := by
  intro d h ht
  have H := data ht
  refine ⟨pair_width H.activePair (H.width_z 0),pair_width H.pair (H.width_v 0),
    pair_limit H.active H.cut2,?_,half_width H.pair H.lower.1 (H.width_v 0),
    H.width_v 1 _ H.member _ H.upper.1,?_⟩
  · exact (cut_magnitude (H.second _ H.member)).trans
      (add_le_add le_rfl (mid_bound (H.active _).2.1 H.single_l _))
  intro hd
  refine ⟨fun i => H.single_radius hd i h.v,?_⟩
  apply (pair_magnitude H.cut2).trans
  apply add_le_add le_rfl
  have hn := (H.active 0).1
  rw [(H.single hd).2] at hn ⊢
  exact Slab.bias (H.single_tight hd) hn _

