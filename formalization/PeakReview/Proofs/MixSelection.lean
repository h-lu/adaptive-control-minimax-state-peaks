module

public import PeakReview.Proofs.CutSupport

/-! The real mixed domains, with both alternatives at the first switch. -/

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

variable {l₁ : Point}

theorem switch_choice (h : atSwitch D z v x p l₁ a b F)
    (hp : p ∈ sliced z (v 0) (1-a) (1-b) (1-|planePair a b ⬝ᵥ z|)) :
    let H := 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 6 ∧ 5/4 ≤ ‖v‖ ∧ 2 ≤ |v 0|+|v 1|
    let T := 2+2/(1/D)
    ∃ d : ℕ, (d=0 ∧ H ∧ |dev F 0 p v| ≤ biasBound v z |v 0| a b |planePair a b ⬝ᵥ z|) ∨
      (d=1 ∧ H ∧ T ≤ measuredRad v z |v 0|) ∨
      (d=2 ∧ ‖z‖ ≤ 1 ∧ T ≤ |v 0|+|v 1|) := by
  obtain ⟨hD,hD',hz,hw,hs,_⟩ := h
  dsimp only
  rw [one_div,div_inv_eq_mul]
  rw [waitTest,not_or,not_or] at hw
  rcases le_total ‖z‖ 1 with hh|hh
  · exact ⟨2,.inr (.inr ⟨rfl,hh,le_of_not_ge fun h' => hw.2.2 ⟨hh,h'⟩⟩)⟩
  have hq : 1/2 ≤ 1/D := (le_div_iff₀ (by linarith : 0 < D)).mpr (by linarith)
  have hb : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 6 ∧ 5/4 ≤ ‖v‖ ∧ 2 ≤ |v 0|+|v 1| :=
    ⟨hh,hz,by linarith [le_of_not_ge hw.1],le_of_not_ge hw.2.1⟩
  have hn := ((hs.1 0).1).mono (hs.2.1 0)
  rcases le_total (rad (evals (single z v 0) v)) (2+2*D) with hr|hr
  · have h' : dev F 0 p v = dev (single z v) 0 p v := by rw [dev,dev,hs.2.2 _ hr]
    exact ⟨0,.inl ⟨rfl,hb,by rw [h'];exact Slab.bias hp hn v⟩⟩
  exact ⟨1,.inr (.inl ⟨rfl,hb,hr.trans_eq (Slab.single_rad hn v)⟩)⟩

theorem mixSelection : Claim.mixSelection := by
  intro D z v x p l a b F h
  have ⟨hD,hD',_,_,hs,ha,hb,hp,hl⟩ := h
  have hp' := (cut_pair hp).1
  have h₁ := Slab.tightened ha hb (moved hp' (hs.2.1 _))
  obtain ⟨ha',hb',hg⟩ := Slab.caps_of h₁
  have hr := cut_radius hp
  have h₂ := Slab.response h₁
  have hl' : l ∈ sliced z (v 1) 1 1 1 := (Slab.single_eq z v 1) ▸ hs.2.1 _ hl.1
  have h₃ : |v 1| ≤ 1+oneNorm z := by unfold oneNorm;linarith only [Slab.response hl']
  have hc := single_good (z := z) (v := v) (fun j => ((hs.1 j).1).mono (hs.2.1 j))
  have hf := reflected_bound hs.1 hs.2.1 (midpoint (hs.1 _).2.2.1 hp') h₁ v
  have hf' := (pair_dev hs.1 hp' v).trans (shrink_radius hs.1 hs.2.1 _ _)
  have hG := (mid_bound (hs.1 1).2.1 hl.1 v).trans (shrink_radius hs.1 hs.2.1 _ _)
  obtain ⟨d,hd⟩ := switch_choice h h₁
  have hd' : 0 < D := by linarith
  exact ⟨d,⟨ha,sub_nonneg.mp ha'⟩,⟨hb,sub_nonneg.mp hb'⟩,
    ⟨(le_div_iff₀ hd').mpr (by linarith),(div_le_iff₀ hd').mpr (by linarith)⟩,sub_nonneg.mp hg,hr,
    abs_nonneg _,abs_nonneg _,show |v 0| ≤ 1+(1-a)*|z 0|+(1-b)*|z 1|-|planePair a b ⬝ᵥ z| by
      linarith only [h₂],h₃,le_sub_iff_add_le.mpr hf',hf.1,hf.2,hG,
    cap_rad (hc 1).1 (hc 1).2.1 _,hd⟩

