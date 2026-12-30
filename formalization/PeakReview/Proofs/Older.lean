module

public import PeakReview.Proofs.OldDual

/-! The previous centered observation bounds actual differences in the subset domain. -/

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

theorem Data.old_min (H : Data d h) (I : Family) :
    let σ := sign (h.v I.row)
    ∃ f ∈ h.start I.row,
      (∀ p ∈ h.active I.row, oldLow h I ≤ sep σ p f ⬝ᵥ h.z) ∧
      (∀ p ∈ h.active I.row, (I = .star → p=h.p) → oldExtra h I ≤ sep σ p f ⬝ᵥ h.z) := by
  obtain ⟨f,hf,_,he,hu⟩ := separation H.start H.cut1
  have hh (p) (hp : p ∈ h.active 0) := hu p (H.first _ hp)
  cases I
  · refine ⟨f,hf,hh,fun p hp _ => ?_⟩
    simpa only [oldExtra,oldLow,Family.row,reduceCtorEq,ite_false,add_zero,Later.g] using hh p hp
  · have hl := H.first 1 H.single_l
    obtain ⟨u,hu,_,_,hv⟩ := separation H.start (zero_pair hl)
    rw [zero_dotProduct,abs_zero] at hv
    refine ⟨u,hu,fun p hp => hv _ (H.first _ hp),fun p hp _ => ?_⟩
    simpa only [oldExtra,oldLow,Family.row,reduceCtorEq,ite_false,ite_true,add_zero] using
      hv _ (H.first _ hp)
  refine ⟨f,hf,hh,fun p _ hi => ?_⟩
  rw [hi rfl]
  change |h.v 0|-1+|h.dir ⬝ᵥ h.z|+|h.dir ⬝ᵥ h.z|/2 ≤ sep (sign (h.v 0)) h.p f ⬝ᵥ h.z
  linarith only [he]

theorem Data.previous_cut (H : Data d h) (hf : f ∈ difference h I) (L : Point) :
    |f ⬝ᵥ L| ≤ oldPair h I L := by
  obtain ⟨p,hp,u,hu,hi,σ,hσ,rfl⟩ := represented hf
  obtain ⟨f,hf,he,hh⟩ := H.old_min I
  have hτ : |sign (h.v I.row)|=1 := outward_abs _
  rw [signed_value hσ, signed_pair_value hτ p f u L]
  exact old_pair (H.cap_row I hτ hp hf hi)
    (sep_coord hτ ((H.active _).2.2.2 hu) ((H.start _).2.2.2 hf)) (hh _ hp hi) (he _ hu) _

theorem Data.bound (H : Data d h) (hf : f ∈ difference h I) (L : Point) :
    |f ⬝ᵥ L| ≤ beta d h I L := by
  refine le_min (H.outer hf L) ?_
  by_cases hd : d=2
  · rw [rowBound,ite_eq_left hd];exact H.previous_cut hf L
  exact H.slice_bound hd hf L

