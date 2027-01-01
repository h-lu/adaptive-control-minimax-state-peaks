module

public import PeakReview.PlanarProof.RadiusProof
public import PeakReview.Proofs.PlaneResult

/-! Use the original real interval estimate directly where the original
controller derivation went via a particular fixed subdivision. The other
premises are the original mixed, terminal and section-tree claims. -/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace StatePeaks.Proof.PlanarProof
open Plane

theorem all_branches (h : Claim.interval) (m : Claim.mixed) (t : Claim.terminal)
    (l : Claim.sectionTrees) : Claim.branches := by
  have hs := Blocks.switch_of_inputs m t
  have hl := Blocks.large_of_trees l
  intro D hD _
  exact ⟨small_of_interval h hD,fun hd => Blocks.online_works hs hl (large := false) hd,
    fun hd => Blocks.online_works hs hl (large := true) hd⟩

theorem coefficient {D : ℝ} (h : Claim.interval) (hD : 0 ≤ D) :
    peak D (StatePeaks.coefficient 2 D) = ENNReal.ofReal (P D) ↔ D ≤ threshold := by
  refine ⟨fun he => le_of_not_gt (fun hh => (Coeff.coefficient_exceeds hh).ne he.symm),
    plain_of_interval h hD⟩

theorem planar (h : Claim.interval) (hs : Claim.storage) : Claim.plane := by
  refine ⟨Coeff.threshold_pos,Coeff.bracket.2.2,fun _ => Coeff.threshold_unique,?_⟩
  intro D hD
  obtain ⟨h₀,_,h₁,h₂,h₃,_⟩ := hs D hD
  exact ⟨V_eq hD,h₂.symm.trans h₃,⟨_,h₀,h₁,h₂⟩,functional_peak hD,
    coefficient h hD,Coeff.coefficient_exceeds⟩

end StatePeaks.Proof.PlanarProof
