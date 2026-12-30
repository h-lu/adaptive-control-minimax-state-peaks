module

public import PeakReview.Proofs.SectionZero
public import PeakReview.Proofs.PickPhysical
public import PeakReview.Proofs.SectionEntry

/-! Combine exact real section coverage with the physical switch inequalities, isolating the remaining multiplier check. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem all_of_positive (hp : Claim.sectionPositive) : Claim.allSections := by
  intro b h
  by_cases hz : b.Z (other (dominant b.Z)) = 0
  · obtain ⟨_,hl,_,z,u,hu,_,ht⟩ := Zero.sectionZero b h hz
    apply use_gap h hl
    apply ge_of_tendsto' ht
    intro k
    obtain ⟨hd,_,_,hs⟩ := hu k
    obtain ⟨alt,ha,hg⟩ := hp _ _ hd
    exact hg.trans (hs alt ha)
  obtain ⟨z,w,hd,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := toSection b h hz
  obtain ⟨alt,ha,hg⟩ := hp _ _ hd
  obtain ⟨hl,hg'⟩ := he alt ha
  exact use_gap h hl (hg.trans_eq hg')

theorem all_of_trees (ht : Claim.sectionTrees) : Claim.allSections :=
  all_of_positive (Zone.positive ht)

theorem sections_of_trees (ht : Claim.sectionTrees) : Claim.sections :=
  sections_of_all (all_of_trees ht)

