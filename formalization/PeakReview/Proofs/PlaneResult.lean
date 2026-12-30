module

public import PeakReview.Proofs.Controllers
public import PeakReview.Proofs.CoeffAttack
public import PeakReview.Proofs.Start

/-! Assemble the planar principal assertions with exactly the listed finite-certificate obligations outstanding. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {u : Point}

theorem coefficient_iff (hc : Fire.cover) (hD : 0 ≤ D) :
    peak D (coefficient 2 D) = ENNReal.ofReal (P D) ↔ D ≤ threshold := by
  refine ⟨fun he => le_of_not_gt (fun hh => (Coeff.coefficient_exceeds hh).ne he.symm),
    Fire.plain_of_cover hc hD⟩

theorem plane_of_storage (hc : Fire.cover) (hs : Claim.storage) : Claim.plane := by
  refine ⟨Coeff.threshold_pos,Coeff.bracket.2.2,fun _ => Coeff.threshold_unique,?_⟩
  intro D hD
  obtain ⟨h₀,_,h₁,h₂,h₃,_⟩ := hs D hD
  exact ⟨V_eq hD,h₂.symm.trans h₃,⟨_,h₀,h₁,h₂⟩,functional_peak hD,
    coefficient_iff hc hD,Coeff.coefficient_exceeds⟩

theorem initial (hs : Claim.storage) (hD : 0 ≤ D) (hu : allowedFirst D u) :
    ∃ K : Policy 2, K [0] = u ∧ through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D := by
  obtain ⟨h₀,_,h₁,h₂,h₃,_⟩ := hs D hD
  by_cases hz : u = 0
  · exact ⟨_,h₀.trans hz.symm,h₁,h₂⟩
  have hp : 0 < D := (hu.resolve_left (fun h => hz h.2)).1
  have hd : D < 1/2 := by
    by_contra! he
    obtain ⟨_,i,a,rfl,ha⟩ := hu.resolve_left (fun h => hz h.2)
    rw [max_eq_right (show 1-2*D ≤ 0 by linarith),zero_div] at ha
    exact hz (by rw [abs_nonpos_iff.mp (ha.trans (min_le_right ..)),zero_smul])
  obtain ⟨ht,hg⟩ := Coeff.Start.start D hp hd u hu
  exact ⟨_,Coeff.Start.zero D u,ht.trans (V_eq hD).symm,hg.trans (h₃.symm.trans h₂)⟩

theorem first_of_storage (hs : Claim.storage) : Claim.firstActions := by
  intro D hD u
  have he : gamma 2 D = ENNReal.ofReal (P D) :=
    (hs D hD).2.2.2.1.symm.trans (hs D hD).2.2.2.2.1
  constructor
  · refine ⟨?_,fun hu => ?_⟩
    · rintro ⟨K,rfl,hk⟩
      exact necessary hD (hk.trans (V_eq hD)).le
    obtain ⟨K,hk,ht,_⟩ := initial hs hD hu
    exact ⟨K,hk,ht⟩
  refine ⟨?_,fun hu => ?_⟩
  · rintro ⟨K,rfl,hk⟩
    exact necessary hD (cost_le_all.trans (hk.trans he).le)
  obtain ⟨K,hk,_,ht⟩ := initial hs hD hu
  exact ⟨K,hk,ht⟩

theorem cover_of_trees (hh : Claim.highTree) (hl : Claim.lowTrees) : Fire.cover :=
  ⟨⟨126,hh⟩,fun e => ⟨126,hl e⟩⟩

theorem storage_of_inputs (hc : Fire.cover) (hd : Claim.sectionPositive) (hm : Claim.mixed)
    (ht : Claim.terminal) : Claim.storage :=
  Blocks.store (Blocks.branches hc (Blocks.switch_of_inputs hm ht)
    (Blocks.large_of_sections (Pick.sections_of_all (Pick.all_of_positive hd))))

theorem plane_of_trees (hh : Claim.highTree) (hl : Claim.lowTrees) (hd : Claim.sectionTrees)
    (hm : Claim.mixTrees) (ht : Claim.termTrees) : Claim.plane ∧ Claim.firstActions := by
  have hc := cover_of_trees hh hl
  have hs := storage_of_inputs hc (Zone.positive hd) (Mesh.mixed_of_trees hm)
    (Mesh.terminal_of_trees ht)
  exact ⟨plane_of_storage hc hs,first_of_storage hs⟩

