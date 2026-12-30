module

public import PeakReview.Proofs.MixedForward
public import PeakReview.Proofs.CellConserve

/-! Local preservation for the six-coordinate tree and its implication for a full cover. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

namespace E4

theorem repack (i : Fin 12) (c : Cell 6) :
    cell6 (initZ i c) (initV i c) (c 4) (c 5) = c := by
  ext j;fin_cases j <;> rfl

theorem local_step (h : mixBad i p c₀) : ∃ b, mixContract i c₀ = some b ∧ mixBad i p b := by
  obtain ⟨hs,hi,hsign,hp,hn⟩ := h
  have hz : rayIn mScale (initZ i c₀) p.z :=
    ray_of_cell hsign.1 (hi 0) (hi 1) (hs 0).1 (hs 1).1
  have hv : rayIn mScale (initV i c₀) p.v :=
    ray_of_cell hsign.2 (hi 2) (hi 3) (hs 2).1 (hs 3).1
  have ha : magIn mScale (c₀ 4) p.a := ⟨(hs 4).1,hi 4⟩
  have hb : magIn mScale (c₀ 5) p.b := ⟨(hs 5).1,hi 5⟩
  obtain ⟨b,he,hb',hs'⟩ := start_ok hp hn hz hv ha hb (hs 4).2.2 (hs 5).2.2
  rw [repack] at hs'
  exact ⟨b,(agree i c₀).trans he,sub_trans hs hs',hb',hsign,hp,hn⟩

end E4

theorem mixLocal : Claim.mixLocal := by
  intro i p
  refine ⟨fun _ => E4.local_step,?_⟩
  intro c h
  obtain ⟨b,hb,hs,hi,hsign,hp,hn⟩ := E4.local_step h
  rw [mixNode,hb]
  have hh := conserve (mixBad i p) ![4,4,3,3,8,8] hi
    (fun _ hs' h' => ⟨sub_trans hs hs',h',hsign,hp,hn⟩)
  dsimp only
  cases he : bisectI ![4,4,3,3,8,8] b <;> rw [he] at hh <;> exact hh

theorem mixed_of_coverage (hc : ∀ i, ∃ k, verifyTree (mixNode i) k (mixRoot i) = true) :
    Claim.mixed := by
  intro d p hp
  obtain ⟨i,hi,hs,hv⟩ := mixEntry d p hp
  obtain ⟨k,hk⟩ := hc i
  by_contra hn
  exact treeSound _ _ _ (mixLocal i p).2 k _ hk ⟨covered_self hv,hv,hs,hi.symm ▸ hp,hn⟩

theorem mixed_of_trees (hc : Claim.mixTrees) : Claim.mixed :=
  mixed_of_coverage fun i => ⟨120,hc i⟩

