module

public import PeakReview.Proofs.PivotIdentity
public import PeakReview.Proofs.PositiveReduction

/-! The two exact finite checks suffice for both gain laws, without relabeling a dominant tie. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

open Pair

theorem clipped (htrees : Claim.pivotTrees) {d : Pair} {first : Bool} (H : d.Legal first)
    (hz : 1 ≤ |d.Z|) (ht : |d.t| ≤ |d.Z|) (hs : |d.s| ≤ 1/2) :
    d.goal first (clip (d.X/d.Z)) := by
  by_contra hf
  obtain ⟨d,hd⟩ := from_closed H hz ht hs hf
  obtain ⟨d',hd',h'⟩ := hd.orient
  obtain ⟨c,side,hc⟩ := Pivot.select ⟨hd',h'⟩
  obtain ⟨p,k,he⟩ := hc.slide
  obtain ⟨ep,E⟩ := he.named
  obtain ⟨j,hj⟩ := E.corner_bad
  obtain ⟨t,ht',h₀⟩ := E.params_eq
  have hh := Pivot.nonnegative htrees E.domain j
  rw [Pivot.evaluate,h₀,E.plus,Pivot.read] at hh
  dsimp only at hh
  rw [Pivot.cleared_eq] at hh
  exact (mul_neg_of_pos_of_neg ht' hj).not_ge hh

theorem ratio_at (htrees : Claim.pivotTrees) (H : B.data)
    (hz : 1 ≤ |B.z j|) (ht : |B.z (other j)| ≤ |B.z j|) (hs : |B.s| ≤ 1/2) :
    B.aim (clip (B.x j/B.z j)) := by
  have hh := clipped htrees (ordered_legal H j) hz ht (by rwa [ordered_s])
  rw [ordered_goal,ordered_X] at hh
  exact hh

theorem ratio_of_trees (htrees : Claim.pivotTrees) : Claim.ratio :=
  fun _ H => ⟨zero_gain H,fun hz ht hs => ratio_at htrees H hz ht hs⟩

theorem gains_of_tables (htrees : Claim.pivotTrees) (hplus : Claim.positiveTable) :
    Claim.gains := by
  intro B D
  refine ⟨fun h hd hu hw hs => medium h hd hu hw hs,?_⟩
  intro h
  have hd : 0 < D := by linarith [h.2.1]
  have hs := h.2.2.2.2.2
  have hg := Plus.of_table hplus h (fun hz => ratio_at htrees h.1
    (by rwa [Plane.Gain.max_abs]) ((abs_coord _ _).trans (Plane.Gain.max_abs _).ge)
    (hs.trans (one_div_le_one_div_of_le zero_lt_two h.2.1)))
  exact ⟨hg,second h.1 hd (of_aim h.1 hs hg)⟩

