module

public import PeakReview.Proofs.PivotRows

/-! The negative small-order row requires both sides of the split at k = 0. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

theorem second_small (H : d.Crosses false) (hs : d.s < 0) (hab : d.a ≤ d.b) :
    ∃ side, Failed d .twoMinusS side := by
  have hh (s : ℤ) : score .twoMinusS s d (1/d.Z) (d.t/d.Z) < 0 := by
    have hp : 0 ≤ proj .twoMinusS s d.b := by
      rw [proj]
      split
      · linarith [H.b.2]
      exact le_rfl
    have ht : d.excessAt false ≤ rate d .twoMinusS := rate_ge (c := .twoMinusS) H
    rw [score_at _ _ _ H.zp,show signL .twoMinusS = -1 from rfl,
      show ang .twoMinusS d.b |d.r| = 0 from rfl]
    have hn := div_nonpos_of_nonpos_of_nonneg hs.le H.zp.le
    linarith [mul_nonpos_of_nonneg_of_nonpos hp hn,H.neg_gap hs]
  obtain ⟨hh',hm,hw⟩ := special_bounds H hab
  rcases mul_neg_iff.mp hm with ⟨hm,ht⟩|⟨hm,ht⟩
  · refine ⟨-1,⟨H.toGeneric,hab,.inl rfl,fun _ => ⟨hh',by simpa using hm.le,hw⟩⟩,
      ?_,?_,hh _⟩
    · change -1 ≤ d.t/d.Z
      rw [le_div_iff₀ H.zp,neg_one_mul];exact (abs_le.mp H.t).1
    exact div_nonpos_of_nonpos_of_nonneg ht.le H.zp.le
  refine ⟨1,⟨H.toGeneric,hab,.inr rfl,fun _ => ⟨hh',by simpa using hm.le,hw⟩⟩,?_,?_,hh _⟩
  · exact div_nonneg ht.le H.zp.le
  change d.t/d.Z ≤ 1
  exact (div_le_one H.zp).mpr (abs_le.mp H.t).2

theorem select {first : Bool} (H : d.Crosses first) : ∃ c side, Failed d c side := by
  cases first
  · rcases H.signs with h|h
    · exact second_plus H h.1
    rcases le_total d.a d.b with hl|hl
    · exact ⟨.twoMinusS,second_small H h.1 hl⟩
    exact ⟨.twoMinusL,1,second_long H h.1 hl⟩
  exact first_row H

theorem select_probe {B : Probe} (h : B.data) (hz : 1 ≤ |B.z 0|) (ht : |B.z 1| ≤ |B.z 0|)
    (hs : |B.s| ≤ 1/2) (hf : ¬B.aim (clip (B.x 0/B.z 0))) :
    ∃ d c side, Failed d c side := by
  obtain ⟨d,hd⟩ := from_closed (ordered_legal h 0) hz ht (by rwa [ordered_s])
    (by rw [ordered_goal,ordered_X];exact hf)
  obtain ⟨d',hd',h'⟩ := hd.orient
  exact ⟨d',select ⟨hd',h'⟩⟩

