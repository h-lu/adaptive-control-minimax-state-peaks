module

public import PeakReview.Proofs.MixedLocal

/-! The simultaneous first and second row estimates use the same
coordinate elimination, including both possible overall orientations. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Corner
open Plane Mesh

variable {L z : Point} {s d a b g C A B e : ℝ}

structure Ratio (L z : Point) (s d : ℝ) : Prop where
  pos : 0 < |z 1|
  slope : s*|z 1| = |L 1|
  det : d*|z 1| = |cross L z|

theorem direction (L z : Point) :
    L 1*sign (z 1) = |L 1| ∨ L 1*sign (z 1) = -|L 1| := by
  apply (abs_eq (abs_nonneg (L 1))).mp
  rw [abs_mul]
  unfold sign
  split <;> simp

namespace Ratio

variable (h : Ratio L z s d)
include h

theorem upper (hn : (sliced z C A B e).Nonempty) :
    supportAt L z C A B e ≤ A*|L 0|+B*|L 1| ∧
    supportAt L z C A B e * |z 1| ≤ C*(L 1*sign (z 1))+e*|L 1|+A*|cross L z| := by
  obtain ⟨hA,hB,he⟩ := Slab.caps_of (Classical.choose_spec hn)
  rw [Slab.support_eq hA hB he hn]
  refine ⟨(Slab.axis_down ..).trans (Slab.axis_down ..),?_⟩
  rw [axisSupport, ite_eq_right (abs_pos.mp h.pos)]
  apply (le_div_iff₀ h.pos).mp
  rw [← mul_assoc C]
  exact min_le_right ..

theorem upper_pos (hn : (sliced z C A B e).Nonempty) (hpos : L 1*sign (z 1) = |L 1|) :
    supportAt L z C A B e ≤ (C+e)*s+A*d := by
  have hu := (h.upper hn).2
  rw [hpos] at hu
  apply le_of_mul_le_mul_right _ h.pos
  rw [add_mul,mul_assoc,mul_assoc A,h.slope,h.det]
  linarith only [hu]

theorem upper_neg (hn : (sliced z C A B e).Nonempty) (hneg : L 1*sign (z 1) = -|L 1|) :
    supportAt L z C A B e ≤ (-C+e)*s+A*d := by
  have hu := (h.upper hn).2
  rw [hneg] at hu
  apply le_of_mul_le_mul_right _ h.pos
  rw [add_mul,mul_assoc,mul_assoc A,h.slope,h.det]
  linarith only [hu]

theorem central (hn : (sliced z 0 A B e).Nonempty) :
    supportAt L z 0 A B e ≤ e*s+A*d := by
  rcases direction L z with hh | hh
  · simpa using h.upper_pos hn hh
  simpa using h.upper_neg hn hh

theorem radius (hn : (sliced z C 1 1 1).Nonempty) :
    2*measuredRad L z C ≤ |L 0|+|L 1|+(1-C)*s+d := by
  have hn' := opposite_of hn
  unfold measuredRad
  rcases direction L z with hh | hh
  · linarith only [(h.upper hn).1,h.upper_pos hn' hh]
  linarith only [(h.upper hn').1,h.upper_neg hn hh]

theorem half (hn : (sliced z |L 0| (1-a) (1-b) (1-g)).Nonempty)
    (hf : (sliced z |L 0| 1 1 1).Nonempty)
    (hd : g*s+a*d ≤ a*|L 0|+b*|L 1|) :
    2*halfBound L z |L 0| a b g ≤ |L 0|+|L 1|+(1-|L 0|-g)*s+(1-a)*d := by
  have hn' := opposite_of hn
  have hf' := opposite_of hf
  unfold halfBound
  dsimp only
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply max_le
  · rcases direction L z with hh | hh
    · linarith only [(h.upper hn).1,h.upper_pos hf' hh,hd]
    linarith only [h.upper_neg hn hh,(h.upper hf').1]
  · rcases direction L z with hh | hh
    · linarith only [h.upper_pos hn' hh,(h.upper hf).1]
    linarith only [(h.upper hn').1,h.upper_neg hf hh,hd]

end Ratio
end StatePeaks.Proof.PlanarProof.Corner
