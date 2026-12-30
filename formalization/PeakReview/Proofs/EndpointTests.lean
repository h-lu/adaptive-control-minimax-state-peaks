module

public import PeakReview.Proofs.Endpoint

/-! The remaining endpoint for each sign, and the coupled row improvement. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

theorem Reduced.regular (s : Reduced b A h m e f F B) (hJ : 0 ≤ J) (hJ' : J ≤ 2-b) :
    J*(b+A*b/2+-F)+(1-b)*(B/b) ≤ 3 := by
  have hf : 0 ≤ F := s.slope.symm ▸ s.Flow
  have ha := mul_le_of_le_one_left s.pos.le s.small.le
  linarith [mul_le_mul_of_nonneg_left (show b+A*b/2+-F ≤ 3*b/2 by linarith) hJ,
    mul_le_mul_of_nonneg_right hJ' s.pos.le,
    mul_le_mul_of_nonneg_left s.coarse (sub_nonneg.mpr s.top),sq_nonneg (3*b-1)]

theorem Reduced.minus (s : Reduced b A h m e f F B) :
    (b+A*(1-b))*(b+A*b/2+F)+(1-b)*(B/b) ≤ 3 := by
  have he : F ≤ 1+A*(1-b/2) := by
    linarith [s.slope,s.f1,mul_le_mul_of_nonneg_left s.mh s.nonneg]
  have h : 0 ≤ 1+b-b^2 := by nlinarith [s.top,s.pos]
  linarith [mul_le_mul_of_nonneg_left s.tight (sub_nonneg.mpr s.top),
    mul_le_mul_of_nonneg_left he s.pos.le,mul_le_of_le_one_left h s.small.le,s.top]

theorem Reduced.plus (s : Reduced b A h m e f F B) (hc : 0 ≤ C) (hm : m ≤ 1-b/2-C) :
    (1+A*C)*(b+A*b/2+F)+C*(B/b) ≤ 1+b+A+C*(1+A*b) := by
  linarith [mul_le_mul_of_nonneg_left s.tight hc,s.slope,s.f1,
    mul_le_mul_of_nonneg_left hm s.nonneg]

theorem Reduced.advantage (s : Reduced b A h m e f F B) (hc : 0 ≤ C) (hc' : C ≤ 1-b)
    (hm : m ≤ 1-b/2-C) (hd : 3 < 1+b+A+C*(1+A*b)) :
    e-A*f ≤ h-A*m ∧ m ≤ f := by
  have hlo : 1-A < A*b*C := by linarith
  have ha := mul_le_of_le_one_left s.pos.le s.small.le
  have hh : 1/2 < A := by
    linarith [mul_le_mul_of_nonneg_right ha hc,mul_le_mul_of_nonneg_left hc' s.pos.le,
      sq_nonneg (b-1/2)]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hm s.nonneg
    have h₂ := mul_le_of_le_one_right (mul_nonneg s.nonneg hc) s.top
    have h₃ := mul_le_of_le_one_left (sub_nonneg.mpr s.f1) s.small.le
    linarith [s.steep,s.e1,mul_nonneg (sub_nonneg.mpr s.small.le) (sub_nonneg.mpr s.top)]
  linarith [s.low,mul_lt_mul_of_pos_right hh s.pos]

theorem Reduced.coupled (s : Reduced b A h m e f F B) (hc : 0 ≤ C) (hc' : C ≤ 1-b)
    (hm : m ≤ 1-b/2-C) :
    (1+A*C)*(b+A*b/2+(F-b/2))+C*(B/b) ≤ 3 := by
  have ha : A*C ≤ 1 :=
    (mul_le_of_le_one_left hc s.small.le).trans (by linarith [s.pos])
  linarith [s.plus hc hm,mul_le_of_le_one_left s.pos.le ha,s.small]

