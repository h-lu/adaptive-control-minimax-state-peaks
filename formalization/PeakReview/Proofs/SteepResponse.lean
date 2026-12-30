module

public import PeakReview.Proofs.Opposite

/-! Putting the reflected prediction and the signed regressor into the endpoint tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

theorem steep_response (hi : Reflect.Trial p d u z X μ) (hj : Second q v z Y ν)
    (hu : |2*μ-u ⬝ᵥ z| ≤ width z) (ha : d 0 = A*d 1)
    (s : Reduced (d 1) A (half p u 0) (half p u 1) (half q v 0) (half q v 1) F B) :
    B*X ≤ 3 := by
  let σ := outwardUnit (z 0)
  let R := |d ⬝ᵥ z|
  let M := max (R/2) |half p u ⬝ᵥ z|
  let t := σ*z 1
  let Z := |z 0|
  have hσ : |σ| = 1 := outward_abs _
  have ht : |t| = |z 1| := by rw [show t= _ from rfl,abs_mul,hσ,one_mul]
  have dot' (a : Point) : σ*(a ⬝ᵥ z) = a 0*Z+a 1*t := by
    rw [show Z = σ*z 0 from (outward_mul _).symm,dot 0,show other 0 = 1 from rfl]
    unfold t;ring
  have hr := reg_limits hi
  have hm : M ≤ 1-R/2 := max_le (by unfold R;linarith [hr.1]) hr.2
  have hx : X ≤ 1+(p 0*z 0+|z 0|)/2+(p 1*z 1+|z 1|)/2-R-M := by
    have h := decrease hi hu
    rw [dot 0,show other 0 = 1 from rfl,width] at h
    unfold M R;linarith
  have hp₀ := (row_bounds hi 0)
  have hp₁ := (row_bounds hi 1)
  have h₀ := regular_cap (t := z 0) hp₀.1
  rw [ha] at h₀
  have h₁ := regular_cap (t := z 1) hp₁.1
  have h : Response (d 1) A (half p u 0) (half p u 1) (half q v 0) (half q v 1) F B X Z t
      (σ*(half p u ⬝ᵥ z)) (σ*(half q v ⬝ᵥ z)) (σ*(d ⬝ᵥ z)) R M := by
    refine ⟨s,abs_nonneg _,by rw [dot',ha],dot' _,dot' _,by rw [abs_mul,hσ,one_mul],hr.1,
      ?_,?_,le_max_left _ _,hm,?_,?_⟩
    · apply (le_abs_self _).trans
      rw [abs_mul,hσ,one_mul];exact (other_bounds hj).2
    · apply (le_abs_self _).trans
      rw [abs_mul,hσ,one_mul];exact le_max_right _ _
    · rw [ht];unfold Z;linarith
    rcases lt_or_ge (z 0) 0 with hz|hz
    · left
      rw [ht]
      unfold Z
      have hb := negative_cap hp₀.2.2 hz
      linarith [mul_le_mul_of_nonneg_right s.high.le (abs_nonneg (z 0))]
    right
    intro ht'
    have hz' : z 1 < 0 := by simpa [t,σ,outwardUnit,not_lt.mpr hz] using ht'
    rw [ht];unfold Z
    have hb := negative_cap hp₁.2.2 hz'
    unfold cut
    rcases min_choice (1-d 1) (1-d 1/2-half p u 1) with hc|hc <;> rw [hc] <;> linarith
  rcases le_or_gt 0 (σ*(d ⬝ᵥ z)) with he|he
  · exact h.positive_case he
  exact h.negative_case he

