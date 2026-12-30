module

public import PeakReview.Proofs.SaturateRows

/-! At the two lower endpoints the signed determinant loss absorbs the trace excess. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

theorem Saturated.impossible (H : d.Saturated) (hh : d.h = -(1-d.a)) (he : d.e = -1) :
    False := by
  have hs := H.sat_pos
  have ht : d.sat ≤ d.a := by
    unfold sat c;linarith [(abs_le.mp H.f).2,H.toGood.b₁]
  have h₁ : 1 ≤ 2*d.b := by
    unfold sat c at hs;linarith [(abs_le.mp H.f).2,H.order]
  have hf : 0 < d.f := by
    unfold sat c at hs;linarith [H.toGood.a₁,H.toGood.b₁]
  have hY : 0 < d.Y := by
    have h := H.s
    unfold Pair.s at h
    exact pos_of_mul_pos_right (by
      linarith [mul_nonpos_of_nonneg_of_nonpos H.a
        (show d.X ≤ 0 by linarith [H.X,H.Z])] : 0 < d.b*d.Y) H.b
  have ht' : d.Y ≤ d.f*d.t := by
    unfold Y;rw [he];linarith [(abs_le.mp H.y).2,H.Z]
  have htp := pos_of_mul_pos_right (hY.trans_le ht') hf.le
  have hy := ht'.trans (mul_le_of_le_one_left htp.le (abs_le.mp H.f).2)
  have hr : d.s ≤ |d.r| := by
    apply le_trans _ (le_abs_self _)
    unfold Pair.s r
    linarith [mul_le_mul_of_nonneg_left hy H.b,mul_le_mul_of_nonneg_left
      (show d.X ≤ d.Z by linarith [H.X,H.Z]) H.a]
  have hu : d.sat*d.s ≤ 2*d.a*d.b*|d.r| := by
    apply mul_le_mul _ hr H.s.le (by linarith [mul_le_mul_of_nonneg_left h₁ H.a,H.a])
    linarith [mul_le_mul_of_nonneg_left h₁ H.a]
  have hl := H.large
  rw [payoff] at hl
  have h₀ := mul_nonneg (mul_nonneg (sub_nonneg.mpr H.toGood.a₁)
    (sub_nonneg.mpr H.toGood.b₁)) (sub_nonneg.mpr H.toGood.r₁)
  linarith [(abs_le.mp H.toGood.loss).1]

theorem Crosses.first_pos (H : d.Crosses true) (hab : d.a ≤ d.b) (hs : 0 < d.s) : False := by
  obtain ⟨hx,hl⟩ := H.saturated hab
  have hh := (H.signs.resolve_right (fun h => h.1.not_ge hs.le)).2
  rw [excessAt,hl] at hh
  change 2+d.L < (d.h+d.f- -1-d.c)*d.s at hh
  have hv : d.Saturated := ⟨H.legal,H.a.1,hab,H.Z,H.t,hx.le,hs,by unfold payoff sat;linarith⟩
  obtain ⟨d',hd,he⟩ := hv.low_h hx
  obtain ⟨d'',hh,he,hf⟩ := hd.low_e he
  exact hh.impossible he hf

