module

public import PeakReview.Proofs.SaturateFirst

/-! Moving to the lower row endpoints cannot cross the zero-projection barrier. -/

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

theorem move_lower {d : Pair} {slope v : ℝ} {f : ℝ → Pair} (hs : 0 < d.s) (hp : 0 < slope)
    (he : ∀ u, (f u).s = d.s+u*slope)
    (hh : ∀ u, v ≤ u → u ≤ 0 → (f u).Good ∧ 2 < (f u).payoff) : 0 < (f v).s := by
  by_contra! hn
  rw [he] at hn
  let u := -d.s/slope
  obtain ⟨h,h'⟩ := hh u ((le_div_iff₀ hp).mpr (by linarith))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  exact h.s_zero h' (by rw [he,div_mul_cancel₀ _ hp.ne',add_neg_cancel])

namespace Saturated

theorem low_h (H : d.Saturated) (hx : d.X < -d.Z) :
    ∃ d : Pair, d.Saturated ∧ d.h = -(1-d.a) := by
  let v := -(1-d.a)-d.h
  have hv : v ≤ 0 := sub_nonpos.mpr (abs_le.mp H.h).1
  have hz := zero_lt_one.trans_le H.Z
  have hh (u) (h : v ≤ u) (hu : u ≤ 0) : (d.moveH u).Good ∧ 2 < (d.moveH u).payoff := by
    refine ⟨H.toGood.h_change ?_,H.h_down hx hu⟩
    unfold v at h
    exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp H.h).2]⟩
  obtain ⟨h,h'⟩ := hh v le_rfl hv
  refine ⟨_,⟨h,H.a_pos,H.order,H.Z,H.t,?_,?_,h'⟩,?_⟩
  · rw [h_X]
    change _ ≤ -d.Z
    linarith [mul_nonpos_of_nonpos_of_nonneg hv hz.le]
  · exact move_lower (f := d.moveH) H.s (mul_pos H.a_pos hz)
      (fun u => by rw [h_s,mul_assoc]) hh
  change d.h+v = -(1-d.a)
  unfold v;ring

theorem deriv_e (H : d.Saturated) :
    d.b*d.X+d.Z*(d.a*d.m+d.b*(d.f+1-d.c)) ≤ 0 := by
  have hh : d.a*d.m+d.b*(d.f+1-d.c) ≤ d.b := by
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp H.m).2 H.a
    have ha := mul_le_mul_of_nonneg_right H.order H.toGood.E₀
    unfold E at hm ha
    unfold c
    linarith [mul_le_of_le_one_right H.b (abs_le.mp H.f).2]
  linarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans H.Z),
    mul_le_mul_of_nonneg_left H.X H.b]

theorem low_e (H : d.Saturated) (h₀ : d.h = -(1-d.a)) :
    ∃ d : Pair, d.Saturated ∧ d.h = -(1-d.a) ∧ d.e = -1 := by
  let v := -1-d.e
  have hv : v ≤ 0 := sub_nonpos.mpr (abs_le.mp H.e).1
  have hh (u) (h : v ≤ u) (hu : u ≤ 0) : (d.moveE u).Good ∧ 2 < (d.moveE u).payoff := by
    refine ⟨H.toGood.e_change ?_,?_⟩
    · unfold v at h
      exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp H.e).2]⟩
    rw [e_expand]
    exact H.large.trans_le (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hu H.deriv_e))
  obtain ⟨h,h'⟩ := hh v le_rfl hv
  refine ⟨_,⟨h,H.a_pos,H.order,H.Z,H.t,H.X,?_,h'⟩,h₀,?_⟩
  · exact move_lower (f := d.moveE) H.s (mul_pos (H.a_pos.trans_le H.order)
      (zero_lt_one.trans_le H.Z)) (fun u => by rw [e_s,mul_assoc]) hh
  change d.e+v = -1
  unfold v;ring

