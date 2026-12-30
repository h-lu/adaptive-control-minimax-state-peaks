module

public import PeakReview.Proofs.LowReject
public import PeakReview.Proofs.SecondSupport

/-! At a violating correction leaf the response has the required orientation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace Low

variable {B : Box}

theorem Correction.positive (hc : Correction B) :
    (0:ℝ) < B.m ∧ (0:ℝ) < B.n ∧ (0:ℝ) < B.s ∧ (0:ℝ) < B.t := by
  obtain ⟨hm,hs⟩ := lt_min_iff.mp hc.mp
  exact ⟨Rat.cast_pos.mpr hm,Rat.cast_pos.mpr hc.np,Rat.cast_pos.mpr hs,
    Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hc.high)⟩

theorem Live.direction (h : Live B p) (hc : Correction B) :
    0 < p.z p.i*p.z p.j*firstM p*secondN p := by
  obtain ⟨hm,hn,hs,_⟩ := hc.positive
  have h₁ : 0 < |p.z p.i| := hs.trans_le h.s_lower
  have h₂ : 0 < |p.z p.j| := h.fall.vpos
  have h₃ : 0 < |firstM p| := hm.trans_le h.mrange.1
  have h₄ : 0 < |secondN p| := hn.trans_le h.nrange.1
  have hz : p.z p.i*p.z p.j*firstM p*secondN p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_pos.mp h₁) (abs_pos.mp h₂))
      (abs_pos.mp h₃)) (abs_pos.mp h₄)
  refine lt_of_le_of_ne (le_of_not_gt ?_) hz.symm
  intro he
  have hg : reverseGain p = (2*p.a-1)*p.s := by
    rw [reverseGain,ite_eq_left]
    exact ⟨h.half,by rw [mul_right_comm];exact he⟩
  have hb := h.slab_bound hc.np
  rw [hg] at hb
  have hx := real_le hc.signs
  push_cast at hx
  have hp := mul_le_mul (sub_le_sub (mul_le_mul_of_nonneg_left h.arange.1
    (by norm_num : (0:ℝ) ≤ 2)) (le_refl 1)) h.s_lower h.s_nonneg (by linarith [h.half])
  linarith only [hx,hp,hb,h.violation]

theorem Live.tilt (h : Live B p) (hc : Correction B) : p.nMag*p.s ≤ p.m*p.v := by
  have hm := real_le hc.slope
  push_cast at hm
  rw [mul_comm]
  exact (mul_le_mul h.s_bound h.nrange.2 (n0 p) ((s0 p).trans h.s_bound)).trans
    (hm.trans (mul_le_mul h.mrange.1 h.t_lower hc.positive.2.2.2.le (m0 p)))

theorem Live.thin (h : Live B p) (hc : Correction B) : max p.G p.H ≤ 4/25 := by
  have he := real_le hc.widths
  push_cast at he
  obtain ⟨hm,hn,_⟩ := hc.positive
  refine max_le (le_of_mul_le_mul_right ?_ hn) (le_of_mul_le_mul_right ?_ hm)
  · linarith only [h.other_widths.1,he,min_le_right (B.m:ℝ) B.n]
  linarith only [h.other_widths.2,he,min_le_left (B.m:ℝ) B.n]

theorem Live.orient (h : Live B p) (hc : Correction B) :
    oriented p.D p.pre p.z (p.radAt p.t) p.i :=
  ⟨h.direction hc,h.s_bound.trans (by simpa using real_le hc.small),
    (show 3 ≤ (B.t:ℝ) by simpa using real_le hc.high).trans h.t_lower,
    h.t_bound.trans (by simpa using real_le hc.top),h.tilt hc,h.thin hc⟩

