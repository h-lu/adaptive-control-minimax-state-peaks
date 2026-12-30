module

public import PeakReview.Proofs.TapeBounds

/-! A scalar comparison for the coordinate radius induction, including both sides of the kink. -/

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

theorem phi_pos (h : 0 ≤ a) : 0 < phi a := by unfold phi;positivity

theorem phi_le {u x : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) (ht : x ≤ 3) :
    1+(x-u)*phi u ≤ phi x := by
  unfold phi
  rcases le_or_gt u 1 with h|h
  · rw [max_eq_left (by linarith : u-1 ≤ 0)]
    rcases le_total x 1 with h'|h'
    · rw [max_eq_left (by linarith : x-1 ≤ 0)];nlinarith
    rw [max_eq_right (by linarith : 0 ≤ x-1)]
    nlinarith [sq_nonneg (x-1-2*u)]
  rw [max_eq_right (by linarith : 0 ≤ u-1),max_eq_right (by linarith : 0 ≤ x-1)]
  have hb : (x-u)*(u-1)^2 ≤ (2*u+1-x)^2 := by
    have hh : (2*(u-1))^2 ≤ (2*u+1-x)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith [mul_le_mul_of_nonneg_right (show x-u ≤ 4 by linarith) (sq_nonneg (u-1))]
  linarith

theorem phi_step (hD : 0 < D) (hD' : D ≤ 4/3)
    (ha : 0 ≤ a) (ha' : a ≤ f) (hf : f ≤ 1)
    (hb : 1/2 ≤ b) (hb' : b ≤ e) (he : e ≤ 1)
    (hs : s ≤ phi (D*decay f e)) :
    1+(D*decay a b-D*decay f e)*s ≤ phi (D*decay a b) := by
  have hb₀ : 0 < b := by linarith
  have hp := mul_nonneg hD.le (decay_nonneg hf he (hb₀.trans_le hb'))
  have hm := mul_le_mul_of_nonneg_left (decay_mono ha' hb' hb₀) hD.le
  have ht : D*decay a b ≤ 3 := by
    linarith [mul_le_mul_of_nonneg_left (decay_le_two ha hb) hD.le]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hm)) _).trans
    (phi_le hp hm ht)

theorem Prefix.aux (h : Prefix T k) (hl : l ≤ k+1) (i)
    (he : 1/2 ≤ T.radAt l i (other i)) :
    |T.x l i| ≤ phi (T.D*decay (T.radAt l i i) (T.radAt l i (other i))) := by
  induction l with
  | zero =>
    rw [h.zero,Pi.zero_apply,abs_zero]
    exact (phi_pos (mul_nonneg h.pos.le (decay_nonneg (h.width hl _ _).2 (h.width hl _ _).2
      (by linarith)))).le
  | succ l ih =>
    have hb := h.band (Nat.le_of_succ_le_succ hl)
    have hlo : l ≤ k+1 := by omega
    have he' : T.radAt (l+1) i (other i) ≤ T.radAt l i (other i) := hb.anti _ _
    exact (hb.decay i he).trans (phi_step h.pos h.maxD (h.width hl _ _).1 (hb.anti _ _)
      (h.width hlo _ _).2 he he' (h.width hlo _ _).2 (ih hlo (he.trans he')))

