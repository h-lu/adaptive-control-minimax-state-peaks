module

public import PeakReview.Proofs.Unclipped

/-! Orient a strict clipped-ratio violation, retaining its sign and its half-unit budget. -/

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

structure Crosses (d : Pair) (first : Bool) : Prop extends d.Generic first where
  hot : 0 < d.excessAt first

namespace Crosses

theorem zp (H : d.Crosses first) : 0 < d.Z := zero_lt_one.trans_le H.Z

theorem angle (H : d.Crosses first) : d.X/d.Z < 1 := by
  by_contra! hn
  have h := H.hot
  rw [excessAt,clip,min_eq_left hn,max_eq_right (by norm_num)] at h
  linarith [H.legal.trace]

theorem saturated (H : d.Crosses first) (hab : d.a ≤ d.b) :
    d.X < -d.Z ∧ clip (d.X/d.Z) = -1 := by
  have h : d.X/d.Z < -1 := by
    by_contra! hn
    have h₁ : |d.X/d.Z| ≤ 1 := abs_le.mpr ⟨hn,H.angle.le⟩
    apply H.fail
    rw [clip,min_eq_right H.angle.le,max_eq_right hn]
    exact H.legal.unclipped H.b.1 hab (div_mul_cancel₀ _ H.zp.ne') h₁
  exact ⟨by simpa using (div_lt_iff₀ H.zp).mp h,
    by rw [clip,min_eq_right H.angle.le,max_eq_left h.le]⟩

theorem slope (H : d.Crosses first) : 0 < d.h+d.f-clip (d.X/d.Z) := by
  have h := H.hot
  unfold excessAt at h
  linarith [H.legal.cost]

theorem signs (H : d.Crosses first) :
    (0 < d.s ∧ 2+d.L < d.excessAt first*d.s) ∨
    (d.s < 0 ∧ 2-d.L < d.excessAt first*(-d.s)) := by
  have h := lt_of_not_ge H.fail
  rw [d.identity] at h
  obtain ⟨hl,hu⟩ := abs_le.mp H.legal.det₂
  rcases le_or_gt 0 d.s with hs|hs
  · rw [abs_of_nonneg hs] at h
    have h₁ := mul_nonneg H.slope.le hs
    have h₂ := mul_nonneg (zero_le_one.trans H.legal.cost) hs
    have hh : 2+d.L < d.excessAt first*d.s := by
      unfold excessAt
      rcases lt_abs.mp h with h|h <;> linarith
    exact .inl ⟨pos_of_mul_pos_right (by linarith : 0 < d.excessAt first*d.s) H.hot.le,hh⟩
  rw [abs_of_neg hs] at h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos H.slope.le hs.le
  have h₂ := mul_nonneg (zero_le_one.trans H.legal.cost) (neg_pos.mpr hs).le
  refine .inr ⟨hs,?_⟩
  unfold excessAt
  rcases lt_abs.mp h with h|h <;> linarith

theorem pos_gap (H : d.Crosses first) (hs : 0 < d.s) : 2+d.L < d.excessAt first/2 := by
  have h := (H.signs.resolve_right (fun hh => hs.not_ge hh.1.le)).2
  linarith [mul_le_mul_of_nonneg_left ((abs_le.mp H.s).2) H.hot.le]

theorem neg_gap (H : d.Crosses first) (hs : d.s < 0) : 2-d.L < d.excessAt first/2 := by
  have h := (H.signs.resolve_left (fun hh => hs.not_ge hh.1.le)).2
  linarith [mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) H.s) H.hot.le]

