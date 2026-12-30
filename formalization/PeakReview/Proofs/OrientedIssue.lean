module

public import PeakReview.Proofs.OrderedIssue

/-! An oriented exit violation has positive trace excess and a large first response. -/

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

structure Concern (d : Pair) (l : ℝ) : Prop extends d.Issue l where
  Z : 1 < d.Z
  excess : 0 < d.τ

theorem Issue.orient (H : d.Issue l) :
    ∃ (d' : Pair) (l' : ℝ), d'.M = d.M ∧ d'.Concern l' := by
  have h₁ : 1 < |d.Z| := lt_of_not_ge fun hz => H.zero.not_ge (H.toGood.zero hz)
  have h₂ : d.c < |d.h+d.f| := by
    by_contra! hn
    apply H.zero.not_ge
    rw [d.bare]
    apply (abs_sub _ _).trans
    rw [abs_mul,add_comm]
    exact add_le_add H.toGood.det₂ (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  have hm : d.rev.M = d.M := by simp [M,Pair.rev]
  rcases lt_abs.mp h₁ with hz|hz <;> rcases lt_abs.mp h₂ with hh|hh
  · exact ⟨d,l,rfl,H,hz,sub_pos.mpr hh⟩
  · exact ⟨d.flip,-l,rfl,H.flip,hz,
      sub_pos.mpr (show d.c < -d.h+-d.f by linarith)⟩
  · exact ⟨d.rev,l,hm,H.rev,show 1 < -d.Z by linarith,sub_pos.mpr hh⟩
  exact ⟨d.rev.flip,-l,hm,H.rev.flip,show 1 < -d.Z by linarith,
    sub_pos.mpr (show d.c < -d.h+-d.f by linarith)⟩

namespace Concern

theorem hot (H : d.Concern l) : d.Hot := ⟨H.toGood,H.excess⟩
theorem zp (H : d.Concern l) : 0 < d.Z := zero_lt_one.trans H.Z

theorem span (H : d.Concern l) : d.Z-1 < |d.t| ∧ |d.t| < d.Z+1 := by
  have h := abs_lt.mp H.close
  rw [abs_of_pos H.zp] at h
  constructor <;> linarith

theorem defect (H : d.Concern l) : 2-|d.L| < d.τ*|d.s| := by
  have h := H.zero
  rw [d.bare] at h
  have hh := h.trans_le (abs_sub _ _)
  rw [abs_mul,abs_of_pos (add_pos H.hot.hp H.hot.fp)] at hh
  unfold τ;linarith

theorem s_ne (H : d.Concern l) : d.s ≠ 0 := by
  intro he
  have h := H.defect
  rw [he,abs_zero,mul_zero] at h
  linarith [H.toGood.det₂]

theorem vol (H : d.Concern l) : 2 < d.U* |d.X| := by
  have h := H.zero
  rw [d.split_g H.hot.bp.ne'] at h
  have hh := h.trans_le (abs_add_le _ _)
  rw [abs_mul,abs_mul] at hh
  linarith [mul_le_mul_of_nonneg_right H.hot.Fx (abs_nonneg d.s),
    mul_le_mul_of_nonneg_right H.hot.B_bound (abs_nonneg d.X)]

theorem U₂ (H : d.Concern l) : d.U < 2 := by unfold U;linarith [H.hot.lt,H.toGood.b₁]

theorem Xlo (H : d.Concern l) : -1-d.E ≤ d.X := by
  have hm := (neg_le_abs (d.m*d.t)).trans ((abs_mul ..).le.trans
    (mul_le_mul H.m H.span.2.le (abs_nonneg _) H.toGood.E₀))
  unfold X
  linarith [mul_le_mul_of_nonneg_right H.hot.hlo.le H.zp.le,(abs_le.mp H.toGood.w₁).1]

theorem Xp (H : d.Concern l) : 0 < d.X := by
  by_contra! h
  have hv := H.vol
  rw [abs_of_nonpos h] at hv
  have hu : d.U ≤ 2*d.b := by unfold U;linarith [H.hot.lt]
  have h₁ := mul_le_mul_of_nonneg_right hu (neg_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_left (H.Xlo) H.b
  unfold E at h₂
  nlinarith [sq_nonneg (1-d.b)]

theorem largeX (H : d.Concern l) : 2 < d.U*d.X := by simpa [abs_of_pos H.Xp] using H.vol

