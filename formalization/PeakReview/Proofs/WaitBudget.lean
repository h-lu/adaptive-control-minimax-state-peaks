module

public import PeakReview.Proofs.ZeroGain

/-! A waiting-test violation forces a positive excess and a projection greater than half its budget. -/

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

structure Excess (d : Pair) (q : ℝ) : Prop extends d.Good where
  qlo : 1/2 ≤ q
  qhi : q ≤ 3/4
  slo : 0 ≤ d.s
  shi : d.s ≤ q
  large : 2+(2-d.U)*q + d.a*d.s < d.g

namespace Excess

theorem mass (H : d.Excess q) : 0 ≤ 2-d.U := by
  unfold U;linarith [H.toGood.a₁,H.toGood.b₁]

theorem bad (H : d.Excess q) : 2+d.c*d.s < d.g := by
  have hh := mul_le_mul_of_nonneg_left H.shi H.mass
  have hl := H.large
  unfold c;unfold U at hh hl;linarith

theorem sp (H : d.Excess q) : 0 < d.s := by
  apply H.slo.lt_of_ne
  intro he
  have ht := H.toGood.trace_le
  have hb := H.bad
  rw [←he,mul_zero] at ht hb
  exact hb.not_ge ht

theorem hot (H : d.Excess q) : d.Hot := by
  have h : d.c*d.s < (d.h+d.f)*d.s := by linarith [H.bad,H.toGood.trace_le]
  exact ⟨H.toGood,sub_pos.mpr (lt_of_mul_lt_mul_right h H.slo)⟩

theorem strong (H : d.Excess q) : (2-d.U)*(q-d.s) < d.τ*d.s := by
  have hh := H.large
  unfold U at hh
  unfold τ c U
  linarith [H.toGood.trace_le]

theorem half (H : d.Excess q) : q < 2*d.s := by
  have h₁ : d.τ ≤ 2-d.U := by unfold U;linarith [H.hot.τ_le,H.toGood.b₁]
  have h₂ := mul_le_mul_of_nonneg_right h₁ H.slo
  linarith [lt_of_mul_lt_mul_left (H.strong.trans_le h₂) H.mass]

theorem Xneg (H : d.Excess q) (hx : |d.X| ≤ 1+q/2) : d.X < 0 := by
  by_contra! hn
  have hh := H.hot
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp H.m).1 (mul_nonneg H.a hh.Alo)
  have hA := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right H.a hh.Ahi.le) H.toGood.E₀
  have hd : d.h-d.f ≤ d.b-2*d.a := by
    have hf := hh.flo
    unfold E at hf
    linarith [(abs_le.mp H.h).2]
  have hb : d.Bx ≤ 9/8 := by
    unfold Bx
    unfold E at hm hA
    nlinarith [mul_le_of_le_one_right H.b (abs_le.mp H.e).2,mul_le_mul_of_nonneg_left hd H.a,
      H.toGood.b₁,sq_nonneg (d.a-1/4)]
  have hg := H.bad
  rw [d.split_g hh.bp.ne'] at hg
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hh.Fx).2 H.slo,
    mul_le_mul hb ((abs_le.mp hx).2.trans (show 1+q/2 ≤ 11/8 by linarith [H.qhi])) hn
      (show (0:ℝ) ≤ 9/8 by norm_num)]

