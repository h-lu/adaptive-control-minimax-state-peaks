module

public import PeakReview.Proofs.PairHot

/-! Both disturbance endpoints in the zero-gain estimate. -/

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

namespace Hot

theorem bQ (H : d.Hot) : d.b*d.Q₀ ≤ d.b*(d.c-d.f)+d.a*d.E := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp H.m).1 H.a
  unfold Q₀ F
  linarith [congrArg (fun r => r*d.m) H.Ab]

theorem bP (H : d.Hot) : d.b*|d.P₀| ≤ d.b+d.a*(d.c-d.h) := by
  apply (mul_le_mul_of_nonneg_left H.P_bound H.b).trans
  rw [mul_add,mul_one,←mul_assoc,mul_comm d.b d.A,H.Ab]

theorem zero₀ (H : d.Hot) : d.τ*d.U+d.b*d.Q₀+d.b*|d.P₀| ≤ 2 := by
  have hv : d.E+d.a ≤ d.c-d.h := by
    unfold E c;linarith [(abs_le.mp H.h).2]
  have hh := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr H.lt.le)
  have ht := mul_le_mul_of_nonneg_left H.τ_le H.a
  have hw := mul_nonneg (sub_nonneg.mpr H.toGood.a₁) (sub_nonneg.mpr H.toGood.b₁)
  have hq := H.bQ
  have hp := H.bP
  unfold τ U
  unfold τ at ht
  unfold E at hh hq
  unfold c at hh hq hp ht ⊢
  linarith

theorem coeff₁ (H : d.Hot) : |d.P₀*d.m-d.Q₀*d.f| ≤
    (1+d.A*d.τ)*d.E + d.f*(d.c-d.f) := by
  have he : d.P₀*d.m-d.Q₀*d.f = (d.e+d.A*d.τ)*d.m - d.f*(d.c-d.f) := by
    unfold P₀ Q₀ F τ
    ring
  have hh : |d.e+d.A*d.τ| ≤ 1+d.A*d.τ := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg H.Alo H.excess.le)]
    exact add_le_add_left H.e _
  have hp : 0 ≤ d.f*(d.c-d.f) :=
    mul_nonneg H.fp.le (sub_nonneg.mpr ((abs_le.mp H.f).2.trans H.toGood.c₀))
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hp,abs_mul]
  exact add_le_add_left (mul_le_mul hh H.m (abs_nonneg _)
    (le_trans (abs_nonneg _) hh)) _

theorem zero₁ (H : d.Hot) : d.τ*d.U+d.b*d.Q₀+|d.P₀*d.m-d.Q₀*d.f| ≤ 2 := by
  have h₁ : (d.f+d.b)*(d.c-d.f) ≤ 1 := by
    unfold c;nlinarith [sq_nonneg (d.f+d.b-1)]
  have h₂ : d.U+d.A*d.E ≤ 1+d.a := by
    have he := mul_le_of_le_one_left H.toGood.E₀ H.Ahi.le
    unfold E at he;unfold U E;linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ H.excess.le
  have h₄ := mul_le_mul_of_nonneg_right H.τ_le (show 0 ≤ 1+d.a by linarith [H.a])
  have hh := H.coeff₁
  have hq := H.bQ
  unfold E at hh hq h₃
  linarith [sq_nonneg d.a]

