module

public import PeakReview.Proofs.PairDet

/-! Consequences of a positive trace excess with the ambiguous row first. -/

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

theorem balance_eq (d : Pair) (hb : d.b ≠ 0) : d.A*d.b = d.a := div_mul_cancel₀ _ hb

theorem split_g (d : Pair) (hb : d.b ≠ 0) : d.g = d.Bx*d.X+d.F*d.s := by
  unfold g Bx F s
  linear_combination -d.m*d.Y*d.balance_eq hb

theorem expand_B (d : Pair) (hb : d.b ≠ 0) : d.Bx = d.b*(d.P₀+d.A*d.Q₀) := by
  unfold Bx P₀ Q₀ F
  linear_combination -(d.h-d.f-d.A*d.m)*d.balance_eq hb

theorem expand_g (d : Pair) (hb : d.b ≠ 0) :
    d.g-d.c*d.s = d.τ*d.Bx*d.Z + (d.P₀*d.m-d.Q₀*d.f)*d.r + d.b*d.P₀*d.w-d.b*d.Q₀*d.y := by
  rw [d.split_g hb,d.expand_B hb]
  unfold τ P₀ Q₀ F s X Y r
  rw [←d.balance_eq hb];ring

structure Hot (d : Pair) : Prop extends d.Good where
  excess : 0 < d.τ

namespace Hot

theorem τ_le (H : d.Hot) : d.τ ≤ d.b-d.a := by
  unfold τ c
  linarith [(abs_le.mp H.h).2,(abs_le.mp H.f).2]

theorem lt (H : d.Hot) : d.a < d.b := sub_pos.mp (H.excess.trans_le H.τ_le)
theorem bp (H : d.Hot) : 0 < d.b := H.a.trans_lt H.lt
theorem Alo (H : d.Hot) : 0 ≤ d.A := div_nonneg H.a H.bp.le
theorem Ahi (H : d.Hot) : d.A < 1 := (div_lt_one H.bp).mpr H.lt
theorem Ab (H : d.Hot) : d.A*d.b = d.a := d.balance_eq H.bp.ne'

theorem hlo (H : d.Hot) : d.E < d.h := by
  have hh := H.excess
  unfold τ c at hh
  unfold E;linarith [(abs_le.mp H.f).2]

theorem flo (H : d.Hot) : d.E+d.a < d.f := by
  have hh := H.excess
  unfold τ c at hh
  unfold E;linarith [(abs_le.mp H.h).2]

theorem hp (H : d.Hot) : 0 < d.h := H.toGood.E₀.trans_lt H.hlo
theorem fp (H : d.Hot) : 0 < d.f := (add_nonneg H.toGood.E₀ H.a).trans_lt H.flo

theorem diff (H : d.Hot) : |d.h-d.f| ≤ d.b := by
  have h₁ := H.hlo
  have h₂ := H.flo
  unfold E at h₁ h₂
  rw [abs_le];constructor <;> linarith [H.a,(abs_le.mp H.h).2,(abs_le.mp H.f).2]

theorem Fx (H : d.Hot) : |d.F| ≤ d.c := by
  unfold F
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg H.Alo]
  have hh := (mul_le_of_le_one_left (abs_nonneg d.m) H.Ahi.le).trans H.m
  unfold E at hh;unfold c;linarith [H.f]

theorem Qlo (H : d.Hot) : 0 ≤ d.Q₀ := sub_nonneg.mpr (abs_le.mp H.Fx).2

theorem B_bound (H : d.Hot) : |d.Bx| ≤ d.U := by
  unfold Bx
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg H.a,abs_of_nonneg H.b,abs_of_nonneg H.Alo]
  have hh := (mul_le_of_le_one_left (abs_nonneg d.m) H.Ahi.le).trans H.m
  have hu := mul_le_mul_of_nonneg_left hh H.a
  unfold E at hu
  unfold U
  linarith [mul_le_of_le_one_right H.b H.e,mul_le_mul_of_nonneg_left H.diff H.a]

theorem P_bound (H : d.Hot) : |d.P₀| ≤ 1+d.A*(d.c-d.h) := by
  have hh := H.toGood.c₀
  unfold P₀
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg H.Alo,abs_of_nonneg (by linarith [(abs_le.mp H.toGood.h₁).2] : 0 ≤ d.c-d.h)]
  exact add_le_add_left H.e _

theorem vhi (H : d.Hot) : d.c-d.h ≤ 1 := by
  have h := H.hlo;unfold E at h;unfold c;linarith

