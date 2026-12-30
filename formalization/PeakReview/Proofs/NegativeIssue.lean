module

public import PeakReview.Proofs.RangeBounds

/-! Signs of both disturbance coefficients and the determinant deficit for a negative projection. -/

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

def μ (d : Pair) := -d.s
def K (d : Pair) := 2-d.L
def W (d : Pair) := 1-d.ρ
def ω (d : Pair) := d.W-d.w
def C₀ (d : Pair) := 2*d.a*d.b+1-d.a+d.h*d.f
def R (d : Pair) := -d.Y

structure Negative (d : Pair) (l : ℝ) : Prop extends d.Concern l where
  neg : d.s < 0

namespace Negative

theorem μp (H : d.Negative l) : 0 < d.μ := neg_pos.mpr H.neg
theorem μle (H : d.Negative l) : d.μ ≤ 1/2 := (neg_le_abs _).trans H.shalf
theorem Kn (H : d.Negative l) : 0 ≤ d.K := sub_nonneg.mpr (abs_le.mp H.toGood.det₂).2
theorem Wn (H : d.Negative l) : 0 ≤ d.W := sub_nonneg.mpr H.toGood.r₁
theorem Wle (d : Pair) : d.W ≤ 1 := sub_le_self _ (abs_nonneg _)
theorem ωn (H : d.Negative l) : 0 ≤ d.ω := sub_nonneg.mpr (abs_le.mp H.w).2
theorem mass (_H : d.Negative l) : d.b*d.R = d.a*d.X+d.μ := by
  unfold R μ s
  ring

theorem Rp (H : d.Negative l) : 0 < d.R :=
  pos_of_mul_pos_right (H.mass.symm ▸ add_pos_of_nonneg_of_pos
    (mul_nonneg H.a H.Xp.le) H.μp) H.b

theorem ratios (H : d.Negative l) : d.agree :=
  mul_pos (div_pos H.Xp H.zp) (div_pos_of_neg_of_neg (neg_pos.mp H.Rp) H.opposite)

theorem lp (H : d.Negative l) : 0 ≤ l := by
  rcases lt_or_ge 2 d.M with h|h
  · exact (H.high h).2.ge
  exact nonneg_of_mul_nonneg_left (H.same h H.ratios) (div_pos H.Xp H.zp)

theorem deficit (H : d.Negative l) : d.K < (d.τ-l)*d.μ := by
  have hf := H.fail
  rw [identity,abs_of_neg H.neg] at hf
  have hh := H.excess
  unfold K τ μ
  unfold τ at hh
  rcases lt_abs.mp hf with h|h
  · have hs : 0 ≤ d.h+d.f-l := by linarith [H.toGood.c₀,(abs_le.mp H.lam).2]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs H.neg.le,
      mul_neg_of_pos_of_neg (zero_lt_one.trans_le H.toGood.c₀) H.neg,(abs_le.mp H.toGood.det₂).1]
  linarith

theorem lam_lt (H : d.Negative l) : l < d.τ :=
  sub_pos.mp (pos_of_mul_pos_left (H.Kn.trans_lt H.deficit) H.μp.le)

theorem small (H : d.Negative l) : d.K < (d.b-d.a)*d.μ :=
  H.deficit.trans_le (mul_le_mul_of_nonneg_right
    ((sub_le_self _ H.lp).trans H.hot.τ_le) H.μp.le)

theorem Kμ (H : d.Negative l) : d.K < d.μ :=
  H.small.trans_le (mul_le_of_le_one_left H.μp.le ((sub_le_self _ H.a).trans H.toGood.b₁))

theorem m_bound (H : d.Negative l) : d.A*d.m < d.h := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp H.m).2 H.hot.Alo
  exact (hh.trans (mul_le_of_le_one_left H.toGood.E₀ H.hot.Ahi.le)).trans_lt H.hot.hlo

theorem first_coeff (H : d.Negative l) : 0 < d.a*d.f-d.b*d.e := by
  have h := (H.zero_sign.resolve_left (fun hh => H.neg.not_ge hh.1.le)).2.2
  unfold Bx at h
  linarith [mul_le_mul_of_nonneg_left H.m_bound.le H.a]

theorem second_coeff (H : d.Negative l) : 0 < d.b*d.h-d.a*d.m := by
  have hh := mul_lt_mul_of_pos_left H.m_bound H.hot.bp
  rw [←mul_assoc,mul_comm d.b d.A,H.hot.Ab] at hh
  exact sub_pos.mpr hh

