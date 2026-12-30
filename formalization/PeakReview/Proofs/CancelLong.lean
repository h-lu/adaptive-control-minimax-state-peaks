module

public import PeakReview.Proofs.LongEnvelope

/-! The weight 1−|r| cancels the free off-diagonal term at the disturbance endpoints. -/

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

def p (d : Pair) := 1/d.Z
def k (d : Pair) := d.T/d.Z

def trial (d : Pair) :=
  (d.h*d.f-d.m*d.e)*d.r+d.W*d.f*d.r*d.p+
  (d.b+d.W*d.a)*d.h-d.a*d.m*(1+d.W*d.k)+
  d.W*d.p*(d.a*d.W+d.b+d.p)+(d.b-d.a)*d.p

namespace Negative

theorem pp (H : d.Negative l) : 0 < d.p := one_div_pos.mpr H.zp
theorem phalf (H : d.Negative l) : d.p ≤ 1/2 :=
  one_div_le_one_div_of_le zero_lt_two (H.long.le.trans H.max_Z.le)
theorem kp (H : d.Negative l) : 0 ≤ d.k := div_nonneg H.Tp.le H.zp.le
theorem kle (H : d.Negative l) : d.k ≤ 1 := (div_le_one H.zp).mpr H.dominant.le
theorem μp' (H : d.Negative l) : d.μ ≤ d.p := by
  have h := H.sm;rw [H.max_Z] at h;exact (neg_le_abs _).trans h

theorem a_half (H : d.Negative l) : d.a ≤ 1/2 := by
  have h := H.toConcern.long H.long
  exact le_trans ((le_div_iff₀ H.zp).mpr ((le_max_left _ _).trans h)) H.phalf

theorem r_cap (H : d.Negative l) : d.r ≤ 2*d.a-d.b := by
  have hh : 2 ≤ d.Z := H.long.le.trans H.max_Z.le
  linarith [H.weighted,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr H.hot.lt.le)]

theorem rho_half (H : d.Negative l) : d.ρ ≤ 1/2 := by
  rcases lt_or_ge d.r 0 with hr|hr
  · exact (H.rho hr).trans (H.Kμ.le.trans H.μle)
  rw [ρ,abs_of_nonneg hr]
  exact H.r_le.trans H.a_half

theorem p_s (H : d.Negative l) :
    d.p*d.s = d.a*(d.h-d.m*d.k+d.p*d.w)+d.b*(d.e-d.f*d.k+d.p*d.y) := by
  unfold p s X Y k T
  have h := H.zp
  field_simp
  ring

theorem p_r (H : d.Negative l) : d.a-d.b*d.k = d.r*d.p := by
  rw [rT,k,p]
  have h := H.zp
  field_simp

theorem cancel (H : d.Negative l) : 2 < d.trial := by
  have hl : 2 < d.L+(d.b-d.a)*d.p := by
    have h := H.small
    unfold K at h
    linarith [mul_le_mul_of_nonneg_left H.μp' (sub_nonneg.mpr H.hot.lt.le)]
  have hh : 2 < d.L+(d.b-d.a)*d.p+d.W*(d.p*d.s+d.p^2) := by
    apply hl.trans_le (le_add_of_nonneg_right (mul_nonneg H.Wn ?_))
    have h := H.μp'
    unfold μ at h
    linarith [mul_le_mul_of_nonneg_left h H.pp.le]
  apply hh.trans_le
  have h₁ := mul_nonneg (add_nonneg H.first_coeff.le
    (mul_nonneg (mul_nonneg H.Wn H.pp.le) H.a)) H.ωn
  have h₂ := mul_nonneg (add_nonneg H.second_coeff.le
    (mul_nonneg (mul_nonneg H.Wn H.pp.le) H.b)) (sub_nonneg.mpr (abs_le.mp H.y).2)
  rw [H.p_s,trial,L]
  unfold ω at h₁
  linear_combination h₁ + h₂ + d.W*d.f*H.p_r

