module

public import PeakReview.Proofs.CriticalBox

/-! A common affine bound in the remaining distance to the upper regressor. -/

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

namespace Critical

variable {M N Y Z U B : ℝ}

theorem Zone.rate (h : Zone p) : p.R ρ ≤ ρ/upper p+7/10*(upper p-p.v) := by
  let Y := upper p
  have hy : 17/5 ≤ Y := h.upper_range.1
  have hp : 0 < Y := by linarith
  have hv : 0 < p.v := h.vp
  have hδ : 0 ≤ Y-p.v := sub_nonneg.mpr h.v_bound
  have hg : p.G ≤ 5/12*(Y-p.v) := by
    unfold Y upper
    linarith only [h.d.before.2.2.1,h.past.2,mul_le_mul_of_nonneg_left h.nlo h.d.G01.1]
  have hh : p.H ≤ 5/12*(Y-p.v) := by
    unfold Y upper
    linarith only [h.d.before.2.2.2,h.past.2,mul_le_mul_of_nonneg_left h.mlo h.d.H01.1]
  have hs : p.s ≤ p.v/3 := by linarith [h.s_hi,h.vlo]
  have hr : p.r ≤ 3/5*(Y-p.v)*p.v := by
    linarith only [h.d.support.2,mul_le_mul_of_nonneg_right hg hv.le,
      mul_le_mul hh hs (s0 p) (show 0 ≤ 5/12*(Y-p.v) by positivity),mul_nonneg hδ hv.le]
  have hq : ρ ≤ ρ/Y*p.v+1/10*(Y-p.v)*p.v := by
    have hb : ρ ≤ 1/10*p.v*Y := by
      linarith only [rho.2,mul_le_mul h.vlo hy (by norm_num) hv.le]
    rw [div_mul_eq_mul_div,div_add' _ _ _ hp.ne',le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hb hδ]
  change (ρ+p.r)/p.v ≤ ρ/Y+7/10*(Y-p.v)
  rw [div_le_iff₀ hv]
  linarith only [hq,hr]

theorem Zone.ratio_small (h : Zone p) : p.R ρ ≤ p.a := by
  have hh : ρ/upper p ≤ 1/4 :=
    (div_le_iff₀ (by linarith [h.upper_range.1] : 0 < upper p)).mpr
      (by linarith [rho.2,h.upper_range.1])
  linarith only [h.rate,h.alo,h.upper_range.2,h.vlo,hh]

theorem Zone.first (h : Zone p) :
    p.W ρ ≤ ρ/upper p*p.s+κ p*upper p+(1-2*p.a)*p.s := by
  have ht := h.fall.min_bound
  have he : 7/10*p.s ≤ κ p := by linarith [h.s_hi,h.k_range.1]
  linarith only [ht,mul_le_mul_of_nonneg_left
    (min_le_left p.s (p.e*p.v/p.a)) h.fall.ratio.1.le,
    mul_le_mul_of_nonneg_right h.new_width h.vp.le,mul_le_mul_of_nonneg_right h.rate (s0 p),
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h.v_bound)]

theorem Zone.second (h : Zone p) :
    p.W ρ ≤ ρ/upper p*p.s+(1-p.a)*p.s+upper p/(2*p.nMag)*(offset p+p.s) := by
  have he := h.fall.older (by linarith [h.alo]) h.np
  have ht : p.R ρ/p.a ≤ 1 := (div_le_one h.ap).mpr h.ratio_small
  rw [max_eq_left (sub_nonpos.mpr ht),zero_mul,add_zero] at he
  have hn : 0 < 2*p.nMag := by have := h.np;positivity
  have hf : 1+p.L-2*p.a*p.m ≤ offset p := by unfold offset;linarith only [h.past.1]
  have hy : 7/10*p.s*(2*p.nMag) ≤ offset p+p.s := by
    linarith only [h.offset_range.1,h.s_hi,mul_le_mul_of_nonneg_left h.nhi (s0 p)]
  have hz : 7/10*(upper p-p.v)*p.s+p.v/(2*p.nMag)*(offset p+p.s) ≤
      upper p/(2*p.nMag)*(offset p+p.s) := by
    rw [div_mul_eq_mul_div p.v,div_mul_eq_mul_div (upper p),add_div' _ _ _ hn.ne',
      div_le_div_iff_of_pos_right hn]
    linarith only [mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h.v_bound)]
  linarith only [he,hz,mul_le_mul_of_nonneg_right h.rate (s0 p),
    mul_le_mul_of_nonneg_left hf (div_nonneg h.vp.le hn.le),reverse_nonneg p,
    mul_nonneg (sub_nonneg.mpr h.d.a1) (s0 p)]

