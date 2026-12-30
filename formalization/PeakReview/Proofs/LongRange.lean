module

public import PeakReview.Proofs.OppositeInput

/-! In the long range the maximum of the two weighted regressor magnitudes is at most one. -/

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

theorem rT (d : Pair) : d.r = d.a*d.Z-d.b*d.T := by unfold r T;ring

namespace Concern

theorem zmax (H : d.Concern l) : d.Z ≤ d.M := H.max_eq ▸ le_max_left _ _
theorem tmax (H : d.Concern l) : d.T ≤ d.M := H.max_eq ▸ le_max_right _ _
theorem sum_max (H : d.Concern l) : d.M < d.Z+d.T-1 ∨ d.M = d.Z := by
  rcases le_total d.Z d.T with h|h
  · rw [H.max_eq,max_eq_right h];exact .inl (by linarith [H.Z])
  exact .inr (H.max_eq.trans (max_eq_left h))

theorem J_bounds (H : d.Concern l) : d.a*d.M ≤ d.J ∧ d.J ≤ d.b*d.M := by
  have h₁ := mul_le_mul_of_nonneg_right H.hot.lt.le H.Tp.le
  have h₂ := mul_le_mul_of_nonneg_right H.hot.lt.le H.zp.le
  unfold J
  rw [H.max_eq,mul_max_of_nonneg _ _ H.a,mul_max_of_nonneg _ _ H.b]
  exact ⟨max_le_max le_rfl h₁,max_le_max h₂ le_rfl⟩

theorem projection (H : d.Concern l) : d.b* |d.Y| ≤ d.a*d.X+1/d.M := by
  have hh := abs_sub d.s (d.a*d.X)
  rw [show d.s-d.a*d.X = d.b*d.Y by rw [s,add_sub_cancel_left],abs_mul,abs_mul,
    abs_of_nonneg H.b,abs_of_nonneg H.a,abs_of_pos H.Xp] at hh
  linarith [H.sm]

theorem long_gap (H : d.Concern l) (hm : 2 < d.M) (hj : 1 < d.J) :
    (d.b-d.a)+2*d.a*((1/d.M)*d.J-1/d.M) < (1/d.M)^2 := by
  have hx := H.ceiling
  have h := (H.high hm).1
  rw [abs_of_pos H.zp,abs_of_neg H.opposite,abs_of_pos H.Xp] at h
  have hy : d.Z+d.T-1 < |d.Y| := (lt_max_iff.mp h).resolve_left
    (by change ¬d.Z+d.T-1 < d.X;linarith)
  have hmin : d.M ≤ d.Z+d.T-1 := by
    rcases H.sum_max with h|h
    · exact h.le
    linarith [H.range.1]
  have hh : (d.b-d.a)*d.M+2*d.a*(d.J-1) < 1/d.M := by
    linarith [H.projection,mul_lt_mul_of_pos_left hy H.hot.bp,mul_le_mul_of_nonneg_left hx H.a,
      mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr H.hot.lt.le)]
  have hz := zero_lt_one.trans H.large
  have hf := mul_lt_mul_of_pos_left hh (one_div_pos.mpr hz)
  have hq := congrArg (fun x => x*(d.b-d.a)) (one_div_mul_cancel hz.ne')
  linarith

theorem long_loss (H : d.Concern l) (hm : 2 < d.M) (hj : 1 < d.J) :
    (1/d.M)^2*(1/d.M) ≤ 2-|d.L| ∧ d.b-d.a < (1/d.M)^2 := by
  let p := 1/d.M
  have hz := zero_lt_one.trans H.large
  have hp : 0 < p := one_div_pos.mpr hz
  have hp' : p < 1/2 := one_div_lt_one_div_of_lt zero_lt_two hm
  have hb : p < d.b := (div_lt_iff₀ hz).mpr (hj.trans_le H.J_bounds.2)
  have hh := H.long_gap hm hj
  have hd : d.b-d.a < p^2 := lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two H.a)
      (sub_nonneg.mpr (le_mul_of_one_le_right hp.le hj.le)))) hh
  have ha : p/2 ≤ d.a := by nlinarith
  have hJ : d.a ≤ p*d.J := by
    rw [show p*d.J = d.J/d.M by unfold p;ring]
    exact (le_div_iff₀ hz).mpr H.J_bounds.1
  have hb' : d.b ≤ 3/4 := by
    change d.b-d.a+2*d.a*(p*d.J-p) < p^2 at hh
    nlinarith [H.a,mul_le_mul_of_nonneg_left hJ H.a,
      mul_le_mul_of_nonneg_left hp'.le H.a,sq_nonneg (d.a-1/2)]
  have h₁ : p^2 ≤ 2*d.a*d.b := by nlinarith [mul_le_mul ha hb.le hp.le H.a]
  have h₂ : p^2*p ≤ 2*(1-d.a)*(1-d.b) := by
    have h₃ := H.hot.lt
    nlinarith [mul_le_mul (mul_self_le_mul_self hp.le hp'.le) hp'.le hp.le (by norm_num),
      mul_le_mul (show 1/4 ≤ 1-d.a by linarith) (show 1/4 ≤ 1-d.b by linarith)
        (by norm_num) (by linarith)]
  refine ⟨?_,hd⟩
  change p^2*p ≤ _
  have h₄ : p^2*p ≤ 2*d.a*d.b := (mul_le_of_le_one_right (sq_nonneg _) (by linarith : p ≤ 1)).trans h₁
  linarith [H.toGood.loss,mul_le_mul_of_nonneg_right h₄ (abs_nonneg d.r),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr H.toGood.r₁)]

