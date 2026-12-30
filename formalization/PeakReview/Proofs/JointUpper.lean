module

public import PeakReview.Proofs.LargeBudget

/-! A single upper constant in all three closed ranges of Theorem 6.2. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Joint

open Real

def upper : ℝ := 4 + 2*exp 1

theorem upper_pos : 0 < upper := by unfold upper; positivity

variable {a g : ℝ}

theorem logsmall (ha : 0 ≤ a) (hp : a ≤ 1) (hl : 1+a ≤ g)
    (hu : g ≤ 1 + a * (2 * exp (a^2))) :
    a / 2 ≤ log g ∧ log g ≤ upper * a := by
  constructor
  · apply le_trans _ (log_le_log (by positivity) hl)
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  · apply le_trans (log_le_sub_one_of_pos (by linarith : 0 < g))
    have hb : exp (a^2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith)
    unfold upper
    nlinarith [mul_le_mul_of_nonneg_left hb ha]

theorem logmid (ha : 1 ≤ a) (hl : 1+a ≤ g) (hu : g ≤ 1 + a * (2 * exp (a^2))) :
    log g ≤ upper * a^2 := by
  have h : 1 ≤ a^2 := one_le_pow₀ ha
  have hp : 1 ≤ a * exp (a^2) :=
    one_le_mul_of_one_le_of_one_le ha (one_le_exp_iff.mpr (sq_nonneg _))
  have h1 := log_le_log (by linarith : 0 < g) (show g ≤ 3 * a * exp (a^2) by linarith)
  have ap : 0 < a := zero_lt_one.trans_le ha
  rw [log_mul (by positivity) (by positivity),log_exp,log_mul (by norm_num) ap.ne'] at h1
  have h2 := log_le_sub_one_of_pos ap
  have h3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  unfold upper
  nlinarith [mul_nonneg (exp_pos 1).le (sq_nonneg a)]

theorem loglarge (hn : 1 ≤ n) (hs : √n ≤ a) (hg : 0 < g) (hu : g ≤ √n * budget n a) :
    log g ≤ upper * (n * (1 + log (a/√n))) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := Energy.sqrt_pos hn
  have ha := hp.trans_le hs
  let x := a/√n
  have hx : 1 ≤ x := (one_le_div hp).mpr hs
  have hxp := zero_lt_one.trans_le hx
  have hy : √(exp 1) ≤ exp 1 * x := by
    have he : 1 ≤ exp 1 := one_le_exp_iff.mpr zero_le_one
    exact (sqrt_le_iff.mpr ⟨(exp_pos _).le,le_self_pow₀ he (by norm_num)⟩).trans
      (le_mul_of_one_le_right (exp_pos _).le hx)
  have hb : a ≤ √n * (exp 1 * x) := by
    rw [mul_left_comm,show √n * x = a from mul_div_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_left ha.le (one_le_exp_iff.mpr zero_le_one)
  have hm := log_le_log hg (hu.trans
    (mul_le_mul_of_nonneg_left (budget_large n ha.le hy hb) hp.le))
  rw [log_mul hp.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by positivity) hxp.ne',log_exp,log_sqrt (by positivity)] at hm
  norm_num only [Nat.cast_ofNat] at hm
  have h1 := log_le_sub_one_of_pos (by linarith : (0:ℝ) < n)
  have h2 := log_le_sub_one_of_pos (by positivity : (0:ℝ) < n+1)
  change _ ≤ upper * (n * (1 + log x))
  have hnn : 0 ≤ (n:ℝ) * log x := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hx)
  have hnn' : 0 ≤ (n:ℝ) * (1 + log x) := by linarith
  unfold upper
  linarith [mul_nonneg (exp_pos 1).le hnn']

