module

public import PeakReview.Proofs.JointUpper
public import PeakReview.Proofs.Group

/-! Taking the best grouped logarithmic lower bound, including all shared endpoints. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Joint

open Real

variable {a g D : ℝ} {k : ℕ}

theorem log_factorial (hk : 1 ≤ k) :
    (k:ℝ)*log k - k ≤ log k.factorial := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp k hp.le k)
  rw [log_div (by positivity) hf.ne',log_pow,log_exp] at h
  linarith

theorem grouped_size (hk : 1 ≤ k) (hn : k ≤ n) (hD : 0 ≤ D) :
    n*D ≤ 2 * k * (↑(n/k) * D) := by
  have h : n ≤ 2*k*(n/k) := by
    have ha := Nat.mul_le_mul_left k (Nat.div_pos hn hk : 1 ≤ n/k)
    have hb := Nat.mod_lt n hk
    have hc := Nat.div_add_mod n k
    rw [mul_assoc]
    omega
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hD

theorem grouped_log (hk : 1 ≤ k) (hD : 0 < D) (ha : 0 < a)
    (hb : a ≤ 2*k*D)
    (hl : 1 + exp (-3*(k:ℝ))*√(k.factorial)*D^k ≤ g) :
    k*(log (a/√k) - 5) ≤ log g := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := log_le_log ha hb
  rw [log_mul (by positivity) hD.ne',log_mul (by norm_num) hp.ne'] at h1
  have h2 := log_le_log (by positivity)
    ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans hl)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_exp,log_sqrt hf.le] at h2
  rw [log_div ha.ne' (by positivity),log_sqrt hp.le]
  have h3 := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith [log_factorial hk,mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_left h3 hp.le]

def c : ℝ := exp (-6)
def lower : ℝ := c^2 / 14

theorem cpos : 0 < c := exp_pos _
theorem c_le : c ≤ 1 := exp_le_one_iff.mpr (by norm_num)
theorem lower_pos : 0 < lower := by have := cpos; unfold lower; positivity

theorem lower_le : lower ≤ 1/2 := by
  unfold lower
  nlinarith [cpos,c_le]

theorem loghalf (ha : 1 ≤ a) (hl : 1 + a ≤ g) : 1/2 ≤ log g := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h
  exact h.trans (log_le_log (by norm_num) (by linarith))

theorem floor_estimate {x l : ℝ} (hx : 0 ≤ x) (hs : x ≤ √n)
    (hh : 1/2 ≤ l) (ha : x ≤ a)
    (hslope : ∀ k : ℕ, 1 ≤ k → k ≤ n → k * (log (a/√k) - 5) ≤ l) :
    c^2*x^2/2 ≤ l := by
  by_cases hu : 1 ≤ (c*x)^2
  · let k := ⌊(c*x)^2⌋₊
    have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr hu
    have hb : (k:ℝ) ≤ (c*x)^2 := Nat.floor_le (sq_nonneg _)
    have he : (c*x)^2 ≤ n := by
      rw [←Real.le_sqrt (mul_nonneg cpos.le hx) (Nat.cast_nonneg _)]
      exact (mul_le_of_le_one_left hx c_le).trans hs
    have hn : k ≤ n := by exact_mod_cast hb.trans he
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hm : √k ≤ c*a :=
      (sqrt_le_iff.mpr ⟨mul_nonneg cpos.le hx,hb⟩).trans (mul_le_mul_of_nonneg_left ha cpos.le)
    rw [c,exp_neg,←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at hm
    have hy := log_le_log (exp_pos 6) ((le_div_iff₀ (by positivity)).mpr hm)
    rw [log_exp] at hy
    have ht : (c*x)^2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [←mul_pow]
    linarith [hslope k hk hn,mul_le_mul_of_nonneg_left hy hk'.le]
  rw [←mul_pow]
  linarith

theorem lower_large {l : ℝ} (hn : 1 ≤ n) (hs : √n ≤ a)
    (hh : 1/2 ≤ l) (hslope : ∀ k : ℕ, 1 ≤ k → k ≤ n → k*(log (a/√k) - 5) ≤ l) :
    lower * (n * (1 + log (a/√n))) ≤ l := by
  have h1 := floor_estimate (sqrt_nonneg _) le_rfl hh hs hslope
  rw [sq_sqrt (Nat.cast_nonneg _)] at h1
  have h2 := mul_le_mul_of_nonneg_left (hslope n hn le_rfl) (sq_nonneg c)
  have h3 := mul_le_mul_of_nonneg_right (show c^2 ≤ 1 by nlinarith [cpos,c_le])
    (by linarith : 0 ≤ l)
  unfold lower
  linarith

