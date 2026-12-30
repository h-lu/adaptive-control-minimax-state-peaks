module

public import PeakReview.Proofs.Energy

/-! A monotonicity-free bound on the weighted budget above the square-root scale. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Joint

open Real

variable {a y D : ℝ}

theorem b_large (ha : 0 ≤ a) (hy : √(exp 1) ≤ y) (hu : a ≤ √n * y)
    (k : ℕ) (hk : k ≤ n) : bTerm a k ≤ y^n := by
  have hy' := (sqrt_le_iff.mp hy).1
  have he := (sqrt_le_iff.mp hy).2
  apply le_of_sq_le_sq _ (pow_nonneg hy' n)
  rw [b_sq,←pow_mul,mul_comm n,pow_mul]
  by_cases hz : k = 0
  · subst k
    rw [pow_zero]
    exact one_le_pow₀ ((one_le_exp_iff.mpr zero_le_one).trans he)
  have hp := Nat.pos_of_ne_zero hz
  have hk' : (0:ℝ) < k := by exact_mod_cast hp
  have ht : (0:ℝ) < n := by exact_mod_cast hp.trans_le hk
  have hrat : ((n:ℝ)/k)^k ≤ (y^2)^(n-k) := by
    calc
      _ ≤ exp ((n:ℝ)/k-1)^k := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp ((n:ℝ)/k-1)]) _
      _ = (exp 1)^(n-k) := by
        rw [←exp_nat_mul,←exp_nat_mul,Nat.cast_sub hk,mul_sub,mul_div_cancel₀ _ hk'.ne',mul_one,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _
  have hab := pow_le_pow_left₀ ha hu 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hab
  calc
    _ ≤ ((n:ℝ)/k*y^2)^k := by rw [div_mul_eq_mul_div];gcongr
    _ ≤ (y^2)^(n-k)*(y^2)^k := by rw [mul_pow];gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]

theorem budget_large (n : ℕ) (ha : 0 ≤ a) (hy : √(exp 1) ≤ y) (hu : a ≤ √n * y) :
    budget n a ≤ ((n:ℝ)+1)^2*y^n := by
  have hw (m : ℕ) : ∑ k ∈ Finset.range m, (2*(k:ℝ)+1) = (m:ℝ)^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ];ring
  rw [←Nat.cast_succ,←hw,Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (b_large ha hy hu k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (by positivity)

theorem gamma_lo (hn : 1 ≤ n) (hD : 0 ≤ D) :
    1+n*D ≤ (gamma n D).toReal := by
  have h := ENNReal.toReal_mono (gamma_finite hn hD) (gamma_lower hn hD)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

theorem gamma_hi (hn : 1 ≤ n) (hD : 0 ≤ D) :
    (gamma n D).toReal ≤ √n * budget n (n*D) ∧
    (gamma n D).toReal ≤ 1 + n*D * (2 * exp ((n*D)^2)) := by
  have ha := mul_nonneg (Nat.cast_nonneg n) hD
  have hcap := (allValue_le_cost _).trans (energy n hn D hD).2.1
  have h1 := hcap.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have h2 := hcap.trans (ENNReal.ofReal_le_ofReal
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (b_sum ha) ha)))))
  have hbudget : 0 ≤ budget n (n*D) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (b_nonneg ha i)
  exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (sqrt_nonneg _) hbudget)),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

theorem sharp_upper (hn : 1 ≤ n) (hD : 0 ≤ D) (hs : √(exp 1 * n) ≤ n*D) :
    (gamma n D).toReal ≤ √n * ((n:ℝ)+1)^2 * (√n*D)^n := by
  have hu : √n * (√n * D) = n*D := by rw [←mul_assoc,mul_self_sqrt (Nat.cast_nonneg n)]
  have hy : √(exp 1) ≤ √n*D := by
    apply le_of_mul_le_mul_left _ (Energy.sqrt_pos hn)
    rw [hu,mul_comm,←sqrt_mul (exp_pos _).le]
    exact hs
  rw [mul_assoc]
  exact (gamma_hi hn hD).1.trans (mul_le_mul_of_nonneg_left
    (budget_large n (by positivity) hy hu.ge) (sqrt_nonneg _))

