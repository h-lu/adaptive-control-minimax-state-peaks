module

public import PeakReview.Proofs.KrylovBound

/-! Projection estimates for a scaled window. Earlier commands use only bounded combinations of the available observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

variable {D : ℝ} {M : Plant n} {d : Vec n} {z u : ℕ → Vec n} {k i j : ℕ}

def proj (M : Plant n) (d : Vec n) (k : ℕ) (v : Vec n) := d ⬝ᵥ (M^k *ᵥ v)

@[simp] theorem proj_zero (M : Plant n) (d : Vec n) (k : ℕ) : proj M d k 0 = 0 := by
  simp [proj]

@[simp] theorem proj_neg (M : Plant n) (d v : Vec n) (k : ℕ) :
    proj M d k (-v) = -proj M d k v := by simp [proj,mulVec_neg,dotProduct_neg]

theorem proj_add (M : Plant n) (d v w : Vec n) (k : ℕ) :
    proj M d k (v+w) = proj M d k v + proj M d k w := by
  rw [proj,proj,proj,mulVec_add,dotProduct_add]

theorem proj_sub (M : Plant n) (d v w : Vec n) (k : ℕ) :
    proj M d k (v-w) = proj M d k v - proj M d k w := by
  rw [proj,proj,proj,mulVec_sub,dotProduct_sub]

theorem proj_smul (M : Plant n) (d v : Vec n) (k : ℕ) (r : ℝ) :
    proj M d k (r • v) = r * proj M d k v := by
  rw [proj,proj,mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem proj_sum (M : Plant n) (d : Vec n) (k : ℕ) (f : ℕ → Vec n) (s : Finset ℕ) :
    proj M d k (∑ j ∈ s, f j) = ∑ j ∈ s, proj M d k (f j) := by
  simp only [proj,mulVec_sum,dotProduct_sum]

theorem proj_succ (M : Plant n) (d v : Vec n) (k : ℕ) :
    proj M d k (M *ᵥ v) = proj M d (k+1) v := by
  rw [proj,proj,mulVec_mulVec,pow_succ]

theorem mv_bound (hm : fits (prior n D) M) (hD : 0 ≤ D) (v : Vec n) :
    ‖M *ᵥ v‖ ≤ n*D * ‖v‖ := by
  rw [norm_iff (by positivity)]
  intro i
  apply (dot_bound (M i) v).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_iff hD).mpr (hm i)) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem pow_mv (hm : fits (prior n 1) M) (v : Vec n) (k : ℕ) :
    ‖M^k *ᵥ v‖ ≤ (n:ℝ)^k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',←mulVec_mulVec,pow_succ',mul_assoc]
    exact (mv_bound hm zero_le_one _).trans (by
      rw [mul_one];exact mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

def noiseBound (n : ℕ) : ℝ := (n:ℝ)^n

theorem proj_noise (hn : 1 ≤ n) (hm : fits (prior n 1) M) (hd : ‖d‖ ≤ D)
    {e : Vec n} (he : D*‖e‖ ≤ 1) (hk : k < n) : |proj M d k e| ≤ noiseBound n := by
  have hp := (norm_nonneg _).trans hd
  apply (dot_bound d _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) (pow_mv hm _ _)
    (norm_nonneg _) (by positivity)).trans
  rw [show n*D*((n:ℝ)^k * ‖e‖) = (n:ℝ)^(k+1)*(D*‖e‖) by rw [pow_succ];ring]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn) hk)

def Pred (M : Plant n) (d : Vec n) (z u : ℕ → Vec n) (i : ℕ) :=
  ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    (∀ j < i, |proj M d k (z j)| ≤ a) →
    (∀ j < i, |proj M d k (u j)| ≤ b) →
    |proj M d k (u i)| ≤ n * capAlpha n * (a+b)

structure Loop (D : ℝ) (M : Plant n) (d : Vec n) (z u : ℕ → Vec n) : Prop where
  n1 : 1 ≤ n
  plant : fits (prior n 1) M
  row : ‖d‖ ≤ D
  past : ∀ i, i+1 < n → |d ⬝ᵥ z i| ≤ 1
  pred : ∀ i, i < n → Pred M d z u i
  flow : ∀ i, i+1 < n → ∃ e : Vec n, D*‖e‖ ≤ 1 ∧ z (i+1) = M *ᵥ z i + u (i+1) + e

def commandBase (n : ℕ) := 1 + 2*n * capAlpha n
def stateBase (n : ℕ) := 1 + commandBase n^n + noiseBound n

theorem noise_nn (n : ℕ) : 0 ≤ noiseBound n := by unfold noiseBound;positivity
theorem command_one (n : ℕ) : 1 ≤ commandBase n :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (alpha_pos _).le)
theorem state_one (n : ℕ) : 1 ≤ stateBase n :=
  (le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans (command_one _)) _)).trans
    (le_add_of_nonneg_right (noise_nn _))

variable (h : Loop D M d z u)
include h

theorem Loop.command_bound {a : ℝ} (ha : 0 ≤ a) (hi : i < n)
    (hz : ∀ j < i, |proj M d k (z j)| ≤ a) :
    |proj M d k (u i)| ≤ commandBase n ^ i * a := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hc := command_one n
    have hp := zero_le_one.trans hc
    by_cases hi0 : i = 0
    · subst i
      have hb := h.pred 0 hi k 0 0 le_rfl le_rfl (by simp) (by simp)
      simpa using hb.trans (by simpa using ha : _ ≤ commandBase n ^ 0 * a)
    have hu (j : ℕ) (hj : j < i) : |proj M d k (u j)| ≤ commandBase n^(i-1)*a :=
      (ih j hj (hj.trans hi) (fun l hl => hz l (hl.trans hj))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) ha)
    apply (h.pred _ hi k _ _ ha (by positivity) hz hu).trans
    have h1 : a ≤ commandBase n^(i-1)*a :=
      le_mul_of_one_le_left ha (one_le_pow₀ hc)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg n) (alpha_pos n).le)
    rw [show commandBase n^i = (1+2*n*capAlpha n)*commandBase n^(i-1) by
      rw [←show commandBase n = 1+2*n*capAlpha n from rfl,←pow_succ',Nat.sub_add_cancel (by omega)]]
    linarith

