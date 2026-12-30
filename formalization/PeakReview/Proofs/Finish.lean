module

public import PeakReview.Proofs.Bookends
public import PeakReview.Proofs.BlockBudget

/-! Halving the remaining dimension, then spending the residual budget one column at a time. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace Completion

variable {m k r : ℕ}

variable {K : Policy n} {D δ : ℝ} {A : Op n n} {t : ℕ} {W : Frame n m}

theorem tail_finish (hn : 1 ≤ n) (hp : 0 < δ) (hm : 1 ≤ m) (ht : t+m = n+1)
    (h : Stage K (opening K) t A W) (ha : fits (prior n (D-m*δ)) (mat A)) :
    Wins K D (δ^m * score K (opening K) t A W) := by
  induction m generalizing t A with
  | zero => omega
  | succ m ih =>
    by_cases hm' : m = 0
    · subst m
      have : t = n := by omega
      subst t
      rw [pow_one]
      rw [Nat.cast_one,one_mul] at ha
      exact terminal hn h hp ha
    rw [Nat.cast_succ,add_mul,one_mul,←sub_sub] at ha
    obtain ⟨B,Z,hz,hb,hg⟩ := single_gain h (by omega) hp ha
    apply (ih (by omega) (by omega) hz hb).mono
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (pow_nonneg hp.le _)

theorem finish (hn : 1 ≤ n) (hp : 0 < δ) (hm : 1 ≤ m) (ht : t+m = n+1)
    (h : Stage K (opening K) t A W) (ha : fits (prior n (D-m*δ)) (mat A)) :
    Wins K D (gain m δ * score K (opening K) t A W) := by
  induction m using Nat.strong_induction_on generalizing t A with
  | ind m ih =>
    by_cases hm' : m < 16
    · exact (tail_finish hn hp hm ht h ha).mono
        (mul_le_mul_of_nonneg_right (small_gain hm' hp.le) (score_pos h).le)
    let k := m/2
    let j := m-k
    let p := 2*((k-2)/2)
    have hmk : m = j+k := by omega
    have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have he : Even p := even_two_mul _
    have hd : D-(m:ℝ)*δ = D-k*δ - 2*((j:ℝ)*δ/2) := by
      have hmk' : (m:ℝ) = j+(k:ℝ) := by exact_mod_cast hmk
      rw [hmk']; ring
    rw [hd] at ha
    obtain ⟨B,Z,hz,hb,hg⟩ := group_gain (p := p) h j hmk (by positivity)
      (by omega) he (by omega) ha
    apply (ih k (by omega) (by omega) (by omega) hz hb).mono
    have hl := large_gain (p := p) hmk (by omega) (by omega) (by omega) (by omega) hp
    apply (mul_le_mul_of_nonneg_right hl (score_pos h).le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hg (gain_nn k hp.le))
    exact le_of_eq (by ring)

end Completion

open Completion in
theorem gaussianCompletion : Claim.gaussianCompletion := by
  intro n hn D hD K
  change Wins K D _
  rcases eq_or_lt_of_le hD with he|hp
  · subst D
    rw [zero_pow (show n ≠ 0 by omega),mul_zero]
    exact (end_noise hn (fits_zero n le_rfl) K).mono (norm_nonneg _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd := div_pos hp hn'
  obtain ⟨h,hb⟩ := initial hn K
  have ha : fits (prior n (D-n*(D/n))) (mat (0 : Op n n)) := by
    rw [mul_div_cancel₀ _ hn'.ne',sub_self,map_zero]
    exact fits_zero n le_rfl
  apply (finish hn hd hn (by omega) h ha).mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (gain_nn n hd.le))
  rw [Completion.gain,mul_div_cancel₀ _ hn'.ne']
  exact le_of_eq (by ring)

