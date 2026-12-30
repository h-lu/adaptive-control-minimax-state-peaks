module

public import PeakReview.Proofs.SwitchBorder

/-! At the earlier switch both reflected predictions are covered by the expansion for consistent plants. -/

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

variable {A : Plant n} {w : Noise n} {t : ℕ} {x f : ℕ → Vec n}

def mainTerm (n : ℕ) (D : ℝ) := H (n+1)/2 * D^n
def costError (n : ℕ) := err n + minorError n + n*small n
def total (n : ℕ) := costError n + 1 + U n

theorem main_ge (h : Large n D) : D^n ≤ mainTerm n D := by
  have h1 := H_ge n
  have h2 := H_double h.n1
  exact le_mul_of_one_le_left (pow_pos h.pos _).le (by linarith)

theorem cost_nn (n : ℕ) : 0 ≤ costError n := add_nonneg
  (add_nonneg (err_nn _) (minorError_pos _).le) (mul_nonneg (Nat.cast_nonneg _) (small_pos _).le)

theorem total_pos (n : ℕ) : 0 < total n := by
  unfold total
  linarith [cost_nn n,U_one n]

theorem expansion_error {a b e c : ℝ} (n : ℕ) (h : |a - (-1)^n * b| ≤ e) (hc : |b| ≤ c) :
    |a| ≤ c + e := by
  have h1 := abs_sub_abs_le_abs_sub a ((-1:ℝ)^n * b)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h1
  linarith

theorem before_last (h : Large n D) (ha : fits (prior n D) A) (hw : legal w)
    (hr : Track D (state (capped n D) A w 0) f) (hb : Big D (state (capped n D) A w 0) t)
    (ht : hit (state (capped n D) A w 0) (t+n-1)) :
    let x := state (capped n D) A w 0
    let d := f (t+n)
    |d ⬝ᵥ x (t+n)| ≤ mainTerm n D + costError n * D^(n-1) := by
  intro x d
  let K := capped n D
  let s := t+n-1
  let F := info D K A w s
  have hn := h.n2
  have hs : s < t+n := by omega
  have he (j : ℕ) (hj : j < n) : |d ⬝ᵥ x (t+j)| ≤ 1 :=
    hr.full _ ⟨s,hs.le,ht.1⟩ _ (by omega)
  have hd : ‖d‖ ≤ small n := row_after h hr ht.1 hs
  let b := mainTerm n D + (err n + minorError n) * D^(n-1)
  have hpair (N : Plant n) (hf : fits F N) : |d ⬝ᵥ (N *ᵥ x s)| ≤ b := by
    obtain ⟨hv,hv'⟩ := expansion h hr hb (.inl rfl) ht hf (hr.norm _) he
    rw [ite_eq_right hs.ne] at hv'
    have hx : |d ⬝ᵥ x t| ≤ 1 := he 0 h.n1
    have h2 := early_border h (info_prior hf) hv hd hx
    exact (expansion_error n hv' h2).trans_eq (by unfold b mainTerm;ring)
  have hf : fits F A := fits_path K 0 ha hw s
  obtain ⟨B,hB,hx⟩ := reflect_eval (info_good h.pos.le K ha hw s) hf (x s)
  have hy : x (t+n) = (1/2:ℝ) • (A *ᵥ x s - B *ᵥ x s) + w s := by
    rw [←hx,show t+n = s+1 by omega]
    exact (state_succ K A w 0 s).trans (by
      rw [←show K (path K A w 0 s) = predict F (x s) from
        after_action ha hw ⟨s,le_rfl,ht.1⟩])
  have hp : |d ⬝ᵥ w s| ≤ n*small n*D^(n-1) := (dot_bound d _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))
      ((hw s).trans (one_le_pow₀ h.one)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (small_pos _).le))
  rw [hy,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hsep := (abs_sub _ _).trans (add_le_add (hpair A hf) (hpair B hB))
  unfold b at hsep
  unfold costError
  linarith

theorem at_last (h : Large n D) (ha : fits (prior n D) A) (hw : legal w)
    (hr : Track D (state (capped n D) A w 0) f) (hb : Big D (state (capped n D) A w 0) t)
    (ht : hit (state (capped n D) A w 0) (t+n))
    (hf : Split (info D (capped n D) A w (t+n)) (f (t+n))) :
    let x := state (capped n D) A w 0
    let d := f (t+n)
    |d ⬝ᵥ x (t+n)| ≤ mainTerm n D + costError n * D^(n-1) := by
  intro x d
  have hn := h.n2
  have he (j : ℕ) (hj : j < n) : |d ⬝ᵥ x (t+j)| ≤ 1 :=
    hr.full _ ⟨_,le_rfl,ht.1⟩ _ (by omega)
  obtain ⟨B,hB,hb'⟩ := late_border h.pos.le ha hw (show t<t+n by omega) hf
  have hu := (expansion h hr hb (.inr rfl) ht hB (hr.norm _) he).2
  rw [ite_eq_left rfl] at hu
  apply (expansion_error n hu hb').trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (minorError_pos n).le)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (small_pos n).le))) (pow_pos h.pos _).le

