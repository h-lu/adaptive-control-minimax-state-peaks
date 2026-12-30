module

public import PeakReview.Proofs.CapTrack

/-! Power rescaling of the row evaluations. Deleting the first row gives a near-triangular matrix. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {d : ℕ → Vec n} {i k : ℕ}

def lens (D : ℝ) (x d : ℕ → Vec n) (t i j : ℕ) :=
  D^i * (d (t+i) ⬝ᵥ x (t+j)) / (D^j * R x t i)

theorem tol (h : Large n D) : 2 / capAlpha n ≤ 1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.n1
  rw [div_le_iff₀ (alpha_pos n),one_mul]
  have hb := mul_le_mul_of_nonneg_left (B_one n) (by positivity : 0 ≤ 8*(n:ℝ))
  linarith [alpha_B n]

theorem power_ratio (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hi : i ≤ n) (hj : 1 ≤ j) :
    capAlpha n * D^i ≤ D^j * R x t i := by
  have h1 := h.error.trans (le_self_pow₀ h.one (show j ≠ 0 by omega))
  calc
    _ ≤ capAlpha n * (U n * R x t i) :=
      mul_le_mul_of_nonneg_left (backward h hr hb hi) (alpha_pos n).le
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right h1 (R_pos x t i).le

theorem lens_above (h : Large n D) (hr : Track D x d) (hij : i < j) (hn : j ≤ n) :
    |lens D x d t i j| ≤ U n := by
  let k := j-i-1
  have he : j=i+1+k := by omega
  have hp := h.pos
  have hv := R_pos x t i
  have ha : magnitude (x (t+j)) ≤ L n^k * D^k * R x t i := by
    rw [show t+j=t+i+1+k by omega]
    exact hr.forward h _ _
  have hu : (n:ℝ)*L n^k ≤ U n := by
    calc
      _ ≤ L n*L n^k := mul_le_mul_of_nonneg_right (by unfold L;linarith) (pow_pos (L_pos n) _).le
      _ = L n^(k+1) := (pow_succ' ..).symm
      _ ≤ _ := pow_le_pow_right₀ (L_one _) (by omega)
  rw [lens,abs_div,abs_of_pos (by positivity : 0 < D^j * R x t i),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((dot_bound _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hr.norm _) (Nat.cast_nonneg _))
      ((mag_norm _).trans ha) (norm_nonneg _) (by positivity))) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [show D^j = D^i*D*D^k by rw [←pow_succ,←pow_add,←he]]
  exact le_of_eq (by ring)

theorem lens_diag (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hi : 1 ≤ i) (hn : i ≤ n) :
    |lens D x d t i i - 1| ≤ 2/capAlpha n ∧ |lens D x d t i i| ≤ 1 := by
  have hp := h.pos
  have hv : 1 ≤ R x t i := mag_ge _
  have h1 : capAlpha n ≤ R x t i := by
    have hz := power_ratio h hr hb hn hi
    rw [mul_comm (capAlpha n)] at hz
    exact le_of_mul_le_mul_left hz (pow_pos hp _)
  rw [lens,hr.now]
  change |D^i*(R x t i-1)/(D^i*R x t i) - 1| ≤ _ ∧ |D^i*(R x t i-1)/(D^i*R x t i)| ≤ _
  rw [mul_div_mul_left _ _ (pow_pos hp i).ne']
  have hv' := R_pos x t i
  rw [show (R x t i-1)/R x t i-1 = -(1/R x t i) by field_simp;ring,
    abs_neg,abs_of_pos (by positivity),abs_of_nonneg (div_nonneg (sub_nonneg.mpr hv) hv'.le)]
  exact ⟨(div_le_div₀ (by norm_num) (by norm_num) (alpha_pos n) h1),
    (div_le_one hv').mpr (by linarith)⟩

theorem lens_below (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hi : i ≤ n) (hj : 1 ≤ j) (hji : j < i) :
    |lens D x d t i j| ≤ 2/capAlpha n := by
  have hm := hr.prev _ _ (active h hr hb (fun he => by omega) hji hi)
  rw [Nat.add_sub_add_left] at hm
  have hp := h.pos
  have hv := R_pos x t i
  have hal := alpha_pos n
  rw [lens,abs_div,abs_of_pos (by positivity : 0 < D^j * R x t i),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hm (pow_pos hp _).le).trans
  change D^i * (1+R x t i/(capAlpha n * D^(i-j))) ≤ _
  rw [mul_add,mul_one,show D^i * (R x t i/(capAlpha n*D^(i-j))) =
      D^j * R x t i / capAlpha n by
    field_simp
    rw [←pow_add,Nat.sub_add_cancel hji.le]]
  have hh := power_ratio h hr hb hi hj
  have hu := (le_div_iff₀ hal).mpr ((mul_comm _ _).le.trans hh)
  rw [show 2 / capAlpha n * (D^j * R x t i) = 2 * (D^j * R x t i / capAlpha n) by ring]
  linarith

def T (D : ℝ) (x d : ℕ → Vec n) (t : ℕ) (a : Fin (n+1)) : Plant n :=
  Matrix.of fun i j => lens D x d t (a.succAbove i).val (j.val+1)


theorem lens_le (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (hi : i ≤ n) (hj : 1 ≤ j) (hn : j ≤ n) : |lens D x d t i j| ≤ U n := by
  rcases lt_trichotomy i j with hh|rfl|hh
  · exact lens_above h hr hh hn
  · exact (lens_diag h hr hb hj hn).2.trans (U_one n)
  exact (lens_below h hr hb hi hj hh).trans ((tol h).trans (U_one n))

theorem T_entries (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (a : Fin (n+1)) (i j : Fin n) : |T D x d t a i j| ≤ U n :=
  lens_le h hr hb (Nat.le_of_lt_succ (a.succAbove i).isLt) (by omega) (by omega)

theorem T_upper (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (a : Fin (n+1)) : |(T D x d t a).det| ≤ B n :=
  det_le (T_entries h hr hb a)

theorem T_lower (h : Large n D) (hr : Track D x d) (hb : Big D x t) :
    1/2 ≤ |(T D x d t 0).det| := by
  have ha := alpha_pos n
  have h1 := near_triangular (U_one n) (by positivity : 0 ≤ 2 / capAlpha n)
    (T_entries h hr hb 0)
    (fun i => by
      simpa only [T,Matrix.of_apply,Fin.succAbove_zero,Fin.val_succ] using
        (lens_diag h hr hb (i := i.val+1) (by omega) (by omega)).1)
    (fun i j hj => by
      simpa only [T,Matrix.of_apply,Fin.succAbove_zero,Fin.val_succ] using
        lens_below h hr hb (i := i.val+1) (j := j.val+1) (by omega) (by omega) (by omega))
  have ht : (n.factorial:ℝ) * (n * U n ^ n * (2 / capAlpha n)) ≤ 1/2 := by
    have hz := alpha_B n
    unfold B at hz
    field_simp
    linarith
  exact le_trans (by linarith [(abs_le.mp (h1.trans ht)).1]) (le_abs_self _)

