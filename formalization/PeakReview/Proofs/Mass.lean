module

public import PeakReview.Proofs.FactorRows

/-! A vanishing bordered determinant charges the pre-switch errors to a single final magnitude. -/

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

theorem zero_border (M : Matrix (Ix n) (Fin n) ℝ) (v : Vec n) :
    (front (M *ᵥ v) M).det = 0 := by
  let C : Matrix (Fin n) (Ix n) ℝ := Matrix.of fun i => Fin.cons (v i) ((1:Plant n) i)
  have hh : front (M *ᵥ v) M = M*C := by
    ext i j
    cases j using Fin.cases with
    | zero => simp [Matrix.mul_apply,C,mulVec,dotProduct]
    | succ j => simp [Matrix.mul_apply,C,Matrix.one_apply]
  rw [hh,det_short_product]

theorem mass_cofactor (x d : ℕ → Vec n) (t : ℕ) :
    |d t ⬝ᵥ x t| * mass x d t 0 ≤
    ∑ i : Fin n, |d (t+i.succ.val) ⬝ᵥ x t| * mass x d t i.succ := by
  let f := fun i : Ix n => (-1:ℝ)^i.val * (d (t+i.val) ⬝ᵥ x t) * (W d t i).det
  have hz := zero_border (rows d t) (x t)
  rw [front_expand] at hz
  change ∑ i, f i = 0 at hz
  rw [Fin.sum_univ_succ] at hz
  have hh := Finset.abs_sum_le_sum_abs (fun i : Fin n => f i.succ) Finset.univ
  rw [eq_neg_of_add_eq_zero_right hz,abs_neg] at hh
  have hf (i : Ix n) : |f i| = |d (t+i.val) ⬝ᵥ x t| * |(W d t i).det| := by
    simp [f,abs_mul]
  simp only [hf,Fin.val_zero,Nat.add_zero] at hh
  simpa only [mass,Finset.sum_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hh (abs_nonneg (V x t).det)

theorem mass_lower (h : Large n D) (hr : Track D x d) (hb : Big D x t) :
    1/2 * R x t n ≤ mass x d t 0 * R x t 0 := by
  have he := mass_eq h x d t 0
  rw [Fin.val_zero,pow_zero,mul_one] at he
  exact (mul_le_mul_of_nonneg_right (T_lower h hr hb) (R_pos x t n).le).trans_eq he.symm

theorem mass_upper (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (h0 : K₀ n / D < ‖x t‖) (i : Fin n) :
    |d (t+i.succ.val) ⬝ᵥ x t| * mass x d t i.succ ≤
      mass x d t i.succ + B n * R x t n / capAlpha n := by
  have hm := hr.prev _ _ (active h hr hb (i := i.succ.val) (j := 0)
    (fun _ => h0) (Nat.succ_pos _) (Nat.le_of_lt_succ i.succ.isLt))
  simp only [Nat.add_zero,Nat.add_sub_cancel_left] at hm
  apply (mul_le_mul_of_nonneg_right hm (mass_nonneg ..)).trans
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  change R x t i.succ.val / (capAlpha n * D^i.succ.val) * mass x d t i.succ ≤ _
  rw [mul_comm,←mul_div_assoc,mass_eq h]
  have hp := h.pos
  have ha := alpha_pos n
  have he := mul_le_mul_of_nonneg_right (T_upper h hr hb i.succ) (R_pos x t n).le
  field_simp
  exact he.trans_eq (mul_comm _ _)

theorem mass_sum (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (h0 : K₀ n / D < ‖x t‖) : R x t n / 4 ≤ ∑ a, mass x d t a := by
  have hb' := (mass_cofactor x d t).trans (Finset.sum_le_sum fun i _ => mass_upper h hr hb h0 i)
  rw [hr.now,abs_of_nonneg (sub_nonneg.mpr (mag_ge _)),Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb'
  have hp : (n:ℝ)*(B n * R x t n / capAlpha n) ≤ R x t n / 8 := by
    have ha := alpha_pos n
    have h1 := mul_le_mul_of_nonneg_right (alpha_B n) (R_pos x t n).le
    field_simp
    linarith
  change (R x t 0 - 1)*_ ≤ _ at hb'
  rw [Fin.sum_univ_succ]
  linarith [mass_lower h hr hb,R_pos x t n]

theorem active_mass (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (h0 : K₀ n / D < ‖x t‖) :
    ∃ a : Ix n, D^n ≤ 4*((n:ℝ)+1)*mass x d t a := by
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image (mass x d t) Finset.univ_nonempty
  have hl := (mass_sum h hr hb h0).trans (Finset.sum_le_sum fun i hi => ha i hi)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hl
  exact ⟨a,hb.trans (by linarith)⟩

theorem reset_mass (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    (h0 : ‖x t‖ ≤ K₀ n / D) : D^n ≤ 2*(1+n*K₀ n)*mass x d t 0 := by
  rw [le_div_iff₀ h.pos,mul_comm] at h0
  have he : R x t 0 ≤ 1+n*K₀ n := (hr.growth _).trans (by
    rw [mul_assoc];exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)))
  have hm := (mass_lower h hr hb).trans (mul_le_mul_of_nonneg_left he (mass_nonneg ..))
  exact hb.trans (by linarith)

