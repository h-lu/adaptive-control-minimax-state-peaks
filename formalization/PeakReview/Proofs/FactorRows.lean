module

public import PeakReview.Proofs.Scaled

/-! Exact cancellation of all row and column weights in each maximal minor. -/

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

abbrev Ix (n : ℕ) := Fin (n+1)

def rows (d : ℕ → Vec n) (t : ℕ) : Matrix (Ix n) (Fin n) ℝ :=
  Matrix.of fun i => d (t+i.val)

def W (d : ℕ → Vec n) (t : ℕ) (a : Ix n) : Plant n :=
  (rows d t).submatrix a.succAbove id

def V (x : ℕ → Vec n) (t : ℕ) : Plant n := normalized x (t+n)

theorem V_col (x : ℕ → Vec n) (t : ℕ) (j : Fin n) :
    (V x t).col j = (R x t j.val)⁻¹ • x (t+(j.val+1)) := by
  ext i
  change x (t+n+1-n+j.val) i / magnitude (x (t+n+1-n+j.val)) =
    (magnitude (x (t+j.val+1)))⁻¹ * x (t+(j.val+1)) i
  rw [show t+n+1-n+j.val = t+j.val+1 by omega,Nat.add_assoc,div_eq_inv_mul]

theorem V_bound (x : ℕ → Vec n) (t : ℕ) : |(V x t).det| ≤ n.factorial := by
  simpa [V] using det_le (test_bounded x (t+n))

theorem W_bound (hr : Track D x d) (t : ℕ) (a : Ix n) :
    |(W d t a).det| ≤ n.factorial * D^n := by
  apply det_le
  intro i j
  exact (abs_coord _ j).trans (hr.norm _)

def q (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (i : Ix n) := D^i.val/R x t i.val
def s (D : ℝ) (x : ℕ → Vec n) (t : ℕ) (j : Fin n) := R x t j.val/D^(j.val+1)

theorem q_pos (h : Large n D) (x : ℕ → Vec n) (t : ℕ) (i : Ix n) :
    0 < q D x t i := div_pos (pow_pos h.pos _) (R_pos ..)

theorem s_pos (h : Large n D) (x : ℕ → Vec n) (t : ℕ) (j : Fin n) :
    0 < s D x t j := div_pos (R_pos ..) (pow_pos h.pos _)

theorem prod_qs (h : Large n D) (x : ℕ → Vec n) (t : ℕ) :
    (∏ i, q D x t i) * (∏ j, s D x t j) * R x t n = 1 := by
  have hp := h.pos
  have he (i : Fin n) : q D x t i.castSucc * s D x t i = 1/D := by
    have hv := R_pos x t i.val
    simp only [q,s,Fin.val_castSucc,pow_succ]
    field_simp
  rw [Fin.prod_univ_castSucc,mul_right_comm _ (q _ _ _ _),←Finset.prod_mul_distrib]
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [q,Fin.val_last,div_pow,one_pow]
  have hv := R_pos x t n
  field_simp

theorem weight_cancel (h : Large n D) (x : ℕ → Vec n) (t : ℕ) (a : Ix n) :
    (∏ i, q D x t (a.succAbove i)) * (∏ j, s D x t j) *
      D^a.val * R x t n = R x t a.val := by
  have he := prod_qs h x t
  rw [Fin.prod_univ_succAbove _ a,show q D x t a = D^a.val/R x t a.val from rfl] at he
  have hv := R_pos x t a.val
  field_simp at he
  linear_combination he

theorem factor_T (h : Large n D) (x d : ℕ → Vec n) (t : ℕ) (a : Ix n) :
    (T D x d t a).det = (∏ i, q D x t (a.succAbove i)) *
      ((∏ j, s D x t j) * ((W d t a).det * (V x t).det)) := by
  rw [←Matrix.det_mul,←Matrix.det_mul_row,←Matrix.det_mul_column]
  congr 1
  ext i j
  rw [Matrix.of_apply,Matrix.of_apply,show (W d t a * V x t) i j =
    d (t+(a.succAbove i).val) ⬝ᵥ (V x t).col j by rfl,
    V_col,dotProduct_smul,smul_eq_mul,T,Matrix.of_apply,lens,q,s]
  have hp := h.pos
  have hv := R_pos x t (a.succAbove i).val
  have hu := R_pos x t j.val
  field_simp

def mass (x d : ℕ → Vec n) (t : ℕ) (a : Ix n) := |(W d t a).det| * |(V x t).det|

theorem mass_nonneg (x d : ℕ → Vec n) (t : ℕ) (a : Ix n) : 0 ≤ mass x d t a :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem mass_eq (h : Large n D) (x d : ℕ → Vec n) (t : ℕ) (a : Ix n) :
    mass x d t a * R x t a.val = |(T D x d t a).det| * D^a.val * R x t n := by
  have hq := Finset.prod_pos (s := Finset.univ) (fun i _ => q_pos h x t (a.succAbove i))
  have hs := Finset.prod_pos (s := Finset.univ) (fun j _ => s_pos h x t j)
  rw [factor_T h,abs_mul,abs_mul,abs_mul,abs_of_pos hq,abs_of_pos hs,
    mass,←weight_cancel h x t a]
  ring

