module

public import PeakReview.Proofs.ClipRows

/-! A common invariant and two bounds on the cost of a decrease in the transverse radius. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {S T U : Set Point} {B C : Rows 2} {Y σ : ℝ}

def weight (D : ℝ) (B : Rows 2) (z : Point) (i : Fin 2) :=
  widths D B i i* |z i| + widths D B i (other i)* |z (other i)|

def safe (D : ℝ) (B : Rows 2) (z : Point) := ∀ i, weight D B z i ≤ 2+2*D

theorem Band.anti (h : Band D B C x y) (i j) : widths D C i j ≤ widths D B i j :=
  width_anti h.pos h.old h.new (h.shrink _) _

theorem weight_le (hD : 0 < D) (hb : good D B) (i) (x : Point) :
    weight D B x i ≤ |x i|+|x (other i)| :=
  add_le_add (mul_le_of_le_one_left (abs_nonneg _) (width_bounds hD hb _ _).2)
    (mul_le_of_le_one_left (abs_nonneg _) (width_bounds hD hb _ _).2)

theorem Band.budget (h : Band D B C x y) (i) : |y i| ≤ 1+D*weight D B x i := by
  apply (h.clip i).trans
  apply sub_le_self
  exact mul_nonneg (by have := h.pos;positivity)
    (le_max_of_le_left (mul_nonneg (width_bounds h.pos h.new _ _).1 (abs_nonneg _)))

theorem Band.simple (h : Band D B C x y) (i j) : |y i| ≤ 1+D*(|x j|+|x (other j)|) := by
  have ht := weight_le h.pos h.old i x
  have he : |x i|+|x (other i)| = |x j|+|x (other j)| := by
    rcases cases i j with rfl|rfl
    · rfl
    rw [twice,add_comm]
  rw [he] at ht
  exact (h.budget i).trans (add_le_add_right (mul_le_mul_of_nonneg_left ht h.pos.le) _)

theorem Band.norm (h : Band D B C x y) (hb : safe D B x) : ‖y‖ ≤ P D := by
  rw [norm_iff (P_pos h.pos.le).le]
  intro i
  unfold P
  linarith [h.budget i,mul_le_mul_of_nonneg_left (hb i) h.pos.le]

def decay (f e : ℝ) := 1/e-f

theorem decay_nonneg (hf : f ≤ 1) (he : e ≤ 1) (hp : 0 < e) : 0 ≤ decay f e :=
  sub_nonneg.mpr (hf.trans ((le_div_iff₀ hp).mpr (by simpa)))

theorem decay_le_two (hf : 0 ≤ f) (he : 1/2 ≤ e) : decay f e ≤ 2 := by
  unfold decay
  have : 1/e ≤ 2 := (div_le_iff₀ (by linarith : 0 < e)).mpr (by linarith)
  linarith

theorem decay_mono (hf : a ≤ f) (he : b ≤ e) (hb : 0 < b) :
    decay f e ≤ decay a b :=
  sub_le_sub (one_div_le_one_div_of_le hb he) hf

theorem decay_loss (ha : a ≤ 1) (he : e ≤ 1) (hb : 0 < b) (hbe : b ≤ e) :
    f-a+(e-b)*a/b ≤ decay a b-decay f e := by
  have hp := hb.trans_le hbe
  have h : a*e ≤ 1 := (mul_le_of_le_one_left hp.le ha).trans he
  unfold decay
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hbe) (sub_nonneg.mpr h)]

theorem balance_loss (ha : a ≤ 1) (he : e ≤ 1) (hb : 1/2 ≤ b) (hbe : b ≤ e)
    (hs : 0 ≤ s) (t : ℝ) :
    f*s+e*t-2*max (a*s) (b*t) ≤ (decay a b-decay f e)*s := by
  have hp : 0 < b := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (decay_loss ha he hp hbe (f := f)) hs)
  have he' := hp.trans_le hbe
  rcases le_total (a*s) (b*t) with ht|ht
  · rw [max_eq_right ht]
    field_simp
    linarith [mul_nonneg (show 0 ≤ 2*b-e by linarith) (sub_nonneg.mpr ht)]
  rw [max_eq_left ht]
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht he'.le]

theorem Band.decay (h : Band D B C x y) (i) (hb : 1/2 ≤ widths D C i (other i)) :
    |y i| ≤ 1+(D*Coeff.decay (widths D C i i) (widths D C i (other i)) -
      D*Coeff.decay (widths D B i i) (widths D B i (other i)))* |x i| := by
  have he := balance_loss (width_bounds h.pos h.new i i).2 (width_bounds h.pos h.old i _).2
    hb (h.anti _ _) (abs_nonneg (x i)) |x (other i)| (f := widths D B i i)
  linarith [h.clip i,mul_le_mul_of_nonneg_left he h.pos.le]

