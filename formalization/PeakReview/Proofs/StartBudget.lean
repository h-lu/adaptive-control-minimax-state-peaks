module

public import PeakReview.Proofs.ClipBudget

/-! The initial command and the first weighted test for small radii. -/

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

namespace Start

variable {U V : ℝ} {B C : Rows 2}

structure Budget (D H : ℝ) : Prop where
  pos : 0 < D
  low : D < 1/2
  base : 1 ≤ H
  size : H ≤ 1+2*D
  rate : 3*D*H ≤ 1+D

theorem Budget.product (h : Budget D H) : D*H ≤ 1/2 := by linarith [h.low,h.rate]
theorem Budget.peak (h : Budget D H) : P D ≤ 2+2*D := by unfold P;nlinarith [h.low,h.pos]
theorem Budget.first_le (h : Budget D H) : H ≤ P D := by unfold P;nlinarith [h.size]

theorem Budget.first (h : Budget D H) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ H) (ht' : t ≤ H)
    (hmin : s ≤ 1 ∨ t ≤ 1)
    (hu : U ≤ 1+D*(s+t)-2*D*max (a*s) (b*t)) (hv : V ≤ 1+D*(s+t)) :
    a*U+b*V ≤ 2+2*D := by
  have hd := h.pos
  let R := 1+D*(s+t)
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hbV : b*V ≤ R := (mul_le_mul_of_nonneg_left hv hb).trans (mul_le_of_le_one_left (by linarith) hb')
  rcases hmin with hh|hh
  · have ht₂ : 2*D*t ≤ 1 := by linarith [mul_le_mul_of_nonneg_left ht' hd.le,h.product]
    have hu' : U ≤ R-2*D*(b*t) := hu.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) _)
    have hp : 0 ≤ R-2*D*b*t := by
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2*D*t) hb']
    have he : a*U ≤ R-2*D*b*t := by
      linarith [mul_le_mul_of_nonneg_left hu' ha,mul_le_of_le_one_left hp ha']
    have hf : b*V ≤ b*R := mul_le_mul_of_nonneg_left hv hb
    have hg := mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ R-2*D*t by linarith)
    unfold R at he hf hg
    linarith [mul_le_of_le_one_right hd.le hh]
  have he : 0 ≤ 1+a-2*a^2 := by nlinarith
  have hu' : U ≤ R-2*D*(a*s) := hu.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) _)
  have h₁ : a*U+b*V ≤ (1+a)*(1+D*(H+1))-2*D*a^2*H := by
    have h₁ := mul_le_mul_of_nonneg_left hu' ha
    unfold R at h₁ hbV
    linarith [mul_nonneg (mul_nonneg hd.le he) (sub_nonneg.mpr hs'),
      mul_le_of_le_one_right (by positivity : 0 ≤ (1+a)*D) hh]
  have hh' : 0 ≤ 1+D-D*H-2*D*H*a := by
    have hp : 0 ≤ D*H := mul_nonneg hd.le (by linarith [h.base])
    linarith [h.rate,mul_le_of_le_one_right hp ha']
  linarith [mul_nonneg (sub_nonneg.mpr ha') hh']

theorem band_first (h : Budget D H) (hs : ‖x‖ ≤ H) (hm : ∀ i, |x i| ≤ 1 ∨ |x (other i)| ≤ 1)
    (hb : Band D B C x y) : safe D C y := by
  intro i
  apply h.first (width_bounds h.pos hb.new i i).1 (width_bounds h.pos hb.new i i).2
    (width_bounds h.pos hb.new i (other i)).1 (width_bounds h.pos hb.new i (other i)).2
    (abs_nonneg _) (abs_nonneg _) ((abs_coord x i).trans hs)
      ((abs_coord x (other i)).trans hs) (hm i) _ (hb.simple _ _)
  apply (hb.clip i).trans
  have hw := mul_le_mul_of_nonneg_left (weight_le h.pos hb.old i x) h.pos.le
  unfold weight at hw
  linarith

