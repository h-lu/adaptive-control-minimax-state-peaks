module

public import PeakReview.Proofs.HighBig

/-! The two real quadratics, cap bound, and optional intersection test of B.2. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

variable {A : ℚ}

theorem Live.left_first (h : Live B p) : leftTerm p ≤ p.a*((B.g:ℝ)-B.y) :=
  h.d.left₁.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub h.g_bound h.y_bound.1) h.d.a0)

theorem Live.left_second (h : Live B p) : leftTerm p ≤ p.a*((B.g:ℝ)-B.S*p.a) := by
  apply h.d.left₂.trans
  apply mul_le_mul_of_nonneg_left _ h.d.a0
  rw [Box.g];push_cast
  linarith only [mul_le_mul (sub_le_sub h.frange.2 (le_refl p.a)) h.s_bound (s0 p)
    (sub_nonneg.mpr (h.d.af.trans h.frange.2))]

theorem Live.left_third (h : Live B p) : leftTerm p ≤ p.a*((B.g:ℝ)+B.Y-2*B.s*p.a) := by
  apply h.d.left₃.trans
  apply mul_le_mul_of_nonneg_left _ h.d.a0
  linarith only [h.g_bound,h.y_bound.2,mul_le_mul_of_nonneg_left h.srange.1 h.d.a0]

theorem Live.quad (h : Live B p) (hy : p.e*p.v ≤ 3/4+p.f*p.s) (ha : p.a ≤ A) :
    leftTerm p ≤ B.quadratic A := by
  have hg := Rat.cast_pos.mp h.g_pos
  have hs := Rat.cast_nonneg.mp ((s0 p).trans h.s_bound)
  have hs' := Rat.cast_nonneg.mp h.s0'
  have ht := Rat.cast_nonneg.mp ((mul_nonneg h.d.e01.1 (v0 p)).trans h.y_bound.2)
  have hu := Rat.cast_nonneg.mp (h.d.a0.trans ha)
  have hq := Boxes.quadratic_le (add_nonneg hg.le ht)
    (show 0 ≤ 2*B.s by positivity) hu h.d.a0 ha
  push_cast at hq
  rw [Box.quadratic,Rat.cast_min,Rat.cast_min,Rat.cast_mul,Rat.cast_sub]
  exact le_min (h.left_first.trans (mul_le_mul_of_nonneg_right ha
    (sub_nonneg.mpr (h.y_bound.1.trans (hy.trans h.g_bound)))))
    (le_min (h.left_second.trans (Boxes.quadratic_le hg.le hs hu h.d.a0 ha))
      (h.left_third.trans hq))

theorem Live.tight_cap (h : Live B p) (hy : p.e*p.v ≤ 3/4+p.f*p.s) (ha : p.a ≤ A) :
    leftTerm p ≤ B.tight A := by
  rw [Box.tight]
  split
  next he =>
    have hp : (0:ℝ) < B.s := Rat.cast_pos.mpr he.1
    have hg := real_le he.2
    push_cast at hg
    push_cast
    refine le_min (h.quad hy ha) ?_
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*B.s)]
    rcases le_total (2*(B.s:ℝ)*p.a) (B.y+(B.Y:ℝ)) with hm|hm
    · linarith only [mul_le_mul_of_nonneg_right h.left_first hp.le,
        mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (h.y_bound.1.trans (hy.trans h.g_bound)))]
    have ht : (B.g:ℝ)-B.y ≤ 2*B.s*p.a := by linarith
    linarith only [mul_le_mul_of_nonneg_right h.left_third hp.le,
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
  exact h.quad hy ha

