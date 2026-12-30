module

public import PeakReview.Proofs.LowSlope

/-! The bound from the older observation and the crossing of the two affine estimates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace Low

variable {B : Box}

theorem Live.extra_bound (h : Live B p) :
    max 0 (p.R B.q/p.a-1)*max 0 (p.e*p.v-p.a*p.s) ≤ (B.extra:ℝ) := by
  rw [Box.extra];push_cast
  exact mul_le_mul (max_le_max le_rfl (sub_le_sub
    (div_le_div₀ h.r_pos.le h.r_bound h.ap h.arange.1) le_rfl))
    (max_le_max le_rfl (sub_le_sub h.k_bound
      (mul_le_mul h.arange.1 h.s_lower h.s_nonneg h.d.a0))) (le_max_left _ _) (le_max_left _ _)

theorem Live.half (h : Live B p) : 1/2 ≤ p.a := h.nonneg.2.2.2.2.trans h.arange.1

theorem Live.slope_pos (h : Live B p) (hn : 0 < B.n) : (0:ℝ) < B.slope := by
  have hp : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  rw [Box.slope];push_cast
  exact add_pos h.r_pos (div_pos (h.fall.vpos.trans_le h.t_bound) (by positivity))

theorem Live.slab_line (h : Live B p) (hn : 0 < B.n) :
    p.W B.q+reverseGain p ≤ (B.slope:ℝ)*p.s+B.offset+B.extra := by
  have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  have hn'' := hn'.trans_le h.nrange.1
  have hi : 0 ≤ 1+p.L-2*p.a*p.m := by
    linarith only [h.d.before.1,s0 p,mul_le_mul_of_nonneg_right h.d.af (m0 p)]
  have hb := div_le_div₀ (h.fall.vpos.le.trans h.t_bound) h.t_bound
    (show (0:ℝ) < 2*B.n by positivity)
    (mul_le_mul_of_nonneg_left h.nrange.1 (by norm_num))
  have hx := mul_le_mul hb (add_le_add h.i_bound (le_refl p.s)) (add_nonneg hi (s0 p))
    (div_nonneg (h.fall.vpos.le.trans h.t_bound) (by positivity))
  rw [Box.slope,Box.offset];push_cast
  rw [mul_div_right_comm (B.H:ℝ) (B.I:ℝ) (2*B.n)]
  linarith only [h.fall.older h.half hn'',h.extra_bound,hx,mul_le_mul_of_nonneg_right h.r_bound (s0 p)]

theorem Live.slab_bound (h : Live B p) (hn : 0 < B.n) :
    p.W B.q+reverseGain p ≤ B.slab := by
  rw [Box.slab];push_cast
  linarith only [h.slab_line hn,mul_le_mul_of_nonneg_left h.s_bound (h.slope_pos hn).le]

theorem Live.extra_zero (h : Live B p) (hc : 0 < B.c₀) : B.extra = 0 := by
  have ha : B.a ≤ 1 := by exact_mod_cast h.arange.1.trans h.d.a1
  rw [Box.c₀] at hc
  have hp := Rat.cast_pos.mp h.ap
  have hr : B.r/B.a ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [Box.extra,max_eq_left (sub_nonpos.mpr hr),zero_mul]

theorem Live.crossing (h : Live B p) (hn : 0 < B.n) : p.W B.q ≤ B.val := by
  have hh := le_min h.raw_bound
    ((le_add_of_nonneg_right (reverse_nonneg p)).trans (h.slab_bound hn))
  rw [Box.val]
  split
  next hc =>
    have hp : (0:ℝ) < B.c₀ := Rat.cast_pos.mpr hc
    have hl := h.slope_pos hn
    have he := h.slab_line hn
    rw [h.extra_zero hc,Rat.cast_zero,add_zero] at he
    push_cast
    refine le_min hh ?_
    rw [le_div_iff₀ (add_pos hl hp)]
    linarith only [mul_le_mul_of_nonneg_left h.line hl.le,
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (reverse_nonneg p)).trans he) hp.le]
  push_cast
  exact hh

