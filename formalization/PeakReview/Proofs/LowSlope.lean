module

public import PeakReview.Proofs.LowRates

/-! The conditional support bound and the piecewise slope tests. -/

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

theorem Live.r_bound (h : Live B p) : p.R B.q ≤ B.r := by
  rw [Box.r]
  split
  next he =>
    have ht : (0:ℝ) < B.t := Rat.cast_pos.mpr he.1
    have hm : (0:ℝ) < B.m := Rat.cast_pos.mpr he.2.1
    have hn : (0:ℝ) < B.n := Rat.cast_pos.mpr he.2.2
    let Y := 1+(B.J:ℝ)-B.t
    have hy : 0 ≤ Y :=
      (mul_nonneg (mul_nonneg (by norm_num) h.d.G01.1) hn.le).trans h.other_widths.1
    have hg : 2*p.G ≤ Y*(1/B.n) := by
      rw [←mul_div_assoc,mul_one,le_div_iff₀ hn]
      exact h.other_widths.1
    have hh : 2*p.H*p.s/p.v ≤ Y*(B.S/((B.t:ℝ)*B.m)) := by
      rw [←mul_div_assoc,div_le_div_iff₀ h.fall.vpos (mul_pos ht hm)]
      have hb := mul_le_mul h.other_widths.2 h.s_bound (s0 p) hy
      have hx := mul_le_mul_of_nonneg_right h.t_lower (mul_nonneg hy ((s0 p).trans h.s_bound))
      unfold Y at *
      linarith only [hx,mul_le_mul_of_nonneg_right hb ht.le]
    have hr : p.R B.q ≤ B.q/(B.t:ℝ)+p.G+p.H*p.s/p.v := by
      rw [Trial.R,add_div]
      have h₁ := div_le_div_of_nonneg_right h.d.support.2 h.fall.vpos.le
      rw [add_div,mul_div_cancel_right₀ _ h.fall.vpos.ne'] at h₁
      linarith only [h₁,div_le_div_of_nonneg_left h.fall.pos.le ht h.t_lower]
    push_cast
    refine le_min h.initial_r ?_
    rw [mul_assoc (2:ℝ) p.H p.s,mul_div_assoc] at hh
    unfold Y at *
    linarith only [hr,hg,hh]
  exact h.initial_r

theorem Live.k_nonneg (h : Live B p) : (0:ℝ) ≤ B.k :=
  (mul_nonneg h.d.e01.1 (v0 p)).trans h.k_bound
theorem Live.r_pos (h : Live B p) : (0:ℝ) < B.r := h.fall.ratio.1.trans_le h.r_bound

theorem Live.line (h : Live B p) : p.W B.q ≤ (B.k:ℝ)-B.c₀*p.s := by
  rw [Box.c₀];push_cast
  linarith only [h.fall.min_bound,h.k_bound,
    mul_le_mul_of_nonneg_right h.arange.1 (s0 p),mul_le_mul_of_nonneg_right h.r_bound (s0 p),
    mul_le_mul_of_nonneg_left (min_le_left p.s (p.e*p.v/p.a)) h.fall.ratio.1.le]

theorem Live.raw_bound (h : Live B p) : p.W B.q ≤ B.raw := by
  rw [Box.raw];push_cast
  refine h.line.trans (sub_le_sub le_rfl ?_)
  rcases le_total 0 (B.c₀:ℝ) with hc|hc
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left h.s_lower hc)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_left h.s_bound hc)

theorem Live.kink (h : Live B p) :
    p.W B.q ≤ (B.k:ℝ)+(1-2*B.a)*B.s+B.r*B.k/B.a := by
  have ht := (min_le_right p.s (p.e*p.v/p.a)).trans
    (div_le_div₀ h.k_nonneg h.k_bound h.ap h.arange.1)
  have he := (mul_le_mul_of_nonneg_left ht h.fall.ratio.1.le).trans
    (mul_le_mul_of_nonneg_right h.r_bound (div_nonneg h.k_nonneg h.ap.le))
  rw [←mul_div_assoc] at he
  linarith only [he,h.k_bound,h.fall.min_bound,mul_le_mul_of_nonneg_right h.arange.1 (s0 p),
    mul_le_mul_of_nonpos_left h.s_lower (show 1-2*(B.a:ℝ) ≤ 0 by linarith [h.nonneg.2.2.2.2])]

