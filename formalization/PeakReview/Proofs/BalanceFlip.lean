module

public import PeakReview.Proofs.BalanceNumbers

/-! One sign reversal suffices when the original projected gain is below target. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

theorem failure (h : Slopes b c B) (hx : 0 < X) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : offset b c t ≤ 1) (hf : ¬enough b c t X H) :
    weight b c t*(1-t/2)/2 < 2*H/X := by
  rw [enough,denom_one h ht' hr,mul_one,not_le] at hf
  have hc := h.c0
  have hb : b/(1+c) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+c)]
    linarith [h.bc]
  have he : 1-t/2 ≤ estimate b c t :=
    le_trans (by nlinarith) (est_j ..)
  have hw : 0 ≤ weight b c t := by linarith [weight_t b c t]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hw) hx.le
  rw [lt_div_iff₀ hx]
  linarith

theorem ratio_boost {u : ℝ} (h : Slopes b c B) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ 1) (he : t+weight b c t*(1-t/2)/2 < u) :
    23/24+9*c/32 < u := by
  have h0 : 0 ≤ 1-t/2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (weight_t b c t) h0
  have hsmall : t < 1/2 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ht')]
  have h₂ : 2-3*t/2+c*(1-t/2) ≤ weight b c t := by
    apply le_trans _ (weight_offset ..)
    unfold offset
    nlinarith [h.bc]
  have h₃ := mul_le_mul_of_nonneg_right h₂ h0
  have h₄ : 9/16 ≤ (1-t/2)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h₄ h.c0,sq_nonneg (3*t-1)]

theorem reversed_gain (h : Slopes b c B) (hx : (2+B)*H ≤ X) (hh : 0 < H)
    (hb : 1/3 < b) (ht : 23/24+9*c/32 < t) (ht' : t ≤ 1) : enough b c t X H := by
  have hc := h.c0
  have ht0 : 23/24 < t := by linarith
  have hden : offset b c t ≤ 1 := by unfold offset;nlinarith
  have hu : c/(1+b) ≤ 3*c/4 := by
    rw [div_le_iff₀ (by linarith : 0 < 1+b)]
    nlinarith
  have hl : 8/9 ≤ estimate b c t := le_trans (by linarith) (est_i ..)
  have hw : 47/24 ≤ weight b c t := le_trans (by linarith) (weight_t ..)
  have hp : 7/3*H ≤ X := le_trans (by nlinarith [h.bB]) hx
  rw [enough,denom_one h ht' hden,mul_one]
  apply le_trans _ (mul_le_mul
    (mul_le_mul hw hl (by norm_num) (by linarith)) hp (by positivity)
    (by exact mul_nonneg (by linarith) (by linarith)))
  linarith

theorem choose_estimate (h : Slopes b c B) (hx : (2+B)*H ≤ X) (hh : 0 < H)
    (ht : t ≤ 1) (hg : 2*H ≤ (1-t)*X) :
    enough b c t X H ∨ enough b c (t+2*H/X) X H := by
  have hB := h.b0.trans h.bB
  have hx0 : 0 < X := (mul_pos (by positivity : 0 < 2+B) hh).trans_le hx
  rcases le_total t 0 with hn|hn
  · exact .inl (negative h hx hh hn)
  rcases le_total 1 (offset b c t) with hr|hr
  · exact .inl (high_offset h hx hh hn hr)
  rcases le_or_gt b (1/3) with hb|hb
  · exact .inl (small_slope h hx0 hn ht hr hb hg)
  by_cases hf : enough b c t X H
  · exact .inl hf
  have hu : t+2*H/X ≤ 1 := by linarith [(div_le_iff₀ hx0).mpr hg]
  exact .inr (reversed_gain h hx hh hb
    (ratio_boost h hn ht hu (add_lt_add_right (failure h hx0 hn ht hr hf) _)) hu)

