module

public import PeakReview.Proofs.LowCross

/-!
In the small-radius nonpositive-slope branch, keep the second magnitude
x as a variable.  Eliminate the first magnitude using the two affine
inequalities.  The resulting quadratic has leading coefficient I ≥ 0
after clearing the positive denominators.  Testing both endpoints covers
the full closed interval, even when the endpoints coincide.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Curve
open Plane Plane.Coeff Plane.Coeff.Low

def bound (b d c I q J t x : ℝ) :=
  d * (c*x*x + b*I*x) + (d*c-I) * (d*q + (1+J-x)*(x+t))

theorem segment {l u x : ℝ} (b d c I q J t g : ℝ) (hi : 0 ≤ I)
    (hl : l ≤ x) (hu : x ≤ u)
    (left : bound b d c I q J t l ≤ g*d*(b*d+l))
    (right : bound b d c I q J t u ≤ g*d*(b*d+u)) :
    bound b d c I q J t x ≤ g*d*(b*d+x) := by
  rcases hl.eq_or_lt with rfl | hx
  · exact left
  have h := hx.trans_le hu
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have ht := mul_nonneg hi (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  unfold bound at *
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hl),mul_nonneg (sub_nonneg.mpr h.le) ht]

theorem eliminate {x s w b r d c I q J t g : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hr : 0 < r) (hrb : r ≤ b)
    (hc : I ≤ d*c) (h₁ : w ≤ c*x - (b-r)*s)
    (h₂ : d*w ≤ d*r*s+x*(I+s))
    (h₃ : d*(x*r) ≤ d*q+(1+J-x)*(x+t))
    (ht : bound b d c I q J t x ≤ g*d*(b*d+x)) : w ≤ g := by
  have hb := hr.trans_le hrb
  apply le_of_mul_le_mul_right _ (show 0 < d*(b*d+x) by positivity)
  have he : w*(b*d+x) ≤ c*x*x+b*I*x+(d*c-I)*(x*r) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d*r+x by positivity),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hrb)]
  unfold bound at ht
  linarith only [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hc),ht]

variable {B : Low.Box} {p : Trial}

theorem support (h : Live B p) (hm : (0:ℝ) < B.m) (hn : (0:ℝ) < B.n) :
    2*(B.n:ℝ)*(p.v*p.R B.q) ≤ 2*(B.n:ℝ)*B.q +
      (1+(B.J:ℝ)-p.v)*(p.v+2*(B.n:ℝ)*B.S/(2*B.m)) := by
  have hg : 2*p.G*B.n ≤ 1+(B.J:ℝ)-p.v := by
    linarith only [h.d.before.2.2.1,h.budgets.2,
      mul_le_mul_of_nonneg_left h.nrange.1 h.d.G01.1]
  have hh : 2*p.H*B.m ≤ 1+(B.J:ℝ)-p.v := by
    linarith only [h.d.before.2.2.2,h.budgets.2,
      mul_le_mul_of_nonneg_left h.mrange.1 h.d.H01.1]
  have ht : 2*(B.n:ℝ)*p.H*p.s ≤
      (1+(B.J:ℝ)-p.v)*(2*(B.n:ℝ)*B.S/(2*B.m)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < 2*B.m)]
    have hy : 0 ≤ 1+(B.J:ℝ)-p.v := (mul_nonneg
      (mul_nonneg (by norm_num) h.d.H01.1) hm.le).trans hh
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hh h.s_bound (s0 p) hy) hn.le]
  rw [Trial.R,mul_div_cancel₀ _ h.fall.vpos.ne']
  linarith only [ht,mul_le_mul_of_nonneg_right hg (v0 p),
    mul_le_mul_of_nonneg_left h.d.support.2 hn.le]

theorem slab (h : Live B p) (hn : (0:ℝ) < B.n) (hr : p.R B.q ≤ p.a) :
    2*(B.n:ℝ)*p.W B.q ≤ 2*(B.n:ℝ)*p.R B.q*p.s+p.v*((B.I:ℝ)+p.s) := by
  have hi : 0 ≤ 1+p.L-2*p.a*p.m := by
    linarith only [h.d.before.1,s0 p,mul_le_mul_of_nonneg_right h.d.af (m0 p)]
  have hx := mul_le_mul
    (div_le_div_of_nonneg_left (v0 p) (show (0:ℝ) < 2*B.n by positivity)
      (mul_le_mul_of_nonneg_left h.nrange.1 (by norm_num)))
    (add_le_add h.i_bound (le_refl p.s)) (add_nonneg hi (s0 p))
    (div_nonneg (v0 p) (by positivity))
  have he := h.fall.older h.half (hn.trans_le h.nrange.1)
  rw [max_eq_left (sub_nonpos.mpr ((div_le_one h.fall.apos).mpr hr)),zero_mul,add_zero] at he
  have hw : p.W B.q - p.R B.q*p.s ≤ p.v/(2*(B.n:ℝ))*((B.I:ℝ)+p.s) := by
    linarith only [he,hx,reverse_nonneg p]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < 2*B.n)] at hw
  linarith only [hw]

def check (b d c I q J t x g : ℚ) : Prop :=
  d * (c*x*x + b*I*x) + (d*c-I) * (d*q + (1+J-x)*(x+t)) ≤ g*d*(b*d+x)

theorem real {b d c I q J t x g : ℚ} (hc : check b d c I q J t x g) :
    bound b d c I q J t x ≤ (g:ℝ)*d*(b*d+x) := by
  unfold bound
  simpa using Rat.cast_le (K := ℝ) |>.mpr hc

def rate (B : Low.Box) : ℚ :=
  min (min 1 (1/(B.a+B.u))) (min ((1+B.M)/B.n) ((1+B.L-B.s)/(2*B.n)))

theorem rate_bound (h : Live B p) (hn : (0:ℝ) < B.n) : p.e ≤ rate B := by
  have he := mul_le_mul_of_nonneg_left h.nrange.1 h.d.e01.1
  unfold rate
  push_cast
  refine le_min (le_min h.d.e01.2 ((le_div_iff₀
    (add_pos_of_pos_of_nonneg h.ap (Rat.cast_nonneg.mpr h.up))).mpr h.new_cost.1)) ?_
  refine le_min ((le_div_iff₀ hn).mpr ?_) ((le_div_iff₀ (by positivity)).mpr ?_)
  · linarith only [he,h.mrange.2,(abs_le.mp h.d.past_balance).1,
      mul_le_of_le_one_left (m0 p) h.d.f01.2]
  linarith only [h.d.before.2.1,h.budgets.1,h.s_lower,he]

theorem first (h : Live B p) (hn : (0:ℝ) < B.n) :
    p.W B.q ≤ (rate B:ℝ)*p.v - (2*(B.a:ℝ)-1-p.R B.q)*p.s := by
  linarith only [h.fall.min_bound,mul_le_mul_of_nonneg_right (rate_bound h hn) (v0 p),
    mul_le_mul_of_nonneg_right h.arange.1 (s0 p),
    mul_le_mul_of_nonneg_left (min_le_left p.s (p.e*p.v/p.a)) h.fall.ratio.1.le]

theorem exclude (h : Live B p) (hm : 0 < B.m) (hn : 0 < B.n)
    (hc : 0 < B.c₀) (hi : B.I ≤ 2*B.n*rate B)
    (hl : check (2*B.a-1) (2*B.n) (rate B) B.I B.q B.J
      (2*B.n*B.S/(2*B.m)) B.t B.goal)
    (hu : check (2*B.a-1) (2*B.n) (rate B) B.I B.q B.J
      (2*B.n*B.S/(2*B.m)) B.H B.goal) : False := by
  have hm' : (0:ℝ) < B.m := Rat.cast_pos.mpr hm
  have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  have hr : (0:ℝ) < B.c₀ := Rat.cast_pos.mpr hc
  rw [Box.c₀] at hr
  push_cast at hr
  have hrb : p.R B.q ≤ 2*(B.a:ℝ)-1 := by linarith only [hr,h.r_bound]
  have hra : p.R B.q ≤ p.a := by linarith only [hrb,h.arange.1,h.d.a1]
  have hI : (0:ℝ) ≤ B.I := by
    linarith only [h.i_bound,h.d.before.1,s0 p,mul_le_mul_of_nonneg_right h.d.af (m0 p)]
  have hb := first h hn'
  have hci := Rat.cast_le (K := ℝ) |>.mpr hi
  have hleft := real hl
  have hright := real hu
  push_cast at hci hleft hright
  exact h.violation.not_ge (eliminate (by positivity) h.fall.vpos h.fall.ratio.1 hrb
    hci hb (slab h hn' hra) (support h hm' hn')
    (segment _ _ _ _ _ _ _ _ hI h.t_lower h.t_bound hleft hright))

end StatePeaks.Proof.PlanarProof.Curve
