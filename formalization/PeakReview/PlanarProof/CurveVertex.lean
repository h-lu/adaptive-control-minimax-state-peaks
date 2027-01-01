module

public import PeakReview.PlanarProof.Curve

/-! The alternative branch of the minimum gives a concave quadratic.
Its vertex projected onto the closed interval suffices. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Curve
open Plane Plane.Coeff Plane.Coeff.Low

theorem vertex {l x u : ℝ} (z : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    x*(z-x) ≤ max l (min u (z/2)) * (z-max l (min u (z/2))) := by
  rcases le_total (z/2) l with h | h
  · rw [max_eq_left ((min_le_right u _).trans h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ x+l-z by linarith only [hl,h])]
  rw [max_eq_right (le_min (hl.trans hu) h)]
  rcases le_total u (z/2) with k | k
  · rw [min_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z-u-x by linarith only [hu,k])]
  rw [min_eq_right k]
  linarith only [sq_nonneg (x-z/2)]

def apex (a d J t l u : ℚ) := max l (min u ((a*d+1+J-t)/2))

def peakTest (a d c q J t s x g : ℚ) : Prop :=
  c*(a*d*x + (d*q+(1+J-x)*(x+t))) ≤ (g+(2*a-1)*s)*a*d

theorem from_vertex {a d c q J t s g l u : ℚ} {x : ℝ} (hc : (0:ℝ) ≤ c)
    (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ))
    (h : peakTest a d c q J t s (apex a d J t l u) g) :
    (c:ℝ)*(a*d*x + (d*q+(1+J-x)*(x+t))) ≤ (g+(2*a-1)*s)*a*d := by
  have hq := Rat.cast_le (K := ℝ) |>.mpr h
  unfold apex at hq
  push_cast at hq
  linarith only [hq,mul_le_mul_of_nonneg_left (vertex ((a:ℝ)*d+1+J-t) hl hu) hc]

def peakOK (B : Low.Box) : Prop :=
  let d := 2*B.n
  let t := d*B.S/(2*B.m)
  peakTest B.a d (rate B) B.q B.J t B.s (apex B.a d B.J t B.t B.H) B.goal

theorem exclude_peak {B : Low.Box} {p : Trial} (h : Live B p)
    (hm : 0 < B.m) (hn : 0 < B.n) (hok : peakOK B) : False := by
  have hm' : (0:ℝ) < B.m := Rat.cast_pos.mpr hm
  have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  have hg := support h hm' hn'
  have he := rate_bound h hn'
  have hc := h.d.e01.1.trans he
  have ha := h.ap
  have hk := from_vertex hc h.t_lower h.t_bound hok
  push_cast at hk
  have hx := (min_le_right p.s (p.e*p.v/p.a)).trans
    (div_le_div₀ (mul_nonneg hc (v0 p))
      (mul_le_mul_of_nonneg_right he (v0 p)) ha h.arange.1)
  have hf : p.W B.q+(2*(B.a:ℝ)-1)*B.s ≤
      (rate B:ℝ)*p.v+p.R B.q*((rate B:ℝ)*p.v/B.a) := by
    linarith only [h.fall.min_bound,mul_le_mul_of_nonneg_left hx h.fall.ratio.1.le,
      mul_le_mul_of_nonneg_right he (v0 p),mul_le_mul_of_nonneg_right h.arange.1 (s0 p),
      mul_le_mul_of_nonneg_left h.s_lower (show 0 ≤ 2*(B.a:ℝ)-1 by linarith [h.nonneg.2.2.2.2])]
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ ha] at hf
  apply h.violation.not_ge
  apply le_of_mul_le_mul_right _ (show 0 < (B.a:ℝ)*(2*B.n) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hf hn'.le,mul_le_mul_of_nonneg_left hg hc,hk]

end StatePeaks.Proof.PlanarProof.Curve
