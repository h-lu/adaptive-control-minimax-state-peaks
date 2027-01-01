module

public import PeakReview.PlanarProof.Curve

/-!
Endpoint inequalities for the two lines, with the second magnitude left
free.  After multiplication by that positive magnitude the quadratic is
either convex, or has nonnegative constant term and a nonpositive leading
coefficient.  In the latter case the left endpoint alone suffices.
-/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Curve
open Plane Plane.Coeff Plane.Coeff.Low

def value (a f q J t y x : ℝ) :=
  (a*x+f)*x + (q+(J-x)*(x+t))*y

theorem window {l u x : ℝ} (a f q J t y g : ℝ)
    (hc : 0 ≤ (q+J*t)*y) (hp : 0 < l) (hl : l ≤ x) (hu : x ≤ u)
    (left : value a f q J t y l ≤ g*l)
    (right : value a f q J t y u ≤ g*u) : value a f q J t y x ≤ g*x := by
  rcases hl.eq_or_lt with rfl | hx
  · exact left
  have h := hx.trans_le hu
  unfold value at *
  rcases le_total y a with he | he
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    have ht := mul_nonneg (sub_nonneg.mpr he)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hl),mul_nonneg (sub_nonneg.mpr h.le) ht]
  apply le_of_mul_le_mul_left _ hp
  have hp' := hp.trans hx
  have ht := mul_nonneg (sub_nonneg.mpr he)
    (mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hp.le hp'.le))
  linarith only [mul_le_mul_of_nonneg_left left hp'.le,ht,mul_nonneg (sub_nonneg.mpr hl) hc]

def ends (a f q J t y g l u : ℚ) : Prop :=
  (a*l+f)*l+(q+(J-l)*(l+t))*y ≤ g*l ∧
  (a*u+f)*u+(q+(J-u)*(u+t))*y ≤ g*u

theorem windowQ {a f q J t y g l u : ℚ} {x : ℝ} (h : ends a f q J t y g l u)
    (hc : 0 ≤ ((q:ℝ)+J*t)*y) (hp : 0 < l) (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ)) :
    value a f q J t y x ≤ g*x := by
  apply window _ _ _ _ _ _ _ hc (Rat.cast_pos.mpr hp) hl hu
  · simpa [value] using Rat.cast_le (K := ℝ) |>.mpr h.1
  simpa [value] using Rat.cast_le (K := ℝ) |>.mpr h.2

def affine (B : Low.Box) (y : ℚ) :=
  ends (2*B.n*rate B) (0-(2*B.a-1)*(2*B.n)*y)
    (2*B.n*B.q) (1+B.J) (2*B.n*B.S/(2*B.m)) y (B.goal*(2*B.n)) B.t B.H

def previous (B : Low.Box) :=
  ends (B.I+B.S) (2*B.n*B.extra)
    (2*B.n*B.q) (1+B.J) (2*B.n*B.S/(2*B.m)) B.S (B.goal*(2*B.n)) B.t B.H

variable {B : Low.Box} {p : Trial}

theorem at_point (h : Live B p) (ht : 0 < B.t)
    {a f y : ℚ} (hy : (0:ℝ) ≤ y)
    (hc : ends a f (2*B.n*B.q) (1+B.J) (2*B.n*B.S/(2*B.m)) y (B.goal*(2*B.n)) B.t B.H) :
    value a f (2*(B.n:ℝ)*B.q) (1+B.J) (2*(B.n:ℝ)*B.S/(2*B.m)) y p.v ≤
      B.goal*(2*(B.n:ℝ))*p.v := by
  have hJ : (0:ℝ) ≤ 1+B.J := by
    linarith only [h.d.before.2.2.1,h.budgets.2,mul_nonneg h.d.G01.1 (n0 p),v0 p]
  have hm := h.nonneg.1
  have hn := h.nonneg.2.1
  have hs := (s0 p).trans h.s_bound
  have hq := h.fall.pos
  have hx := windowQ hc (by push_cast; positivity) ht h.t_lower h.t_bound
  push_cast at hx
  exact hx

theorem exclude_line (h : Live B p) (hm : 0 < B.m) (hn : 0 < B.n)
    (ht : 0 < B.t) (ls : affine B B.s) (us : affine B B.S) : False := by
  have hm' : (0:ℝ) < B.m := Rat.cast_pos.mpr hm
  have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  have hw := first h hn'
  have hg := support h hm' hn'
  have hv := h.fall.vpos
  have part : ∀ y : ℚ, (0:ℝ) ≤ y → affine B y →
      (rate B:ℝ)*p.v - (2*(B.a:ℝ)-1-p.R B.q)*y ≤ B.goal := by
    intro y hy htest
    have hp := at_point h ht hy htest
    unfold value at hp
    push_cast at hp
    apply le_of_mul_le_mul_right _ (show 0 < 2*(B.n:ℝ)*p.v by positivity)
    linarith only [hp,mul_le_mul_of_nonneg_right hg hy]
  apply h.violation.not_ge
  apply hw.trans
  rcases le_total 0 (2*(B.a:ℝ)-1-p.R B.q) with he | he
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h.s_lower he) _).trans
      (part _ h.s_nonneg ls)
  exact (sub_le_sub_left (mul_le_mul_of_nonpos_left h.s_bound he) _).trans
    (part _ ((s0 p).trans h.s_bound) us)

theorem exclude_previous (h : Live B p) (hm : 0 < B.m) (hn : 0 < B.n)
    (ht : 0 < B.t) (hok : previous B) : False := by
  have hm' : (0:ℝ) < B.m := Rat.cast_pos.mpr hm
  have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
  have hv := h.fall.vpos
  have hs := (s0 p).trans h.s_bound
  have hg := support h hm' hn'
  have hp := at_point h ht hs hok
  unfold value at hp
  push_cast at hp
  have hi : 0 ≤ 1+p.L-2*p.a*p.m := by
    linarith only [h.d.before.1,s0 p,mul_le_mul_of_nonneg_right h.d.af (m0 p)]
  have hx := mul_le_mul
    (div_le_div_of_nonneg_left hv.le (show (0:ℝ) < 2*B.n by positivity)
      (mul_le_mul_of_nonneg_left h.nrange.1 (by norm_num)))
    (add_le_add h.i_bound h.s_bound) (add_nonneg hi (s0 p))
    (div_nonneg hv.le (by positivity))
  have hw : p.W B.q - p.R B.q*B.S-B.extra ≤ p.v/(2*(B.n:ℝ))*((B.I:ℝ)+B.S) := by
    linarith only [h.fall.older h.half (hn'.trans_le h.nrange.1),hx,reverse_nonneg p,
      h.extra_bound,mul_le_mul_of_nonneg_left h.s_bound h.fall.ratio.1.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < 2*B.n)] at hw
  apply h.violation.not_ge
  apply le_of_mul_le_mul_right _ (show 0 < 2*(B.n:ℝ)*p.v by positivity)
  linarith only [mul_le_mul_of_nonneg_right hw hv.le,mul_le_mul_of_nonneg_right hg hs,hp]

end StatePeaks.Proof.PlanarProof.Curve
