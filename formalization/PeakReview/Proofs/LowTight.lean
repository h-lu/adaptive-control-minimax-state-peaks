module

public import PeakReview.Proofs.LowData

/-! Soundness of the simultaneous state and budget tightening on low-slope boxes. -/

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

theorem ends_bound {M N a b v c : ℚ} {u x : ℝ}
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hf : (a:ℝ) ≤ f) (hg : f ≤ b)
    (he : 0 ≤ e) (he' : e ≤ 1) (hc : e*(f+v) ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ M) (hx : 0 ≤ x) (hx' : x ≤ N)
    (hl : f*u+e*x ≤ c) : f*u+e*x ≤ (twoEnds M N a b v c:ℝ) := by
  have ha' : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have hm := Rat.cast_nonneg.mp (hu.trans hu')
  have hn := Rat.cast_nonneg.mp (hx.trans hx')
  have hab := Rat.cast_le.mp (hf.trans hg)
  have he₁ : e*max 1 (f+(v:ℝ)) ≤ 1 := by
    rw [mul_max_of_nonneg _ _ he,mul_one]
    exact max_le he' hc
  have he₂ : e*x ≤ (N:ℝ)/max 1 (f+(v:ℝ)) := by
    rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    linarith only [mul_le_mul_of_nonneg_right he₁ hx,hx']
  have hh := (Boxes.twoCandidates M N a b v c hm hn ha hab hv).2
    ⟨_,⟨hf,hg⟩,rfl⟩
  exact le_trans (le_min hl (add_le_add (mul_le_mul_of_nonneg_left hu' (ha'.trans hf)) he₂)) hh

theorem Live.budgets (h : Live B p) : p.L ≤ B.L ∧ J p ≤ B.J := by
  have ha := h.arange.1.trans (h.d.af.trans h.d.past.1)
  have hl : p.L ≤ ((B.cap-1:ℚ):ℝ) := by push_cast;rw [scale];exact h.d.Lcap h.top
  have hj : J p ≤ ((B.cap-1:ℚ):ℝ) := by push_cast;rw [scale];exact h.d.Jcap h.top
  exact ⟨ends_bound (Rat.cast_nonneg.mp h.ap.le) h.up ha
    (show f₀ p ≤ ((1:ℚ):ℝ) by push_cast;exact h.d.past1.1)
    (h.d.prev01 _ _).1 h.d.past1.2.1 h.old.1 (m0 p) h.mrange.2 (n0 p) h.nrange.2 hl,
    ends_bound le_rfl h.vp
      (show ((0:ℚ):ℝ) ≤ g₀ p by push_cast;exact (h.d.prev01 _ _).1) h.g_upper
      (h.d.prev01 _ _).1 h.d.past1.2.2.2 h.old.2 (n0 p) h.nrange.2 (m0 p) h.mrange.2 hj⟩

theorem Live.i_bound (h : Live B p) : 1+p.L-2*p.a*p.m ≤ B.I := by
  rw [Box.I];push_cast
  linarith only [h.budgets.1,mul_le_mul h.arange.1 h.mrange.1 h.nonneg.1 h.d.a0]

theorem Live.s_bound (h : Live B p) : p.s ≤ B.S := by
  rw [Box.S];push_cast
  exact le_min h.srange.2 (by linarith only [h.i_bound,h.d.before.1,
    mul_le_mul_of_nonneg_right h.d.af (m0 p)])

theorem Live.t_bound (h : Live B p) : p.v ≤ B.H := by
  rw [Box.H];push_cast
  refine le_min h.trange.2 ?_
  have hz := mul_nonneg h.d.G01.1 (n0 p)
  linarith only [h.d.before.2.2.1,h.budgets.2,hz]

theorem Live.threshold_bound (h : Live B p) : (B.goal:ℝ) ≤ (2+2*(B.q:ℝ))/p.a-B.q := by
  unfold Box.goal Box.C;push_cast
  exact sub_le_sub (div_le_div_of_nonneg_left
    (by have := h.fall.pos;positivity) h.fall.apos h.arange.2) le_rfl

theorem Live.violation (h : Live B p) : (B.goal:ℝ) < p.W B.q :=
  h.threshold_bound.trans_lt (h.fall.violation h.bad)

theorem Live.sufficient (h : Live B p) (he : p.W B.q ≤ (B.goal:ℝ)+1/5) :
    p.excess ≤ p.a/5 := by
  have hh := mul_le_mul_of_nonneg_left
    (show p.W B.q-((2+2*(B.q:ℝ))/p.a-B.q) ≤ 1/5 by linarith [h.threshold_bound]) h.d.a0
  linarith only [h.fall.goal,hh]

theorem Live.sum (h : Live B p) : p.W B.q ≤ p.e*p.v+p.s := by
  linarith only [h.fall.safe,mul_le_of_le_one_left (s0 p) h.d.f01.2]

theorem Live.domain (h : Live B p) : (B.goal:ℝ) < p.s+p.v := by
  linarith only [h.violation,h.sum,mul_le_of_le_one_left (v0 p) h.d.e01.2]

theorem Live.s_lower (h : Live B p) : (B.s:ℝ) ≤ p.s := by
  rw [Box.s];push_cast
  exact max_le h.srange.1 (by linarith only [h.domain,h.t_bound])

theorem Live.t_lower (h : Live B p) : (B.t:ℝ) ≤ p.v := by
  rw [Box.t];push_cast
  exact max_le h.trange.1 (by linarith only [h.domain,h.s_bound])

theorem Live.s_nonneg (h : Live B p) : (0:ℝ) ≤ B.s := by
  rw [Box.s];push_cast
  exact le_max_of_le_left h.nonneg.2.2.1

