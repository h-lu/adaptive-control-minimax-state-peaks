module

public import PeakReview.Proofs.LowTight

/-! The guarded bounds on the transverse product and slope in Appendix B.5. -/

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

theorem Live.safe (h : Live B p) :
    p.f*p.s+p.e*p.v ≤ B.T ∧ p.r ≤ B.T := by
  unfold Box.T;push_cast
  exact ⟨by linarith [h.d.safe,h.top],by linarith [h.d.support.2,h.d.other_safe,h.top]⟩

theorem Live.new_cost (h : Live B p) :
    p.e*((B.a:ℝ)+B.u) ≤ 1 ∧ p.e*((B.a:ℝ)+B.w) ≤ 1 := by
  have ha := h.arange.1.trans h.d.af
  have hp : (0:ℝ) ≤ B.u := Rat.cast_nonneg.mpr h.up
  constructor
  · exact (mul_le_mul h.d.past.2.1 (add_le_add (ha.trans h.d.past.1) le_rfl)
      (add_nonneg h.ap.le hp) (h.d.prev01 _ _).1).trans h.old.1
  unfold Box.w;push_cast
  exact (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) h.d.e01.1).trans
    (h.d.prefix.cost (Nat.le_succ p.t) p.i h.top (constants B).1 (constants B).2 h.s_lower)

theorem Live.initial_k (h : Live B p) : p.e*p.v ≤ B.k₀ := by
  have hu : (0:ℝ) ≤ B.u := Rat.cast_nonneg.mpr h.up
  have hw : (0:ℝ) ≤ B.w := by
    rw [Box.w];push_cast
    exact le_min h.fall.pos.le (div_nonneg (le_max_left _ _) h.Dp.le)
  rw [Box.k₀];push_cast
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (mul_le_of_le_one_left (v0 p) h.d.e01.2).trans h.t_bound
  · linarith only [h.safe.1,mul_le_mul (h.arange.1.trans h.d.af) h.s_lower
      h.s_nonneg h.d.f01.1]
  · rw [le_div_iff₀ (add_pos_of_pos_of_nonneg h.ap hu)]
    linarith only [mul_le_mul_of_nonneg_right h.new_cost.1 (v0 p),h.t_bound]
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg h.ap hw)]
  linarith only [mul_le_mul_of_nonneg_right h.new_cost.2 (v0 p),h.t_bound]

theorem Live.k_bound (h : Live B p) : p.e*p.v ≤ B.k := by
  rw [Box.k]
  split
  next hn =>
    have hn' : (0:ℝ) < B.n := Rat.cast_pos.mpr hn
    have he := mul_le_mul_of_nonneg_left h.nrange.1 h.d.e01.1
    have hi : p.e*B.n ≤ 1+(B.M:ℝ) := by
      linarith only [he,h.mrange.2,(abs_le.mp h.d.past_balance).1,
        mul_le_of_le_one_left (m0 p) h.d.f01.2]
    have hj : 2*p.e*B.n ≤ 1+(B.L:ℝ)-B.s := by
      linarith only [h.d.before.2.1,h.budgets.1,h.s_lower,he]
    push_cast
    refine le_min h.initial_k (le_min ?_ ?_)
    · rw [le_div_iff₀ hn']
      linarith only [mul_le_mul h.t_bound hi (mul_nonneg h.d.e01.1 hn'.le)
        (h.fall.vpos.le.trans h.t_bound)]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*B.n)]
    linarith only [mul_le_mul h.t_bound hj (mul_nonneg (by linarith [h.d.e01.1]) hn'.le)
      (h.fall.vpos.le.trans h.t_bound)]
  exact h.initial_k

theorem Live.initial_r (h : Live B p) : p.R B.q ≤ B.r₀ := by
  have h₁ : p.R B.q ≤ 2*(B.A:ℝ) := by linarith [h.fall.ratio.2,h.arange.2]
  rw [Box.r₀]
  split
  next ht =>
    have ht' : (0:ℝ) < B.t := Rat.cast_pos.mpr ht
    push_cast
    exact le_min h₁ (div_le_div₀ (add_nonneg h.fall.pos.le
      (h.d.support.1.trans h.safe.2)) (add_le_add le_rfl h.safe.2) ht' h.t_lower)
  push_cast
  exact h₁

theorem Live.other_widths (h : Live B p) :
    2*p.G*B.n ≤ 1+(B.J:ℝ)-B.t ∧ 2*p.H*B.m ≤ 1+(B.J:ℝ)-B.t := by
  exact ⟨by linarith only [h.d.before.2.2.1,h.budgets.2,h.t_lower,
    mul_le_mul_of_nonneg_left h.nrange.1 h.d.G01.1],
    by linarith only [h.d.before.2.2.2,h.budgets.2,h.t_lower,
      mul_le_mul_of_nonneg_left h.mrange.1 h.d.H01.1]⟩

