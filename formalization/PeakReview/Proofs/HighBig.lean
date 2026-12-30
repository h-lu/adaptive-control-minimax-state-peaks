module

public import PeakReview.Proofs.HighLoss

/-! The large-product pair of endpoint tests in the original box. -/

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

theorem Live.FS (h : Live B p) : p.f*p.s ≤ (B.F:ℝ)*B.S :=
  mul_le_mul h.frange.2 h.s_bound (s0 p) (h.d.f01.1.trans h.frange.2)

theorem Live.g_bound (h : Live B p) : 3/4+p.f*p.s ≤ B.g := by
  rw [Box.g];push_cast;exact add_le_add le_rfl h.FS

theorem Live.g_pos (h : Live B p) : (0:ℝ) < B.g := by
  linarith only [h.g_bound,mul_nonneg h.d.f01.1 (s0 p)]

theorem Live.y_bound (h : Live B p) : (B.y:ℝ) ≤ p.e*p.v ∧ p.e*p.v ≤ B.Y := by
  rw [Box.y,Box.Y];push_cast
  exact ⟨h.et,mul_le_mul h.erange.2 h.t_bound (v0 p) (h.d.e01.1.trans h.erange.2)⟩

theorem Live.val_bound (h : Live B p) (hl : (M:ℝ) ≤ slack p) : p.r ≤ B.val M := by
  rw [Box.val];push_cast
  unfold slack at hl
  exact le_min h.budget.2 (by linarith only [hl,h.s_bound,h.t_bound])

def big (p : Trial) := p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s) ≤ 2 ∧
    (p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r) ≤ 7

theorem Live.big_upper (h : Live B p) (hy : 3/4+p.f*p.s ≤ p.e*p.v) :
    (3/4+p.f*p.s)/p.v ≤ B.upper := by
  have hv : 0 < p.v := by
    linarith only [hy,mul_nonneg h.d.f01.1 (s0 p),mul_le_of_le_one_left (v0 p) h.d.e01.2]
  have he := ((div_le_iff₀ hv).mpr hy).trans h.erange.2
  rw [Box.upper]
  split
  next ht =>
    push_cast
    exact le_min he (div_le_div₀ h.g_pos.le h.g_bound (Rat.cast_pos.mpr ht) h.trange.1)
  exact he

theorem Live.big_test (h : Live B p) (hl : (M:ℝ) ≤ slack p)
    (hy : 3/4+p.f*p.s ≤ p.e*p.v)
    (hh : ¬(2 < B.E*B.val M-(2-B.E)*max (3/4) (B.y-B.F*B.S) ∨
      2*(2+2*(3/4)) < (B.E+B.upper)*(3/4+B.val M))) : big p := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hh
  have ha := real_le (le_of_not_gt h₁)
  have hb := real_le (le_of_not_gt h₂)
  push_cast at ha hb
  have hr := h.val_bound hl
  have he := h.d.e01.1.trans h.erange.2
  constructor
  · have hm : max (3/4) ((B.y:ℝ)-B.F*B.S) ≤ p.e*p.v-p.f*p.s :=
      max_le (by linarith) (sub_le_sub h.y_bound.1 h.FS)
    have h₀ : (0:ℝ) ≤ max (3/4) ((B.y:ℝ)-B.F*B.S) := le_max_of_le_left (by norm_num)
    linarith only [ha,mul_le_mul h.erange.2 hr h.d.support.1 he,
      mul_le_mul (sub_le_sub (le_refl 2) h.erange.2) hm h₀ (by linarith [h.d.e01.2])]
  have h₀ := div_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 3/4)
    (mul_nonneg h.d.f01.1 (s0 p))) (v0 p)
  have hm := add_le_add h.erange.2 (h.big_upper hy)
  have hn := (add_nonneg h.d.e01.1 h₀).trans hm
  linarith only [hb,mul_le_mul hm (add_le_add (le_refl (3/4)) hr)
    (by linarith [h.d.support.1]) hn]

theorem Region.final_tests (h : Region B p M N) (hr : (B.finish M N).isSome) :
    (B.last M N).isSome ∧ (3/4+p.f*p.s ≤ p.e*p.v → big p) := by
  have hj := (Rat.cast_le.mp (h.j_bound.2.trans h.hn)).not_gt
  rw [Box.finish,ite_eq_right hj] at hr
  split at hr
  · split at hr
    · contradiction
    next hh => exact ⟨hr,fun hy => h.big_test h.loss_bounds.2 hy hh⟩
  next hh =>
    refine ⟨hr,fun hy => (hh ?_).elim⟩
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith only [hy,h.fs,h.y_bound.2]

