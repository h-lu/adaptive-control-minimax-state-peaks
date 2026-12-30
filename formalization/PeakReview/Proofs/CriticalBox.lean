module

public import PeakReview.Proofs.Critical

/-! The crossing region and the cost of moving away from the cubic equality. -/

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

namespace Critical

variable {M N Y Z U B : ℝ}

theorem Zone.k_range (h : Zone p) : 989/1000 ≤ κ p ∧ κ p ≤ 1 := by
  have he : max 0 (p.m-threshold-8/5*(1-p.a)) ≤ over p.m :=
    max_le_max le_rfl (by linarith [h.d.a1])
  unfold κ
  constructor <;> linarith only [he,(over_limit h.mhi).2,
    le_max_left 0 (p.m-threshold-8/5*(1-p.a))]

theorem Zone.paid (_h : Zone p) :
    1/5*over p.m ≤ 3/4*(1-p.a)+11/5*(1-κ p) := by
  unfold over κ
  have hn := le_max_left 0 (p.m-threshold-8/5*(1-p.a))
  have hm := le_max_right 0 (p.m-threshold-8/5*(1-p.a))
  rcases max_choice 0 (p.m-threshold) with he|he <;> rw [he] <;> linarith [_h.d.a1]

theorem Zone.new_width (h : Zone p) : p.e ≤ κ p := by
  rcases le_total p.e (24/25) with he|he
  · linarith [h.k_range.1]
  have ha₀ : p.a ≤ f₀ p := h.d.af.trans h.d.past.1
  have he₀ := h.d.past.2.1
  have h₁ : (5/8)*(p.m-threshold) ≤ earlier threshold (3/4) p.m := by
    have hh : p.m-threshold ≤ over p.m := le_max_right _ _
    linarith only [hh,over_cost h.mhi,(over_limit h.mhi).1]
  have h₂ : p.e*(p.a+(5/8)*(p.m-threshold)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (add_le_add ha₀ h₁) h.d.e01.1).trans
      ((mul_le_mul_of_nonneg_right he₀ (add_nonneg (h.d.prev01 _ _).1
        ((mul_nonneg (by norm_num) (over_limit h.mhi).1).trans (over_cost h.mhi)))).trans h.info.1)
  rcases le_total (p.m-threshold-8/5*(1-p.a)) 0 with hb|hb
  · rw [κ,max_eq_left hb];linarith [h.d.e01.2]
  rw [κ,max_eq_right hb]
  linarith only [h₂,mul_le_mul_of_nonneg_right he hb]

theorem Zone.upper_range (h : Zone p) : 17/5 ≤ upper p ∧ upper p ≤ 7/2 := by
  have hc := credit_limit h.nlo h.nhi
  unfold upper
  constructor <;> linarith [h.mlo,h.mhi]

theorem Zone.offset_range (h : Zone p) : 93/100 ≤ offset p ∧ offset p ≤ 11/10 := by
  unfold offset credit
  constructor <;> linarith only [(over_limit h.mhi).1,(over_limit h.mhi).2,
    h.mlo,h.nlo,h.mhi,h.nhi,mul_le_of_le_one_left h.mp.le h.d.a1,
    mul_le_mul_of_nonneg_right h.alo h.mp.le]

theorem Zone.s_bound (h : Zone p) : p.s ≤ offset p := by
  unfold offset
  linarith only [h.d.before.1,h.past.1,mul_le_mul_of_nonneg_right h.d.af h.mp.le]

theorem Zone.v_bound (h : Zone p) : p.v ≤ upper p := by
  unfold upper
  linarith only [h.d.before.2.2.1,h.past.2,mul_nonneg h.d.G01.1 h.np.le]

theorem Zone.s_hi (h : Zone p) : p.s ≤ 11/10 := h.s_bound.trans h.offset_range.2

