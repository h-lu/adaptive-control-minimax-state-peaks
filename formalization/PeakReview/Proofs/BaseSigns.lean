module

public import PeakReview.Proofs.BasePoint

/-! Signs of the finite differences on the four sides of the algebraic point. -/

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

theorem Zone.y_bounds (h : Zone p) : 4/5 ≤ yRate p ∧ yRate p ≤ 89/100 := by
  have hf := h.factor_bounds
  have hb := base_bounds
  unfold yRate
  constructor
  · linarith only [mul_le_mul (show 1-baseB ≤ 14/25 by linarith) hf.2
      (by linarith) (by norm_num)]
  linarith only [mul_le_mul (show 11/20 ≤ 1-baseB by linarith) hf.1 (by norm_num) (by linarith)]

theorem Zone.m_sign (h : Zone p) :
    (yRate p-baseB)*(p.m-threshold)-77/100*baseB*over p.m ≤ 1/5*over p.m := by
  rcases le_total p.m threshold with hm|hm
  · rw [over,max_eq_left (sub_nonpos.mpr hm)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ yRate p-baseB by linarith [h.y_bounds.1,base_bounds.2]) (sub_nonpos.mpr hm)]
  rw [over,max_eq_right (sub_nonneg.mpr hm)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (show yRate p-177/100*baseB-1/5 ≤ 0 by linarith [h.y_bounds.2,base_bounds.1])
      (sub_nonneg.mpr hm)]

theorem Zone.n_sign (h : Zone p) :
    (yRate p-baseB+2*baseB*factor p)*(p.nMag-threshold)-77/100*yRate p*over p.nMag ≤ 0 := by
  have hf := h.factor_bounds
  have hb := base_bounds
  rcases le_total p.nMag threshold with hn|hn
  · rw [over,max_eq_left (sub_nonpos.mpr hn)]
    have hp : 0 ≤ yRate p-baseB+2*baseB*factor p := by
      linarith only [h.y_bounds.1,hb.2,mul_nonneg (show 0 ≤ baseB by linarith)
        (show 0 ≤ factor p by linarith)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hn)]
  rw [over,max_eq_right (sub_nonneg.mpr hn)]
  have hp : 23/100*yRate p-baseB+2*baseB*factor p ≤ 0 := by
    have hu := mul_le_mul (show 223/100*baseB-23/100 ≤ 1547/2000 by linarith)
      hf.2 (by linarith) (by norm_num)
    unfold yRate
    linarith only [hu,hb.1]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hn)]

theorem Zone.a_bound (h : Zone p) : aRate p ≤ 2+2*ρ-3/4 := by
  have hb := base_bounds
  have hf := h.factor_bounds
  have hm := mul_le_mul h.mhi hb.2 (by linarith) (by norm_num)
  have hn := mul_le_mul hb.1 h.nlo (by norm_num) (by linarith)
  have hu : upper p-baseB*p.nMag ≤ 3 := by linarith [h.upper_range.2]
  have he := (mul_le_mul_of_nonneg_left hu (show 0 ≤ factor p by linarith)).trans
    (mul_le_mul_of_nonneg_right hf.2 (by norm_num))
  unfold aRate
  linarith only [hm,he,rho.1]

theorem Zone.k_bound (h : Zone p) : 11/5 ≤ upper p-2*p.nMag*baseB := by
  linarith only [mul_le_mul h.nhi base_bounds.2 (by linarith [base_bounds.1]) (by norm_num),
    h.upper_range.1]

theorem Zone.charge (h : Zone p) :
    p.W ρ ≤ (2+2*ρ)/p.a-ρ := by
  have hc : (2+2*ρ)*(2-p.a) ≤ (2+2*ρ)/p.a := by
    rw [le_div_iff₀ h.ap]
    linarith only [mul_nonneg (show 0 ≤ 2+2*ρ by linarith [rho.1]) (sq_nonneg (1-p.a))]
  linarith only [h.envelope,h.difference,h.m_sign,h.n_sign,h.paid,hc,base_value,
    mul_le_mul_of_nonneg_right h.a_bound (sub_nonneg.mpr h.d.a1),
    mul_le_mul_of_nonneg_right h.k_bound (sub_nonneg.mpr h.k_range.2)]

end Critical

theorem lowCorner : Claim.lowCorner := by
  refine ⟨bracket.1,bracket.2.1,bracket.2.2,?_⟩
  intro p hp hl ht hm hn ha hv
  obtain ⟨hm₀,hn₀⟩ := le_min_iff.mp hm
  obtain ⟨hm₁,hn₁⟩ := max_le_iff.mp hn
  rw [show (2:ℝ)/threshold=2*(1/threshold) by ring]
  exact Critical.Zone.charge ⟨data hp,hl,ht,hm₀,hn₀,hm₁,hn₁,ha,hv⟩

