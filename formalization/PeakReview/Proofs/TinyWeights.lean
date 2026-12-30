module

public import PeakReview.Proofs.Tiny

/-! Two explicit affine envelopes of the transverse support near the corner. -/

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

def C₁ (p : Trial) := 72/100*p.s+73/100+7672/10000*(1-p.e)
def C₂ (p : Trial) := 695/1000*p.s+72/100+7672/10000*(1-p.e)-1/20*p.f*μ p

theorem Tiny.linear (h : Tiny p) :
    p.s+p.v-2-2*(1-p.e)*(137/100) ≤ 27/10*slack p := by
  have h₁ : p.s+p.v-2-2*(1-p.e)*(137/100) ≤ 2*(1-p.H)*p.m := by
    linarith only [h.d.joint_loss,mul_le_mul_of_nonneg_left h.size_n (sub_nonneg.mpr h.d.e01.2)]
  have hm : p.m ≤ 27/20*p.s := by linarith [h.size_m,h.large]
  linarith only [h₁,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.d.H01.2),
    h.d.loss,mul_nonneg (sub_nonneg.mpr h.d.G01.2) (v0 p)]

theorem Tiny.linear' (h : Tiny p) : p.v-1 ≤ 137/100*slack p := by
  rcases le_total p.v 1 with hv|hv
  · linarith [h.d.slack0]
  have hm : 100/137*p.m ≤ p.s := by linarith [h.size_m,h.large]
  have hn : 100/137*p.nMag ≤ p.v := by linarith [h.size_n]
  linarith only [h.d.weak_loss (by norm_num : (0:ℝ) ≤ 100/137) hm hn]

theorem Tiny.first_line (h : Tiny p) : p.r ≤ C₁ p+55/100*p.v := by
  have he : (28/100)*(p.s+p.v-2-2*(1-p.e)*(137/100))+17/100*(p.v-1) ≤ slack p := by
    linarith only [h.linear,h.linear',h.d.slack0]
  unfold C₁
  unfold slack at he
  linarith only [he]

theorem Tiny.second_line (h : Tiny p) (hv : 3/4 ≤ p.v) :
    p.r ≤ C₂ p+635/1000*p.v ∨ p.a*p.s*μ p ≤ 1+4/3*decay p.f p.e := by
  have hm : 75/137*p.m ≤ p.s := by linarith [h.size_m,h.large]
  have hn : 75/137*p.nMag ≤ p.v := by linarith [h.size_n]
  have ht : p.m ≤ p.D*(1+4/3*decay p.f p.e) := by
    have hd := h.d.d0 (by linarith [h.half] : 0 < p.e)
    have he := mul_le_mul h.d.top hd.2 hd.1 (by norm_num : (0:ℝ) ≤ 4/3)
    apply (h.d.aux_pre (h.half.trans h.d.past.2.1)).trans
    rw [phi_linear (show p.D*decay (f₀ p) (e₀ p) ≤ 1 by linarith [h.gap.2.2])]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) h.d.pos.le
  rcases h.d.direction h.large (by linarith : 0 < p.v) (by norm_num) hm hn
      h.rates.1.le h.rates.2.1 h.slight.1 ht with ha|ha
  · left
    have he : 28/100*(p.s+p.v-2-2*(1-p.e)*(137/100))+11/100*(p.v-1)+
        25/1000*(2*p.f*μ p+p.s-2-p.v) ≤ slack p := by
      linarith only [ha,h.linear,h.linear',h.d.slack0]
    unfold C₂
    unfold slack at he
    linarith only [he]
  exact .inr ha

theorem Tiny.C₁bound (h : Tiny p) : 145/100 ≤ C₁ p ∧ C₁ p ≤ 147/100 := by
  unfold C₁
  constructor <;> linarith [h.d.e01.2,h.es,h.size_s,h.large]

theorem Tiny.C₂bound (h : Tiny p) : 13482/10000 ≤ C₂ p ∧ C₂ p ≤ 147/100 := by
  unfold C₂
  constructor <;> linarith only [h.d.e01.2,h.es,h.size_s,h.large,
    mul_nonneg h.d.f01.1 h.rates.1.le,mul_le_of_le_one_left h.rates.1.le h.d.f01.2,h.rates.2.2.1]

