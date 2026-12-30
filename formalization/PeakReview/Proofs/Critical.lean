module

public import PeakReview.Proofs.RadiusCost

/-! Local estimates at the exact algebraic threshold. -/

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

def ρ := 1/threshold
def over (m : ℝ) := max 0 (m-threshold)
def credit (m : ℝ) := m-77/100*over m
def κ (p : Trial) := 1-3/5*max 0 (p.m-threshold-8/5*(1-p.a))
def upper (p : Trial) := 1+p.m+credit p.nMag
def offset (p : Trial) := 1+credit p.m+p.nMag-2*p.a*p.m

structure Zone (p : Trial) : Prop where
  d : Data p
  low : ¬p.high
  below : p.D ≤ threshold
  mlo : 6/5 ≤ p.m
  nlo : 6/5 ≤ p.nMag
  mhi : p.m ≤ 5/4
  nhi : p.nMag ≤ 5/4
  alo : 49/50 ≤ p.a
  vlo : 33/10 ≤ p.v

theorem rho : 81/100 ≤ ρ ∧ ρ ≤ 203/250 := by
  rw [ρ,le_div_iff₀ threshold_pos,div_le_iff₀ threshold_pos]
  constructor <;> linarith [bracket.1,bracket.2.1]

theorem Zone.fall (h : Zone p) : Fall p ρ :=
  ⟨h.d,h.low,by linarith [rho.1],one_div_le_one_div_of_le h.d.pos h.below⟩

theorem Zone.ap (h : Zone p) : 0 < p.a := by linarith [h.alo]
theorem Zone.mp (h : Zone p) : 0 < p.m := by linarith [h.mlo]
theorem Zone.np (h : Zone p) : 0 < p.nMag := by linarith [h.nlo]
theorem Zone.vp (h : Zone p) : 0 < p.v := by linarith [h.vlo]

theorem over_limit (hm : m ≤ 5/4) : 0 ≤ over m ∧ over m ≤ 17/1000 :=
  ⟨le_max_left _ _,max_le (by norm_num) (by linarith [bracket.1])⟩

theorem credit_limit (hm : 6/5 ≤ m) (ht : m ≤ 5/4) : 6/5 ≤ credit m ∧ credit m ≤ 5/4 := by
  unfold credit over
  rcases max_choice 0 (m-threshold) with he|he <;> rw [he] <;> constructor <;>
    linarith [bracket.1,bracket.2.1]

theorem over_cost (hm : m ≤ 5/4) : 82/125*over m ≤ earlier threshold (3/4) m := by
  refine le_min (by linarith [(over_limit hm).2]) ?_
  rw [le_div_iff₀ (sq_pos_of_pos threshold_pos)]
  have he : 82/125*threshold^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ threshold_pos.le bracket.2.1.le 2]
  change _ ≤ over m
  linarith only [mul_le_mul_of_nonneg_right he (over_limit hm).1]

theorem local_loss (hf : f ≤ 1) (he : e ≤ 1) (h₀ : 0 ≤ e)
    (hm : 6/5 ≤ m) (ht : m ≤ 5/4) (hn : 6/5 ≤ N)
    (hc : e*(f+earlier threshold (3/4) m) ≤ 1) :
    f*m+e*N ≤ credit m+N := by
  have hi : 77/100*over m ≤ 6/5*((1-f)+(1-e)) := by
    rcases le_total e (49/50) with h|h
    · linarith only [hf,h,(over_limit ht).2]
    have h₁ := mul_le_mul h (over_cost ht)
      (mul_nonneg (by norm_num) (over_limit ht).1) h₀
    linarith only [hc,h₁,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf),
      (over_limit ht).1]
  unfold credit
  linarith only [hi,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hf),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr he)]

theorem Zone.info (h : Zone p) :
    e₀ p*(f₀ p+earlier threshold (3/4) p.m) ≤ 1 ∧
    h₀ p*(g₀ p+earlier threshold (3/4) p.nMag) ≤ 1 :=
  h.d.old_cost h.below (by norm_num) (by linarith [bracket.2.1]) le_rfl le_rfl

theorem Zone.past (h : Zone p) : p.L ≤ credit p.m+p.nMag ∧ J p ≤ credit p.nMag+p.m :=
  ⟨local_loss h.d.past1.1 h.d.past1.2.1 (h.d.prev01 _ _).1 h.mlo h.mhi h.nlo h.info.1,
    local_loss h.d.past1.2.2.1 h.d.past1.2.2.2 (h.d.prev01 _ _).1
      h.nlo h.nhi h.mlo h.info.2⟩

