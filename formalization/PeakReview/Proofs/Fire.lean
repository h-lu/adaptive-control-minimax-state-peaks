module

public import PeakReview.Proofs.LowLocal

/-! Tests available at a correction and the two signs of the shifted state. -/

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

structure Active (p : Trial) : Prop where
  d : Data p
  large : threshold < p.D
  test : p.test

def θ (p : Trial) := sign (p.z p.i*p.z p.j*(p.D*p.pre p.j))
def adjusted (p : Trial) := p.after-shift p.D p.pre p.z p.i • axis p.i
def back (p : Trial) := -θ p*(p.after p.i/p.D)+1/5

theorem direction_unit (p : Trial) : |θ p|=1 := outward_abs _

theorem Active.lo (h : Active p) : 1233/1000 < p.D := bracket.1.trans h.large
theorem Active.qtop (h : Active p) : 1/p.D ≤ 203/250 := by
  rw [div_le_iff₀ h.d.pos];linarith [h.lo]
theorem Active.small (h : Active p) : p.s ≤ 7/5 := h.test.1.2.1
theorem Active.tall (h : Active p) : 3 ≤ p.v ∧ p.v ≤ 4 :=
  ⟨h.test.1.2.2.1,h.test.1.2.2.2.1⟩
theorem Active.thin (h : Active p) : max p.G p.H ≤ 4/25 := h.test.1.2.2.2.2.2
theorem Active.np (h : Active p) : 0 < p.nMag := by
  rw [Trial.nMag,abs_pos]
  intro he
  have ht : 0 < p.z p.i*p.z p.j*(p.D*p.pre p.i)*(p.D*p.pre p.j) := h.test.1.1
  rw [he,mul_zero] at ht
  exact lt_irrefl _ ht
theorem Active.range_test (h : Active p) : Low.trialBound p ≤ 2233/500 ∧
    ∀ c ∈ Set.Icc (0:ℝ) 1, c*(203/250+Low.trialBound p+53/100*p.s-c*p.m*p.v/p.nMag) ≤ 7/2 := by
  unfold Low.trialBound Trial.L
  rw [←add_assoc 1]
  exact h.test.2

theorem Active.other (h : Active p) : p.V ≤ 419/250 ∧ p.V ≤ 53/100*p.v := by
  have hv : p.V ≤ 203/250+4/25*(p.s+p.v) := by
    have he := max_le_iff.mp h.thin
    linarith only [h.d.transverse,h.d.support.2,h.qtop,
      mul_le_mul_of_nonneg_right he.1 (v0 p),mul_le_mul_of_nonneg_right he.2 (s0 p)]
  constructor <;> linarith [h.tall.1,h.tall.2,h.small]

theorem Active.bound_b (h : Active p) : p.b ≤ 553/750 := by
  linarith only [(abs_le.mp h.d.bal).1,h.qtop,mul_le_of_le_one_left (s0 p) h.d.a1,
    h.small,mul_le_mul_of_nonneg_left h.tall.1 h.d.b0]

theorem Active.backward (h : Active p) :
    back p ≤ 1/p.D + Low.trialBound p - p.a*p.m*p.v/p.nMag - max 0 (p.b*p.v-p.a*p.s) := by
  have he := h.d.signed h.np (.inr h.test.1) (show |-θ p|=1 by rw [abs_neg,direction_unit])
  change -θ p*(p.after p.i/p.D) ≤ 1/p.D+(1+p.L-2*p.a*p.m+ -θ p*θ p*p.s)*p.v/(2*p.nMag)
      -max 0 (p.b*p.v-p.a*p.s)-reverseGain p at he
  rw [neg_mul (θ p) (θ p),coord_square (direction_unit p)] at he
  have hh : (1+p.L-2*p.a*p.m+ -1*p.s)*p.v/(2*p.nMag) =
      (1+p.L-p.s)*p.v/(2*p.nMag)-p.a*p.m*p.v/p.nMag := by ring
  rw [hh] at he
  rw [back,Low.trialBound]
  linarith only [he,reverse_nonneg p]

theorem Active.back_cap (h : Active p) : back p ≤ 1/p.D+(2+2*p.D) := by
  linarith only [h.backward,h.range_test.1,h.lo,
    div_nonneg (mul_nonneg (mul_nonneg h.d.a0 (m0 p)) (v0 p)) h.np.le,
    le_max_left 0 (p.b*p.v-p.a*p.s)]

