module

public import PeakReview.Proofs.Cancel

/-! The zero at the cubic root and a finite-difference identity about that point. -/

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

def baseY := 1+2*threshold
def baseU := 2*threshold-1
def baseB := (baseY-ρ)/(1+4*threshold)

theorem base_equation : baseB*(1+4*threshold)=baseY-ρ :=
  div_mul_cancel₀ _ (by linarith [threshold_pos])

theorem base_bounds : 11/25 ≤ baseB ∧ baseB ≤ 9/20 := by
  have hp : 0 < 1+4*threshold := by linarith [threshold_pos]
  rw [baseB,le_div_iff₀ hp,div_le_iff₀ hp,baseY]
  constructor <;> linarith only [rho.1,rho.2,bracket.1,bracket.2.1]

theorem base_value : baseY-baseB*baseU = (2+2*ρ)-ρ := by
  have he := bracket.2.2
  have ht := threshold_pos
  have hd : 0 < 1+4*threshold := by linarith
  unfold cubic at he
  unfold baseB baseY baseU ρ
  field_simp
  linarith only [he]

def yRate (p : Trial) := 1-(1-baseB)*factor p
def aRate (p : Trial) := 2*p.m*baseB+2*factor p*(upper p-baseB*p.nMag)

theorem Zone.difference (h : Zone p) :
    κ p*upper p-beta p*mass p-(baseY-baseB*baseU) =
      (yRate p-baseB)*(p.m-threshold)-77/100*baseB*over p.m+
      ((yRate p-baseB+2*baseB*factor p)*(p.nMag-threshold)-77/100*yRate p*over p.nMag)+
      aRate p*(1-p.a)-(upper p-2*p.nMag*baseB)*(1-κ p) := by
  have he : (beta p-baseB)*mass p = factor p*((1-baseB)*(upper p-baseY)-
      2*baseB*(p.nMag-threshold)-2*(1-p.a)*(upper p-baseB*p.nMag)) := by
    have ha : (beta p-baseB)*(2*p.a*p.nMag+upper p) = (1-baseB)*(upper p-baseY)-
        2*baseB*(p.nMag-threshold)-2*(1-p.a)*(upper p-baseB*p.nMag) := by
      have hb := base_equation
      unfold baseY at *
      linarith only [hb,h.beta_id]
    rw [←ha,factor,mul_left_comm,mul_comm (mass p/_),mul_div_cancel₀ _ h.den.ne']
  have hf : upper p-baseY = p.m-threshold+(p.nMag-threshold)-77/100*over p.nMag := by
    unfold upper baseY credit;ring
  have hg : mass p-baseU = p.m-threshold+(p.nMag-threshold)+77/100*over p.m-
      2*(1-p.a)*p.m-2*p.nMag*(1-κ p) := by
    unfold mass offset baseU credit;ring
  unfold yRate aRate
  linear_combination -he + (1-(1-baseB)*factor p)*hf - baseB*hg

