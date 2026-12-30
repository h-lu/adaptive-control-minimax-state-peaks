module

public import PeakReview.Proofs.CriticalRatio

/-! Cancelling the regressor by a weighted sum at the common endpoint. -/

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

def beta (p : Trial) := ((2*p.a-1)*upper p-ρ)/(2*p.a*p.nMag+upper p)
def mass (p : Trial) := 2*p.nMag*κ p-offset p
def factor (p : Trial) := mass p/(2*p.a*p.nMag+upper p)

theorem Zone.up (h : Zone p) : 0 < upper p := by linarith [h.upper_range.1]
theorem Zone.den (h : Zone p) : 0 < 2*p.a*p.nMag+upper p :=
  add_pos (mul_pos (by linarith [h.ap]) h.np) h.up

theorem Zone.beta_id (h : Zone p) :
    beta p*(2*p.a*p.nMag+upper p) = (2*p.a-1)*upper p-ρ :=
  div_mul_cancel₀ _ h.den.ne'

theorem Zone.weights (h : Zone p) : 0 ≤ 2*p.nMag*beta p ∧ 2*p.nMag*beta p ≤ upper p := by
  have hl : 0 ≤ beta p := by
    apply div_nonneg _ h.den.le
    linarith only [rho.2,mul_le_mul (show 24/25 ≤ 2*p.a-1 by linarith [h.alo])
      h.upper_range.1 (by norm_num) (by linarith [h.alo])]
  have hu : beta p ≤ 1 := by
    rw [beta,div_le_one h.den]
    linarith only [rho.1,mul_le_of_le_one_left h.up.le h.d.a1,mul_pos h.ap h.np]
  exact ⟨mul_nonneg (by linarith [h.np]) hl,
    by linarith only [mul_le_of_le_one_right h.np.le hu,h.nhi,h.upper_range.1]⟩

theorem weighted {W K : ℝ} (hy : 0 < Y) (hn : 0 < N)
    (hl : 0 ≤ 2*N*B) (hu : 2*N*B ≤ Y) (hb : B*(2*a*N+Y)=(2*a-1)*Y-ρ)
    (h₁ : W ≤ ρ/Y*s+K*Y+(1-2*a)*s)
    (h₂ : W ≤ ρ/Y*s+(1-a)*s+Y/(2*N)*(Z+s)) :
    W ≤ K*Y-B*(2*N*K-Z) := by
  apply le_of_mul_le_mul_left _ hy
  have he : Y*(ρ/Y)=ρ := mul_div_cancel₀ _ hy.ne'
  have hf : 2*N*(Y/(2*N))=Y := mul_div_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ hl,congrArg (fun x => x*s) he,
    congrArg (fun x => x*B*(Z+s)) hf,congrArg (fun x => x*s) hb]

theorem Zone.envelope (h : Zone p) :
    p.W ρ ≤ κ p*upper p-beta p*mass p :=
  weighted h.up h.np h.weights.1 h.weights.2 h.beta_id h.first h.second

theorem Zone.factor_bounds (h : Zone p) : 1/5 ≤ factor p ∧ factor p ≤ 53/200 := by
  have hn := mul_le_mul h.nlo h.k_range.1 (by norm_num) h.np.le
  have hg := mul_le_mul h.alo h.nlo (by norm_num) h.ap.le
  have h₁ := mul_le_of_le_one_left h.np.le h.d.a1
  have hm : mass p ≤ 15131/10000 := by
    rw [mass,offset,credit]
    linarith only [mul_le_of_le_one_right h.np.le h.k_range.2,
      mul_le_of_le_one_left h.mp.le h.d.a1,h.mhi,h.nhi,(over_limit h.mhi).2]
  rw [factor,le_div_iff₀ h.den,div_le_iff₀ h.den]
  constructor
  · rw [mass];linarith only [hn,h₁,h.nhi,h.offset_range.2,h.upper_range.2]
  linarith only [hg,hm,h.upper_range.1]

