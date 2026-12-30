module

public import PeakReview.Proofs.ProjectionRows

/-! Normalized absolute determinants and the two coordinate elimination inequalities. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {s₀ s₁ : Bool}

structure GapRange (p q d : ℝ) : Prop where
  lo : 0 ≤ d
  hi : d ≤ 1
  sum : d ≤ p+q
  opp : d ≤ 2-p-q
  left : p-q ≤ d
  right : q-p ≤ d

theorem gap_bounds (s : Bool) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    GapRange p q (gap s p q) := by
  cases s
  · have h₁ := mul_nonneg hp hq
    have h₂ := mul_nonneg hp (sub_nonneg.mpr hq')
    have h₃ := mul_nonneg (sub_nonneg.mpr hp') hq
    have h₄ := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
    simp only [gap,Bool.cond_false]
    constructor <;> linarith
  simp only [gap,Bool.cond_true]
  cases le_total p q with
  | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; constructor <;> linarith
  | inr h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; constructor <;> linarith

theorem multiplied_track (ht : tracks s₀ a b p r) (hq : 0 ≤ q) :
    -(q*(r+1/2048)) ≤ q * signal s₀ a b p ∧ q * signal s₀ a b p ≤ q*(r+1/2048) := by
  rw [← abs_le,abs_mul,abs_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left ht hq

set_option maxHeartbeats 1200000 in
theorem gap_caps (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : tracks s₀ a b p r) (hs : tracks s₁ a b q s) :
    a * gap (s₀ == s₁) p q ≤ (1-p)*(s+1/2048) + (1-q)*(r+1/2048) ∧
    b * gap (s₀ == s₁) p q ≤ p*(s+1/2048) + q*(r+1/2048) := by
  constructor
  · have h₁ := multiplied_track hr (sub_nonneg.mpr hq')
    have h₂ := multiplied_track hs (sub_nonneg.mpr hp')
    cases s₀ <;> cases s₁ <;> simp [signal,gap] at h₁ h₂ ⊢
    all_goals first
      | linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
      | rcases le_total p q with h|h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have h₁ := multiplied_track hr hq
  have h₂ := multiplied_track hs hp
  cases s₀ <;> cases s₁ <;> simp [signal,gap] at h₁ h₂ ⊢
  all_goals first
    | linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
    | rcases le_total p q with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

