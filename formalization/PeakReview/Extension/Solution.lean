module

public import PeakReview.Proofs.Stop
public import PeakReview.Proofs.Cells
public import PeakReview.Proofs.LargeDone

/-! Readiness, permanent switching and finite approximations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Step 1 of Theorem 7.2. Only a bounded prefix is needed. -/
theorem Target.waitingTime :
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
    ∀ x : ℕ → Vec n, (∀ j ≤ horizon n, ‖x j‖ ≤ 2 * poly n D) →
    ∀ t : ℕ, (t = 1 ∨ t = 2) → ∃ s, t < s ∧ s ≤ horizon n ∧ ready D x s := by
  exact Proof.waitingTime

/-- Lemma 7.3. After the test the switch is permanent and uses undivided
observations and the unit noise bound, even after a scaled finite segment. -/
theorem Target.stop :
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
    ∀ (K : Policy n) (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
    let x := state K A w 0
    ∀ s, (∃ t < s, factor n / D ≤ ‖x t‖) → ready D x s →
      ∀ i, s < i → ‖state (switchAt D K s) A w 0 i‖ ≤ D^n := by
  exact Proof.stop

/-- Equality of values does not imply preservation of a given optimal prefix.
The example after (7.5) fixes the entire nine-step policy on its domain. -/
theorem Target.nonextension :
  ∀ D : ℝ, 2 ≤ D →
    ∃ K : Policy 2, K [0] = 0 ∧ through D K 9 = V 2 9 D ∧ V 2 9 D = gamma 2 D ∧
      ∀ K' : Policy 2, (∀ h : List Point, 1 ≤ h.length → h.length ≤ 9 → K' h = K h) →
        ENNReal.ofReal (1 + D * P D) ≤ through D K' 10 ∧ gamma 2 D < peak D K' := by
  exact Proof.nonextension

/-- Supporting quantitative approximation, Proposition H.1. -/
theorem Target.reciprocals :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ m T : ℕ, 1 ≤ m → m^n ≤ T →
    (V n T D).toReal⁻¹ - 2*n*D/m ≤ (gamma n D).toReal⁻¹ ∧
    (gamma n D).toReal⁻¹ ≤ (V n T D).toReal⁻¹ := by
  exact Proof.reciprocals
