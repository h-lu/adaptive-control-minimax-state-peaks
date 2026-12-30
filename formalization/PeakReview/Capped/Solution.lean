module

public import PeakReview.Proofs.Locate

/-! Coefficient caps, dual witnesses and timing of the permanent switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Existence and duality for (8.2), also when there has just been a reset. -/
theorem Target.capDuality :
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 < D → ∀ (x : ℕ → Vec n) (t : ℕ),
    minimizesCap D x t (takeCap D x t) ∧
    IsGreatest {b : ℝ | ∃ d ∈ box n D, b = capDual D x t d} (capCost D x t (takeCap D x t)) := by
  exact Proof.capDuality

/-- Lemma 8.3 and (8.3). A witness after the switch uses the whole history. -/
theorem Target.cappedRows :
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 1 ≤ D → ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t : ℕ,
      let R := magnitude (x (t+1))
      let F := rowsAt (prior n D) K (path K A w 0 t)
      R ≤ 1+n*D*‖x t‖ ∧ 1+n*D*‖x t‖ ≤ ((n : ℝ)+1)*D*magnitude (x t) ∧
      ∃ d : Vec n, ‖d‖ ≤ D ∧ dotProduct d (x t) = R-1 ∧
        (∀ j ∈ available D x t, |dotProduct d (x j)| ≤ 1 + R/(capAlpha n * D^(t-j))) ∧
        ((∃ s ≤ t, largeMinor x s) →
          (∀ j < t, |dotProduct d (x j)| ≤ 1) ∧
          ∃ i, ∃ f ∈ F i, ∃ g ∈ F i, ∃ r ∈ Set.Icc (0 : ℝ) 1, d = (r/2) • (f-g)) := by
  exact Proof.cappedRows

/-- Lemma 8.4 on any actual large window, with the starting regressor
not necessarily zero. The trigger is tested even at a reset. -/
theorem Target.whereSwitch :
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop, ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t, D^n ≤ magnitude (x (t+n+1)) →
      K (path K A w 0 t) = 0 ∧
      ∃ s, (s = t+n-1 ∨ s = t+n) ∧ hit x s ∧
        ∀ i, t ≤ i → i < s → ∀ j ∈ available D x i, t ≤ j := by
  exact Proof.whereSwitch
