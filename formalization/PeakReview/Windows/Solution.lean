module

public import PeakReview.Proofs.WindowBound
public import PeakReview.Proofs.Witness
public import PeakReview.Proofs.Grow
public import PeakReview.Proofs.Maximal
public import PeakReview.Proofs.Leading
public import PeakReview.Proofs.FourLimit

/-! Windows of observations, determinant estimates and their trajectory witnesses. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Cube extrema and sign attainment, including the empty case.
Doubling needs k positive. The three small orders are used in §8. -/
theorem Target.maximal :
  H 0 = 1 ∧ H 1 = 1 ∧ H 2 = 2 ∧ H 3 = 4 ∧ H 4 = 16 ∧ H 5 = 48 ∧
  ∀ k : ℕ,
    (∀ A : Plant k, fits (prior k 1) A → |A.det| ≤ H k) ∧
    (∃ A : Plant k, (∀ i j, |A i j| = 1) ∧ |A.det| = H k) ∧
    1 ≤ H k ∧ H k ≤ (Real.sqrt k)^k ∧
    (1 ≤ k → 2 * H k ≤ H (k+1)) := by
  exact Proof.maximal

/-- Lemma 6.1. Local x₀ need not be zero. -/
theorem Target.window :
  ∀ n : ℕ, 1 ≤ n → ∀ (d x : ℕ → Vec n) (R : ℕ → ℝ),
    (∀ i ≤ n, 0 < R (i+1)) →
    R (n+1) = ∑ j ∈ Finset.range (n+1), (block d x R j).det := by
  exact Proof.window

/-- Cauchy–Binet term bounds, their sum, and (6.4) with an older regressor. -/
theorem Target.windowBound :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ (d x : ℕ → Vec n) (R : ℕ → ℝ),
  respects D d x R →
    (∀ j ≤ n, let k := n-j
      |(block d x R j).det| ≤ (n.choose k : ℝ) * H (k+1) * H k * D^k) ∧
    R (n+1) ≤ poly n D ∧
    (∀ v : Vec n, v ≠ 0 → (∀ i ≤ n, |dotProduct (d i) v| ≤ 1) →
      |(block d x R 0).det| ≤ H (n+1) * H n * D^(n-1) / ‖v‖) := by
  exact Proof.windowBound

/-- Witnesses for (6.3), in both versions, with no constraint from future states. -/
theorem Target.witnesses :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
  (K = functional n D ∨ K = recent n D) → ∀ (A : Plant n) (w : Noise n),
  fits (prior n D) A → legal w →
    let x := state K A w 0
    ∀ i, ∃ d : Vec n, ‖d‖ ≤ D ∧ dotProduct d (x i) = max 1 ‖x (i+1)‖ - 1 ∧
      ∀ j < i, (K = functional n D ∨ i-n ≤ j) → |dotProduct d (x j)| ≤ 1 := by
  exact Proof.witnesses

/-- §6.1 with the completing plant outside the entire trajectory. -/
theorem Target.cofactors :
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      1 + n * D^n + lowerExtra D * D^(n-1) ≤ ‖state K A w 0 (n+1)‖ := by
  exact Proof.cofactors

/-- Proposition 8.1, with an actual policy for each large radius. -/
theorem Target.augmented :
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    ∃ K : Policy n, peak D K ≤ ENNReal.ofReal (H (n+1)/2 * D^n + C*D^(n-1)) := by
  exact Proof.augmented

/-- Propositions 8.5 and 8.6. The extra three-dimensional estimate alone
uses a bound on the first action. -/
theorem Target.lowDimensions :
  ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + 8*D^3 + lowerExtra D*D^2 + D) ≤ V 3 4 D ∧
    (∀ K : Policy 3, ‖K [0]‖ ≤ 2 →
      ENNReal.ofReal (1 + 8*D^3 + 4*D^2 + 2*D) ≤ through D K 4) ∧
    ENNReal.ofReal (1 + D + D^2 + D^3 + 16*D^4) ≤ V 4 5 D := by
  exact Proof.lowDimensions
