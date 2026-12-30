module

public import PeakReview.Proofs.Polynomial
public import PeakReview.Proofs.Recovery

/-! Compact row limits and uniform control of arbitrary starting states. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The two different limit assertions in the proof of Theorem 7.1.
In the second the responses may vary to keep a tangent posterior. -/
theorem Target.slabLimits :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ (F : Rows n) (x : Vec n)
    (Fs : ℕ → Rows n) (xs : ℕ → Vec n), good D F → (∀ j, good D (Fs j)) →
    rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
    (∀ ys : ℕ → Vec n, (∀ j, ys j ∈ observations (Fs j) (xs j)) →
      ∃ (φ : ℕ → ℕ) (y : Vec n) (G : Rows n), StrictMono φ ∧
        Tendsto (ys ∘ φ) atTop (𝓝 y) ∧ y ∈ observations F x ∧
        rowLimit (fun j => update (Fs (φ j)) (xs (φ j)) (ys (φ j))) G ∧
        good D G ∧ (∀ i, G i ⊆ update F x y i)) ∧
    ∀ y ∈ observations F x, ∃ ys : ℕ → Vec n, Tendsto ys atTop (𝓝 y) ∧
      (∀ j, ys j ∈ observations (Fs j) (xs j)) ∧
      rowLimit (fun j => update (Fs j) (xs j) (ys j)) (update F x y) := by
  exact Proof.slabLimits

/-- Finiteness for the information-state problem, without a bound on x. -/
theorem Target.stateBound :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    (∃ A, fits F A) ∧ ENNReal.ofReal ‖x‖ ≤ allValue F x ∧
    ∃ K : Policy n, allCost F x K ≤ ENNReal.ofReal (max 1 ‖x‖ * poly n D) := by
  exact Proof.stateBound
