module

public import PeakReview.Proofs.Marginal
public import PeakReview.Proofs.SlabAxis
public import PeakReview.Proofs.Finish

/-! Gaussian marginal, slab and slice estimates for matrix completions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The instance of Prékopa's theorem used for the preceding slabs in Lemma G.1. -/
theorem Target.marginal :
  ∀ k : ℕ, ∀ C : Set (ℝ × Euclid k), IsClosed C → Convex ℝ C →
    let f := sectionMass C
    (∀ x y t : ℝ, 0 < t → t < 1 →
      (f x)^(1-t) * (f y)^t ≤ f ((1-t)*x+t*y)) ∧
    ((∀ v ∈ C, -v ∈ C) →
      (∀ x : ℝ, f (-x) = f x) ∧ ∀ x y : ℝ, |x| ≤ |y| → f y ≤ f x) := by
  exact Proof.marginal

/-- Lemma G.1. An isometry from orthonormal coordinates presents the subspace.
The zero-dimensional case has probability one. -/
theorem Target.slabMass :
  ∀ m N : ℕ, ∀ U : Euclid m →ₗᵢ[ℝ] Euclid N,
    Real.exp (-(m : ℝ)/17) ≤ (normalLaw m).real {q | ∀ i, |U q i| ≤ 2} := by
  exact Proof.slabMass

/-- Lemma G.2. The two factors have their own standard Gaussian probabilities. -/
theorem Target.slice :
  ∀ m k : ℕ, ∀ F : Set (Euclid m × Euclid k), IsCompact F →
    let V₀ := ((normalLaw m).prod (normalLaw k)).real F
    0 < V₀ → ∀ (U : Submodule ℝ (Euclid m)) (b : Euclid m) (p : ℕ),
      let l := Module.finrank ℝ U
      0 < p → Even p → p+2 ≤ l →
      ∃ q, 0 < sectionMass F q ∧
        Real.sqrt ((l : ℝ) / Real.exp 1) *
          (V₀ / sectionMass F q)^(1 / (p : ℝ)) ≤ ‖U.starProjection (q+b)‖ := by
  exact Proof.slice

/-- Proposition 6.4. The completion has no disturbance between the first
and final choices. There is no integral of a policy or of its trajectories. -/
theorem Target.gaussianCompletion :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ (A : Plant n) (w : Noise n), fits (prior n D) A ∧ legal w ∧
      (∀ s, 1 ≤ s → s < n → w s = 0) ∧
      1 + Real.exp (-3*(n : ℝ)) * Real.sqrt n.factorial * D^n ≤ ‖state K A w 0 (n+1)‖ := by
  exact Proof.gaussianCompletion
