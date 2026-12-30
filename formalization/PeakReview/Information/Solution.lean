module

public import PeakReview.Proofs.Selector

/-! Theorem 7.1, from the unrestricted history game to a stationary selector. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 7.1, information states and the attained extrema in (7.1). -/
theorem Target.bellman :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    (observations F x).Nonempty ∧ IsCompact (observations F x) ∧
    (∀ y, y ∈ observations F x ↔
      ∃ (A : Plant n) (w : Vec n), fits F A ∧ ‖w‖ ≤ 1 ∧ y = A *ᵥ x + w) ∧
    (∀ y ∈ observations F x, good D (update F x y)) ∧
    value F x 0 = ENNReal.ofReal ‖x‖ ∧
    ∀ k : ℕ,
      value F x (k+1) = max (ENNReal.ofReal ‖x‖) (⨅ u, worst k F x u) ∧
      (∃ u, worst k F x u = ⨅ v, worst k F x v) ∧
      (∀ u, worst k F x u ≠ ⊤ ∧
        ∃ y ∈ observations F x, worst k F x u = value (update F x y) (u+y) k) ∧
      value F x k ≠ ⊤ ∧ (∃ K, cost F x K k = value F x k) := by
  exact Proof.bellman

/-- Sequential continuity on the product of compact-row hyperspaces and state space.
No continuity of the posterior update is asserted. -/
theorem Target.continuity :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F →
  ∀ (x u : Vec n) (Fs : ℕ → Rows n) (xs us : ℕ → Vec n),
  (∀ j, good D (Fs j)) → rowLimit Fs F → Tendsto xs atTop (𝓝 x) →
  Tendsto us atTop (𝓝 u) → ∀ k : ℕ,
    Tendsto (fun j => (value (Fs j) (xs j) k).toReal) atTop (𝓝 (value F x k).toReal) ∧
    Tendsto (fun j => (worst k (Fs j) (xs j) (us j)).toReal)
      atTop (𝓝 (worst k F x u).toReal) := by
  exact Proof.continuity

/-- Theorem 7.1, monotonicity and convergence to the actual all-time game. -/
theorem Target.increase :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
    Monotone (value F x) ∧
    (∀ G : Rows n, good D G → (∀ i, F i ⊆ G i) →
      ∀ k, value F x k ≤ value G x k) ∧
    allValue F x ≠ ⊤ ∧
    (⨆ k, value F x k) = allValue F x ∧
    Tendsto (fun k => (value F x k).toReal) atTop (𝓝 (allValue F x).toReal) := by
  exact Proof.increase

/-- Theorem 7.1, exact set of extendible moves at every admissible real level. -/
theorem Target.actions :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ F : Rows n, good D F → ∀ x : Vec n,
  ∀ L : ℝ, (allValue F x).toReal ≤ L →
    feasibleFirst F x L = safeFirst F x L ∧
    (safeFirst F x L).Nonempty ∧ IsCompact (safeFirst F x L) := by
  exact Proof.actions

/-- One stationary selector works from every permitted information state.
The policy attains the infimum over unrestricted history laws. -/
theorem Target.selector :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ∃ σ : Rows n → Vec n → Vec n,
      (∀ (F : Rows n), good D F → ∀ x : Vec n,
        lexFirst (safeFirst F x (allValue F x).toReal) (σ F x) ∧
        allCost F x (stationary σ F) = allValue F x ∧
        ∀ y ∈ observations F x, allValue (update F x y) (σ F x + y) ≤ allValue F x) ∧
      peak D (stationary σ (prior n D)) = gamma n D := by
  exact Proof.selector
