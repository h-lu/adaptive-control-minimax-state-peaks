module

public import PeakReview.Proofs.Energy
public import PeakReview.Proofs.Dimension

/-! Dimension estimates from feasible matrix projections and lower-bound constructions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Proposition 6.3, unique projection, squared increment budget (6.8) and (6.7). -/
theorem Target.energy :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    let a := (n : ℝ)*D
    let K := leastEnergy n D
    Summable (bTerm a) ∧
    peak D K ≤ ENNReal.ofReal (min (Real.sqrt n * budget n a)
      (min (1 + a * budget n a) (1 + a * ∑' k, bTerm a k))) ∧
    ∀ (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
      let F := fun t => rowsAt (prior n D) K (path K A w 0 t)
      let M := fun t => leastMatrix (F t)
      (∀ t, ∃! B, projects (F t) B) ∧
      (∀ T : ℕ, (∑ t ∈ Finset.range T, sqFrob (M (t+1) - M t)) ≤ sqFrob A) ∧
      sqFrob A ≤ a^2 := by
  exact Proof.energy

/-- Proposition 6.4 and Lemma 6.5. Grouping scales D by floor(n/k). -/
theorem Target.dimension :
  ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + Real.exp (-3*(n : ℝ))*Real.sqrt n.factorial*D^n) ≤ gamma n D ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → gamma k (((n/k : ℕ) : ℝ)*D) ≤ gamma n D) ∧
    ENNReal.ofReal (1 + n*D) ≤ gamma n D ∧
    (∀ E, D ≤ E → gamma n D ≤ gamma n E) := by
  exact Proof.dimension
