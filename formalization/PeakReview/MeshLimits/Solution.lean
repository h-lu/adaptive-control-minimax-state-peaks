module

public import PeakReview.Proofs.Measured

/-! Signed projection, determinant and support enclosures on the two integer grids. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Preservation through a simultaneous four-variable projection contraction. -/
theorem Target.projectionCuts :
  ∀ (N : ℤ) (p : Ray) (A B : ZI) (z : Point) (a b : ℝ) (r : ℤ),
  0 < N → rayIn N p z → magIn N A a → magIn N B b →
  (N : ℝ)*|dotProduct (planePair a b) z| ≤ r →
    holdsI N (projectionI N A B p r) |dotProduct (planePair a b) z| ∧
    ∃ t C E, contractI N p A B r = some (t,C,E) ∧
      rayIn N t z ∧ magIn N C a ∧ magIn N E b := by
  exact Proof.Mesh.projectionCuts

/-- Both determinant conventions in (E.19), including a zero lower pivot. -/
theorem Target.determinantCuts :
  ∀ (N d : ℤ) (v z : Ray) (V₀ Z : Point) (A B : ZI) (a b : ℝ) (r g : ℤ),
    0 < N → (d = N ∨ d = 1) → directRay N v V₀ → directRay N z Z →
    magIn N A a → magIn N B b →
    (N : ℝ)*|dotProduct (planePair a b) V₀| ≤ r →
    (N : ℝ)*|dotProduct (planePair a b) Z| ≤ g →
    let det := crossI (N/d) v z
    holdsI (N*d) det (cross V₀ Z) ∧
    holdsI (N*d) (tightenI d v z A B r g det) (cross V₀ Z) := by
  exact Proof.Mesh.determinantCuts

/-- Support intervals with both signs of the observation. The lower floor
on the terminal grid must be justified by the box at each application. -/
theorem Target.measuredCuts :
  ∀ (fine : Bool) (N : ℤ) (v z : Ray) (V₀ Z : Point) (det C : ZI)
    (c : ℝ) (A B e : ℤ), 0 < N → directRay N v V₀ → directRay N z Z →
    holdsI N C c → 0 ≤ A → 0 ≤ B → 0 ≤ e →
    let d := if fine then N else 1
    magIn (N*d) det |cross V₀ Z| →
    let a := (A : ℝ)/N
    let b := (B : ℝ)/N
    let h := (e : ℝ)/N
    (fine = false → a*|V₀ 0|+b*|V₀ 1| ≤ 50) →
    (sliced Z c a b h).Nonempty →
    holdsI N (measuredI fine N v z det C A B e) (supportAt V₀ Z c a b h) ∧
    (N : ℝ)*supportAt V₀ Z 0 a b h ≤ slabBound N d v z det.hi e A B := by
  exact Proof.Mesh.measuredCuts
