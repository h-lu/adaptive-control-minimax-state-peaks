module

public import PeakReview.Proofs.SectionZero

/-! Real sections of the physical switch, including the vanishing coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The signed permutation is reflected in the physical pair, both radii,
the magnitude of the projection and the permissible losses. -/
theorem Target.toSection :
  ∀ b : SwitchPair, b.valid →
    let j := dominant b.Z
    b.Z (other j) ≠ 0 →
    ∃ z w, sectionDomain z w ∧ (z.row = 0 ↔ b.i = j) ∧ (z.ν : ℝ) = b.ν ∧
      w.q = 1/b.D ∧ w.p = 1/‖b.Z‖ ∧ w.k = w.p*|b.Z (other j)| ∧
      w.x = w.p*|b.V j| ∧ w.y = w.p*|b.V (other j)| ∧
      w.a z = |b.d j| ∧ w.b = |b.d (other j)| ∧ w.v = w.p*|dotProduct b.d b.Z| ∧
      |w.s| = |dotProduct b.d b.V| ∧
      sectionRadius z w 0 = b.R j ∧ sectionRadius z w 1 = b.R (other j) ∧
      ∀ alt : Bool, (alt = true → z.allowAlt = true) →
        sectionLoss z w alt ≤ b.distance ∧ sectionGap z w alt = b.gap (sectionLoss z w alt) := by
  exact Proof.Plane.Pick.toSection

/-- D.5. Only a delayed switch admits k = 0. The relaxed loss is an
upper bound for either tested loss and yields the required limit. -/
theorem Target.sectionZero :
  ∀ b : SwitchPair, b.valid →
    let j := dominant b.Z
    b.Z (other j) = 0 →
    let p := 1/‖b.Z‖
    b.D ≤ ‖b.Z‖ ∧ zeroLoss b ≤ b.distance ∧
    (∀ i, b.R i = p*|b.V j| * min 1 ((1+p-p*|b.V i|)/(2*p)) + |b.V (other j)|) ∧
    ∃ (z : ℕ → SecKey) (u : ℕ → SectionData),
      (∀ k, sectionDomain (z k) (u k) ∧ (u k).p = p ∧ (u k).q = 1/b.D ∧
        ∀ alt : Bool, (alt = true → (z k).allowAlt = true) →
          sectionGap (z k) (u k) alt ≤ relaxedGap (z k) (u k)) ∧
      Tendsto (fun k => (u k).k) atTop (𝓝 0) ∧
      Tendsto (fun k => relaxedGap (z k) (u k)) atTop (𝓝 (b.gap (zeroLoss b))) := by
  exact Proof.Plane.Pick.Zero.sectionZero
