module

public import PeakReview.Proofs.HighCorner
public import PeakReview.Proofs.BaseSigns
public import PeakReview.Proofs.BoxResult

/-! Real trajectory estimates for the coefficient policy and its correction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (4.2), (4.3), Lemma 4.2 and the signed inequality before correction.
The variable v is the magnitude called t in Appendix B. -/
theorem Target.coeffData :
  ∀ p : Trial, p.ready →
    |p.a*p.s-p.b*p.v| ≤ 1/p.D ∧
    p.U ≤ 1/p.D+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.b*p.v) ∧
    p.V ≤ 1/p.D+p.r ∧ p.r ≤ p.G*p.v+p.H*p.s ∧
    p.s ≤ 1+p.L-2*max (p.f*p.m) (p.e*p.nMag) ∧
    (let G₀ := p.radAt (p.t-1) p.j p.j
     let H₀ := p.radAt (p.t-1) p.j p.i
     p.v ≤ 1+G₀*p.nMag+H₀*p.m-2*max (p.G*p.nMag) (p.H*p.m)) ∧
    (1/2 ≤ p.e → p.s ≤ phi (p.D*(1/p.e-p.f))) ∧
    (p.e < 1/2 → 1/2 ≤ p.f → p.s ≤ phi (p.D*(2-p.f))+p.D*P p.D*(1-2*p.e)) ∧
    (0 < p.nMag → 0 < p.v → (1/2 ≤ p.a ∨ oriented p.D p.pre p.z (p.radAt p.t) p.i) →
      ∀ σ : ℝ, |σ| = 1 →
      let b := p.z p.i*p.z p.j*(p.D*p.pre p.j)
      let gain₀ := if 1/2 ≤ p.a ∧ b*(p.D*p.pre p.i) < 0 then (2*p.a-1)*p.s else 0
      σ*(p.after p.i/p.D) ≤ 1/p.D+(1+p.L-2*p.a*p.m+σ*sign b*p.s)*p.v/(2*p.nMag)
        - max 0 (p.b*p.v-p.a*p.s)-gain₀) := by
  exact Proof.Plane.Coeff.coeffData

/-- B.1, the two analytic regimes for the nonnegative slope. -/
theorem Target.highCorner :
  ∀ p : Trial, p.ready → p.high → p.e*p.v ≤ 3/4+p.f*p.s →
    (p.s ≤ 1 ∨ 249/250 ≤ min p.f p.e) → p.htest := by
  exact Proof.Plane.Coeff.highCorner

/-- B.4 near the exact cubic equality. No enlargement of the root in W. -/
theorem Target.lowCorner :
  1233/1000 < threshold ∧ threshold < 617/500 ∧ cubic threshold = 0 ∧
  ∀ p : Trial, p.ready → ¬p.high → p.D ≤ threshold →
    6/5 ≤ min p.m p.nMag → max p.m p.nMag ≤ 5/4 → 49/50 ≤ p.a → 33/10 ≤ p.v →
    p.W (1/threshold) ≤ (2+2/threshold)/p.a-1/threshold := by
  exact Proof.Plane.Coeff.lowCorner

/-- B.1 and B.3. The two slopes require different elimination arguments. -/
theorem Target.slopeBounds :
  ∀ p : Trial, p.ready →
    (p.high →
      (p.e*p.v ≤ 3/4+p.f*p.s → p.htest) →
      (3/4+p.f*p.s ≤ p.e*p.v →
        p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s) ≤ 2 ∧
        (p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r) ≤ 7) → p.excess ≤ 0) ∧
    (¬p.high → ∀ q : ℝ, 0 < q → q ≤ 1/p.D →
      let K := p.e*p.v
      0 < p.a ∧ 0 < p.v ∧
      p.excess ≤ p.a*(p.W q+q)-2-2*q-(2-p.a-p.b)*(1/p.D-q) ∧
      p.W q ≤ K+(1-2*p.a)*p.s+p.R q*min p.s (K/p.a) ∧
      p.W q ≤ p.f*p.s+K ∧
      (1/2 ≤ p.a → 0 < p.nMag →
        p.W q ≤ p.R q*p.s+p.v/(2*p.nMag)*(1+p.L-2*p.a*p.m+p.s)
          +max 0 (p.R q/p.a-1)*max 0 (K-p.a*p.s))) := by
  exact Proof.Plane.Coeff.slopeBounds

/-- Lemma 4.5 for actual trajectories of either form of coefficient storage. -/
theorem Target.interval :
  ∀ p : Trial, p.ready → 0 < p.excess → p.remedy := by
  exact Proof.interval
