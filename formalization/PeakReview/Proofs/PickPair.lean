module

public import PeakReview.Proofs.FirstLoss
public import PeakReview.Proofs.MixUse

/-! From the pairwise prediction inequality to a bound on each surviving half-difference at the next state. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem y_le (hp : picked D Z V E) (h : f ∈ centeredCut E V W q i) :
    |W i| ≤ q+rad (evals (single Z V i) V) := by
  have hg := hp.2.1
  exact (Cuts.cut_magnitude h).trans (add_le_add le_rfl
    ((mid_bound (hg i).2.1 h.1 _).trans
      (Cuts.radius_sub (hg i).1 (hg i).2.1 (full hp i).2.1 ((selection hp).2.1 i) V)))

theorem weighted (b : SwitchPair) :
    |b.d 0| *b.R 0+|b.d 1| *b.R 1 =
      |b.d b.i| *b.R b.i+|b.d (other b.i)| *b.R (other b.i) := by
  generalize b.i = i
  fin_cases i
  · rfl
  exact add_comm ..

theorem pair_bound (hb : b.prediction)
    (hc : pairIn (centeredCut b.E b.V W (1/b.D) b.i) b.f b.d)
    (hy : |W (other b.i)| ≤ 1/b.D+b.R (other b.i)) :
    |b.d ⬝ᵥ W| ≤ 2+2*(1/b.D) := by
  have hi : |W b.i| ≤ 1/b.D-|b.d ⬝ᵥ b.V|+b.F := Cuts.pair_magnitude hc
  rw [dot b.i]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  rw [SwitchPair.prediction,SwitchPair.margin,sub_sub,weighted,Gain.sum_abs b.d b.i,
    div_eq_mul_one_div] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hi (abs_nonneg (b.d b.i)),
    mul_le_mul_of_nonneg_left hy (abs_nonneg (b.d (other b.i)))]

theorem pair_peak (hall : Claim.allSections) (h : picked D Z V E)
    (hc : pairIn (centeredCut E V (D⁻¹ • W) (1/D) i) f d)
    (hy : (centeredCut E V (D⁻¹ • W) (1/D) (other i)).Nonempty) :
    |D*(d ⬝ᵥ W)| ≤ P D-1 := by
  obtain ⟨g,hg⟩ := hy
  let b : SwitchPair := ⟨D,Z,V,E,i,f,d⟩
  have hv : b.valid := ⟨h,(Cuts.cut_pair hc).1,Cuts.cut_radius hc⟩
  exact Cuts.physical_peak (by linarith [h.1] : 0 < D)
    (pair_bound (hall b hv) hc (y_le h hg))

