module

public import PeakReview.Proofs.PickTransfer

/-! A single observation becomes a section of a box. The center of a retained pair lies in the smaller box. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

def resp (b : SwitchPair) (i : Fin 2) := (chart b).p*b.V i

def incident (v : Chart) (r A B C X Y : ℝ) :=
  |X| ≤ A ∧ |Y| ≤ B ∧ |r-(X+v.k*Y)| ≤ C

def centered (b : SwitchPair) (i : Fin 2) (A B C : ℝ) :=
  {f | incident (chart b) (resp b i) A B C (coord b f (main b)) (coord b f (side b))}

theorem residual (h : b.valid) (f : Point) (i : Fin 2) :
    |resp b i-(coord b f (main b)+(chart b).k*coord b f (side b))| =
      (chart b).p*|f ⬝ᵥ b.Z - b.V i| := by
  rw [resp,←coord_Z h,←mul_sub,abs_mul,abs_of_pos (pos h),abs_sub_comm]

theorem box_iff (b : SwitchPair) (f : Point) :
    f ∈ box 2 1 ↔ |f (main b)| ≤ 1 ∧ |f (side b)| ≤ 1 := by
  refine ⟨fun h => ⟨h _,h _⟩,fun h j => ?_⟩
  rcases Plane.cases (main b) j with rfl|rfl
  · exact h.1
  exact h.2

theorem single_iff (h : b.valid) (i : Fin 2) :
    single b.Z b.V i = centered b i 1 1 (chart b).p := by
  ext f
  change (f ∈ box 2 1 ∧ |f ⬝ᵥ b.Z-b.V i| ≤ 1) ↔ incident _ _ _ _ _ _ _
  rw [box_iff b,incident,coord_abs,coord_abs,residual h,←and_assoc]
  exact and_congr_right fun _ => (mul_le_iff_le_one_right (pos h)).symm

theorem center_mem (h : b.valid) :
    b.f ∈ centered b b.i (1-|(chart b).a|) (1-(chart b).b) ((chart b).p-(chart b).diff) := by
  unfold centered incident
  simp only [Set.mem_ofPred_eq,coord_abs,residual h,abs_a,abs_diff h]
  exact ⟨le_sub_iff_add_le.mpr (narrow_pair h _),le_sub_iff_add_le.mpr (narrow_pair h _),
    by rw [le_sub_iff_add_le,←mul_add];exact mul_le_of_le_one_right (pos h).le (strip h)⟩

theorem central_total (h : b.valid) :
    (chart b).p*|b.V b.i| ≤ (chart b).total - 2*(chart b).height := by
  obtain ⟨h₀,h₁,h₂⟩ := center_mem h
  let v := chart b
  have hY : |v.k*coord b b.f (side b)| ≤ v.k-v.u := by
    rw [abs_mul,abs_of_nonneg (bounds h).k₀,Chart.u]
    linarith only [mul_le_mul_of_nonneg_left h₁ (bounds h).k₀]
  rw [Chart.total,Chart.high (bounds h).u₀,←abs_of_pos (pos h),←abs_mul,abs_of_pos (pos h)]
  let X := coord b b.f (main b)
  let Y := v.k*coord b b.f (side b)
  have hh := abs_add_le (resp b b.i-(X+Y)) (X+Y)
  rw [sub_add_cancel] at hh
  change |resp b b.i| ≤ _
  linarith only [hh,abs_add_le X Y,h₀,hY,h₂]

theorem caps (h : b.valid) : (chart b).caps (row b) := by
  intro i
  rw [response h];split
  · next he => rw [he,at_row];exact central_total h
  exact totals h _

theorem resp_abs (h : b.valid) (i : Fin 2) : |resp b i| = (chart b).p*|b.V i| := by
  rw [resp,abs_mul,abs_of_pos (pos h)]

