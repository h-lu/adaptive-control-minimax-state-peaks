module

public import PeakReview.Proofs.ThirdState

/-! The half-square and the untouched square for the perturbed planar trajectory. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Loss

variable {ε : ℝ}

def small (D ε : ℝ) := 0 < ε ∧ ε < min 1 (min (1/(2*D)) (1/(2*D^2)))
def first (ε : ℝ) : Point := ![ε,ε]
def second (D ε : ℝ) : Point := ![1,1-2*D*ε]
def third (D ε : ℝ) : Point := ![-1-D+4*D^2*ε,1+2*D-2*D^2*ε]
def rows (D ε : ℝ) := update (prior 2 D) (first ε) (second D ε)
def line (D : ℝ) : Point := ![D,-D]
def top (D : ℝ) : Point := ![D,D]

theorem small.bounds (he : small D ε) (hD : 0 < D) :
    ε ≤ 1 ∧ 2*D*ε ≤ 1 ∧ 2*D^2*ε ≤ 1 := by
  obtain ⟨h,h₁,h₂⟩ := (show ε < 1 ∧ ε < 1/(2*D) ∧ ε < 1/(2*D^2) by
    simpa only [lt_min_iff] using he.2)
  exact ⟨h.le,by linarith [(lt_div_iff₀ (by positivity : 0 < 2*D)).mp h₁],
    by linarith [(lt_div_iff₀ (by positivity : 0 < 2*D^2)).mp h₂]⟩

theorem small.unit (he : small D ε) : ‖first ε‖ ≤ 1 := by
  have ht : ε < 1 := he.2.trans_le (min_le_left _ _)
  rw [norm_iff zero_le_one]
  intro i
  fin_cases i <;> exact (abs_of_pos he.1).le.trans ht.le

theorem prior_lines (hD : 0 ≤ D) :
    line D ∈ box 2 D ∧ -line D ∈ box 2 D ∧ top D ∈ box 2 D ∧ -top D ∈ box 2 D := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> simp [line,top,abs_of_nonneg hD]

theorem small.members (he : small D ε) (hD : 0 < D) :
    line D ∈ rows D ε 0 ∧ -line D ∈ rows D ε 0 ∧ top D ∈ rows D ε 0 ∧
    top D ∈ rows D ε 1 ∧ -top D ∈ rows D ε 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := prior_lines hD.le
  have hb := (he.bounds hD).2.1
  refine ⟨⟨h₁,?_⟩,⟨h₂,?_⟩,⟨h₃,?_⟩,⟨h₃,?_⟩,⟨h₄,?_⟩⟩ <;>
    simp [top,line,first,second,dotProduct,Fin.sum_univ_two,abs_le] <;>
    constructor <;> linarith [mul_pos hD he.1]

theorem small.pop (he : small D ε) (hD : 0 < D) : populated (rows D ε) := by
  intro j
  fin_cases j
  · exact ⟨_,(he.members hD).1⟩
  exact ⟨_,(he.members hD).2.2.2.1⟩

theorem small.square (he : small D ε) (hD : 0 < D) (hp : p ∈ box 2 D) :
    -(2*D-2*D^2*ε) ≤ p ⬝ᵥ second D ε ∧ p ⬝ᵥ second D ε ≤ 2*D-2*D^2*ε := by
  have h : 0 ≤ 1-2*D*ε := sub_nonneg.mpr (he.bounds hD).2.1
  have hm := abs_le.mp (hp 1)
  have hl := abs_le.mp (hp 0)
  simp [second,dotProduct,Fin.sum_univ_two]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hm.1 h,mul_le_mul_of_nonneg_right hm.2 h]

theorem small.half (he : small D ε) (hD : 0 < D) (hp : p ∈ rows D ε 0) :
    -2*D^2*ε ≤ p ⬝ᵥ second D ε := by
  have hr := (abs_le.mp hp.2).1
  simp [first,second,dotProduct,Fin.sum_univ_two] at hr ⊢
  have hh : 0 ≤ p 0+p 1 := nonneg_of_mul_nonneg_right (by linarith) he.1
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp (hp.1 1)).2 (mul_pos hD he.1).le]

theorem small.center (he : small D ε) (hD : 0 < D) :
    predict (rows D ε) (second D ε) = ![-D+2*D^2*ε,0] := by
  obtain ⟨_,hm,h₁,h₂,h₃⟩ := he.members hD
  have ht : top D ⬝ᵥ second D ε = 2*D-2*D^2*ε := by
    simp [top,dotProduct,second,Fin.sum_univ_two];ring
  have hl : -line D ⬝ᵥ second D ε = -2*D^2*ε := by
    simp [line,dotProduct,second,Fin.sum_univ_two];ring
  ext i
  fin_cases i
  · change -mid (evals (rows D ε 0) (second D ε)) = _
    rw [mid_eq (fun p hp => ⟨he.half hD hp,(he.square hD hp.1).2⟩) ⟨_,hm,hl⟩ ⟨_,h₁,ht⟩]
    simp;ring
  change -mid (evals (rows D ε 1) (second D ε)) = _
  rw [mid_eq (S := rows D ε 1) (fun p hp => he.square hD hp.1) ⟨_,h₃,by rw [neg_dotProduct,ht]⟩ ⟨_,h₂,ht⟩]
  simp

