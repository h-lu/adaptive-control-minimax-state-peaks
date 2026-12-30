module

public import PeakReview.Proofs.WaitEstimate

/-! The survival inequality for the second disturbance in the original coordinates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

open Pair

def Budget (B : Probe) (D l : ℝ) :=
  |B.g-l*B.s| ≤ 2+(2-(B.d B.i+B.d (other B.i)))*(1/D)+B.d B.i*|B.s|

theorem second (h : B.data) (hD : 0 < D) (hb : Budget B D l)
    (w : Point) (hw : B.survives D w) :
    |D*(B.d ⬝ᵥ B.second D l w)| ≤ P D-1 := by
  have ha := (h.1 B.i).1
  have h₀ := (h.1 (other B.i)).1
  have hh : |B.d ⬝ᵥ w| ≤ B.d B.i*(1-D*|B.s|)+B.d (other B.i) := by
    rw [Plane.dot B.i]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg h₀]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hw.2) ha)
      (mul_le_of_le_one_right h₀ ((abs_coord _ _).trans hw.1))
  have he : B.d ⬝ᵥ B.second D l w = D*(B.g-l*B.s)+B.d ⬝ᵥ w := by
    rw [Probe.second,dotProduct_add,dotProduct_smul,dotProduct_sub,dotProduct_smul]
    rfl
  rw [he,abs_mul,abs_of_pos hD]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hD.le)
  rw [abs_mul,abs_of_pos hD]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb hD.le) hh) hD.le)
  apply le_of_eq
  unfold P
  field_simp
  ring

theorem of_aim (h : B.data) (hs : |B.s| ≤ 1/D) (hb : B.aim l) : Budget B D l := by
  have hi (i) : B.d i ≤ 1 := by linarith [(h.1 i).2.1,abs_nonneg (B.H B.i i)]
  have hf : 0 ≤ 2-(B.d B.i+B.d (other B.i)) := by linarith [hi B.i,hi (other B.i)]
  apply LE.le.trans hb
  linarith [mul_le_mul_of_nonneg_left hs hf]

theorem medium (h : B.data) (hD : 4/3 ≤ D) (hD' : D ≤ 2)
    (hw : waitTest D B.z B.x) (hs : |B.s| ≤ 1/D)
    (w : Point) (hw' : B.survives D w) :
    |D*(B.d ⬝ᵥ B.second D 0 w)| ≤ P D-1 := by
  have hd : 0 < D := by linarith
  apply second h hd _ w hw'
  have h₁ : 1/2 ≤ 1/D := one_div_le_one_div_of_le hd hD'
  have h₂ : 1/D ≤ 3/4 := (div_le_iff₀ hd).mpr (by linarith)
  have hh := (ordered_good h).wait h₁ h₂ (ordered_wait hw) (by rwa [ordered_s])
  rw [ordered_g,ordered_s] at hh
  rw [Budget,zero_mul,sub_zero]
  exact hh

