module

public import PeakReview.Proofs.MixRun

/-! When the incoming regressor has norm at most D, both entire slices qualify. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

theorem physical_single (hD : 0 < D) (hp : p ∈ single z v i) :
    D • p ∈ update (prior 2 D) (D⁻¹ • z) v i := by
  refine ⟨?_,?_⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le (hp.1 _)
  rw [smul_dotProduct,dotProduct_smul,smul_inv_smul₀ hD.ne']
  exact hp.2

theorem slice_small (hD : 0 < D) (hz : ‖z‖ ≤ D) (hp : populated (single z v)) (i) :
    rad (evals (single z v i) v) ≤ 2+2*D := by
  have hs : ‖D⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hD,inv_mul_le_iff₀ hD,mul_one]
    exact hz
  have hf : populated (update (prior 2 D) (D⁻¹ • z) v) := by
    intro j
    obtain ⟨p,hp⟩ := hp j
    exact ⟨_,physical_single hD hp⟩
  obtain ⟨_,hh⟩ := third_radius hD.le hs hf
  obtain ⟨p,d,h₁,h₂,he⟩ := (rad_greatest (hp i) (norm_single hp i).2.1 v).1
  have hc := (update_good (prior_good 2 hD.le) hf i).2.1
  have hg : |(D • d) ⬝ᵥ v| ≤ P D-1 :=
    ((rad_greatest (hf i) hc v).2
      ⟨D • p,D • d,by rw [←smul_add];exact physical_single hD h₁,
       by rw [←smul_sub];exact physical_single hD h₂,rfl⟩).trans (hh i)
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos hD,P] at hg
  rw [he]
  apply le_of_mul_le_mul_left _ hD
  linarith

theorem first_all (hr : r.valid) (hu : r.untilState t m)
    (hw : (r.atTime (t-1)).phase = .waiting) (ht : t ≤ l) (hl : l < m)
    (h2 : l ≤ t+2) (hz : ‖r.Z t‖ ≤ r.D) :
    reduce r.D (r.hull t l) = single (r.Z t) (r.x t) := by
  have hs := first_selection hr hu hw ht hl h2
  exact funext fun i => hs.2.2 i (slice_small (pos hr) hz (single_pop hs.1 hs.2.1) i)

theorem larger_Z (hr : r.valid) (hl : r.large = true) (hw : (r.atTime (t-1)).phase = .waiting) :
    ‖r.Z t‖ ≤ r.D := by
  rw [z_bound r _ hr]
  exact mul_le_of_le_one_right (pos hr).le (large_wait hl hw)

theorem after_Z (hr : r.valid) (hu : r.untilState t (k+3)) (hk : t < k) : r.D ≤ ‖r.Z k‖ := by
  rw [z_bound r _ hr]
  exact le_mul_of_one_le_right (pos hr).le (centered (hu.2 (k-1) (by omega) (by omega))).2.le

