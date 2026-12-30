module

public import PeakReview.Proofs.ZeroRanges

/-! Near zero choose opposite signs for a vanishing second response, so only orders zero and two are needed. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Zero

variable {v : Chart} {r x y : ℝ}

variable {l : Fin 2} {g : ZoneFamily}

theorem near : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
  exact fun t ht hu => ⟨ht,hu⟩

theorem at_zero (hk : v.k = 0) : tilt v 0 = v := by
  cases v
  simp [tilt] at hk ⊢
  exact hk.symm

theorem order (v : Chart) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (tilt v t).order = 0 ∨ (tilt v t).order = 2 := by
  rcases le_or_gt v.y 0 with hy|hy
  · filter_upwards [near] with t ht
    have hh : (tilt v t).y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) hy
    exact .inr (by rw [Chart.order,ite_eq_left hh])
  have he : ∀ᶠ t : ℝ in 𝓝 0, t*v.p*v.x < v.y := by
    have hf : ContinuousAt (fun t : ℝ => t*v.p*v.x) 0 := by fun_prop
    exact hf.eventually (gt_mem_nhds (by simpa))
  filter_upwards [near,eventually_nhdsWithin_of_eventually_nhds he] with t ht hl
  have hp := sub_pos.mpr ht.2
  have h₁ : 0 < (tilt v t).y := mul_pos hp hy
  have h₂ : (tilt v t).k*(tilt v t).x ≤ (tilt v t).y := by
    change t*v.p*((1-t)*v.x) ≤ (1-t)*v.y
    linarith only [mul_lt_mul_of_pos_left hl hp]
  exact .inl (by rw [Chart.order,ite_eq_right h₁.not_ge,ite_eq_left h₂])

def delta (v : Chart) := if v.order = 2 then -v.k else v.k

theorem k_limit (v : Chart) :
    Tendsto (fun t => (tilt v t).k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t*v.p) (𝓝 0) (𝓝 (0*v.p)) :=
    (continuousAt_id (x := (0:ℝ))).mul continuousAt_const
  rw [zero_mul] at ht;exact ht.mono_left nhdsWithin_le_nhds

theorem delta_limit (v : Chart) :
    Tendsto (fun t => delta (tilt v t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : ∀ v : Chart, ‖delta v‖ = ‖v.k‖ := by
    intro v;unfold delta;split <;> simp
  simp only [he]
  simpa only [norm_zero] using (k_limit v).norm

