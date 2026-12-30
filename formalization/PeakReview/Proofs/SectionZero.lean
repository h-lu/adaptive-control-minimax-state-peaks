module

public import PeakReview.Proofs.ZeroGap

/-! Choose an entire sequence in the correct delayed domain with the fixed physical parameters and limiting loss. -/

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

def secKey (b : SwitchPair) (t : ℝ) := (tilt (chart b) t).key (late b) (row b)
def point (b : SwitchPair) (t : ℝ) := (tilt (chart b) t).data

theorem interior (h : b.valid) (hz : b.Z (side b) = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, sectionDomain (secKey b t) (point b t) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, b.ν = 2 →
      2+2*b.D < formula (tilt (chart b) t) (late b) (row b) (row b) := by
    by_cases he : b.ν = 2
    · have hr := radius_at h hz (row b)
      rw [at_row] at hr
      exact (hr.eventually (lt_mem_nhds (threshold h he))).mono (fun _ hh _ => hh)
    simp [he]
  filter_upwards [near,ht] with t he hr
  have hh : t ∈ Set.Icc (0:ℝ) 1 := ⟨he.1.le,he.2.le⟩
  exact (tilted (bounds h) (k_eq hz) hh).valid (k_pos (bounds h) he.1)
    (tilted_caps (bounds h) (k_eq hz) (caps h) hh)
    (late_domain h (delayed h.1 hz) _ rfl rfl hr)

theorem gap_limit (h : b.valid) (hz : b.Z (side b) = 0) :
    Tendsto (fun t => relaxedGap (secKey b t) (point b t)) (𝓝[>] (0:ℝ))
      (𝓝 (b.gap (zeroLoss b))) := by
  refine (gap_at h hz).congr' ?_
  filter_upwards [near] with t ht
  exact (relaxed (tilted (bounds h) (k_eq hz) ⟨ht.1.le,ht.2.le⟩)
    (k_pos (bounds h) ht.1) b).symm

theorem sequence (h : b.valid) (hz : b.Z (side b) = 0) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      ∀ n, (0 < u n ∧ u n < 1) ∧ sectionDomain (secKey b (u n)) (point b (u n)) := by
  let d : ℕ → ℝ := fun n => 1/(n+1:ℝ)
  have ht : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall
      fun n => show 0 < 1/(n+1:ℝ) by positivity⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (near.and (interior h hz)))
  have he : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) tendsto_id
  exact ⟨_,ht.comp he,fun n => hN (n+N) (Nat.le_add_left ..)⟩

theorem sectionZero : Claim.sectionZero := by
  intro b h j hz p
  refine ⟨delayed h.1 hz,loss h hz,radius_formula h hz,?_⟩
  obtain ⟨u,ht,hu⟩ := sequence h hz
  refine ⟨secKey b ∘ u,point b ∘ u,?_,(k_limit (chart b)).comp ht,(gap_limit h hz).comp ht⟩
  intro n
  obtain ⟨⟨h₁,h₂⟩,hd⟩ := hu n
  exact ⟨hd,rfl,rfl,fun alt _ => Chart.relax (tilted (bounds h) (k_eq hz) ⟨h₁.le,h₂.le⟩)
    (k_pos (bounds h) h₁) _ _ alt⟩

