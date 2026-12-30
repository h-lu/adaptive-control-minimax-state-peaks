module

public import PeakReview.Proofs.ZeroOrder

/-! The real prediction radii converge to the exact free-coordinate formulas as the second coordinate opens. -/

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

theorem limit (hk : v.k = 0) (F : Chart → ℝ)
    (hc : ContinuousAt (fun t => F (tilt v t)) 0) :
    Tendsto (fun t => F (tilt v t)) (𝓝[>] (0:ℝ)) (𝓝 (F v)) := by
  have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [at_zero hk] at he

theorem resp_limit (hk : v.k = 0) (i : Fin 2) :
    Tendsto (fun t => (tilt v t).data.response i) (𝓝[>] (0:ℝ)) (𝓝 (v.data.response i)) := by
  apply limit hk (fun w => w.data.response i)
  simp only [SectionData.response,Chart.data,tilt]
  split <;> fun_prop

theorem eta_limit (h : v.Bounds) (hk : v.k = 0) :
    Tendsto (fun t => (tilt v t).η) (𝓝[>] (0:ℝ)) (𝓝 |v.Y|) := by
  have he : v.η = |v.Y| := by
    rw [Chart.η,Chart.Y,hk,zero_mul,zero_sub,abs_neg,abs_div]
    rw [abs_of_pos h.p]
  rw [←he]
  apply limit hk Chart.η
  simp only [Chart.η,tilt]
  fun_prop

theorem width_eq (h : v.Bounds) (i : Fin 2) :
    width v (v.data.response i) =
      min (2*v.p) (1+v.p+0-v.data.response i)*v.X/2+|v.Y| := by
  have hp := h.p
  have hn : 0 ≤ v.data.response i := by
    fin_cases i;exact h.x;exact abs_nonneg _
  have he (x : ℝ) : min 1 (x/(2*v.p)) = min (2*v.p) x / (2*v.p) := by
    rw [←min_div_div_right (by positivity),div_self (by positivity)]
  rw [width,abs_of_nonneg hn,he,add_zero,Chart.X];ring

theorem radius_limit (h : v.Bounds) (hk : v.k = 0) (hp : v.p ≤ 1/2) (hc : v.caps l)
    (g : ZoneFamily) (i : Fin 2) :
    Tendsto (fun t => formula (tilt v t) g l i) (𝓝[>] (0:ℝ)) (𝓝 (width v (v.data.response i))) := by
  have hx := limit hk Chart.X (by simp only [Chart.X,tilt];fun_prop)
  have hh := ((tendsto_const_nhds (x := 1+v.p)).add (delta_limit v)).sub (resp_limit hk i)
  have hu := (tendsto_const_nhds (x := 2*v.p)).min hh
  rw [width_eq h]
  refine (((hu.mul hx).div_const 2).add (eta_limit h hk)).congr' ?_
  filter_upwards [near,order v] with t ht ho
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hr : (tilt v t).p+(tilt v t).k ≤ 1 := by
    change v.p+(tilt v t).k ≤ 1;linarith only [hp,k_bound h ht.2.le]
  exact (noise_m (k_pos h ht.1) hr (slack hk hc ht' i) ho g l).symm

