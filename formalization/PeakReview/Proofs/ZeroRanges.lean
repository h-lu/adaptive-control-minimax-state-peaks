module

public import PeakReview.Proofs.ZeroTilt

/-! Both responses stay admissible, with sufficient slack for the full width of the opening coordinate. -/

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

theorem tilted_caps (h : v.Bounds) (hk : v.k = 0) (hc : v.caps l)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : (tilt v t).caps l := by
  intro i
  have he := mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr ht.2)
  rw [resp_eq v _ ht.2]
  apply he.trans
  have hp := mul_nonneg ht.1 h.p.le
  have hu : (tilt v t).total = 1+(tilt v t).k+v.p := rfl
  have hv : v.total = 1+v.p := by rw [Chart.total,hk,add_zero]
  rw [hu,hv]
  split
  · linarith only [hp,height_le h ht,k_le h ht]
  linarith only [hp,ht.1,show 0 ≤ (tilt v t).k from hp]

theorem slack (hk : v.k = 0) (hc : v.caps l)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin 2) :
    2*(tilt v t).k ≤ (tilt v t).total-(tilt v t).data.response i := by
  have hh : 0 ≤ v.height := (abs_nonneg _).trans (le_max_left ..)
  have he : v.data.response i ≤ 1+v.p := by
    apply (hc i).trans
    rw [Chart.total,hk,add_zero]
    split <;> linarith
  rw [resp_eq v _ ht.2,Chart.total]
  change 2*(t*v.p) ≤ 1+t*v.p+v.p-(1-t)*v.data.response i
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2),ht.1]

def formula (v : Chart) (g : ZoneFamily) (l i : Fin 2) :=
  sectionRadius (v.key g l) v.data i

theorem noise_m (hk : 0 < v.k) (hp : v.p+v.k ≤ 1)
    (hl : 2*v.k ≤ v.total-v.data.response i)
    (ho : v.order = 0 ∨ v.order = 2) (g : ZoneFamily) (l : Fin 2) :
    formula v g l i =
      min (2*v.p) (1+v.p+(if v.order = 2 then -v.k else v.k)-v.data.response i)*v.X/2+v.η := by
  have hm := min_eq_left hl
  have hh : min 2 (2*(v.p+v.k)) = 2*(v.p+v.k) := min_eq_right (by linarith)
  have hd : min (2*(v.p+v.k)) (v.total-v.data.response i)-2*v.k =
      min (2*v.p) (1+v.p+ -v.k-v.data.response i) := by
    rw [←min_sub_sub_right]
    simp only [Chart.total]
    congr 1 <;> ring
  have he : 2*v.k*v.η/(2*v.k) = v.η := mul_div_cancel_left₀ _ (by positivity)
  rw [formula,sectionRadius,Chart.eta]
  change (if v.order = 2 then min (min 2 (2*(v.p+v.k))) (v.total-v.data.response i) -
    min (2*v.k) (v.total-v.data.response i) else min (2*v.p) (v.total-v.data.response i))*v.x/(2*v.p) +
    (if v.order = 1 then min (min 2 (2*(v.p+v.k))) (v.total-v.data.response i) -
    min (2*v.p) (v.total-v.data.response i) else min (2*v.k) (v.total-v.data.response i))*v.η/(2*v.k) = _
  rcases ho with h₀|h₀
  · simp only [h₀,show (0:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 1 by decide,ite_false,hm,he]
    rw [show v.total = 1+v.p+v.k by unfold Chart.total;ring,Chart.X];ring
  simp only [h₀,show (2:Fin 3) ≠ 1 by decide,ite_false,ite_true,hm,he,hh,hd,Chart.X]
  ring

