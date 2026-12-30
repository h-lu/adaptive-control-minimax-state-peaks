module

public import PeakReview.Proofs.ZeroPhysical

/-! Open the zero coordinate by setting k to tp and scaling the response and pair by 1−t. -/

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

def tilt (v : Chart) (t : ℝ) : Chart :=
  ⟨v.p,t*v.p,v.q,(1-t)*v.a,(1-t)*v.b,(1-t)*v.x,(1-t)*v.y⟩

theorem k_pos (h : v.Bounds) (ht : 0 < t) : 0 < (tilt v t).k := mul_pos ht h.p

theorem k_le (h : v.Bounds) (ht : t ∈ Set.Icc (0:ℝ) 1) : (tilt v t).k ≤ t :=
  mul_le_of_le_one_right ht.1 h.p₁

theorem k_bound (h : v.Bounds) (ht : t ≤ 1) : (tilt v t).k ≤ v.p :=
  mul_le_of_le_one_left h.p.le ht

theorem b_le (h : v.Bounds) (ht : t ∈ Set.Icc (0:ℝ) 1) : (tilt v t).b ≤ 1 :=
  (mul_le_of_le_one_left h.b (sub_le_self _ ht.1)).trans h.b₁

theorem a_eq (v : Chart) (ht : t ≤ 1) : |(tilt v t).a| = (1-t)*|v.a| := by
  rw [tilt];dsimp only
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]

theorem s_eq (v : Chart) (t : ℝ) : (tilt v t).s = (1-t)^2*v.s := by
  simp only [Chart.s,tilt];ring

theorem u_le (h : v.Bounds) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (tilt v t).u ≤ (tilt v t).k :=
  mul_le_of_le_one_right (mul_nonneg ht.1 h.p.le) (b_le h ht)

theorem diff_le (h : v.Bounds) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (tilt v t).diff ≤ (1-t)*|v.a|+(tilt v t).k := by
  have hu : 0 ≤ (tilt v t).u :=
    mul_nonneg (mul_nonneg ht.1 h.p.le) (mul_nonneg (sub_nonneg.mpr ht.2) h.b)
  exact (Chart.v_gap hu).trans (add_le_add (a_eq v ht.2).le (u_le h ht))

theorem height_le (h : v.Bounds) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (tilt v t).height ≤ (1-t)*v.height+(tilt v t).k := by
  have he : (1-t)*|v.a| ≤ (1-t)*v.height :=
    mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr ht.2)
  have hk : 0 ≤ (tilt v t).k := mul_nonneg ht.1 h.p.le
  have hn : 0 ≤ (1-t)*|v.a| := mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg _)
  exact max_le (by linarith only [a_eq v ht.2,he,hk]) (max_le
    (by linarith only [he,hn,u_le h ht]) ((diff_le h ht).trans (add_le_add he le_rfl)))

theorem tilted (h : v.Bounds) (hk : v.k = 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (tilt v t).Bounds := by
  have hr := sub_nonneg.mpr ht.2
  have hs := sub_le_self (1:ℝ) ht.1
  refine ⟨h.p,h.p₁,mul_nonneg ht.1 h.p.le,(k_le h ht).trans ht.2,h.q,?_,
    mul_nonneg hr h.b,b_le h ht,mul_nonneg hr h.x,?_,?_⟩
  · rw [a_eq v ht.2]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h.a
  · have ha : |v.a| ≤ v.p := (diff_zero hk).ge.trans h.diff
    apply (diff_le h ht).trans
    change (1-t)*|v.a|+t*v.p ≤ v.p
    linarith only [mul_le_mul_of_nonneg_left ha hr]
  rw [s_eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hs)).trans h.s

theorem resp_eq (v : Chart) (i : Fin 2) (ht : t ≤ 1) :
    (tilt v t).data.response i = (1-t)*v.data.response i := by
  fin_cases i
  · rfl
  change |(1-t)*v.y| = (1-t)*|v.y|
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]

