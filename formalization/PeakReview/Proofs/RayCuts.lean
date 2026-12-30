module

public import PeakReview.Proofs.OrientRoots

/-! Maximum and sum constraints tighten closed magnitude intervals. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem ray_ok (h : rayIn N P z) : rayOK P = true := by
  simp only [rayOK,ok h.2.1.2,ok h.2.2.2,Bool.and_self]

theorem ray_cap (h : rayIn N P z) (hx : (N:ℝ)*|z 0| ≤ k) (hy : (N:ℝ)*|z 1| ≤ m) :
    rayIn N ⟨capI P.x k,capI P.y m,P.pos⟩ z ∧
      raySub P ⟨capI P.x k,capI P.y m,P.pos⟩ :=
  ⟨⟨h.1,cap_mag h.2.1 hx,cap_mag h.2.2 hy⟩,sub.cap _ _,sub.cap _ _,rfl⟩

theorem limit (hn : 0 < N) (h : rayIn N P z) (hm : (N:ℝ)*‖z‖ ≤ k) :
    rayIn N (limitRay P k) z ∧ raySub P (limitRay P k) :=
  ray_cap h ((mul_le_mul_of_nonneg_left (abs_coord _ _) (num hn).le).trans hm)
    ((mul_le_mul_of_nonneg_left (abs_coord _ _) (num hn).le).trans hm)

theorem norm_bounds (hn : 0 < N) (h : rayIn N P z) :
    magIn N ⟨max P.x.lo P.y.lo,max P.x.hi P.y.hi⟩ ‖z‖ := by
  refine ⟨h.2.1.1.trans (le_max_left ..),?_⟩
  simp only [holdsI,norm_max,mul_max_of_nonneg _ _ (num hn).le,Int.cast_max]
  exact ⟨max_le_max h.2.1.2.1 h.2.2.2.1,max_le_max h.2.1.2.2 h.2.2.2.2⟩

theorem min_norm (hn : 0 < N) (h : rayIn N P z) (hm : (k:ℝ) ≤ N*‖z‖) :
    rayIn N (minNormI P k) z ∧ raySub P (minNormI P k) := by
  rw [norm_max,mul_max_of_nonneg _ _ (num hn).le] at hm
  have hx : magIn N (minNormI P k).x |z 0| ∧ sub P.x (minNormI P k).x := by
    simp only [minNormI]
    split
    · next hl =>
      have hh := h.2.2.2.2.trans_lt (Int.cast_lt.mpr hl)
      exact ⟨raise_mag h.2.1 ((le_max_iff.mp hm).resolve_right hh.not_ge),sub.raise _ _⟩
    exact ⟨h.2.1,sub.refl _⟩
  have hy : magIn N (minNormI P k).y |z 1| ∧ sub P.y (minNormI P k).y := by
    simp only [minNormI]
    split
    · next hl =>
      have hh := h.2.1.2.2.trans_lt (Int.cast_lt.mpr hl)
      exact ⟨raise_mag h.2.2 ((le_max_iff.mp hm).resolve_left hh.not_ge),sub.raise _ _⟩
    exact ⟨h.2.2,sub.refl _⟩
  exact ⟨⟨h.1,hx.1,hy.1⟩,hx.2,hy.2,rfl⟩

theorem sum_hi (h : rayIn N P z) : (N:ℝ)*oneNorm z ≤ ((P.x.hi+P.y.hi:ℤ):ℝ) := by
  rw [Int.cast_add,oneNorm,mul_add]
  exact add_le_add h.2.1.2.2 h.2.2.2.2

theorem min_sum (h : rayIn N P z) (hm : (k:ℝ) ≤ N*oneNorm z) :
    rayIn N (minSumI P k) z ∧ raySub P (minSumI P k) := by
  rw [oneNorm,mul_add] at hm
  refine ⟨⟨h.1,raise_mag h.2.1 ?_,raise_mag h.2.2 ?_⟩,sub.raise _ _,sub.raise _ _,rfl⟩
  · rw [Int.cast_sub];linarith only [hm,h.2.2.2.2]
  rw [Int.cast_sub];linarith only [hm,h.2.1.2.2]

theorem length_low (hq : 0 < q) (h : 2+2/q ≤ a) (hu : (N:ℝ)*a ≤ u) (hn : 0 < N) :
    ((2*N*N/(u-2*N):ℤ):ℝ) ≤ N*q := by
  have hh := (mul_le_mul_of_nonneg_left h (num hn).le).trans hu
  have he : 2*(N:ℝ) ≤ (u-2*(N:ℝ))*q := by
    field_simp at hh
    linarith only [hh]
  have hp : 0 < (u:ℝ)-2*N :=
    pos_of_mul_pos_left ((mul_pos (by norm_num : (0:ℝ)<2) (num hn)).trans_le he) hq.le
  apply floor (by exact_mod_cast hp)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (num hn).le]

