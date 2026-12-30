module

public import PeakReview.Proofs.GridPair

/-! Upper component bounds from a rectangle, with the subtracted projection rounded down. -/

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

variable {h L M δ α β γ : ℝ} {fine : Bool} {I J : ZI}

theorem rect_up (hn : 0 < N) (hz : rayIn N P z)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : (N:ℝ)*a ≤ A) (hb : (N:ℝ)*b ≤ B) :
    (N:ℝ)*(a*|z 0|+b*|z 1|) ≤ (roundUp (A*P.x.hi+B*P.y.hi) N : ℝ) :=
  (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (over hn ha) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (over hn hb) (abs_nonneg _))) (num hn).le).trans
    (rect_bounds hn hz (up_nonneg hn ha₀ ha) (up_nonneg hn hb₀ hb)).2

theorem box_up (hn : 0 < N) (hz : rayIn N P z) (hv : c ≤ 1+oneNorm z) :
    (N:ℝ)*c ≤ ((N+P.x.hi+P.y.hi:ℤ):ℝ) := by
  rw [add_assoc]
  exact (mul_le_mul_of_nonneg_left hv (num hn).le).trans
    (sum_up (mul_one _).le (sum_hi hz))

theorem first_up (hn : 0 < N) (hz : rayIn N P z)
    (ha : a ≤ 1) (hb : b ≤ 1) (ha' : (A:ℝ) ≤ N*a) (hb' : (B:ℝ) ≤ N*b) (hg : (g:ℝ) ≤ N*s)
    (hv : c ≤ 1+(1-a)*|z 0|+(1-b)*|z 1|-s) :
    (N:ℝ)*c ≤ ((N+roundUp ((N-A)*P.x.hi+(N-B)*P.y.hi) N-g : ℤ):ℝ) := by
  rw [add_assoc] at hv
  have hh := rect_up hn hz (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    (comp_upper hn ha') (comp_upper hn hb')
  exact (mul_le_mul_of_nonneg_left hv (num hn).le).trans (diff_up (sum_up (mul_one _).le hh) hg)

theorem half_first_up (hn : 0 < N) (hz : rayIn N P z)
    (ha : a ≤ 1) (hb : b ≤ 1) (ha' : (A:ℝ) ≤ N*a) (hb' : (B:ℝ) ≤ N*b) (hg : (g:ℝ) ≤ N*s)
    (hv : c ≤ 1+(1-a/2)*|z 0|+(1-b/2)*|z 1|-3*s/2) :
    (N:ℝ)*c ≤ ((N+roundUp ((N-A/2)*P.x.hi+(N-B/2)*P.y.hi) N-3*g/2 : ℤ):ℝ) := by
  refine first_up hn hz (a := a/2) (b := b/2) (s := 3*s/2)
    (by linarith) (by linarith) ?_ ?_ ?_ hv
  · linarith only [half_down ha']
  · linarith only [half_down hb']
  linarith only [three_down hg]

