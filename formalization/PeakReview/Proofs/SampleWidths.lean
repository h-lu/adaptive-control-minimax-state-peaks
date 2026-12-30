module

public import PeakReview.Proofs.StartExtent

/-! Width and projection limits, retaining the two upper readings of the parameter until the rounding error is charged. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


theorem ceil_half (k : ℤ) : 2 * roundUp k 2 ≤ k+1 := by
  have := (outward k 2 (by decide)).2.2.1
  omega

namespace Small
variable (h : Small i c t u)
include h

theorem top_bound : (u.S.w.top:ℝ) ≤ M₀+zlen c := by
  have ht := h.viewZ.total
  unfold size at ht
  simp only [Base.top,tScale,Int.cast_add,Int.cast_ofNat]
  linarith only [ht]

theorem loss_vx : (c 2).hi ≤ u.S.w.v.x.lo+50 := by
  have he : (c 2).lo ≤ u.S.w.v.x.lo := h.vs.1.1
  have hw : (c 2).hi-(c 2).lo ≤ 50 := tiny_coords h.thin 2
  omega
theorem loss_vy : (c 3).hi ≤ u.S.w.v.y.lo+50 := by
  have he : (c 3).lo ≤ u.S.w.v.y.lo := h.vs.2.1.1
  have hw : (c 3).hi-(c 3).lo ≤ 50 := tiny_coords h.thin 3
  omega
theorem loss_xx : (c 4).hi ≤ u.x.x.lo+50 := by
  have he : (c 4).lo ≤ u.x.x.lo := h.xs.1.1
  have hw : (c 4).hi-(c 4).lo ≤ 50 := tiny_coords h.thin 4
  omega
theorem loss_xy : (c 5).hi ≤ u.x.y.lo+50 := by
  have he : (c 5).lo ≤ u.x.y.lo := h.xs.2.1.1
  have hw : (c 5).hi-(c 5).lo ≤ 50 := tiny_coords h.thin 5
  omega

theorem room_m : 2*(u.S.w.m:ℝ) + (c 2).hi ≤ M₀+zlen c+51 := by
  have hh : u.S.w.m ≤ roundUp (u.S.w.top-u.S.w.v.x.lo) 2 := min_le_right ..
  have he : 2*u.S.w.m+(c 2).hi ≤ u.S.w.top+51 := by
    have := h.loss_vx; have := ceil_half (u.S.w.top-u.S.w.v.x.lo);omega
  exact (show 2*(u.S.w.m:ℝ)+(c 2).hi ≤ u.S.w.top+51 by exact_mod_cast he).trans
    (add_le_add_left h.top_bound 51)

theorem room_n : 2*(u.S.w.n₂:ℝ) + (c 3).hi ≤ M₀+zlen c+51 := by
  have hh : u.S.w.n₂ ≤ roundUp (u.S.w.top-u.S.w.v.y.lo) 2 := min_le_right ..
  have he : 2*u.S.w.n₂+(c 3).hi ≤ u.S.w.top+51 := by
    have := h.loss_vy;have := ceil_half (u.S.w.top-u.S.w.v.y.lo);omega
  exact (show 2*(u.S.w.n₂:ℝ)+(c 3).hi ≤ u.S.w.top+51 by exact_mod_cast he).trans
    (add_le_add_left h.top_bound 51)

theorem room_h : (u.h:ℝ) ≤ u.S.q.lo+20 := by
  have he : u.h ≤ u.S.q.lo+20 := by have := h.h_upper;have := h.qgap;omega
  exact_mod_cast he
theorem room_j : (u.j:ℝ) ≤ u.S.q.lo+20 := by
  have he : u.j ≤ u.S.q.lo+20 := by have := h.j_upper;have := h.qgap;omega
  exact_mod_cast he

theorem x_products :
    0 ≤ 3*ratioX c u - 4*(param u * ratioX c u) ∧
    0 ≤ 2*(param u * ratioX c u) - ratioX c u ∧
    0 ≤ 4*(param u * ratioX c u) - 3*ratioX c u - 4*param u + 3 ∧
    0 ≤ ratioX c u + 2*param u - 1 - 2*(param u * ratioX c u) := by
  have hx := h.ratioX01
  have hm : 0 ≤ 3-4*param u := by linarith only [h.param_range.2]
  have hn : 0 ≤ 2*param u-1 := by linarith only [h.param_range.1]
  repeat' apply And.intro
  all_goals linarith only [mul_nonneg hm hx.1,mul_nonneg hn hx.1,
    mul_nonneg hm (sub_nonneg.mpr hx.2),mul_nonneg hn (sub_nonneg.mpr hx.2)]

