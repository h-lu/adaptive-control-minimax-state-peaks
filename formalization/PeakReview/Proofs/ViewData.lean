module

public import PeakReview.Proofs.NormalizedView

/-! The three actual sampled rays are approximated with respect to the original cell scales. -/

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


def zlen (c : Cell 9) : ℝ := (c 0).hi + ((c 1).hi:ℝ)
def vlen (c : Cell 9) : ℝ := (c 2).hi + ((c 3).hi:ℝ)
def xlen (c : Cell 9) : ℝ := (c 4).hi + ((c 5).hi:ℝ)
def zdir (c : Cell 9) : ℝ := (c 0).hi / zlen c
def vdir (c : Cell 9) : ℝ := (c 2).hi / vlen c
def xdir (c : Cell 9) : ℝ := (c 4).hi / xlen c

def costA (u : E7.Last) : ℝ := u.S.w.a.hi / M₀
def costB (u : E7.Last) : ℝ := u.S.w.b.hi / M₀
def param (u : E7.Last) : ℝ := u.S.q.lo / M₀

namespace Frame
variable (h : Frame i c t u)
include h

theorem Zlen : M₀ ≤ zlen c ∧ zlen c ≤ 5033166 := by
  unfold zlen
  exact ⟨by exact_mod_cast h.totals.1,by exact_mod_cast h.totals.2.1⟩

theorem Vlen : M₀ ≤ vlen c ∧ vlen c ≤ 12163484 := by
  unfold vlen
  exact ⟨by exact_mod_cast h.totals.2.2.1,by exact_mod_cast h.totals.2.2.2.1⟩

theorem Xlen : 524288 ≤ xlen c ∧ xlen c ≤ 25899832 := by
  unfold xlen
  exact ⟨by exact_mod_cast (show 524288 ≤ (c 4).hi + (c 5).hi from h.totals.2.2.2.2.1),
    by exact_mod_cast h.totals.2.2.2.2.2⟩

theorem param_range : 1/2 ≤ param u ∧ param u ≤ 3/4 := by
  have hl : (524288:ℝ) ≤ u.S.q.lo := by
    exact_mod_cast (show 524288 ≤ u.S.q.lo from h.qrange.1)
  have hu : (u.S.q.lo:ℝ) ≤ 786432 := by
    exact_mod_cast (show u.S.q.lo ≤ 786432 from h.qrange.2.1.trans h.qrange.2.2)
  unfold param
  constructor <;> linarith

end Frame

namespace Small
variable (h : Small i c t u)
include h

theorem viewZ : View u.S.w.z (zlen c) (zdir c) := by
  refine view_of_sub (P := initZ i c) (k := 83) (h.lo 0) (h.lo 1) h.zs h.oz
    (tiny_coords h.thin 0) (tiny_coords h.thin 1) ?_ ?_
  · exact le_trans (by norm_num : (524288:ℝ) ≤ M₀) h.Zlen.1
  exact le_trans (by norm_num : (10000:ℝ)*(83:ℤ) ≤ M₀) h.Zlen.1

theorem viewV : View u.S.w.v (vlen c) (vdir c) := by
  refine view_of_sub (P := initV i c) (k := 50) (h.lo 2) (h.lo 3) h.vs h.ov
    (tiny_coords h.thin 2) (tiny_coords h.thin 3) ?_ ?_
  · exact le_trans (by norm_num : (524288:ℝ) ≤ M₀) h.Vlen.1
  exact le_trans (by norm_num : (10000:ℝ)*(50:ℤ) ≤ M₀) h.Vlen.1

theorem viewX : View u.x (xlen c) (xdir c) :=
  view_of_sub (P := initX i c) (k := 50) (h.lo 4) (h.lo 5) h.xs h.ox
    (tiny_coords h.thin 4) (tiny_coords h.thin 5) h.Xlen.1
    (le_trans (by norm_num : (10000:ℝ)*(50:ℤ) ≤ 524288) h.Xlen.1)

theorem actA : Action u.S.w.a (costA u) := by
  refine ⟨(h.lo 6).trans h.sa.1,of_decide_eq_true h.oa,h.ab_max.1,?_,?_⟩
  · have hw : (c 6).hi-(c 6).lo ≤ 41 := tiny_coords h.thin 6
    have := h.sa.1; have := h.sa.2; omega
  unfold costA; ring

theorem actB : Action u.S.w.b (costB u) := by
  refine ⟨(h.lo 7).trans h.sb.1,of_decide_eq_true h.ob,h.ab_max.2,?_,?_⟩
  · have hw : (c 7).hi-(c 7).lo ≤ 41 := tiny_coords h.thin 7
    have := h.sb.1; have := h.sb.2; omega
  unfold costB; ring

theorem qgap : u.S.q.hi-u.S.q.lo ≤ 20 := by
  have hw : (c 8).hi-(c 8).lo ≤ 20 := tiny_coords h.thin 8
  have := h.sq.1; have := h.sq.2; omega

theorem zmax : max (c 0).hi (c 1).hi ≤ upper u.S.w.z + 83 := by
  have hw : (c 0).hi-(c 0).lo ≤ 83 := tiny_coords h.thin 0
  have hw' : (c 1).hi-(c 1).lo ≤ 83 := tiny_coords h.thin 1
  have hx : (c 0).lo ≤ u.S.w.z.x.hi := (h.within 0).1.trans (h.within 0).2.1
  have hy : (c 1).lo ≤ u.S.w.z.y.hi := (h.within 1).1.trans (h.within 1).2.1
  unfold upper;omega

