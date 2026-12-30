module

public import PeakReview.Proofs.StartScales

/-! Every active coordinate lies in the specific starting interval used by the integer certificates. -/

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


open Mesh.Dual Mesh.Dual.Directions
variable {e : Dual.Point} {d : Case} {P₀ P₁ : Lin} {s₀ s₁ : Bool}

namespace Small
variable (h : Small i c t u)
include h

theorem s_limit : u.s/xlen c ≤ param u * ratioX c u + 1/1024 := by
  have hp := h.viewX.pos
  unfold param ratioX
  field_simp
  linarith only [h.s_upper,h.Xlen.1]

theorem startS : span 0 (u.s / xlen c) 24608 := by
  have hl := div_nonneg (nonneg h.projX.1) h.viewX.pos.le
  have hu := h.param_mul.2
  norm_num [scale] at hu
  unfold span scale
  push_cast
  constructor <;>linarith only [hl,h.s_limit,hu]

theorem supportSpan {l : ℤ} (hl : 0 ≤ l) (hu : l ≤ u.x.x.hi+u.x.y.hi) :
    span 0 (l / xlen c) 32768 := by
  apply span.unit (div_nonneg (nonneg hl) h.viewX.pos.le)
  apply (div_le_one h.viewX.pos).mpr
  exact le_trans (by unfold size; exact_mod_cast hu : (l:ℝ) ≤ size u.x) h.viewX.total

theorem fSpan : span 0 (u.F₃ / xlen c) 32768 :=
  h.supportSpan h.F0 (h.F_U.trans (slab_simple ..))

theorem gSpan : span 0 (u.G₃ / xlen c) 32768 :=
  h.supportSpan h.failed.2.1 ((G_L u).trans (second_simple ..))

theorem vspan {l : ℤ} (hl : 0 ≤ l) (hu : (l:ℝ) ≤ M₀+zlen c+50) :
    span 0 (l/zlen c) 65568 := by
  apply span.cast h.viewZ.pos
  · norm_num;exact hl
  norm_num;linarith only [hu,h.Zlen.1]

theorem xspan {l : ℤ} (hl : 0 ≤ l) (hu : (l:ℝ) ≤ 786432+vlen c+50) :
    span 0 (l/vlen c) 57376 := by
  apply span.cast h.viewV.pos
  · norm_num;exact hl
  norm_num;linarith only [hu,h.Vlen.1]

theorem startD : GapRange (vdir c) (zdir c) (crossD i c) :=
  gap_bounds _ h.viewV.p0 h.viewV.p1 h.viewZ.p0 h.viewZ.p1
theorem startE : GapRange (xdir c) (zdir c) (crossE i c) :=
  gap_bounds _ h.viewX.p0 h.viewX.p1 h.viewZ.p0 h.viewZ.p1
theorem startY : GapRange (xdir c) (vdir c) (crossY i c) :=
  gap_bounds _ h.viewX.p0 h.viewX.p1 h.viewV.p0 h.viewV.p1

set_option maxHeartbeats 1200000 in
theorem start_bounds : extent (point i c u) (scenario i c) := by
  intro j hj
  change span (Directions.lo (scenario i c) j) (point i c u j) (Directions.hi (scenario i c) j)
  interval_cases j
  · exact span.unit (v := 1) (by norm_num) le_rfl
  · exact span.half h.viewZ.p0 h.viewZ.p1
  · exact span.half h.viewV.p0 h.viewV.p1
  · exact span.half h.viewX.p0 h.viewX.p1
  · exact span.unit h.actA.a0 h.actA.a1
  · exact span.unit h.actB.a0 h.actB.a1
  · have he : span 16384 (param u) 24576 := by
      norm_num [span,scale];constructor <;>linarith only [h.param_range.1,h.param_range.2]
    exact he
  · exact h.const_span h.projZ.1 h.g_upper
  · exact h.quot_span h.projV.1 h.rq
  · exact h.startS
  · exact h.fSpan
  · exact h.gSpan
  · exact h.const_span (h.projZ.1.trans h.gm) (min_le_left ..)
  · exact h.const_span h.n0 (min_le_left ..)
  · exact h.quot_span (h.projV.1.trans h.hr) h.h_upper
  · exact h.quot_span h.j0 h.j_upper
  · exact h.supportSpan h.U0 (slab_simple ..)
  · exact h.supportSpan h.L0 (second_simple ..)
  · exact h.initZspan
  · exact h.initVspan
  · exact h.initXspan
  · exact h.vspan (h.hi 2) h.VZmax.1
  · exact h.vspan (h.hi 3) h.VZmax.2
  · exact h.xspan (h.hi 4) h.XVmax.1
  · exact h.xspan (h.hi 5) h.XVmax.2
  · exact span.unit h.startD.lo h.startD.hi
  · exact span.unit h.startE.lo h.startE.hi
  · exact span.unit h.startY.lo h.startY.hi
  · exact h.initWspan
  · exact h.initQspan
  · exact h.param_mul
  exact span.unit (v := 0) le_rfl (by norm_num)

