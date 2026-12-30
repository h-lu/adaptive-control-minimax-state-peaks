module

public import PeakReview.Proofs.RegionRows

/-! Bounds used for the initial intervals of the normalized variables. -/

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

def span (l : ℕ) (x : ℝ) (r : ℕ) := (l:ℝ) ≤ scale*x ∧ scale*x ≤ (r:ℝ)

theorem span.unit {v : ℝ} (hl : 0 ≤ v) (hu : v ≤ 1) : span 0 v 32768 := by
  norm_num [span,scale]; constructor <;> linarith

theorem span.half {v : ℝ} (hl : 0 ≤ v) (hu : v ≤ 1) :
    span (bif decide (1/2 ≤ v) then 16384 else 0) v
      (bif decide (1/2 ≤ v) then 32768 else 16384) := by
  by_cases hv : 1/2 ≤ v <;> simp only [hv,decide_true,decide_false,Bool.cond_true,Bool.cond_false]
  all_goals norm_num [span,scale];constructor <;> linarith

theorem span.cap {v w : ℝ} {k r : ℕ} (hv : 0 ≤ v) (hvw : v ≤ w)
    (hw : span k w r) : span 0 v r := by
  refine ⟨by rw [Nat.cast_zero];exact mul_nonneg (Nat.cast_nonneg _) hv,?_⟩
  exact (mul_le_mul_of_nonneg_left hvw (Nat.cast_nonneg _)).trans hw.2

theorem span.cast {v R : ℝ} {k r : ℕ} (hR : 0 < R)
    (hl : k * R ≤ 32768*v) (hu : 32768*v ≤ r*R) : span k (v/R) r := by
  rw [span,← mul_div_assoc,le_div_iff₀ hR,div_le_iff₀ hR]
  norm_num [scale] at *
  exact ⟨hl,hu⟩

def zmaxBound (d : Case) := bif d.later then 24608 else 32768
def vmaxBound (d : Case) := bif d.later then 24576 else 12288

namespace Small
variable (h : Small i c t u)
include h

theorem initZspan : span 6144 (ratioZ c) (zmaxBound (scenario i c)) := by
  apply span.cast h.viewZ.pos
  · norm_num;linarith only [h.Zlen.2]
  rcases h.mid with hd|hd
  · norm_num [zmaxBound,scenario,which,hd]
    linarith only [h.Zlen.1]
  norm_num [zmaxBound,scenario,which,hd]
  linarith only [h.gap_z hd]

theorem initVspan : span 1024 (ratioV c u) (vmaxBound (scenario i c)) := by
  apply span.cast h.viewV.pos
  · norm_num;linarith only [h.Vlen.2,h.qlo]
  rcases h.mid with hd|hd
  · norm_num [vmaxBound,scenario,which,hd]
    linarith only [(h.firstRegion hd).2.1,h.qle]
  norm_num [vmaxBound,scenario,which,hd]
  linarith only [h.Vlen.1,h.qle]

theorem initXspan : span 512 (ratioX c u) 32768 := by
  apply span.cast h.viewX.pos
  · norm_num; linarith only [h.Xlen.2,h.qlo]
  norm_num; linarith only [h.minX,h.mXle]

theorem initWspan : span 6144 (vlen c/zlen c) 131136 := by
  apply span.cast h.viewZ.pos
  · norm_num;linarith only [h.Vlen.1,h.Zlen.2]
  norm_num
  have he : vlen c ≤ 2*(M₀+zlen c+50) := by
    unfold vlen;linarith only [h.VZmax.1,h.VZmax.2]
  linarith only [he,h.Zlen.1]

theorem initQspan : span 1024 (xlen c/vlen c) 114752 := by
  apply span.cast h.viewV.pos
  · norm_num; linarith only [h.Xlen.1,h.Vlen.2]
  norm_num
  have he : xlen c ≤ 2*(786432+vlen c+50) := by
    unfold xlen;linarith only [h.XVmax.1,h.XVmax.2]
  linarith only [he,h.Vlen.1]

theorem ratioX01 : 0 ≤ ratioX c u ∧ ratioX c u ≤ 1 := by
  unfold ratioX
  exact ⟨div_nonneg (by linarith only [h.qlo]) h.viewX.pos.le,
    (div_le_one h.viewX.pos).mpr (h.minX.trans h.mXle)⟩

theorem param_mul : span 0 (param u * ratioX c u) 24576 := by
  have hn := h.param_range
  have hp := mul_nonneg (by linarith only [hn.1] : 0 ≤ param u) h.ratioX01.1
  have hh := mul_le_of_le_one_right (by linarith only [hn.1] : 0 ≤ param u) h.ratioX01.2
  norm_num [span,scale];constructor <;> linarith

theorem quot_span {l : ℤ} (hl : 0 ≤ l) (hu : l ≤ u.S.q.hi) :
    span 0 (l/vlen c) 24608 := by
  have hh := (Int.cast_le (R := ℝ) |>.mpr hu).trans h.qhi
  apply span.cast h.viewV.pos
  · norm_num; exact hl
  norm_num;linarith only [h.Vlen.1,hh]

theorem const_span {l : ℤ} (hl : 0 ≤ l) (hu : l ≤ N₀) :
    span 0 (l/zlen c) (zmaxBound (scenario i c)) :=
  span.cap (div_nonneg (nonneg hl) h.viewZ.pos.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast hu : (l:ℝ) ≤ M₀) h.viewZ.pos.le) h.initZspan

