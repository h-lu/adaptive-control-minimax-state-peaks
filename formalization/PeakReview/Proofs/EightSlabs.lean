module

public import PeakReview.Proofs.SlabRows

/-! The three V,Z supports and the five surviving X supports. -/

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

theorem slabR : Satisfies (point i c u) (Directions.slab R v z (scenario i c).D m) := by
  apply slab_rows rfl
  rw [Rval,eval_D]
  exact simple_cost h.viewV h.viewZ h.startD.lo h.startD.hi h.measuredD
    (h.projZ.1.trans h.gm) h.approxR (first_cut _)

theorem slabS : Satisfies (point i c u) (Directions.slab S v z (scenario i c).D n₂) := by
  apply slab_rows rfl
  rw [Sval,eval_D]
  exact simple_cost h.viewV h.viewZ h.startD.lo h.startD.hi h.measuredD
    h.n0 h.approxS (second_cut _)

theorem slabPair : Satisfies (point i c u) (Directions.star P₂ v z (scenario i c).D mr₂) := by
  refine star_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 ?_
    h.viewV.p0 h.viewV.p1 ?_
  · rw [eval_D];exact h.startD.lo
  rw [Pval,eval_D,mr₂,l_sub,l_smul,Nat.cast_ofNat]
  exact half_cost h.viewV h.viewZ h.startD.lo h.startD.hi h.measuredD h.actA h.actB
    h.mr_nonneg h.approxPair (star_cut _)

theorem slabU : Satisfies (point i c u) (Directions.slab U x z (scenario i c).E m) := by
  apply slab_rows rfl
  rw [eval_E]
  exact simple_cost (f := u.two.rawF) h.viewX h.viewZ h.startE.lo h.startE.hi h.measuredE
    (h.projZ.1.trans h.gm) (le_add_of_nonneg_right (by norm_num)) le_rfl

theorem slabL : Satisfies (point i c u) (Directions.slab L x z (scenario i c).E n₂) := by
  apply slab_rows rfl
  rw [eval_E]
  exact simple_cost (f := u.two.second) h.viewX h.viewZ h.startE.lo h.startE.hi h.measuredE
    h.n0 (le_add_of_nonneg_right (by norm_num)) (second_cut _)

theorem slabG : Satisfies (point i c u) (Directions.slab G x v (scenario i c).Y J) := by
  apply slab_rows rfl
  rw [eval_Y]
  exact simple_cost (f := u.G₃) h.viewX h.viewV h.startY.lo h.startY.hi h.measuredY
    h.j0 (le_add_of_nonneg_right (by norm_num)) (G_cut u).2

theorem slabFZ : Satisfies (point i c u) (Directions.star (2 • F) x z (scenario i c).E mr₂) := by
  refine star_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 ?_
    h.viewX.p0 h.viewX.p1 ?_
  · rw [eval_E];exact h.startE.lo
  rw [eval_E,mr₂,l_sub,l_smul,l_smul,Nat.cast_ofNat]
  have he : 2*((u.F₃:ℝ)/xlen c)/2 ≤ u.F₃/xlen c+1/8192 := by linarith
  exact half_cost h.viewX h.viewZ h.startE.lo h.startE.hi h.measuredE h.actA h.actB
    h.mr_nonneg he (F_cut u).1

theorem slabFV : Satisfies (point i c u) (Directions.star (2 • F) x v (scenario i c).Y hr₂) := by
  refine star_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 ?_
    h.viewX.p0 h.viewX.p1 ?_
  · rw [eval_Y];exact h.startY.lo
  rw [eval_Y,hr₂,l_sub,l_smul,l_smul,Nat.cast_ofNat]
  have he : 2*((u.F₃:ℝ)/xlen c)/2 ≤ u.F₃/xlen c+1/8192 := by linarith
  exact half_cost h.viewX h.viewV h.startY.lo h.startY.hi h.measuredY h.actA h.actB
    h.hr_nonneg he (F_cut u).2

