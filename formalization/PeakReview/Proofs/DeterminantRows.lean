module

public import PeakReview.Proofs.GapBounds

/-! Evaluating the determinant constraints at the three pairs of signed directions. -/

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

set_option maxHeartbeats 800000 in
theorem det_rows {I J K : Lin} (ho : o.val e = 1) (ha : a.val e ≤ 1) (hb : b.val e ≤ 1)
    (ha₀ : 0 ≤ a.val e) (hb₀ : 0 ≤ b.val e)
    (hp : 0 ≤ P₀.val e) (hp' : P₀.val e ≤ 1) (hq : 0 ≤ P₁.val e) (hq' : P₁.val e ≤ 1)
    (hr : tracks s₀ (a.val e) (b.val e) (P₀.val e) (I.val e))
    (hs : tracks s₁ (a.val e) (b.val e) (P₁.val e) (J.val e))
    (hd : K.val e = gap (s₀ == s₁) (P₀.val e) (P₁.val e)) :
    Satisfies e (detRows (s₀ == s₁) P₀ P₁ I J K) := by
  have hu := gap_bounds (s₀ == s₁) hp hp' hq hq'
  have hc := gap_caps hp hp' hq hq' hr hs
  rw [← hd] at hu hc
  rw [detRows,okMore]
  constructor
  · have ha' := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu.hi)
    have hb' := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu.hi)
    simp only [okCons,okNil,and_true,pad,q_sub,q_smul,Quad.val,l_add,l_sub,l_smul,Nat.cast_ofNat,ho]
    repeat' apply And.intro
    all_goals linarith only [ha',hb',mul_nonneg ha₀ hu.lo,mul_nonneg hb₀ hu.lo,hu.hi,hu.sum,hu.opp,hu.left,hu.right,hc.1,hc.2,hp,hq,hp',hq']
  cases hx : (s₀ == s₁)
  · rw [hx] at hd
    simp only [okEq,Bool.cond_false,q_smul,Quad.val,l_sub,Nat.cast_ofNat,hd,gap]
    ring
  simpa only [Bool.cond_true,okCons,okNil,and_true,Quad.val] using hu.lo

namespace Small
variable (h : Small i c t u)
include h

theorem rowsD : Satisfies (point i c u) (detRows ((scenario i c).plusV == (scenario i c).plusZ)
    v z r g (scenario i c).D) :=
  det_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewV.p0 h.viewV.p1 h.viewZ.p0 h.viewZ.p1
    h.projV.2 h.projZ.2 eval_D

theorem rowsE : Satisfies (point i c u) (detRows ((scenario i c).plusX == (scenario i c).plusZ)
    x z s g (scenario i c).E) :=
  det_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewX.p0 h.viewX.p1 h.viewZ.p0 h.viewZ.p1
    h.projX.2 h.projZ.2 eval_E

theorem rowsY : Satisfies (point i c u) (detRows ((scenario i c).plusX == (scenario i c).plusV)
    x v s r (scenario i c).Y) :=
  det_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewX.p0 h.viewX.p1 h.viewV.p0 h.viewV.p1
    h.projX.2 h.projV.2 eval_Y

