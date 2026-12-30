module

public import PeakReview.Proofs.SampleError

/-! The normalized projection inequalities, with both orientations of each ray. -/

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

theorem proj_rows (ho : o.val e = 1) (ha : a.val e ≤ 1) (hb : b.val e ≤ 1)
    (ha₀ : 0 ≤ a.val e) (hb₀ : 0 ≤ b.val e)
    (hp : 0 ≤ P₀.val e) (hp' : P₀.val e ≤ 1)
    (hs : tracks s₀ (a.val e) (b.val e) (P₀.val e) (P₁.val e)) :
    Satisfies e (Directions.projection s₀ P₀ P₁) := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp')
  have h₂ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hp')
  have h₃ := mul_le_mul_of_nonneg_right ha hp
  have h₄ := mul_le_mul_of_nonneg_right hb hp
  have h₅ := mul_nonneg ha₀ hp
  have h₆ := mul_nonneg hb₀ (sub_nonneg.mpr hp')
  cases s₀ <;>
    simp only [tracks,signal,abs_le,Directions.projection,Bool.cond_true,Bool.cond_false,
      okMore,okCons,okNil,and_true,slack,pad,q_sub,q_smul,Quad.val,
    l_add,l_sub,l_smul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,zero_mul,ho] at hs ⊢
  all_goals constructor
  all_goals repeat' apply And.intro
  all_goals linarith only [hs.1,hs.2,h₁,h₂,h₃,h₄,h₅,h₆,hp,hp']

namespace Small

variable (h : Small i c t u)
include h

theorem rowsZ : Satisfies (point i c u) (Directions.projection (scenario i c).plusZ z g) :=
  proj_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewZ.p0 h.viewZ.p1 h.projZ.2

theorem rowsV : Satisfies (point i c u) (Directions.projection (scenario i c).plusV v r) :=
  proj_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewV.p0 h.viewV.p1 h.projV.2

theorem rowsX : Satisfies (point i c u) (Directions.projection (scenario i c).plusX x s) :=
  proj_rows rfl h.actA.a1 h.actB.a1 h.actA.a0 h.actB.a0 h.viewX.p0 h.viewX.p1 h.projX.2

