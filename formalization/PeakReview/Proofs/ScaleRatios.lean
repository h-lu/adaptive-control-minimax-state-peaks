module

public import PeakReview.Proofs.DeterminantRows

/-! All scale changes in the arithmetic model are exact, including the products eliminated by normalization. -/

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

theorem ratio_rows : Satisfies (point i c u) ratios := by
  have hz := h.viewZ.pos
  have hv := h.viewV.pos
  have hx := h.viewX.pos
  simp only [ratios,okMore,okEq,q_sub,Quad.val,l_sub,Directions.W,v₁,w₁,Directions.Q,x₁,y₁,v,x,
    Directions.V,q,Directions.Z,X,Directions.t,Lin.val,Nat.reduceMod,point,
    vdir,xdir,ratioV,ratioZ,ratioX,param]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · unfold vlen; ring
  · unfold xlen; ring
  all_goals field_simp
  all_goals ring

