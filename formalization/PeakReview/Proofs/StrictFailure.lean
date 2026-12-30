module

public import PeakReview.Proofs.ScaleRatios

/-! Turning the failed terminal test into a real inequality. Strict failure in the integers recovers one unit of the error introduced by the floor. -/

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

variable {α β θ s₀' f k : ℤ}

theorem failed_floor {a b : ℤ} (h : 2*(a/N₀) < b) :
    2*(a:ℝ)/M₀ ≤ (b:ℝ)+1 := by
  have hh : 2*((a/N₀:ℤ):ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show 2*(a/N₀)+1 ≤ b by omega)
  linarith only [hh,downScale a]

theorem objective_bound {R : ℝ} (hR : 524288 ≤ R)
    (h : 2*(θ*(2*N₀*N₀+(2*N₀-α-β)*θ)/N₀) < α*(2*f-3*s₀')+2*β*k) :
    0 ≤ M₀ * ((α:ℝ)/M₀*(2*((f:ℝ)/R)-3*((s₀':ℝ)/R)) + 2*((β:ℝ)/M₀*((k:ℝ)/R)) -
        4*((θ:ℝ)/R) - 2*((2-(α:ℝ)/M₀-(β:ℝ)/M₀)*((θ:ℝ)/M₀*((θ:ℝ)/R)))) + 1 := by
  have he := failed_floor h
  simp only [tScale,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at he
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  field_simp
  linarith only [he,hR]

namespace Small
variable (h : Small i c t u)
include h

theorem failed : u.s ≤ 2*u.F₃ ∧ 0 ≤ u.G₃ ∧
    2*(u.S.q.lo*(2*N₀*N₀+(2*N₀-u.S.w.a.hi-u.S.w.b.hi)*u.S.q.lo)/N₀) <
      u.S.w.a.hi*(2*u.F₃-3*u.s)+2*u.S.w.b.hi*u.G₃ := by
  have he := h.last
  simpa only [Last.test,termPass,Bool.not_eq_true',decide_eq_false_iff_not,not_or,
    not_lt,not_le] using he

theorem F0 : 0 ≤ u.F₃ := by
  have := h.projX.1
  have := h.failed.1
  omega

theorem objective_row :
    Satisfies (point i c u) [1048576 • objective + Quad.line o] := by
  simp only [okCons,okNil,and_true,objective,q_sub,q_smul,Quad.val,l_sub,l_smul,
    a,b,F,s,G,X,o,Directions.t,Lin.val,Nat.reduceMod,point,Nat.cast_ofNat,mul_one]
  exact objective_bound h.Xlen.1 h.failed.2.2

