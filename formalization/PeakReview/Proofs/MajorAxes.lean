module

public import PeakReview.Proofs.NumeratorBounds

/-! Removing the major-coordinate flags using the actual order of the two upper endpoints. -/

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

def mZ (c : Cell 9) : ℝ := (max (c 0).hi (c 1).hi : ℤ)
def mV (c : Cell 9) : ℝ := (max (c 2).hi (c 3).hi : ℤ)
def mX (c : Cell 9) : ℝ := (max (c 4).hi (c 5).hi : ℤ)

theorem order_dir {a b R : ℝ} (hp : 0 < R) (he : R = a+b) :
    (1/2 ≤ a/R ↔ b ≤ a) := by rw [le_div_iff₀ hp,he];constructor <;> intro h <;> linarith

theorem axis_val {a b R : ℝ} (hp : 0 < R) (he : R = a+b) (ho : o.val e = 1)
    (h : P₀.val e = a/R) :
    (Directions.axis (decide (1/2 ≤ a/R)) P₀).val e = max a b/R := by
  by_cases hv : b ≤ a
  · simp only [Directions.axis,order_dir hp he,hv,decide_true,Bool.cond_true,h,max_eq_left hv]
  simp only [Directions.axis,order_dir hp he,hv,decide_false,Bool.cond_false,l_sub,ho,h,
    max_eq_right (le_of_not_ge hv)]
  field_simp;linarith

theorem big_val {a b R S : ℝ} (hp : 0 < R) (he : R = a+b)
    (h₁ : P₀.val e = a/S) (h₂ : P₁.val e = b/S) :
    (big (decide (1/2 ≤ a/R)) P₀ P₁).val e = max a b/S := by
  by_cases hv : b ≤ a
  · simp only [big,order_dir hp he,hv,decide_true,Bool.cond_true,h₁,max_eq_left hv]
  simp only [big,order_dir hp he,hv,decide_false,Bool.cond_false,h₂,max_eq_right (le_of_not_ge hv)]

namespace Small
variable (h : Small i c t u)
include h

theorem majorZ : (Directions.axis (scenario i c).majorZ z).val (point i c u) = mZ c/zlen c := by
  unfold mZ
  rw [Int.cast_max]
  exact axis_val h.viewZ.pos rfl rfl rfl

theorem majorV : (Directions.axis (scenario i c).majorV v).val (point i c u) = mV c/vlen c := by
  unfold mV
  rw [Int.cast_max]
  exact axis_val h.viewV.pos rfl rfl rfl

theorem majorX : (Directions.axis (scenario i c).majorX x).val (point i c u) = mX c/xlen c := by
  unfold mX
  rw [Int.cast_max]
  exact axis_val h.viewX.pos rfl rfl rfl

theorem bigV : (big (scenario i c).majorV v₁ w₁).val (point i c u) = mV c/zlen c := by
  unfold mV
  rw [Int.cast_max]
  exact big_val h.viewV.pos rfl rfl rfl

theorem bigX : (big (scenario i c).majorX x₁ y₁).val (point i c u) = mX c/vlen c := by
  unfold mX
  rw [Int.cast_max]
  exact big_val h.viewX.pos rfl rfl rfl

theorem mZle : mZ c ≤ zlen c := by
  have := h.hi 0; have := h.hi 1
  unfold mZ zlen;exact_mod_cast (show max (c 0).hi (c 1).hi ≤ (c 0).hi+(c 1).hi by omega)

theorem mXle : mX c ≤ xlen c := by
  have := h.hi 4; have := h.hi 5
  unfold mX xlen;exact_mod_cast (show max (c 4).hi (c 5).hi ≤ (c 4).hi+(c 5).hi by omega)

theorem minZ : M₀ ≤ mZ c := by unfold mZ;exact_mod_cast h.Zmin
theorem minV : M₀ ≤ mV c := by unfold mV;exact_mod_cast h.Vmin
theorem minX : (u.S.q.lo:ℝ) ≤ mX c := Int.cast_le.mpr h.Xmin
theorem qlo : (524288:ℝ) ≤ u.S.q.lo := by
  exact_mod_cast (show 524288 ≤ u.S.q.lo from h.qrange.1)
theorem qhi : (u.S.q.hi:ℝ) ≤ 786432 := by
  exact_mod_cast (show u.S.q.hi ≤ 786432 from h.qrange.2.2)
theorem qle : (u.S.q.lo:ℝ) ≤ 786432 :=
  (Int.cast_le.mpr h.qrange.2.1).trans h.qhi

