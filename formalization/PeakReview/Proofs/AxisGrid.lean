module

public import PeakReview.Proofs.DirectedGrid

/-! Coordinate and determinant eliminations for one signed support witness. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

theorem coord_det (f x v : Point) (i : Fin 2) :
    |(f ⬝ᵥ x)*v i-(f ⬝ᵥ v)*x i| ≤ |cross x v| *|f (other i)| := by
  rw [Slab.dot_index,mul_comm]

theorem second_abs (hx : directRay N P x) (hv : directRay N Q v) (s t : ℝ) :
    |s*|v 1| - t*orient (P.pos == Q.pos) (|x 1|)| = |s*v 1-t*x 1| := by
  conv => rhs;rw [direct_y hv,direct_y hx]
  cases P.pos <;> cases Q.pos <;> simp [orient]
  all_goals exact abs_eq_abs.mpr (.inr (by ring))

theorem axis_pair (hx : directRay N₀ P x) (hv : directRay N₀ Q v)
    (hm : (N₀:ℝ)*|cross x v| ≤ m) (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B)
    (ht : (l:ℝ) ≤ N₀*(f ⬝ᵥ v)) (hs : (N₀:ℝ)*orient p (f ⬝ᵥ x) ≤ u) :
    (N₀:ℝ)*orient p (f ⬝ᵥ x) ≤ axesI u P Q m A B l p := by
  have hh := directed (direct_x hx).2 (direct_x hv).2 (abs_nonneg _) (abs_nonneg _)
    hb hm ht (coord_det f x v 0) hs
  exact directed (signed hx.1.2.2.2 _) hv.1.2.2.2 (abs_nonneg _) (abs_nonneg _)
    ha hm ht ((second_abs hx hv _ _).le.trans (coord_det f x v 1)) hh

def line (P Q : Ray) (X Y : ZI) (m u k A B l : ℤ) (p : Bool) :=
  directedI (axesI u P Q m A B l p) X Y m k l p

theorem line_ok (hx : directRay N₀ P x) (hv : directRay N₀ Q v)
    (hxz : holdsI N₀ X (cross x z)) (hvz : holdsI N₀ Y (cross v z))
    (hm : (N₀:ℝ)*|cross x v| ≤ m) (hk : (N₀:ℝ)*|f ⬝ᵥ z| ≤ k)
    (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B)
    (ht : (l:ℝ) ≤ N₀*(f ⬝ᵥ v)) (hs : (N₀:ℝ)*orient p (f ⬝ᵥ x) ≤ u) :
    (N₀:ℝ)*orient p (f ⬝ᵥ x) ≤ line P Q X Y m u k A B l p := by
  refine directed hxz hvz (abs_nonneg _) (abs_nonneg _) hk hm ht ?_ (axis_pair hx hv hm ha hb ht hs)
  rw [Slab.dot_cross,abs_mul,abs_neg,mul_comm]

