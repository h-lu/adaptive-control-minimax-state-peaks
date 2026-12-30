module

public import PeakReview.Proofs.AlignedGrid

/-! Upper bounds for directed terms at the physical witnesses in either orientation. -/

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

theorem axis_score (hx : rayIn N₀ P x) (hv : rayIn N₀ Q v)
    (hm : (N₀:ℝ)*|cross x v| ≤ m) (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B)
    (ht : (l:ℝ) ≤ N₀*(f ⬝ᵥ v)) (hs : (N₀:ℝ)*|f ⬝ᵥ x| ≤ u) (p) :
    (N₀:ℝ)*orient p (score P Q x v f) ≤ axesI u P Q m A B l p := by
  have he := (mul_le_mul_of_nonneg_left (orient_abs p (score P Q x v f)) (num tpos).le).trans
    ((congrArg (fun a => (N₀:ℝ)*a) (abs_score hx Q v f)).le.trans hs)
  exact axis_pair (f := align Q v f) (direct hx) (direct hv) (by rw [front_cross hx hv];exact hm)
    (by rw [align_abs];exact ha) (by rw [align_abs];exact hb) (by rw [align_value hv];exact ht) he

theorem line_score (hx : rayIn N₀ P x) (hv : rayIn N₀ Q v) (hz : rayIn N₀ T z)
    (hxz : holdsI N₀ X (cross (front P x) (front T z)))
    (hvz : holdsI N₀ Y (cross (front Q v) (front T z)))
    (hm : (N₀:ℝ)*|cross x v| ≤ m) (hk : (N₀:ℝ)*|f ⬝ᵥ z| ≤ k)
    (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B)
    (ht : (l:ℝ) ≤ N₀*(f ⬝ᵥ v)) (hs : (N₀:ℝ)*|f ⬝ᵥ x| ≤ u) (p) :
    (N₀:ℝ)*orient p (score P Q x v f) ≤ line P Q X Y m u k A B l p := by
  have he := (mul_le_mul_of_nonneg_left (orient_abs p (score P Q x v f)) (num tpos).le).trans
    ((congrArg (fun a => (N₀:ℝ)*a) (abs_score hx Q v f)).le.trans hs)
  exact line_ok (f := align Q v f) (direct hx) (direct hv) hxz hvz
    (by rw [front_cross hx hv];exact hm) (by rw [abs_align hz];exact hk)
    (by rw [align_abs];exact ha) (by rw [align_abs];exact hb) (by rw [align_value hv];exact ht) he

theorem full_coord (hf : |f j| ≤ 1) : (N₀:ℝ)*|f j| ≤ N₀ :=
  mul_le_of_le_one_right (num tpos).le hf

theorem full_box (hx : rayIn N₀ P x) (hf : ∀ j, |f j| ≤ 1) :
    (N₀:ℝ)*|f ⬝ᵥ x| ≤ ((P.x.hi+P.y.hi:ℤ):ℝ) := by
  have h : |f ⬝ᵥ x| ≤ oneNorm x := by
    simpa only [oneNorm,one_mul] using Slab.box_bound (hf 0) (hf 1) x
  exact (mul_le_mul_of_nonneg_left h (num tpos).le).trans (sum_hi hx)

theorem pair_box (hx : rayIn N₀ P x) (ha : (N₀:ℝ)*|f 0| ≤ A) (hb : (N₀:ℝ)*|f 1| ≤ B) :
    (N₀:ℝ)*|f ⬝ᵥ x| ≤ (roundUp (A*P.x.hi+B*P.y.hi) N₀ : ℝ) :=
  (mul_le_mul_of_nonneg_left (Slab.box_bound (le_refl |f 0|) (le_refl |f 1|) x) (num tpos).le).trans
    (rect_up tpos hx (abs_nonneg _) (abs_nonneg _) ha hb)

