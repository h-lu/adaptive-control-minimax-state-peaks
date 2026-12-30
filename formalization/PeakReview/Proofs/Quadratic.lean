module

public import PeakReview.Proofs.RationalSplit

/-! Real maximum of a concave quadratic and its rational evaluation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Boxes

variable {a b c g l u x y v z : ℝ}

theorem quad_increasing (hy : 0 ≤ y) (hua : u ≤ a) (ha : 2*y*a ≤ x) :
    u*(x-y*u) ≤ a*(x-y*a) := by
  have h : y*(a+u) ≤ x := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr h)]

theorem quad_vertex (hy : 0 ≤ y) (ha : 2*y*a = x) :
    u*(x-y*u) ≤ a*(x-y*a) := by
  rw [←ha]
  linarith only [mul_nonneg hy (sq_nonneg (u-a))]

theorem quadratic : Claim.quadratic := by
  intro x y a hx hy ha
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (0:ℝ) ≤ y := by exact_mod_cast hy
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  unfold quadraticQ
  split
  next he =>
    subst y
    push_cast
    refine ⟨⟨a,⟨ha',le_rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact quad_increasing le_rfl hu.2 (by simpa)
  next he =>
    have hp : (0:ℝ) < y := by exact_mod_cast (lt_of_le_of_ne hy (Ne.symm he))
    have hp' : (0:ℝ) < 2*y := by positivity
    push_cast
    rcases le_total (a:ℝ) (x/(2*(y:ℝ))) with hv|hv
    · rw [min_eq_left hv]
      refine ⟨⟨a,⟨ha',le_rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact quad_increasing hy' hu.2 (by rw [mul_comm];exact (le_div_iff₀ hp').mp hv)
    rw [min_eq_right hv]
    refine ⟨⟨_,⟨div_nonneg hx' hp'.le,hv⟩,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact quad_vertex hy' (mul_div_cancel₀ _ hp'.ne')

theorem quadratic_le {x y a : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu' : u ≤ a) :
    u*((x:ℝ)-y*u) ≤ (quadraticQ x y a : ℝ) :=
  (quadratic _ _ _ hx hy ha).2 ⟨_,⟨hu,hu'⟩,rfl⟩

