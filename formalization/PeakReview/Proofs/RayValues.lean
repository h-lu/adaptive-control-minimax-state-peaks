module

public import PeakReview.Proofs.Grid
public import PeakReview.Proofs.AxisEstimate

/-! A magnitude ray represents two overall signs. Absolute projections are unchanged. -/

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

def product (X Y : ZI) := ZI.mk (X.lo*Y.lo) (X.hi*Y.hi)
theorem times (h : magIn N X a) (h' : magIn N Y b) :
    magIn (N*N) (product X Y) (a*b) := by
  refine ⟨mul_nonneg h.1 h'.1,?_⟩
  simp only [holdsI,product,Int.cast_mul,mul_mul_mul_comm (N:ℝ) _ a b]
  exact ⟨mul_le_mul h.2.1 h'.2.1 (lo0 h') (mult0 h),
    mul_le_mul h.2.2 h'.2.2 (mult0 h') (hi0 h)⟩

def shrink (k : ℤ) (X : ZI) := ZI.mk (X.lo/k) (roundUp X.hi k)

theorem divide {m : ℤ} (h : holdsI N X a) (hk : 0 < k) (he : m*k=N) :
    holdsI m (shrink k X) a := by
  have ht : (m:ℝ)*a*k=N*a := by rw [mul_right_comm,←Int.cast_mul,he]
  exact ⟨floor hk (ht.symm ▸ h.1),ceil hk (ht.symm ▸ h.2)⟩

def front (P : Ray) (z : Point) : Point := ![|z 0|,orient P.pos |z 1|]

theorem front_cases (h : rayIn N P z) : z = front P z ∨ z = -front P z := h.1

theorem direct (h : rayIn N P z) : directRay N P (front P z) := by
  have h₁ : |front P z 1| = |z 1| := by
    simp only [front,Matrix.cons_val_one,Matrix.cons_val_zero,orient]
    split <;> simp
  have h₀ : |front P z 0| = |z 0| := abs_abs _
  refine ⟨⟨.inl ?_,h₀.symm ▸ h.2.1,h₁.symm ▸ h.2.2⟩,abs_nonneg _,?_⟩
  · rw [h₀,h₁];rfl
  rw [h₁];rfl

theorem direct_x (h : directRay N P z) : magIn N P.x (z 0) := by
  simpa only [abs_of_nonneg h.2.1] using h.1.2.1

theorem direct_y (h : directRay N P z) : z 1 = orient P.pos |z 1| := h.2.2

theorem proj_front (h : rayIn N P z) (a b : ℝ) :
    |planePair a b ⬝ᵥ front P z| = |planePair a b ⬝ᵥ z| := by
  rcases front_cases h with hh|hh
  · exact congrArg (fun x => |planePair a b ⬝ᵥ x|) hh.symm
  exact ((congrArg (fun x => |planePair a b ⬝ᵥ x|) hh).trans
    (by rw [dotProduct_neg,abs_neg])).symm

theorem proj_abs (h : rayIn N P z) (a b : ℝ) :
    |planePair a b ⬝ᵥ z| = |a*|z 0| - orient P.pos (b*|z 1|)| := by
  rw [←proj_front h,Cuts.project_pair]
  simp only [front,Matrix.cons_val_one,Matrix.cons_val_zero,orient]
  split <;> simp

theorem projection (hn : 0 < N) (h : rayIn N P z) (ha : magIn N X a) (hb : magIn N Y b)
    (hr : (N:ℝ)*|planePair a b ⬝ᵥ z| ≤ r) :
    magIn N (projectionI N X Y P r) |planePair a b ⬝ᵥ z| := by
  let e := absI (minusI (product X P.x) (signedI P.pos (product Y P.y)))
  have hh : magIn (N*N) e |planePair a b ⬝ᵥ z| := by
    rw [proj_abs h]
    exact absolute (mul_pos hn hn)
      (diff (times ha h.2.1).2 (signed (times hb h.2.2).2 _))
  have hu := divide hh.2 hn (m := N) rfl
  exact ⟨Int.ediv_nonneg hh.1 hn.le,hu.1,by
    change (N:ℝ)*_ ≤ ((min r (roundUp e.hi N) : ℤ) : ℝ)
    rw [Int.cast_min];exact le_min hr hu.2⟩

