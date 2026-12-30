module

public import PeakReview.Proofs.SlabAxisBound

/-! Attainment of the minimum of the three dual support bounds, even on a degenerate slice. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Slab

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point} {A B C J N M ε X Y low : ℝ}

theorem slab : Claim.slab := by
  intro L z C A B e hA hB he hn
  let m := A*|L 0| + B*|L 1|
  let M := axisSupport L z C e B m 0
  let T := axisSupport L z C e A M 1
  have upper (p) (hp : p ∈ sliced z C A B e) : p ⬝ᵥ L ≤ T := by
    have hh : p ⬝ᵥ L ≤ m := (le_abs_self _).trans (box_bound hp.1 hp.2.1 _)
    exact axis_upper (measured (i := 1) hp.1 hp.2.2 L)
      (axis_upper (measured (i := 0) hp.2.1 hp.2.2 L) hh)
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := hn
    have h₁ := upper p hp
    have h₂ : T ≤ M := axis_down ..
    have h₃ : T ≤ m := h₂.trans (axis_down ..)
    have hX : |T| ≤ m := abs_le.mpr
      ⟨(abs_le.mp (box_bound hp.1 hp.2.1 L)).1.trans h₁,h₃⟩
    by_cases hL : L = 0
    · exact ⟨p,hp,by
        change p ⬝ᵥ L = T
        apply le_antisymm h₁
        simpa only [m,hL,dotProduct_zero,Pi.zero_apply,abs_zero,mul_zero,zero_add] using h₃⟩
    exact feasible hL hA hB he
      (axis_recover (measured (i := 0) hp.2.1 hp.2.2 L) h₁ h₂)
      (axis_recover (measured (i := 1) hp.1 hp.2.2 L) h₁ (le_refl T)) hX
  rintro _ ⟨p,hp,rfl⟩
  exact upper p hp

theorem support_eq (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hn : (sliced z C A B e).Nonempty) (L : Point) :
    supportAt L z C A B e =
      axisSupport L z C e A (axisSupport L z C e B (A*|L 0|+B*|L 1|) 0) 1 :=
  (slab _ _ _ _ _ _ hA hB he hn).csSup_eq

