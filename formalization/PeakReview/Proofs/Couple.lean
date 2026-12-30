module

public import PeakReview.Proofs.EqualFiles

/-! A single comparison of the two policies covers bounded and full storage. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

structure Coupled (r u : Tape) : Prop where
  trace : ∀ t, r.trace t
  eqD : r.D = u.D
  start : r.x 0 = u.x 0 ∧ r.F 0 = u.F 0
  rows : ∀ t, (∀ k ≤ t, r.x k = u.x k) → r.F (t+1) = u.F (t+1)
  step : ∀ t, u.x (t+1) = r.A *ᵥ u.x t + coefficients (u.F t) (u.x t) + r.w t - change u t
  band : ∀ t, change u t = 0 → Band u.D (u.F t) (u.F (t+1)) (u.x t) (u.x (t+1))

theorem coupled (hD : 0 < D) (hd : D ≤ 4/3) (ha : fits (prior 2 D) A) (hw : legal w) (b : Bool) :
    Coupled (makeTape D A w b false) (makeTape D A w b true) := by
  refine ⟨coeffTrace D hD hd A w ha hw b,rfl,?_,rows D A w b,?_,?_⟩
  · cases b
    · exact ⟨rfl,(info_zero D (coefficient 2 D) A w).trans (info_zero D (corrected D) A w).symm⟩
    exact ⟨rfl,(initial D plainStep A w).trans (initial D (smallStep D) A w).symm⟩
  · intro t
    cases b
    · let L := corrected D
      have he : state L A w 0 (t+1) = A *ᵥ state L A w 0 t + command L A w t + w t :=
        state_succ ..
      rw [show command L A w t = _ from full_change ha hw t,←add_sub_assoc,sub_add_eq_add_sub] at he
      exact he
    have he := play D (smallStep D) A w t
    rw [stored_change hD ha hw,←add_sub_assoc,sub_add_eq_add_sub] at he
    exact he
  intro t ht
  cases b
  · let L := corrected D
    have hc : command L A w t = coefficients (info D L A w t) (state L A w 0 t) := by
      rw [show command L A w t = _ from full_change ha hw t,
        show change (fullTape D L A w) t = 0 from ht,sub_zero]
    refine ⟨hD,info_good hD.le L ha hw t,info_good hD.le L ha hw (t+1),
      fun i j => Set.image_mono (info_sub (Nat.le_succ t) i),?_⟩
    intro i p hp
    have hs := info_strip (D := D) (K := L) (A := A) (w := w) (i := i) (k := t) le_rfl hp
    rw [hc,strip_adjust] at hs
    exact hs
  let g := smallStep D
  have hc : (atStep D g A w t).u = coefficients (saved D g A w t) (pos D g A w t) := by
    rw [stored_change hD ha hw,show change (onlineTape D g A w) t = 0 from ht,sub_zero]
  refine ⟨hD,(small_short D).good ha hw t,(small_short D).good ha hw (t+1),
    (small_short D).projects ha hw t,?_⟩
  intro i p hp
  have hs := (small_short D).strips (D := D) (A := A) (w := w) (t := t)
    (k := t) ⟨Nat.sub_le _ _,le_rfl⟩ i hp
  rw [hc,strip_adjust] at hs
  exact hs

