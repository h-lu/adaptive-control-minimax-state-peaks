module

public import PeakReview.Proofs.ChartRadius

/-! Compute the available endpoint loss after shrinking both coefficients and the disturbance by the pair widths. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Chart

variable {v : Chart} {g : ZoneFamily} {l : Fin 2} {r w : ℝ}

open Slice

def debit (v : Chart) (g : ZoneFamily) (l : Fin 2) :=
  (v.key g l).atResponse v.data l (v.data.response l) 2

theorem debit_eq (v : Chart) (g : ZoneFamily) (l : Fin 2) :
    v.debit g l = max 0 (min
      (2*if (v.key g l).σ < 0 ∧ v.order ≠ 0 then min v.u v.diff else 0)
      (v.k+v.p-1+v.data.response l)) := by
  have hh : (v.key g l).row = l := rfl
  have ho : (v.key g l).zone = v.order := rfl
  simp only [debit,SecKey.atResponse,hh,ho,and_true,Matrix.cons_val_two]
  rfl

theorem debit_nonneg (v : Chart) (g : ZoneFamily) (l : Fin 2) : 0 ≤ v.debit g l := by
  rw [debit_eq];exact le_max_left ..

theorem debit_zero (ho : v.order = 0) (g : ZoneFamily) (l : Fin 2) : v.debit g l = 0 := by
  rw [debit_eq]
  simp [ho]

theorem diff_sum (hu : 0 ≤ v.u) (g : ZoneFamily) (l : Fin 2) :
    v.u+v.diff-|v.a| =
      2*(if (v.key g l).σ < 0 then min v.u v.diff else 0) := by
  simp only [key,SecKey.σ,sign,diff]
  split
  · next ha =>
    simp [abs_of_nonneg (hu.trans ha),abs_of_nonneg (sub_nonneg.mpr ha)]
  next ha =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ha))]
    split
    · next he =>
      rw [abs_of_nonneg he,min_eq_right (by linarith)]
      norm_num;ring
    next he =>
      rw [abs_of_nonpos (le_of_not_ge he),min_eq_left (by linarith)]
      norm_num;ring

theorem drops_one (hu : 0 ≤ v.u) (g : ZoneFamily) (ho : v.order ≠ 0)
    (he : v.data.response l = |r|) :
    drops 1 (v.k+v.p) |v.a| (v.u+v.diff) r (v.u+v.diff-v.debit g l) := by
  have h := extra (H := 1) (N := v.k+v.p) (a := |v.a|) (b := v.u+v.diff) r
  rw [debit_eq,he,show v.k+v.p-1+|r| = v.k+v.p+|r|-1 by ring]
  simp only [ho,ne_eq,not_false_eq_true,and_true]
  rwa [diff_sum hu g l] at h

theorem loss_eq (hk : 0 < v.k) (g : ZoneFamily) (l : Fin 2) (alt : Bool) :
    sectionLoss (v.key g l) v.data alt =
      if alt then (v.diff-v.debit g l)*v.X+v.u*(v.η/v.k)
      else v.diff*v.X+(v.u-v.debit g l)*(v.η/v.k) := by
  simp only [sectionLoss,eta,beta hk]
  change (if alt then (v.diff-v.debit g l)*v.x/v.p+v.b*v.η
    else v.diff*v.x/v.p+(v.b-v.debit g l/v.k)*v.η) = _
  unfold X u
  split <;> field_simp

