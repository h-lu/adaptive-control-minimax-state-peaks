module

public import PeakReview.Proofs.GainSegment

/-! All scalar consequences of a violation at a delayed exit, preserving the dominant tie break. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

def damped (d : Pair) := clip (d.X/d.Z * max
  (1-(1-abs (|d.Z|-|d.t|))/min |d.X| |d.Y|) 0)

def agree (d : Pair) := 0 < d.X/d.Z*(d.Y/d.t)

structure Issue (d : Pair) (l : ℝ) : Prop extends d.Good where
  large : 1 < d.M
  close : abs (|d.Z|-|d.t|) < 1
  shalf : |d.s| ≤ 1/2
  sm : |d.s| ≤ 1/d.M
  zero : 2+d.c*|d.s| < |d.g|
  fail : 2+d.c*|d.s| < |d.g-l*d.s|
  lam : |l| ≤ 1
  high : 2 < d.M → |d.Z|+|d.t|-1 < max |d.X| |d.Y| ∧ l = 0
  same : d.M ≤ 2 → d.agree → 0 ≤ l*(d.X/d.Z)
  law : d.M ≤ 2 → d.agree → |d.t| < |d.Z| → l = d.damped

theorem dominant_of_lt {z : Point} (h : |z (other j)| < |z j|) : dominant z = j := by
  rcases Plane.cases j (dominant z) with he|he
  · exact he.symm
  rw [he,Plane.Gain.max_abs] at h
  exact (h.not_ge (abs_coord z j)).elim

theorem ordered_law (B : Probe) (j) (hm : 1 < ‖B.z‖) (hh : ‖B.z‖ ≤ 2)
    (hd : balance B.z < 1) (ha : (ordered B j).agree) (hj : dominant B.z = j) :
    gain B.z B.x = (ordered B j).damped := by
  rw [agree,ordered_test] at ha
  have hmin : min |B.x j| |B.x (other j)| = min |B.x 0| |B.x 1| := by
    fin_cases j
    · rfl
    exact min_comm _ _
  simp only [gain,ite_eq_right (show ¬(1 < ‖B.z‖ ∧ 1 ≤ balance B.z) from fun h => hd.not_ge h.2),
    ite_eq_left (And.intro hm (And.intro hh (And.intro hd ha))),hj,damped,ordered_balance,ordered_X,ordered_Y,hmin]
  rfl

theorem damped_sign (d : Pair) : 0 ≤ d.damped*(d.X/d.Z) := by
  unfold damped
  obtain ⟨c,hc,he⟩ := Plane.Gain.clip_factor
    (d.X/d.Z * max (1-(1-abs (|d.Z|-|d.t|))/min |d.X| |d.Y|) 0)
  rw [he,mul_assoc,mul_right_comm (d.X/d.Z)]
  exact mul_nonneg hc.1 (mul_nonneg (mul_self_nonneg _) (le_max_right _ _))

theorem ordered_same (B : Probe) (j) (hm : 1 < ‖B.z‖) (hh : ‖B.z‖ ≤ 2)
    (hd : balance B.z < 1) (ha : (ordered B j).agree) :
    0 ≤ gain B.z B.x*((ordered B j).X/(ordered B j).Z) := by
  have h₁ : (ordered B (dominant B.z)).agree := by
    rw [agree,ordered_test];rwa [agree,ordered_test] at ha
  rw [ordered_law B _ hm hh hd h₁ rfl]
  rcases Plane.cases j (dominant B.z) with he|he
  · rw [he];exact damped_sign _
  have h₂ := damped_sign (ordered B (dominant B.z))
  apply nonneg_of_mul_nonneg_right _ (show 0 < (ordered B j).X/(ordered B j).Z *
    ((ordered B j).Y/(ordered B j).t) from ha)
  rw [←he] at h₂ ⊢
  have h₃ : (ordered B (other j)).X/(ordered B (other j)).Z =
      (ordered B j).Y/(ordered B j).t := by rw [ordered_X,ordered_Y];rfl
  rw [h₃] at h₂
  linarith only [mul_nonneg (sq_nonneg ((ordered B j).X/(ordered B j).Z)) h₂]

