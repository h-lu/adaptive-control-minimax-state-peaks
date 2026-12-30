module

public import PeakReview.Proofs.TwinFinish

/-! The case of two large components with input gap at most two. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Twin

theorem radius (ha : 3 < a) : 16/3 ≤ total (state₁ a)-4*ratio a := by
  have hp : 0 < a := by linarith
  rw [total_eq,ratio]
  field_simp
  nlinarith

theorem short_gap (hq : 0 < q) (ha : 3 < a) (h : |u 0-u 1| ≤ 4)
    (hl : |left a ⬝ᵥ u| ≤ |right a ⬝ᵥ u|) :
    victory q (state₁ a) u := by
  let s := state₁ a
  let σ := outwardUnit (right a ⬝ᵥ u)
  let z := high q s u 3 σ
  let K := |right a ⬝ᵥ u| + (total s+q)
  let J := |diff a ⬝ᵥ u| + |left a ⬝ᵥ u|
  have ht : 0 < total s := by unfold s;rw [total_eq];linarith
  have hk : |right a ⬝ᵥ z| = K := by
    rw [high_dot,show right a 3 = 1 from rfl,mul_one,outward_add _ (by positivity)]
  have hj : |diff a ⬝ᵥ z| + |left a ⬝ᵥ z| = J := by
    rw [high_dot,high_dot,show diff a 3 = 0 from rfl,show left a 3 = 0 from rfl,
      mul_zero,add_zero,add_zero]
  have hb := (ratio_bounds ha).1
  have hp : 0 < ratio a := by linarith
  have hres : 16/3 + q ≤ K-J := by
    have h' := mul_le_mul_of_nonneg_left h hp.le
    unfold K J
    rw [eval_diff,abs_mul,abs_of_pos hp]
    unfold s
    linarith [radius ha]
  have hnn : 0 ≤ J := add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply high_win (k := 3) hq (show |σ| = 1 from outward_abs _)
  have hsup := (plate_turn ha).supply hk hj (by linarith) (mul_pos hq hq).le
  apply opposite hq hb (by linarith [mul_pos hq hq]) (by linarith [mul_pos hq hq])
    (by linarith) hsup
  · simp [subtract,diff,right];ring
  · simp [subtract,left,right]

theorem equal_force (hq : 0 < q) (ha : 3 < a) :
    force q (target q) 3 q (prior 4 1) (state₁ a) := by
  intro u
  rcases le_total 4 |u 0-u 1| with h|h
  · exact gap hq ha h
  rcases le_total |left a ⬝ᵥ u| |right a ⬝ᵥ u| with h'|h'
  · exact short_gap hq ha h h'
  let e : Perm 4 := Equiv.swap 2 3
  apply arrange e (show state₁ a ∘ e = state₁ a by ext i;fin_cases i <;> rfl)
  apply short_gap (u := u ∘ e) hq ha h
  rw [eval_left,eval_right]
  rw [eval_left,eval_right] at h'
  exact h'

