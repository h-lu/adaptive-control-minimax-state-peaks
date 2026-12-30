module

public import PeakReview.Proofs.CrossEnd

/-! Lemma 3.1 by affine interpolation and a bound for each of the two index orders. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Cross

variable {α β g h r p u q v d b : ℝ}

theorem blend {r x y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (he : x = (1-r)*y+r*z) :
    |x| ≤ (1-r)* |y| + r* |z| := by
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]

theorem combine (hr : 0 ≤ r) (hr' : r ≤ 1) (α β g h p u q v d b : ℝ) :
    cost ((1-r)*α) β g h r p u q v d b ≤
      (1-r)*cost α β g h 0 p u q v d b + r*cost 0 β g h 1 p u q v d b := by
  unfold cost
  rw [mul_add,mul_add,mul_add r,mul_add r,add_add_add_comm,add_add_add_comm
    ((1-r)* |term α β g h 0 p u q v d b|)]
  apply add_le_add
  · apply add_le_add
    · apply blend hr hr';unfold term;ring
    exact blend hr hr' (by ring)
  exact blend hr hr' (by ring)

theorem order (hr : 0 ≤ r) (ha : |α|+|r| ≤ 1) (hb : |β| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1)
    (hp : |p|+|d| ≤ 1) (hu : |u| ≤ 1) (hq : |q| ≤ 1) (hv : |v| ≤ 1) (b : ℝ) :
    cost α β g h r p u q v d b ≤ 4+(4-2* |d|)* |b| := by
  rw [abs_of_nonneg hr] at ha
  have hr' : r ≤ 1 := by linarith [abs_nonneg α]
  rcases hr'.eq_or_lt with h'|h'
  · have he : α = 0 := abs_eq_zero.mp (by linarith [abs_nonneg α])
    rw [h',he]
    exact last hb hg hh hp hu hq hv b
  have hs := sub_pos.mpr h'
  let a := α/(1-r)
  have he : α = (1-r)*a := (mul_div_cancel₀ _ hs.ne').symm
  have ha' : |a| ≤ 1 := by
    rw [show a = _ from rfl,abs_div,abs_of_pos hs,div_le_one hs]
    linarith
  rw [he]
  apply (combine hr hr' _ _ _ _ _ _ _ _ _ _).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (first ha' hb hg hh hp hu hq hv b) hs.le)
    (mul_le_mul_of_nonneg_left (last hb hg hh hp hu hq hv b) hr)).trans (le_of_eq (by ring))

theorem crossBound : Claim.crossBound := by
  intro P B U Q V hr hp hm hu hq hv
  let K := halfCross (P-U) B
  let L := halfCross (Q-V) B
  let T := L ⬝ᵥ U - K ⬝ᵥ Q + L 2*(P 2-B 2*U 2)-K 2*Q 2
  let W (i j : Fin 3) := term (P 2) (U 2) (Q 2) (V 2) (B 2) (P i) (U i) (Q j) (V j) (B i) (B j)
  have he : 2*T = W 0 1-W 1 0 := by
    simp [T,W,K,L,halfCross,dotProduct,Fin.sum_univ_three,term]
    ring
  have hab (i) : |P i|+|B i| ≤ 1 := abs_pair.mp ⟨hp i,hm i⟩
  have h (i j : Fin 3) := order hr (hab 2) (hu 2) (hq 2) (hv 2) (hab i) (hu i) (hq j) (hv j) (B j)
  have h01 : |W 0 1|+|-(2*K 1)|+|2*L 0| ≤ 4+(4-2* |B 0|)* |B 1| := by
    rw [show -(2*K 1) = B 2*(P 0-U 0)-(P 2-U 2)*B 0 by simp [K,halfCross];ring,
      show 2*L 0 = B 2*(Q 1-V 1)-(Q 2-V 2)*B 1 by simp [L,halfCross];ring]
    exact h 0 1
  have h10 : |W 1 0|+|2*K 0|+|-(2*L 1)| ≤ 4+(4-2* |B 1|)* |B 0| := by
    rw [show 2*K 0 = B 2*(P 1-U 1)-(P 2-U 2)*B 1 by simp [K,halfCross];ring,
      show -(2*L 1) = B 2*(Q 0-V 0)-(Q 2-V 2)*B 0 by simp [L,halfCross];ring]
    exact h 1 0
  have ht : |2*T| ≤ |W 0 1|+|W 1 0| := he ▸ abs_sub _ _
  simp only [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht h01 h10
  change |T|+|K 0|+|K 1|+|L 0|+|L 1| ≤ 6
  have hB (i) : 0 ≤ 1-|B i| := by linarith [hab i,abs_nonneg (P i)]
  linarith [mul_nonneg (hB 0) (hB 1)]

