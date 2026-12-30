module

public import PeakReview.Proofs.PlanePlay

/-! Proposition 2.1. Arbitrary first commands, including the radius zero boundary. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem axis_of_allowance (hD : 0 < D) (hj : u (other i) = 0) (hi : |u i| ≤ allowance D) :
    allowedFirst D u := by
  refine .inr ⟨hD,i,u i,?_,hi⟩
  ext j
  rcases cases i j with rfl|rfl <;> simp [axis,hj]

theorem P_pos (hD : 0 ≤ D) : 0 < P D := by unfold P;positivity

theorem attack : Claim.planeAttack := by
  intro D hD K
  let u := K [0]
  obtain ⟨i,hi⟩ := norm_attained (by decide : 1 ≤ 2) u
  rcases hD.eq_or_lt with hD|hD
  · subst D
    let w : Noise 2 := fun _ => outer u
    refine ⟨0,w,1,fits_zero _ le_rfl,fun _ => outer_le _,by decide,?_⟩
    have hb : ‖u‖+1 ≤ ‖state K 0 w 0 1‖ := by
      rw [first_step]
      exact le_trans (by rw [outer_add,hi]) (abs_coord (u+outer u) i)
    refine ⟨?_,fun h => ?_⟩
    · norm_num [P];linarith [norm_nonneg u]
    have he : u ≠ 0 := fun hu => h (.inl ⟨rfl,hu⟩)
    norm_num [P]
    linarith [norm_pos_iff.mpr he]
  let x := u+outer u
  have hx : ‖x-K [0]‖ ≤ 1 := by
    change ‖u+outer u-u‖ ≤ 1
    rw [add_sub_cancel_left]
    exact outer_le _
  have he (j) : |x j| = |u j|+1 := outer_add u _
  have hs : |x (other i)| ≤ |x i| := by rw [he,he,hi];exact add_le_add_left (abs_coord u _) _
  have ht : 1 ≤ |x (other i)| := by rw [he];linarith [abs_nonneg (u (other i))]
  rcases le_or_gt (|x i|+|x (other i)|) (2+2*D) with hb|hb
  · obtain ⟨a,ha⟩ := alpha hD ht hs hb
    obtain ⟨A,w,hA,hw,h⟩ := step_three hD hx i ha
    refine ⟨A,w,3,hA,hw,le_rfl,?_,?_⟩
    · unfold P
      linarith [mul_le_mul_of_nonneg_left ha.2.1 hD.le]
    intro hn
    by_contra! hh
    have hf : F D |x i| |x (other i)| a ≤ 2+2*D := by
      apply le_of_mul_le_mul_left _ hD
      unfold P at hh
      linarith
    obtain ⟨hj,hj'⟩ := ha.2.2 hf
    rw [he] at hj hj'
    exact hn (axis_of_allowance (u := u) (i := i) hD
      (abs_eq_zero.mp (by linarith)) (by linarith))
  obtain ⟨A,w,hA,hw,h⟩ := step_two hD.le hx i
  have hg : P D < ‖state K A w 0 2‖ := by
    apply lt_of_lt_of_le _ h
    unfold P radius
    linarith [mul_lt_mul_of_pos_left hb hD]
  exact ⟨A,w,2,hA,hw,by decide,hg.le,fun _ => hg⟩

theorem V_lb (hD : 0 ≤ D) : ENNReal.ofReal (P D) ≤ V 2 3 D := by
  refine le_iInf fun K => ?_
  obtain ⟨A,w,t,hA,hw,ht,h,_⟩ := attack D hD K
  exact (ENNReal.ofReal_le_ofReal h).trans (state_le_cost hA hw ht)

theorem gamma_lb (hD : 0 ≤ D) : ENNReal.ofReal (P D) ≤ gamma 2 D :=
  (V_lb hD).trans value_le_all

theorem necessary (hD : 0 ≤ D) (hk : through D K 3 ≤ ENNReal.ofReal (P D)) :
    allowedFirst D (K [0]) := by
  obtain ⟨A,w,t,hA,hw,ht,_,h⟩ := attack D hD K
  by_contra hn
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (P_pos hD).le (h hn))).mpr (h hn)
    |>.not_ge ((state_le_cost hA hw ht).trans hk)

