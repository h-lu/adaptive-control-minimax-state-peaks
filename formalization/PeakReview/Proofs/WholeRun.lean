module

public import PeakReview.Proofs.SwitchBounds
public import PeakReview.Proofs.LargeSelection

/-! Every centering action has a last switch. The waiting and delayed phases need no eventual switch hypothesis. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

theorem last_switch (hc : (r.atTime k).phase = .centering) :
    ∃ t ≤ k, r.untilState t (k+1) := by
  induction k with
  | zero => rw [zero] at hc;contradiction
  | succ k ih =>
    by_cases hp : (r.atTime k).phase = .centering
    · obtain ⟨t,ht,hs,hu⟩ := ih hp
      refine ⟨t,by omega,hs,fun i hi hi' => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hl|rfl
      · exact hu i hi hl
      exact hc
    refine ⟨k+1,le_rfl,⟨Nat.succ_pos k,hp,hc⟩,fun i hi hi' => ?_⟩
    rwa [show i = k+1 by omega]

theorem large_late (hs : Claim.switchBounds) (hr : r.valid) (hl : r.large = true)
    (hk : t ≤ k) (hu : r.untilState t (k+3)) : ‖r.x (k+3)‖ ≤ P r.D := by
  have hD := Rebase.large hr hl
  rcases lt_or_ge ‖r.Z k‖ 2 with hz|hz
  · obtain rfl : t = k := hk.eq_of_not_lt (fun h => hz.not_ge (hD.trans (Rebase.after_Z hr hu h)))
    have hw : (r.atTime (t-1)).phase = .waiting := by
      apply was_waiting hu.1.2.1
      intro hd
      rw [Rebase.z_bound r _ hr] at hz
      exact hz.not_ge (hD.trans (le_mul_of_one_le_right (pos hr).le (delayed_size hd).le))
    exact (hs r hr t).2 hl hu hw hz
  have hq : 1/r.D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD
  have hz' : 3/(2-1/r.D) ≤ ‖r.Z k‖ :=
    le_trans ((div_le_iff₀ (by linarith : 0 < 2-1/r.D)).mpr (by linarith)) hz
  obtain ⟨h₁,h₂⟩ := lateBlock r hr t k hk hu hz'
  exact h₁.trans h₂

theorem center_size (hs : Claim.switchBounds) (hs' : Claim.largeSelection)
    (hr : r.valid) (hc : (r.atTime k).phase = .centering) : ‖r.x (k+1)‖ ≤ P r.D := by
  obtain ⟨t,ht,hu⟩ := last_switch hc
  rcases ht.eq_or_lt with rfl|ht
  · exact switch_first hr hu.1
  cases hl : r.large
  · exact (hs r hr t).1 hl _ (by omega) hu
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl|hn
  · exact (hs' r hr hl t hu.1).2.2.2.2.2 hu
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact large_late hs hr hl (by omega : t ≤ j) hu

theorem run_bound (hs : Claim.switchBounds) (hs' : Claim.largeSelection)
    (hr : r.valid) (k : ℕ) : ‖r.x k‖ ≤ P r.D := by
  cases k with
  | zero => rw [Run.x,state_zero,norm_zero];exact (P_pos (pos hr).le).le
  | succ k =>
    by_cases hc : (r.atTime k).phase = .centering
    · exact center_size hs hs' hr hc
    cases hl : r.large
    · exact before_size hr (.inl ⟨hl,medium_wait hl hc⟩)
    by_cases hd : (r.atTime k).phase = .delayed
    · exact before_size hr (.inr ⟨hl,hd⟩)
    have hw := was_waiting hc hd
    apply from_small hr (wait_eq hw).1
    linarith only [large_wait hl hw,Gain.sum_le (r.x k),pos hr]

