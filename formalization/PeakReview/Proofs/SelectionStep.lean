module

public import PeakReview.Proofs.BeforeBounds
public import PeakReview.Proofs.SmallSlice

/-! At a switch the third stored strip is empty. The first following update is exact for either record format. -/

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

theorem picked_eq (h : mode r t = .pick force) : (r.atTime (t+1)).F = selected r t force := by
  rw [advance,h];rfl

theorem empty_after (hb : r.bounded = true) (hs : r.switch t) (i : Fin 2) :
    ((mem r t).files i).third = blank := by
  cases t
  · exact (Nat.lt_irrefl _ hs.1).elim
  obtain ⟨force,hm⟩ := switch_pick hs
  rw [mem_move hb,hm]
  change (selectFiles _ _ _ _ i).third = _
  unfold selectFiles
  split <;> rfl

theorem follows (hc : (r.atTime t).phase = .centering) (hh : 1 < ‖r.x (t+1)‖) :
    mode r t = .follow := by simp [mode,choose,hc,hh.not_ge]

theorem next_exact (hr : r.valid) (hs : r.switch t) (hh : 1 < ‖r.x (t+1)‖) :
    (r.atTime (t+1)).F = update (r.atTime t).F (r.x t) (r.x (t+1)-(r.atTime t).u) := by
  have he := follows hs.2.2 hh
  cases hb : r.bounded
  · exact complete_follow hb he
  have ha := pop_of_fits (retained hr t)
  rw [mem_rows hb] at ha
  rw [mem_rows hb (t+1),follow_record hb he,record_exact (empty_after hb hs) ha,mem_z hb,
    mem_u hb,←mem_rows hb]

theorem next_size (hr : r.valid) (hc : (r.atTime t).phase = .centering)
    (hw : ∀ i, rad (evals ((r.atTime t).F i) (r.x t)) ≤ P r.D-1) :
    ‖r.x (t+1)‖ ≤ P r.D := by
  rw [trajectory,action hr hc,norm_iff (P_pos (pos hr).le).le]
  intro i
  change |r.A i ⬝ᵥ r.x t + -mid (evals ((r.atTime t).F i) (r.x t)) + r.w t i| ≤ _
  rw [←sub_eq_add_neg]
  exact (abs_add_le ..).trans (by
    linarith only [mid_bound (shapes hr t i).1 (retained hr t i) (r.x t),hw i,
      (abs_coord _ i).trans (hr.2.2 t)])

theorem next_pair (hr : r.valid) (hc : (r.atTime t).phase = .centering)
    (hw : ∀ i, ∀ f ∈ (r.atTime t).F i, ∀ g ∈ (r.atTime t).F i,
      |(f-g) ⬝ᵥ r.x t|/2 ≤ P r.D-1) : ‖r.x (t+1)‖ ≤ P r.D := by
  apply next_size hr hc
  intro i
  obtain ⟨m,d,hp,hm,he⟩ := (rad_greatest ⟨_,retained hr t i⟩ (shapes hr t i).1 (r.x t)).1
  have hh := hw i _ hp _ hm
  rw [show m+d-(m-d) = (2:ℝ) • d by rw [two_smul];abel,smul_dotProduct,smul_eq_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  rw [he];linarith only [hh]

theorem delayed_size (hd : (r.atTime t).phase = .delayed) : 1 < ‖r.x t‖ := by
  cases t
  · rw [zero] at hd;contradiction
  exact (passes (was_delayed hd)).2.2.2.1

