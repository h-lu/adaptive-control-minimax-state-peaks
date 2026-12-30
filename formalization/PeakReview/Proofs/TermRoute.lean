module

public import PeakReview.Proofs.SmallSlice

/-! Routing by regime, time since the switch and size of the incoming regressor. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

def range (d : ℕ) (q : ℝ) (z v : Point) :=
  let M := ‖z‖
  let first := 1+q/2 ≤ ‖v‖
  let long := 2+2/q ≤ oneNorm v
  let middle := 1/2 ≤ q ∧ q ≤ 3/4
  (d = 0 ∧ middle ∧ M ≤ 1 ∧ long ∧ first) ∨
  (d = 1 ∧ middle ∧ 1 ≤ M ∧ M ≤ 1/q ∧ 2 ≤ oneNorm v ∧ first) ∨
  (d = 2 ∧ middle ∧ 1/q ≤ M ∧ M ≤ 3/(2-q) ∧ 1 ≤ ‖v‖) ∨
  (d = 3 ∧ 1/4 ≤ q ∧ q ≤ 1/2 ∧ M ≤ 2 ∧ long ∧ first)

def scope (r : Run) (t k : ℕ) :=
  if r.large then k = t ∧ (r.atTime (t-1)).phase = .waiting ∧ ‖r.Z t‖ < 2
  else ‖r.Z k‖ ≤ 3/(2-1/r.D)

theorem prev_wait (hu : r.untilState t (k+3)) (hs : scope r t k) :
    (r.atTime (t-1)).phase = .waiting := by
  unfold scope at hs
  split at hs
  · exact hs.2.1
  next hm => exact (wait_switch (by simpa using hm) hu.1).1

theorem early (hr : r.valid) (hl : r.large = true) (hu : r.switch t)
    (hw : (r.atTime (t-1)).phase = .waiting) (hz : ‖r.Z t‖ < 2) :
    range 3 (1/r.D) (r.Z t) (r.x t) := by
  have hn : nowTest r.D (r.Z t) (r.x t) := by
    cases t
    · exact (Nat.lt_irrefl _ hu.1).elim
    exact (passes (force_switch hl hu hw)).2.2.2.2
  have hh : 2+2*r.D < oneNorm (r.x t) :=
    hn.resolve_right (fun he => hz.not_gt he.1)
  have hb : r.D < 4 := by
    have hs := obs_size (wait_true hr hw hu.1)
    linarith only [hh,hz,hs,Gain.sum_le (r.x t),Gain.sum_le (r.Z t)]
  have hd := large hr hl
  have hD := pos hr
  refine .inr (.inr (.inr ⟨rfl,(le_div_iff₀ hD).mpr (by linarith),
    (div_le_iff₀ hD).mpr (by linarith),hz.le,?_,?_⟩))
  · rw [one_div,div_inv_eq_mul];exact hh.le
  linarith only [hh,hd,Gain.sum_le (r.x t),(qrange hr).2]

theorem route (hr : r.valid) (ht : t ≤ k) (hu : r.untilState t (k+3)) (hs : scope r t k) :
    ∃ d, range d (1/r.D) (r.Z k) (r.x k) ∧ (d = 3 ↔ r.large = true) ∧
      (d ≠ 2 → k = t ∧ ‖r.Z k‖ ≤ r.D) := by
  cases hl : r.large with
  | true =>
    rw [scope,ite_eq_left hl] at hs
    obtain ⟨rfl,hw,hz⟩ := hs
    exact ⟨3,early hr hl hu.1 hw hz,iff_of_true rfl rfl,fun _ => ⟨rfl,larger_Z hr hl hw⟩⟩
  | false =>
    rw [scope,hl] at hs
    have hD := pos hr
    have hh : 1/2 ≤ 1/r.D ∧ 1/r.D ≤ 3/4 :=
      ⟨(le_div_iff₀ hD).mpr (by linarith only [(medium hr hl).2]),(qrange hr).2⟩
    rcases le_or_gt r.D ‖r.Z k‖ with hz|hz
    · refine ⟨2,.inr (.inr (.inl ⟨rfl,hh,by rw [one_div_one_div];exact hz,hs,?_⟩)),
        by simp,by simp⟩
      exact (centered (hu.2 k ht (by omega))).2.le
    have he : k = t := (ht.eq_or_lt.resolve_right fun h => hz.not_ge (after_Z hr hu h)).symm
    subst k
    have hw := (wait_switch hl hu.1).2
    rw [waitTest,not_or,not_or] at hw
    have hn := le_of_not_ge hw.1
    rcases le_total ‖r.Z t‖ 1 with hm|hm
    · refine ⟨0,.inl ⟨rfl,hh,hm,?_,hn⟩,by simp,fun _ => ⟨rfl,hz.le⟩⟩
      rw [one_div,div_inv_eq_mul];exact le_of_not_ge (fun h => hw.2.2 ⟨hm,h⟩)
    exact ⟨1,.inr (.inl ⟨rfl,hh,hm,by rw [one_div_one_div];exact hz.le,le_of_not_ge hw.2.1,hn⟩),
      by simp,fun _ => ⟨rfl,hz.le⟩⟩

