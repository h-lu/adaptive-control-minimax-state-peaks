module

public import PeakReview.Proofs.RunSteps

/-! Controller tests and the phase immediately before and after each transition. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

def test (r : Run) (t : ℕ) : Mode → Prop
  | .reset => (r.large = true ∨ (r.atTime t).phase = .centering) ∧ ‖r.x (t+1)‖ ≤ 1
  | .follow => (r.atTime t).phase = .centering ∧ 1 < ‖r.x (t+1)‖
  | .wait => r.large = false ∧ (r.atTime t).phase ≠ .centering ∧
      waitTest r.D (r.D • r.x t) (r.x (t+1))
  | .delay => r.large = true ∧ (r.atTime t).phase ≠ .centering ∧
      (r.atTime t).phase ≠ .delayed ∧ 1 < ‖r.x (t+1)‖ ∧
      ¬nowTest r.D (r.D • r.x t) (r.x (t+1))
  | .pick true => r.large = true ∧ (r.atTime t).phase ≠ .centering ∧
      (r.atTime t).phase ≠ .delayed ∧ 1 < ‖r.x (t+1)‖ ∧
      nowTest r.D (r.D • r.x t) (r.x (t+1))
  | .pick false => (r.atTime t).phase ≠ .centering ∧
      ((r.large = false ∧ ¬waitTest r.D (r.D • r.x t) (r.x (t+1))) ∨
       (r.large = true ∧ (r.atTime t).phase = .delayed ∧ 1 < ‖r.x (t+1)‖))

theorem tested (r : Run) (t : ℕ) : test r t (mode r t) := by
  unfold mode choose
  split
  next h => exact h
  next hr =>
    split
    next hc => exact ⟨hc,lt_of_not_ge fun hh => hr ⟨.inr hc,hh⟩⟩
    next hc =>
      split
      next hm =>
        split
        next hw => rw [at_z] at hw;exact ⟨hm,hc,hw⟩
        next hw => rw [at_z] at hw;exact ⟨hc,.inl ⟨hm,hw⟩⟩
      next hm =>
        have hl : r.large = true := by simpa using hm
        have hn := lt_of_not_ge (fun hh => hr ⟨.inl hl,hh⟩)
        split
        next hd => exact ⟨hc,.inr ⟨hl,hd,hn⟩⟩
        next hd =>
          split
          next hx => rw [at_z] at hx;exact ⟨hl,hc,hd,hn,hx⟩
          next hx => rw [at_z] at hx;exact ⟨hl,hc,hd,hn,hx⟩

theorem passes {q : Mode} (h : mode r t = q) : test r t q := h ▸ tested r t

def resulting : Mode → Phase
  | .reset | .wait => .waiting
  | .follow | .pick _ => .centering
  | .delay => .delayed

theorem phase (r : Run) (t : ℕ) : (r.atTime (t+1)).phase = resulting (mode r t) := by
  rw [advance];cases mode r t <;> rfl

theorem pick_prior (h : mode r t = .pick force) : (r.atTime t).phase ≠ .centering := by
  cases force
  · exact (passes h).1
  exact (passes h).2.1

theorem next_center (h : (r.atTime t).phase = .centering)
    (hn : (r.atTime (t+1)).phase = .centering) : mode r t = .follow := by
  rw [phase] at hn
  cases he : mode r t <;> rw [he] at hn <;> try contradiction
  exact (pick_prior he h).elim

theorem switch_pick (h : r.switch (t+1)) : ∃ force, mode r t = .pick force := by
  have hn := h.2.2
  rw [phase] at hn
  cases he : mode r t <;> rw [he] at hn <;> try contradiction
  · exact (h.2.1 (passes he).1).elim
  exact ⟨_,rfl⟩

theorem centered (h : (r.atTime t).phase = .centering) :
    (r.atTime t).u = onRows (r.atTime t).F predict (r.x t) ∧ 1 < ‖r.x t‖ := by
  cases t with
  | zero => rw [zero] at h;contradiction
  | succ t =>
    rw [phase] at h
    rw [advance]
    cases he : mode r t <;> rw [he] at h <;> try contradiction
    · exact ⟨rfl,(passes he).2⟩
    rename_i force
    cases force
    · refine ⟨rfl,?_⟩
      rcases (passes he).2 with ⟨_,hw⟩|⟨_,_,hn⟩
      · apply lt_of_not_ge
        intro hv
        exact hw (.inr (.inl ((Gain.sum_le _).trans (by linarith))))
      exact hn
    exact ⟨rfl,(passes he).2.2.2.1⟩

