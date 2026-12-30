module

public import PeakReview.Proofs.Axes

/-! Split and join independently checked subtrees by their exact paths. At the end of a schedule every valid child still requires a successful test. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

structure Task (n : ℕ) where
  test : Rect n → Bool
  axes : List (Fin n)
  c : Rect n

namespace Task

variable (t : Task n)

def ok : Prop := covered t.test t.axes t.c

def l : Task n := match t.axes with
  | [] => t
  | a::s => ⟨t.test,s,left a t.c⟩
def r : Task n := match t.axes with
  | [] => t
  | a::s => ⟨t.test,s,right a t.c⟩

theorem join (hl : t.l.ok) (hr : t.r.ok) : t.ok := by
  obtain ⟨test,_|⟨a,s⟩,c⟩ := t
  · exact hl
  exact combine test (a := a) (s := s) (c := c) hl hr

def run (b : ℕ) : ℕ := trace t.test b t.axes t.c 0

theorem checked (b : ℕ) (h : t.run b ≠ 0) : t.ok := trace_ok t.test h

end Task

def highJob : Task 4 := ⟨hiTest,highAxes,top⟩
def smallJob : Task 5 := ⟨loTest false,lowAxes,bot false⟩
def extendedJob : Task 5 := ⟨loTest true,lowAxes,bot true⟩

theorem finishLow (h : smallJob.ok) (g : extendedJob.ok) : Claim.lowTrees := by
  apply from_bot
  intro e
  cases e
  · exact h
  exact g

