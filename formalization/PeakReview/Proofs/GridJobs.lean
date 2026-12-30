module

public import PeakReview.Proofs.GridSplit

/-! Jobs keep the original step at every vertex. At zero budget or on an endpoint failure, no split can turn failure into success. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc


structure Job (α : Type) where
  test : α → Decision α
  budget : ℕ
  arg : α

namespace Job

variable {α : Type}

def run (p : Job α) : Bool := verifyTree p.test p.budget p.arg

def child (p : Job α) (b : Bool) : Job α :=
  match p.budget with
  | 0 => p
  | k+1 => match p.test p.arg with
    | .branch l r => ⟨p.test,k,bif b then r else l⟩
    | _ => p

def l (p : Job α) := p.child false
def r (p : Job α) := p.child true

theorem join (p : Job α) (hl : p.l.run = true) (hr : p.r.run = true) :
    p.run = true := by
  obtain ⟨s,k,c⟩ := p
  cases k with
  | zero => exact hl
  | succ k =>
    cases hs : s c <;>
      simp only [l,r,child,run,hs,Bool.cond_true,Bool.cond_false] at hl hr ⊢
    · exact hl
    · exact hl
    · rw [verifyTree,hs]
      simp only [Bool.and_eq_true,hl,hr,and_self]

