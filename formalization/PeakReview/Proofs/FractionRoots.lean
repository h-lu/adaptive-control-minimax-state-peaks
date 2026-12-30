module

public import PeakReview.Proofs.FractionTree
public import PeakReview.Proofs.LowerFast
public import PeakReview.Proofs.UpperPass

/-! Decode the three initial rectangles and the exact tie-breaking weights for Appendix B. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

def top : Rect 4 :=
  let u : Span := ⟨0,1,1,by decide⟩
  let p : Span := ⟨0,65,9,by decide⟩
  ![u,u,p,p]

def bot (ext : Bool) : Rect 5 :=
  if ext then
    let s : Span := ⟨0,260,27,by decide⟩
    let p : Span := ⟨0,65,9,by decide⟩
    ![s,s,p,p,⟨16,25,25,by decide⟩]
  else
    let s : Span := ⟨0,502354613,62500000,by decide⟩
    let p : Span := ⟨0,814189,125000,by decide⟩
    ![s,s,p,p,⟨17,25,25,by decide⟩]

def hiWeight : Weights 4 := ![6,7,3,2]
def loWeight : Weights 5 := ![4,4,3,4,25]
def hiTest (c : Rect 4) := (Upper.mk c).accept.isSome
def loTest (e : Bool) (c : Rect 5) := (Lower.mk e c).accept.isSome

def hi (c : Rect 4) := action hiWeight c hiTest
def lo (e : Bool) (c : Rect 5) := action loWeight c (loTest e)

theorem high (h : verifyTree hi 126 top = true) : Claim.highTree := by
  have hw : weights hiWeight = ![6,7,3,2] := by
    funext i; fin_cases i <;> decide +kernel
  have ht : read top = highRoot := by
    funext i; fin_cases i <;> decide +kernel
  unfold Claim.highTree
  rw [← ht]
  refine transfer hiWeight top hiTest ?_ h
  intro c
  unfold highNode hiTest
  rw [Upper.correct,hw]

theorem low (e : Bool) (h : verifyTree (lo e) 126 (bot e) = true) :
    verifyTree (lowNode e) 126 (lowRoot e) = true := by
  have hw : weights loWeight = ![4,4,3,4,25] := by
    funext i; fin_cases i <;> decide +kernel
  have ht : read (bot e) = lowRoot e := by
    funext i; cases e <;> fin_cases i <;> decide +kernel
  rw [← ht]
  refine transfer loWeight (bot e) (loTest e) ?_ h
  intro c
  unfold lowNode loTest
  rw [Lower.correct,hw]

