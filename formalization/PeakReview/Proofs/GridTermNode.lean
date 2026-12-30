module

public import PeakReview.Proofs.GridTerm
public import PeakReview.Proofs.GridSplit

/-! Exact term node and root correspondence, preserving both children and the absolute depth. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def termNode (i : Fin 32) (c : Frame 9) : Decision (Frame 9) :=
  match termContract i c with
  | none => .close
  | some b => bisectI ![3,3,5,5,5,5,6,6,12] b

theorem term_step (i : Fin 32) (c : Frame 9) :
    liftD cell (termNode i c) = StatePeaks.termNode i (cell c) := by
  unfold termNode StatePeaks.termNode
  rw [←term_val]
  cases termContract i c with
  | none => rfl
  | some b =>
    have he : (fun j => (![3,3,5,5,5,5,6,6,12] j : Z).val) = (![3,3,5,5,5,5,6,6,12] : Fin 9 → ℤ) := by
      funext j
      fin_cases j <;> simp
    simp only [Option.map_some,bisect_val,he]

def termSuccess (i : Fin 32) := verifyTree (termNode i) 144 (termRoot i)

theorem term_verify (i : Fin 32) :
    termSuccess i = verifyTree (StatePeaks.termNode i) 144 (StatePeaks.termRoot i) := by
  rw [termSuccess,verify_val cell _ _ (term_step i),root_val]

