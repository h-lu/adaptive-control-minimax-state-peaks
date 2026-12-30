module

public import PeakReview.Proofs.GridMix
public import PeakReview.Proofs.GridSplit

/-! Exact mix node and root correspondence, preserving both children and the absolute depth. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def mixNode (i : Fin 12) (c : Frame 6) : Decision (Frame 6) :=
  match mixContract i c with
  | none => .close
  | some b => bisectI ![4,4,3,3,8,8] b

theorem mix_step (i : Fin 12) (c : Frame 6) :
    liftD cell (mixNode i c) = StatePeaks.mixNode i (cell c) := by
  unfold mixNode StatePeaks.mixNode
  rw [←mix_val]
  cases mixContract i c with
  | none => rfl
  | some b =>
    have he : (fun j => (![4,4,3,3,8,8] j : Z).val) = (![4,4,3,3,8,8] : Fin 6 → ℤ) := by
      funext j
      fin_cases j <;> simp
    simp only [Option.map_some,bisect_val,he]

def mixSuccess (i : Fin 12) := verifyTree (mixNode i) 120 (mixRoot i)

theorem mix_verify (i : Fin 12) :
    mixSuccess i = verifyTree (StatePeaks.mixNode i) 120 (StatePeaks.mixRoot i) := by
  rw [mixSuccess,verify_val cell _ _ (mix_step i),mix_root_val]

