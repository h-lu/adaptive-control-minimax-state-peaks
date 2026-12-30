module

public import PeakReview.Proofs.Guided

/-! Certified axis lists for the high tree and the two low trees. No child after the last axis may split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox


def highAxes : List (Fin 4) :=
  [2,3,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,
   1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3,1,0,2,3]

def lowAxes : List (Fin 5) :=
  [0,1,3,2,0,1,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,
   4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,4,3,2,0,1,
   4,3]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem top_axes : follows hiWeight highAxes top = true := by decide +kernel
theorem bot_axes (e : Bool) : follows loWeight lowAxes (bot e) = true := by
  cases e <;> decide +kernel

theorem from_top (h : covered hiTest highAxes top) : Claim.highTree :=
  high (realize hiWeight hiTest rfl top_axes (by decide +kernel) h)

theorem from_bot (h : ∀ e, covered (loTest e) lowAxes (bot e)) : Claim.lowTrees :=
  fun e => low e (realize loWeight (loTest e) rfl (bot_axes e) (by decide +kernel) (h e))

