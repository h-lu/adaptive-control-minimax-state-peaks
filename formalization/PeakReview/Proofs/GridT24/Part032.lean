module

public import PeakReview.Proofs.GridT24.Part031

/-! Terminal root 24, tasks covering leaves 47093 through 48398 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlllrrlllrl : start.l.l.r.l.l.l.r.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llrlllrrlllrr : start.l.l.r.l.l.l.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrlllrrlllr : start.l.l.r.l.l.l.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.l.r pass_llrlllrrlllrl pass_llrlllrrlllrr

theorem pass_llrlllrrlll : start.l.l.r.l.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.l.l.r.r.l.l.l pass_llrlllrrllll pass_llrlllrrlllr

theorem pass_llrlllrrllrl : start.l.l.r.l.l.l.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llrlllrrllrrl : start.l.l.r.l.l.l.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llrlllrrllrrrll : start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llrlllrrllrrrlrl : start.l.l.r.l.l.l.r.r.l.l.r.r.r.l.r.l.run = true := by decide +kernel
