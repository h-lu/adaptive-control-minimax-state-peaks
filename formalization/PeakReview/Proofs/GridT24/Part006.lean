module

public import PeakReview.Proofs.GridT24.Part005

/-! Terminal root 24, tasks covering leaves 8408 through 9872 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlllrrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrlr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.r pass_lllllrrrlllrrrlrl pass_lllllrrrlllrrrlrr

theorem pass_lllllrrrlllrrrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l pass_lllllrrrlllrrrll pass_lllllrrrlllrrrlr

theorem pass_lllllrrrlllrrrrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrrrll : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.l.run = true := by decide +kernel
