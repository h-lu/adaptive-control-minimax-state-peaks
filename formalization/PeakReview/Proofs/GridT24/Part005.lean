module

public import PeakReview.Proofs.GridT24.Part004

/-! Terminal root 24, tasks covering leaves 7015 through 8407 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrlrr : start.l.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllrlr : start.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r pass_lllllrlrl pass_lllllrlrr

theorem pass_lllllrl : start.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.l pass_lllllrll pass_lllllrlr

theorem pass_lllllrrl : start.l.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrl : start.l.l.l.l.l.r.r.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrll : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.l.run = true := by decide +kernel
