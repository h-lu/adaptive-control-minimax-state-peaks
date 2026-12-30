module

public import PeakReview.Proofs.GridT24.Part010

/-! Terminal root 24, tasks covering leaves 15769 through 17041 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r pass_lllllrrrlrrrrlrrl pass_lllllrrrlrrrrlrrr

theorem pass_lllllrrrlrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r pass_lllllrrrlrrrrlrl pass_lllllrrrlrrrrlrr

theorem pass_lllllrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l pass_lllllrrrlrrrrll pass_lllllrrrlrrrrlr
