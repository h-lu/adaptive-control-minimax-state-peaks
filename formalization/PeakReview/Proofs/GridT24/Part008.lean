module

public import PeakReview.Proofs.GridT24.Part007

/-! Terminal root 24, tasks covering leaves 11437 through 12826 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.l pass_lllllrrrlrllrll pass_lllllrrrlrllrlr

theorem pass_lllllrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.l.r pass_lllllrrrlrllrl pass_lllllrrrlrllrr

theorem pass_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.l pass_lllllrrrlrlll pass_lllllrrrlrllr

theorem pass_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.run = true := by decide +kernel
