module

public import PeakReview.Proofs.GridT24.Part003

/-! Terminal root 24, tasks covering leaves 5637 through 7014 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrlrllrrrl : start.l.l.l.l.l.r.l.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrlrllrrrrl : start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrlrllrrrrrl : start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrlrllrrrrrr : start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrlrllrrrrr : start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r pass_lllllrlrllrrrrrl pass_lllllrlrllrrrrrr

theorem pass_lllllrlrllrrrr : start.l.l.l.l.l.r.l.r.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l.r.r.r.r pass_lllllrlrllrrrrl pass_lllllrlrllrrrrr

theorem pass_lllllrlrllrrr : start.l.l.l.l.l.r.l.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l.r.r.r pass_lllllrlrllrrrl pass_lllllrlrllrrrr

theorem pass_lllllrlrllrr : start.l.l.l.l.l.r.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l.r.r pass_lllllrlrllrrl pass_lllllrlrllrrr

theorem pass_lllllrlrllr : start.l.l.l.l.l.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l.r pass_lllllrlrllrl pass_lllllrlrllrr

theorem pass_lllllrlrll : start.l.l.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.l pass_lllllrlrlll pass_lllllrlrllr

theorem pass_lllllrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.r.r pass_lllllrlrlrrl pass_lllllrlrlrrr

theorem pass_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l.r pass_lllllrlrlrl pass_lllllrlrlrr

theorem pass_lllllrlrl : start.l.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.l.r.l pass_lllllrlrll pass_lllllrlrlr
