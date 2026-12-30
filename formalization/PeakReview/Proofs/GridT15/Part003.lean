module

public import PeakReview.Proofs.GridT15.Part002

/-! Terminal root 15, tasks covering leaves 4320 through 5631 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrlllrrlrllrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrllrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrllr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r pass_lllllllrlllrrlrllrl pass_lllllllrlllrrlrllrr

theorem pass_lllllllrlllrrlrll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l pass_lllllllrlllrrlrlll pass_lllllllrlllrrlrllr

theorem pass_lllllllrlllrrlrlr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l pass_lllllllrlllrrlrll pass_lllllllrlllrrlrlr

theorem pass_lllllllrlllrrlrrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrrrll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrrrlrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrrrlrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrrrlr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r pass_lllllllrlllrrlrrrlrl pass_lllllllrlllrrlrrrlrr

theorem pass_lllllllrlllrrlrrrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l pass_lllllllrlllrrlrrrll pass_lllllllrlllrrlrrrlr

theorem pass_lllllllrlllrrlrrrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrlrrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r pass_lllllllrlllrrlrrrl pass_lllllllrlllrrlrrrr

theorem pass_lllllllrlllrrlrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r pass_lllllllrlllrrlrrl pass_lllllllrlllrrlrrr

theorem pass_lllllllrlllrrlr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r pass_lllllllrlllrrlrl pass_lllllllrlllrrlrr

theorem pass_lllllllrlllrrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l pass_lllllllrlllrrll pass_lllllllrlllrrlr

theorem pass_lllllllrlllrrrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.r.l.run = true := by decide +kernel
