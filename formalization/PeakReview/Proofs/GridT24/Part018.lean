module

public import PeakReview.Proofs.GridT24.Part017

/-! Terminal root 24, tasks covering leaves 26159 through 27609 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrlrllrrrl : start.l.l.l.l.r.r.l.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrlrllrrrrll : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllrrlrllrrrrlr : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrlrllrrrrl : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.l pass_llllrrlrllrrrrll pass_llllrrlrllrrrrlr

theorem pass_llllrrlrllrrrrrl : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrlrllrrrrrr : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrlrllrrrrr : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.r pass_llllrrlrllrrrrrl pass_llllrrlrllrrrrrr

theorem pass_llllrrlrllrrrr : start.l.l.l.l.r.r.l.r.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.r.r.r pass_llllrrlrllrrrrl pass_llllrrlrllrrrrr

theorem pass_llllrrlrllrrr : start.l.l.l.l.r.r.l.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.r.r pass_llllrrlrllrrrl pass_llllrrlrllrrrr

theorem pass_llllrrlrllrr : start.l.l.l.l.r.r.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.r pass_llllrrlrllrrl pass_llllrrlrllrrr

theorem pass_llllrrlrllr : start.l.l.l.l.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r pass_llllrrlrllrl pass_llllrrlrllrr

theorem pass_llllrrlrll : start.l.l.l.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l pass_llllrrlrlll pass_llllrrlrllr

theorem pass_llllrrlrlrl : start.l.l.l.l.r.r.l.r.l.r.l.run = true := by decide +kernel
