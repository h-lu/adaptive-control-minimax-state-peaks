module

public import PeakReview.Proofs.GridT24.Part014

/-! Terminal root 24, tasks covering leaves 21498 through 23091 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrllrlrr : start.l.l.l.l.r.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llllrllrlr : start.l.l.l.l.r.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.l.l.r.l.r pass_llllrllrlrl pass_llllrllrlrr

theorem pass_llllrllrl : start.l.l.l.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.l.l.r.l pass_llllrllrll pass_llllrllrlr

theorem pass_llllrllrr : start.l.l.l.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_llllrllr : start.l.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.l.l.r pass_llllrllrl pass_llllrllrr

theorem pass_llllrll : start.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.l.l pass_llllrlll pass_llllrllr

theorem pass_llllrlrlll : start.l.l.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrlrllr : start.l.l.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llllrlrll : start.l.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.l.r.l.l pass_llllrlrlll pass_llllrlrllr

theorem pass_llllrlrlr : start.l.l.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llllrlrl : start.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.l.r.l pass_llllrlrll pass_llllrlrlr

theorem pass_llllrlrrlll : start.l.l.l.l.r.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrlrrllrl : start.l.l.l.l.r.l.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrlrrllrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrlrrllrrrll : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.l.run = true := by decide +kernel
