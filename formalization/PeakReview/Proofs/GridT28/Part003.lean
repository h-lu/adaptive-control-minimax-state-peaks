module

public import PeakReview.Proofs.GridT28.Part002

/-! Terminal root 28, tasks covering leaves 4277 through 5685 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrlllrlr : start.l.l.l.r.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrlllrl : start.l.l.l.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.r.l pass_lllrlllrll pass_lllrlllrlr

theorem pass_lllrlllrr : start.l.l.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllr : start.l.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r pass_lllrlllrl pass_lllrlllrr

theorem pass_lllrlll : start.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l pass_lllrllll pass_lllrlllr

theorem pass_lllrllrl : start.l.l.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrllrrl : start.l.l.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrllrrr : start.l.l.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrllrr : start.l.l.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.r.r pass_lllrllrrl pass_lllrllrrr

theorem pass_lllrllr : start.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.r pass_lllrllrl pass_lllrllrr

theorem pass_lllrll : start.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l pass_lllrlll pass_lllrllr

theorem pass_lllrlrll : start.l.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlrlrll : start.l.l.l.r.l.r.l.r.l.l.run = true := by decide +kernel
