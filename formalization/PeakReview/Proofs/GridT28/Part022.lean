module

public import PeakReview.Proofs.GridT28.Part021

/-! Terminal root 28, tasks covering leaves 32255 through 33703 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrllrlrll : start.l.r.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lrllrlrlr : start.l.r.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lrllrlrl : start.l.r.l.l.r.l.r.l.run = true :=
  Job.join start.l.r.l.l.r.l.r.l pass_lrllrlrll pass_lrllrlrlr

theorem pass_lrllrlrr : start.l.r.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lrllrlr : start.l.r.l.l.r.l.r.run = true :=
  Job.join start.l.r.l.l.r.l.r pass_lrllrlrl pass_lrllrlrr

theorem pass_lrllrl : start.l.r.l.l.r.l.run = true :=
  Job.join start.l.r.l.l.r.l pass_lrllrll pass_lrllrlr

theorem pass_lrllrrl : start.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lrllrrrlll : start.l.r.l.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lrllrrrllr : start.l.r.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lrllrrrll : start.l.r.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.r.l.l.r.r.r.l.l pass_lrllrrrlll pass_lrllrrrllr

theorem pass_lrllrrrlr : start.l.r.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lrllrrrl : start.l.r.l.l.r.r.r.l.run = true :=
  Job.join start.l.r.l.l.r.r.r.l pass_lrllrrrll pass_lrllrrrlr
