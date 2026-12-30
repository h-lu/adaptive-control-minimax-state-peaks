module

public import PeakReview.Proofs.GridT28.Part027

/-! Terminal root 28, tasks covering leaves 41359 through 42879 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rllrlllrlll : start.r.l.l.r.l.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_rllrlllrllr : start.r.l.l.r.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_rllrlllrll : start.r.l.l.r.l.l.l.r.l.l.run = true :=
  Job.join start.r.l.l.r.l.l.l.r.l.l pass_rllrlllrlll pass_rllrlllrllr

theorem pass_rllrlllrlr : start.r.l.l.r.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_rllrlllrl : start.r.l.l.r.l.l.l.r.l.run = true :=
  Job.join start.r.l.l.r.l.l.l.r.l pass_rllrlllrll pass_rllrlllrlr

theorem pass_rllrlllrr : start.r.l.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_rllrlllr : start.r.l.l.r.l.l.l.r.run = true :=
  Job.join start.r.l.l.r.l.l.l.r pass_rllrlllrl pass_rllrlllrr

theorem pass_rllrlll : start.r.l.l.r.l.l.l.run = true :=
  Job.join start.r.l.l.r.l.l.l pass_rllrllll pass_rllrlllr

theorem pass_rllrllrl : start.r.l.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_rllrllrrll : start.r.l.l.r.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_rllrllrrlr : start.r.l.l.r.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_rllrllrrl : start.r.l.l.r.l.l.r.r.l.run = true :=
  Job.join start.r.l.l.r.l.l.r.r.l pass_rllrllrrll pass_rllrllrrlr
