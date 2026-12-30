module

public import PeakReview.Proofs.GridT28.Part028

/-! Terminal root 28, tasks covering leaves 42880 through 44437 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rllrllrrr : start.r.l.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_rllrllrr : start.r.l.l.r.l.l.r.r.run = true :=
  Job.join start.r.l.l.r.l.l.r.r pass_rllrllrrl pass_rllrllrrr

theorem pass_rllrllr : start.r.l.l.r.l.l.r.run = true :=
  Job.join start.r.l.l.r.l.l.r pass_rllrllrl pass_rllrllrr

theorem pass_rllrll : start.r.l.l.r.l.l.run = true :=
  Job.join start.r.l.l.r.l.l pass_rllrlll pass_rllrllr

theorem pass_rllrlr : start.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_rllrl : start.r.l.l.r.l.run = true :=
  Job.join start.r.l.l.r.l pass_rllrll pass_rllrlr

theorem pass_rllrrlll : start.r.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_rllrrllr : start.r.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_rllrrll : start.r.l.l.r.r.l.l.run = true :=
  Job.join start.r.l.l.r.r.l.l pass_rllrrlll pass_rllrrllr

theorem pass_rllrrlr : start.r.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_rllrrl : start.r.l.l.r.r.l.run = true :=
  Job.join start.r.l.l.r.r.l pass_rllrrll pass_rllrrlr

theorem pass_rllrrrlllll : start.r.l.l.r.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_rllrrrllllr : start.r.l.l.r.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_rllrrrllll : start.r.l.l.r.r.r.l.l.l.l.run = true :=
  Job.join start.r.l.l.r.r.r.l.l.l.l pass_rllrrrlllll pass_rllrrrllllr
