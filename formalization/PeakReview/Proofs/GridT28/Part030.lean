module

public import PeakReview.Proofs.GridT28.Part029

/-! Terminal root 28, tasks covering leaves 44438 through 45915 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rllrrrlllr : start.r.l.l.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rllrrrlll : start.r.l.l.r.r.r.l.l.l.run = true :=
  Job.join start.r.l.l.r.r.r.l.l.l pass_rllrrrllll pass_rllrrrlllr

theorem pass_rllrrrllr : start.r.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_rllrrrll : start.r.l.l.r.r.r.l.l.run = true :=
  Job.join start.r.l.l.r.r.r.l.l pass_rllrrrlll pass_rllrrrllr

theorem pass_rllrrrlrlll : start.r.l.l.r.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_rllrrrlrllr : start.r.l.l.r.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_rllrrrlrll : start.r.l.l.r.r.r.l.r.l.l.run = true :=
  Job.join start.r.l.l.r.r.r.l.r.l.l pass_rllrrrlrlll pass_rllrrrlrllr

theorem pass_rllrrrlrlr : start.r.l.l.r.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_rllrrrlrl : start.r.l.l.r.r.r.l.r.l.run = true :=
  Job.join start.r.l.l.r.r.r.l.r.l pass_rllrrrlrll pass_rllrrrlrlr

theorem pass_rllrrrlrr : start.r.l.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_rllrrrlr : start.r.l.l.r.r.r.l.r.run = true :=
  Job.join start.r.l.l.r.r.r.l.r pass_rllrrrlrl pass_rllrrrlrr

theorem pass_rllrrrl : start.r.l.l.r.r.r.l.run = true :=
  Job.join start.r.l.l.r.r.r.l pass_rllrrrll pass_rllrrrlr

theorem pass_rllrrrrl : start.r.l.l.r.r.r.r.l.run = true := by decide +kernel
