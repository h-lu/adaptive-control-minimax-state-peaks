module

public import PeakReview.Proofs.GridT04.Part002

/-! Terminal root 4, tasks covering leaves 4367 through 5942 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T04Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrrr : start.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lrrr : start.l.r.r.r.run = true :=
  Job.join start.l.r.r.r pass_lrrrl pass_lrrrr

theorem pass_lrr : start.l.r.r.run = true :=
  Job.join start.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rlllll : start.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_rllllr : start.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_rllll : start.r.l.l.l.l.run = true :=
  Job.join start.r.l.l.l.l pass_rlllll pass_rllllr

theorem pass_rlllr : start.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr

theorem pass_rllrlll : start.r.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_rllrllr : start.r.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_rllrll : start.r.l.l.r.l.l.run = true :=
  Job.join start.r.l.l.r.l.l pass_rllrlll pass_rllrllr

theorem pass_rllrlr : start.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_rllrl : start.r.l.l.r.l.run = true :=
  Job.join start.r.l.l.r.l pass_rllrll pass_rllrlr
