module

public import PeakReview.Proofs.GridT30.Part002

/-! Terminal root 30, tasks covering leaves 4411 through 5935 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T30Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrlll : start.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lrllr : start.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrrll : start.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lrrlrl : start.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lrrlrr : start.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lrrlr : start.l.r.r.l.r.run = true :=
  Job.join start.l.r.r.l.r pass_lrrlrl pass_lrrlrr

theorem pass_lrrl : start.l.r.r.l.run = true :=
  Job.join start.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrr : start.l.r.r.r.run = true := by decide +kernel

theorem pass_lrr : start.l.r.r.run = true :=
  Job.join start.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rllll : start.r.l.l.l.l.run = true := by decide +kernel
