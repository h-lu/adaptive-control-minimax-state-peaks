module

public import PeakReview.Proofs.GridT00.Part001

/-! Terminal root 0, tasks covering leaves 2997 through 4408 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T00Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrll : start.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lrrlr : start.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lrrl : start.l.r.r.l.run = true :=
  Job.join start.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrrl : start.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lrrrr : start.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lrrr : start.l.r.r.r.run = true :=
  Job.join start.l.r.r.r pass_lrrrl pass_lrrrr

theorem pass_lrr : start.l.r.r.run = true :=
  Job.join start.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rllll : start.r.l.l.l.l.run = true := by decide +kernel

theorem pass_rlllr : start.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr
