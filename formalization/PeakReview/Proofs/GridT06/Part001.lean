module

public import PeakReview.Proofs.GridT06.Part000

/-! Terminal root 6, tasks covering leaves 1545 through 3011 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T06Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrr : start.l.r.r.r.run = true := by decide +kernel

theorem pass_lrr : start.l.r.r.run = true :=
  Job.join start.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : start.l.r.run = true :=
  Job.join start.l.r pass_lrl pass_lrr

theorem pass_l : start.l.run = true :=
  Job.join start.l pass_ll pass_lr

theorem pass_rlll : start.r.l.l.l.run = true := by decide +kernel

theorem pass_rllrl : start.r.l.l.r.l.run = true := by decide +kernel

theorem pass_rllrr : start.r.l.l.r.r.run = true := by decide +kernel

theorem pass_rllr : start.r.l.l.r.run = true :=
  Job.join start.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rrlll : start.r.r.l.l.l.run = true := by decide +kernel

theorem pass_rrllr : start.r.r.l.l.r.run = true := by decide +kernel

theorem pass_rrll : start.r.r.l.l.run = true :=
  Job.join start.r.r.l.l pass_rrlll pass_rrllr
