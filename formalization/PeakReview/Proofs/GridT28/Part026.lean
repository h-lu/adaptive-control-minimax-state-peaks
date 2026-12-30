module

public import PeakReview.Proofs.GridT28.Part025

/-! Terminal root 28, tasks covering leaves 38298 through 39897 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrlrrrllr : start.l.r.r.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrrrll : start.l.r.r.l.r.r.r.l.l.run = true :=
  Job.join start.l.r.r.l.r.r.r.l.l pass_lrrlrrrlll pass_lrrlrrrllr

theorem pass_lrrlrrrlr : start.l.r.r.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lrrlrrrl : start.l.r.r.l.r.r.r.l.run = true :=
  Job.join start.l.r.r.l.r.r.r.l pass_lrrlrrrll pass_lrrlrrrlr

theorem pass_lrrlrrrr : start.l.r.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lrrlrrr : start.l.r.r.l.r.r.r.run = true :=
  Job.join start.l.r.r.l.r.r.r pass_lrrlrrrl pass_lrrlrrrr

theorem pass_lrrlrr : start.l.r.r.l.r.r.run = true :=
  Job.join start.l.r.r.l.r.r pass_lrrlrrl pass_lrrlrrr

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

theorem pass_rllllll : start.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_rlllllrl : start.r.l.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_rlllllrrl : start.r.l.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_rlllllrrr : start.r.l.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_rlllllrr : start.r.l.l.l.l.l.r.r.run = true :=
  Job.join start.r.l.l.l.l.l.r.r pass_rlllllrrl pass_rlllllrrr

theorem pass_rlllllr : start.r.l.l.l.l.l.r.run = true :=
  Job.join start.r.l.l.l.l.l.r pass_rlllllrl pass_rlllllrr

theorem pass_rlllll : start.r.l.l.l.l.l.run = true :=
  Job.join start.r.l.l.l.l.l pass_rllllll pass_rlllllr

theorem pass_rllllr : start.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_rllll : start.r.l.l.l.l.run = true :=
  Job.join start.r.l.l.l.l pass_rlllll pass_rllllr
