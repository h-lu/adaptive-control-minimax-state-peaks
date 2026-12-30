module

public import PeakReview.Proofs.GridT04.Part001

/-! Terminal root 4, tasks covering leaves 2984 through 4366 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T04Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrrlll : start.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lrrllr : start.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lrrll : start.l.r.r.l.l.run = true :=
  Job.join start.l.r.r.l.l pass_lrrlll pass_lrrllr

theorem pass_lrrlrl : start.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lrrlrr : start.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lrrlr : start.l.r.r.l.r.run = true :=
  Job.join start.l.r.r.l.r pass_lrrlrl pass_lrrlrr

theorem pass_lrrl : start.l.r.r.l.run = true :=
  Job.join start.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrrl : start.l.r.r.r.l.run = true := by decide +kernel
