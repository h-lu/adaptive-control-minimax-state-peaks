module

public import PeakReview.Proofs.GridT28.Part023

/-! Terminal root 28, tasks covering leaves 35209 through 36714 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrlrllllr : start.l.r.r.l.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrllll : start.l.r.r.l.r.l.l.l.l.run = true :=
  Job.join start.l.r.r.l.r.l.l.l.l pass_lrrlrlllll pass_lrrlrllllr

theorem pass_lrrlrlllr : start.l.r.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrlll : start.l.r.r.l.r.l.l.l.run = true :=
  Job.join start.l.r.r.l.r.l.l.l pass_lrrlrllll pass_lrrlrlllr

theorem pass_lrrlrllr : start.l.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrll : start.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.r.r.l.r.l.l pass_lrrlrlll pass_lrrlrllr

theorem pass_lrrlrlrlll : start.l.r.r.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lrrlrlrllr : start.l.r.r.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrlrll : start.l.r.r.l.r.l.r.l.l.run = true :=
  Job.join start.l.r.r.l.r.l.r.l.l pass_lrrlrlrlll pass_lrrlrlrllr

theorem pass_lrrlrlrlr : start.l.r.r.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lrrlrlrl : start.l.r.r.l.r.l.r.l.run = true :=
  Job.join start.l.r.r.l.r.l.r.l pass_lrrlrlrll pass_lrrlrlrlr

theorem pass_lrrlrlrr : start.l.r.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lrrlrlr : start.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.r.r.l.r.l.r pass_lrrlrlrl pass_lrrlrlrr

theorem pass_lrrlrl : start.l.r.r.l.r.l.run = true :=
  Job.join start.l.r.r.l.r.l pass_lrrlrll pass_lrrlrlr
