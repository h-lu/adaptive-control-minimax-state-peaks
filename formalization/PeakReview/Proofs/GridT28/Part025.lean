module

public import PeakReview.Proofs.GridT28.Part024

/-! Terminal root 28, tasks covering leaves 36715 through 38297 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrrlrrlllll : start.l.r.r.l.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lrrlrrllllr : start.l.r.r.l.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrrllll : start.l.r.r.l.r.r.l.l.l.l.run = true :=
  Job.join start.l.r.r.l.r.r.l.l.l.l pass_lrrlrrlllll pass_lrrlrrllllr

theorem pass_lrrlrrlllr : start.l.r.r.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrrlll : start.l.r.r.l.r.r.l.l.l.run = true :=
  Job.join start.l.r.r.l.r.r.l.l.l pass_lrrlrrllll pass_lrrlrrlllr

theorem pass_lrrlrrllr : start.l.r.r.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrrll : start.l.r.r.l.r.r.l.l.run = true :=
  Job.join start.l.r.r.l.r.r.l.l pass_lrrlrrlll pass_lrrlrrllr

theorem pass_lrrlrrlr : start.l.r.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lrrlrrl : start.l.r.r.l.r.r.l.run = true :=
  Job.join start.l.r.r.l.r.r.l pass_lrrlrrll pass_lrrlrrlr

theorem pass_lrrlrrrllll : start.l.r.r.l.r.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lrrlrrrlllr : start.l.r.r.l.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lrrlrrrlll : start.l.r.r.l.r.r.r.l.l.l.run = true :=
  Job.join start.l.r.r.l.r.r.r.l.l.l pass_lrrlrrrllll pass_lrrlrrrlllr
