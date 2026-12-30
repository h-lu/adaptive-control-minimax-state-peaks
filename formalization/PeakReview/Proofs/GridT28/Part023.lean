module

public import PeakReview.Proofs.GridT28.Part022

/-! Terminal root 28, tasks covering leaves 33704 through 35208 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lrllrrrr : start.l.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lrllrrr : start.l.r.l.l.r.r.r.run = true :=
  Job.join start.l.r.l.l.r.r.r pass_lrllrrrl pass_lrllrrrr

theorem pass_lrllrr : start.l.r.l.l.r.r.run = true :=
  Job.join start.l.r.l.l.r.r pass_lrllrrl pass_lrllrrr

theorem pass_lrllr : start.l.r.l.l.r.run = true :=
  Job.join start.l.r.l.l.r pass_lrllrl pass_lrllrr

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr

theorem pass_lrrlll : start.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lrrllrl : start.l.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lrrllrr : start.l.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lrrllr : start.l.r.r.l.l.r.run = true :=
  Job.join start.l.r.r.l.l.r pass_lrrllrl pass_lrrllrr

theorem pass_lrrll : start.l.r.r.l.l.run = true :=
  Job.join start.l.r.r.l.l pass_lrrlll pass_lrrllr

theorem pass_lrrlrlllll : start.l.r.r.l.r.l.l.l.l.l.run = true := by decide +kernel
