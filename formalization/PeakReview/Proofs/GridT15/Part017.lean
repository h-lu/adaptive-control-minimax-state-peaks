module

public import PeakReview.Proofs.GridT15.Part016

/-! Terminal root 15, tasks covering leaves 24802 through 26315 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllllrrllr : start.l.l.l.r.l.l.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrll : start.l.l.l.r.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l pass_lllrllllrrlll pass_lllrllllrrllr

theorem pass_lllrllllrrlrll : start.l.l.l.r.l.l.l.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrllllrrlrlr : start.l.l.l.r.l.l.l.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrlrl : start.l.l.l.r.l.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.r.l pass_lllrllllrrlrll pass_lllrllllrrlrlr

theorem pass_lllrllllrrlrr : start.l.l.l.r.l.l.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrllllrrlr : start.l.l.l.r.l.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.r pass_lllrllllrrlrl pass_lllrllllrrlrr

theorem pass_lllrllllrrl : start.l.l.l.r.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l pass_lllrllllrrll pass_lllrllllrrlr

theorem pass_lllrllllrrrll : start.l.l.l.r.l.l.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrllllrrrlr : start.l.l.l.r.l.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrrl : start.l.l.l.r.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.r.l pass_lllrllllrrrll pass_lllrllllrrrlr

theorem pass_lllrllllrrrrl : start.l.l.l.r.l.l.l.l.r.r.r.r.l.run = true := by decide +kernel
