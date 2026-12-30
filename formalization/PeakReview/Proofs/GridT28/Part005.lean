module

public import PeakReview.Proofs.GridT28.Part004

/-! Terminal root 28, tasks covering leaves 6979 through 8510 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrll : start.l.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrrlrlll : start.l.l.l.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrrlrllr : start.l.l.l.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrrlrll : start.l.l.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l pass_lllrrlrlll pass_lllrrlrllr

theorem pass_lllrrlrlr : start.l.l.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrrlrl : start.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l pass_lllrrlrll pass_lllrrlrlr

theorem pass_lllrrlrrll : start.l.l.l.r.r.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrrlrrlr : start.l.l.l.r.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrlrrl : start.l.l.l.r.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.r.l pass_lllrrlrrll pass_lllrrlrrlr

theorem pass_lllrrlrrr : start.l.l.l.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrrlrr : start.l.l.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.r.r.l.r.r pass_lllrrlrrl pass_lllrrlrrr

theorem pass_lllrrlr : start.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.r.r.l.r pass_lllrrlrl pass_lllrrlrr

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.l pass_lllrrll pass_lllrrlr
