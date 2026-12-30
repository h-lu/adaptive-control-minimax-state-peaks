module

public import PeakReview.Proofs.GridT15.Part018

/-! Terminal root 15, tasks covering leaves 27793 through 29312 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllrr : start.l.l.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrllr : start.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.r pass_lllrllrl pass_lllrllrr

theorem pass_lllrll : start.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l pass_lllrlll pass_lllrllr

theorem pass_lllrlrlll : start.l.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrlrllr : start.l.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrlrll : start.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.l pass_lllrlrlll pass_lllrlrllr

theorem pass_lllrlrlrl : start.l.l.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrlrlrrll : start.l.l.l.r.l.r.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrlrlrrlr : start.l.l.l.r.l.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrlrlrrl : start.l.l.l.r.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.r.l pass_lllrlrlrrll pass_lllrlrlrrlr

theorem pass_lllrlrlrrr : start.l.l.l.r.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrlrlrr : start.l.l.l.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.r pass_lllrlrlrrl pass_lllrlrlrrr

theorem pass_lllrlrlr : start.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r.l.r pass_lllrlrlrl pass_lllrlrlrr

theorem pass_lllrlrl : start.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l pass_lllrlrll pass_lllrlrlr

theorem pass_lllrlrr : start.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlr : start.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r pass_lllrlrl pass_lllrlrr

theorem pass_lllrl : start.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l pass_lllrll pass_lllrlr
