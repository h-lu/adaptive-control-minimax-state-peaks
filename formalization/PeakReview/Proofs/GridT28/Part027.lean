module

public import PeakReview.Proofs.GridT28.Part026

/-! Terminal root 28, tasks covering leaves 39898 through 41358 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rlllrl : start.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_rlllrrll : start.r.l.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_rlllrrlrll : start.r.l.l.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_rlllrrlrlr : start.r.l.l.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_rlllrrlrl : start.r.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.r.l.l.l.r.r.l.r.l pass_rlllrrlrll pass_rlllrrlrlr

theorem pass_rlllrrlrr : start.r.l.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_rlllrrlr : start.r.l.l.l.r.r.l.r.run = true :=
  Job.join start.r.l.l.l.r.r.l.r pass_rlllrrlrl pass_rlllrrlrr

theorem pass_rlllrrl : start.r.l.l.l.r.r.l.run = true :=
  Job.join start.r.l.l.l.r.r.l pass_rlllrrll pass_rlllrrlr

theorem pass_rlllrrr : start.r.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_rlllrr : start.r.l.l.l.r.r.run = true :=
  Job.join start.r.l.l.l.r.r pass_rlllrrl pass_rlllrrr

theorem pass_rlllr : start.r.l.l.l.r.run = true :=
  Job.join start.r.l.l.l.r pass_rlllrl pass_rlllrr

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr

theorem pass_rllrllll : start.r.l.l.r.l.l.l.l.run = true := by decide +kernel
