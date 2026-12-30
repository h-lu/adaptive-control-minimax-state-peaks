module

public import PeakReview.Proofs.GridT15.Part014

/-! Terminal root 15, tasks covering leaves 21965 through 23359 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllllrlllrl : start.l.l.l.r.l.l.l.l.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrllllrlllrr : start.l.l.l.r.l.l.l.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrllllrlllr : start.l.l.l.r.l.l.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l.r pass_lllrllllrlllrl pass_lllrllllrlllrr

theorem pass_lllrllllrlll : start.l.l.l.r.l.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l pass_lllrllllrllll pass_lllrllllrlllr

theorem pass_lllrllllrllr : start.l.l.l.r.l.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrll : start.l.l.l.r.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l pass_lllrllllrlll pass_lllrllllrllr

theorem pass_lllrllllrlrlll : start.l.l.l.r.l.l.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrllllrlrllr : start.l.l.l.r.l.l.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrlrll : start.l.l.l.r.l.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.r.l.l pass_lllrllllrlrlll pass_lllrllllrlrllr

theorem pass_lllrllllrlrlr : start.l.l.l.r.l.l.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrllllrlrl : start.l.l.l.r.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.r.l pass_lllrllllrlrll pass_lllrllllrlrlr
