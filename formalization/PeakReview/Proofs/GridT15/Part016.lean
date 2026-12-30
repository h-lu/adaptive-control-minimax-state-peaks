module

public import PeakReview.Proofs.GridT15.Part015

/-! Terminal root 15, tasks covering leaves 23360 through 24801 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllllrlrr : start.l.l.l.r.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrllllrlr : start.l.l.l.r.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.r pass_lllrllllrlrl pass_lllrllllrlrr

theorem pass_lllrllllrl : start.l.l.l.r.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l pass_lllrllllrll pass_lllrllllrlr

theorem pass_lllrllllrrlllll : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrllllrrllllrlll : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrllllrrllllrllr : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrllllrll : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.l pass_lllrllllrrllllrlll pass_lllrllllrrllllrllr

theorem pass_lllrllllrrllllrlr : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrllllrl : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.l pass_lllrllllrrllllrll pass_lllrllllrrllllrlr

theorem pass_lllrllllrrllllrr : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrllllrrllllr : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.r pass_lllrllllrrllllrl pass_lllrllllrrllllrr

theorem pass_lllrllllrrllll : start.l.l.l.r.l.l.l.l.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l.l.l pass_lllrllllrrlllll pass_lllrllllrrllllr

theorem pass_lllrllllrrlllr : start.l.l.l.r.l.l.l.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrrlll : start.l.l.l.r.l.l.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.l.l.l pass_lllrllllrrllll pass_lllrllllrrlllr
