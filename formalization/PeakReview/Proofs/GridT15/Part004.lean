module

public import PeakReview.Proofs.GridT15.Part003

/-! Terminal root 15, tasks covering leaves 5632 through 7170 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrlllrrrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.r pass_lllllllrlllrrrl pass_lllllllrlllrrrr

theorem pass_lllllllrlllrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r pass_lllllllrlllrrl pass_lllllllrlllrrr

theorem pass_lllllllrlllr : start.l.l.l.l.l.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r pass_lllllllrlllrl pass_lllllllrlllrr

theorem pass_lllllllrlll : start.l.l.l.l.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l pass_lllllllrllll pass_lllllllrlllr

theorem pass_lllllllrllr : start.l.l.l.l.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllllllrll : start.l.l.l.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l pass_lllllllrlll pass_lllllllrllr

theorem pass_lllllllrlrll : start.l.l.l.l.l.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrlrlrl : start.l.l.l.l.l.l.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrlrlrrl : start.l.l.l.l.l.l.l.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllllrlrlrrrl : start.l.l.l.l.l.l.l.r.l.r.l.r.r.r.l.run = true := by decide +kernel
