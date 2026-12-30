module

public import PeakReview.Proofs.GridT15.Part017

/-! Terminal root 15, tasks covering leaves 26316 through 27792 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllllrrrrr : start.l.l.l.r.l.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllrllllrrrr : start.l.l.l.r.l.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.r.r pass_lllrllllrrrrl pass_lllrllllrrrrr

theorem pass_lllrllllrrr : start.l.l.l.r.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r.r pass_lllrllllrrrl pass_lllrllllrrrr

theorem pass_lllrllllrr : start.l.l.l.r.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.r pass_lllrllllrrl pass_lllrllllrrr

theorem pass_lllrllllr : start.l.l.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r pass_lllrllllrl pass_lllrllllrr

theorem pass_lllrllll : start.l.l.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l pass_lllrlllll pass_lllrllllr

theorem pass_lllrlllrl : start.l.l.l.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrlllrrl : start.l.l.l.r.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrlllrrrl : start.l.l.l.r.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllrlllrrrr : start.l.l.l.r.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllrlllrrr : start.l.l.l.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r.r.r pass_lllrlllrrrl pass_lllrlllrrrr

theorem pass_lllrlllrr : start.l.l.l.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r.r pass_lllrlllrrl pass_lllrlllrrr

theorem pass_lllrlllr : start.l.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r pass_lllrlllrl pass_lllrlllrr

theorem pass_lllrlll : start.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l pass_lllrllll pass_lllrlllr

theorem pass_lllrllrll : start.l.l.l.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrllrlrl : start.l.l.l.r.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrllrlrr : start.l.l.l.r.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrllrlr : start.l.l.l.r.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.r.l.r pass_lllrllrlrl pass_lllrllrlrr

theorem pass_lllrllrl : start.l.l.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.r.l pass_lllrllrll pass_lllrllrlr
