module

public import PeakReview.Proofs.GridT15.Part013

/-! Terminal root 15, tasks covering leaves 20503 through 21964 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrlllllrlrrl : start.l.l.l.r.l.l.l.l.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrlllllrlrrr : start.l.l.l.r.l.l.l.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrlllllrlrr : start.l.l.l.r.l.l.l.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.r.r pass_lllrlllllrlrrl pass_lllrlllllrlrrr

theorem pass_lllrlllllrlr : start.l.l.l.r.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.r pass_lllrlllllrlrl pass_lllrlllllrlrr

theorem pass_lllrlllllrl : start.l.l.l.r.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l pass_lllrlllllrll pass_lllrlllllrlr

theorem pass_lllrlllllrr : start.l.l.l.r.l.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllllr : start.l.l.l.r.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r pass_lllrlllllrl pass_lllrlllllrr

theorem pass_lllrlllll : start.l.l.l.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l pass_lllrllllll pass_lllrlllllr

theorem pass_lllrllllrllllll : start.l.l.l.r.l.l.l.l.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrllllrlllllr : start.l.l.l.r.l.l.l.l.r.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllrlllll : start.l.l.l.r.l.l.l.l.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l.l.l pass_lllrllllrllllll pass_lllrllllrlllllr

theorem pass_lllrllllrllllrll : start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrllllrllllrlr : start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrllllrllllrl : start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.l pass_lllrllllrllllrll pass_lllrllllrllllrlr

theorem pass_lllrllllrllllrr : start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrllllrllllr : start.l.l.l.r.l.l.l.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l.l.r pass_lllrllllrllllrl pass_lllrllllrllllrr

theorem pass_lllrllllrllll : start.l.l.l.r.l.l.l.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.r.l.l.l.l pass_lllrllllrlllll pass_lllrllllrllllr
