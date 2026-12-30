module

public import PeakReview.Proofs.GridT15.Part000

/-! Terminal root 15, tasks covering leaves 1426 through 2818 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrllllll : start.l.l.l.l.l.l.l.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrlllllr : start.l.l.l.l.l.l.l.r.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllllllrlllll : start.l.l.l.l.l.l.l.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.l.l pass_lllllllrllllll pass_lllllllrlllllr

theorem pass_lllllllrllllrl : start.l.l.l.l.l.l.l.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrllllrr : start.l.l.l.l.l.l.l.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrllllr : start.l.l.l.l.l.l.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.l.r pass_lllllllrllllrl pass_lllllllrllllrr

theorem pass_lllllllrllll : start.l.l.l.l.l.l.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.l pass_lllllllrlllll pass_lllllllrllllr

theorem pass_lllllllrlllrlll : start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrlllrllrl : start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.r.l.run = true := by decide +kernel
