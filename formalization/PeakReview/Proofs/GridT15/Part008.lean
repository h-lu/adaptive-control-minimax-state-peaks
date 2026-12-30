module

public import PeakReview.Proofs.GridT15.Part007

/-! Terminal root 15, tasks covering leaves 11485 through 12972 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrllrl : start.l.l.l.l.l.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llllllrllrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllllrllrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllllrllrr : start.l.l.l.l.l.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.l.r.r pass_llllllrllrrl pass_llllllrllrrr

theorem pass_llllllrllr : start.l.l.l.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.l.r pass_llllllrllrl pass_llllllrllrr

theorem pass_llllllrll : start.l.l.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.l pass_llllllrlll pass_llllllrllr

theorem pass_llllllrlrllllll : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllrlrlllllrl : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllllrlrlllllrrl : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.r.l.run = true := by decide +kernel
