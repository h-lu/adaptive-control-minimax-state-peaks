module

public import PeakReview.Proofs.GridT15.Part008

/-! Terminal root 15, tasks covering leaves 12973 through 14546 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrlrlllllrrr : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllllrlrlllllrr : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.r pass_llllllrlrlllllrrl pass_llllllrlrlllllrrr

theorem pass_llllllrlrlllllr : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.r pass_llllllrlrlllllrl pass_llllllrlrlllllrr

theorem pass_llllllrlrlllll : start.l.l.l.l.l.l.r.l.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l.l.l pass_llllllrlrllllll pass_llllllrlrlllllr

theorem pass_llllllrlrllllrl : start.l.l.l.l.l.l.r.l.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllllrlrllllrr : start.l.l.l.l.l.l.r.l.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llllllrlrllllr : start.l.l.l.l.l.l.r.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l.l.r pass_llllllrlrllllrl pass_llllllrlrllllrr

theorem pass_llllllrlrllll : start.l.l.l.l.l.l.r.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l.l pass_llllllrlrlllll pass_llllllrlrllllr

theorem pass_llllllrlrlllr : start.l.l.l.l.l.l.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llllllrlrlll : start.l.l.l.l.l.l.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l.l pass_llllllrlrllll pass_llllllrlrlllr

theorem pass_llllllrlrllr : start.l.l.l.l.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llllllrlrll : start.l.l.l.l.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.l pass_llllllrlrlll pass_llllllrlrllr

theorem pass_llllllrlrlrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllrlrlrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.run = true := by decide +kernel
