module

public import PeakReview.Proofs.GridT15.Part009

/-! Terminal root 15, tasks covering leaves 14547 through 15968 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrlrlrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llllllrlrlrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r pass_llllllrlrlrlllrl pass_llllllrlrlrlllrr

theorem pass_llllllrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l pass_llllllrlrlrllll pass_llllllrlrlrlllr

theorem pass_llllllrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llllllrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r.l.l pass_llllllrlrlrlll pass_llllllrlrlrllr

theorem pass_llllllrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llllllrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r.l pass_llllllrlrlrll pass_llllllrlrlrlr

theorem pass_llllllrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllllrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllllrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r.r pass_llllllrlrlrrl pass_llllllrlrlrrr

theorem pass_llllllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l.r pass_llllllrlrlrl pass_llllllrlrlrr

theorem pass_llllllrlrl : start.l.l.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.r.l pass_llllllrlrll pass_llllllrlrlr

theorem pass_llllllrlrrl : start.l.l.l.l.l.l.r.l.r.r.l.run = true := by decide +kernel
