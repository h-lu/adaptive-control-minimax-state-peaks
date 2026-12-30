module

public import PeakReview.Proofs.GridT24.Part016

/-! Terminal root 24, tasks covering leaves 24648 through 26158 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrlllrr : start.l.l.l.l.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llllrrlllr : start.l.l.l.l.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.l.l.r pass_llllrrlllrl pass_llllrrlllrr

theorem pass_llllrrlll : start.l.l.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.l.l pass_llllrrllll pass_llllrrlllr

theorem pass_llllrrllr : start.l.l.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llllrrll : start.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.l pass_llllrrlll pass_llllrrllr

theorem pass_llllrrlrlll : start.l.l.l.l.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrrlrllrll : start.l.l.l.l.r.r.l.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllrrlrllrlrl : start.l.l.l.l.r.r.l.r.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrrlrllrlrrl : start.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrlrllrlrrr : start.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrlrllrlrr : start.l.l.l.l.r.r.l.r.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.l.r.r pass_llllrrlrllrlrrl pass_llllrrlrllrlrrr

theorem pass_llllrrlrllrlr : start.l.l.l.l.r.r.l.r.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.l.r pass_llllrrlrllrlrl pass_llllrrlrllrlrr

theorem pass_llllrrlrllrl : start.l.l.l.l.r.r.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.l.r.l pass_llllrrlrllrll pass_llllrrlrllrlr

theorem pass_llllrrlrllrrl : start.l.l.l.l.r.r.l.r.l.l.r.r.l.run = true := by decide +kernel
