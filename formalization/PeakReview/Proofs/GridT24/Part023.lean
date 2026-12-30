module

public import PeakReview.Proofs.GridT24.Part022

/-! Terminal root 24, tasks covering leaves 33723 through 35180 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrrllrlrrlrl : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllrlrrlrrl : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllrlrrlrrr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrllrlrrlrr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.r pass_llllrrrrllrlrrlrrl pass_llllrrrrllrlrrlrrr

theorem pass_llllrrrrllrlrrlr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.r pass_llllrrrrllrlrrlrl pass_llllrrrrllrlrrlrr

theorem pass_llllrrrrllrlrrl : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l pass_llllrrrrllrlrrll pass_llllrrrrllrlrrlr

theorem pass_llllrrrrllrlrrr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrllrlrr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l.r.r pass_llllrrrrllrlrrl pass_llllrrrrllrlrrr

theorem pass_llllrrrrllrlr : start.l.l.l.l.r.r.r.r.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l.r pass_llllrrrrllrlrl pass_llllrrrrllrlrr

theorem pass_llllrrrrllrl : start.l.l.l.l.r.r.r.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.l pass_llllrrrrllrll pass_llllrrrrllrlr

theorem pass_llllrrrrllrrl : start.l.l.l.l.r.r.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllrrrl : start.l.l.l.l.r.r.r.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllrrrrl : start.l.l.l.l.r.r.r.r.l.l.r.r.r.r.l.run = true := by decide +kernel
