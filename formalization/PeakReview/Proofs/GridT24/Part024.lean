module

public import PeakReview.Proofs.GridT24.Part023

/-! Terminal root 24, tasks covering leaves 35181 through 36550 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrrllrrrrr : start.l.l.l.l.r.r.r.r.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrllrrrr : start.l.l.l.l.r.r.r.r.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.r.r.r pass_llllrrrrllrrrrl pass_llllrrrrllrrrrr

theorem pass_llllrrrrllrrr : start.l.l.l.l.r.r.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.r.r pass_llllrrrrllrrrl pass_llllrrrrllrrrr

theorem pass_llllrrrrllrr : start.l.l.l.l.r.r.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r.r pass_llllrrrrllrrl pass_llllrrrrllrrr

theorem pass_llllrrrrllr : start.l.l.l.l.r.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.r pass_llllrrrrllrl pass_llllrrrrllrr

theorem pass_llllrrrrll : start.l.l.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l pass_llllrrrrlll pass_llllrrrrllr

theorem pass_llllrrrrlrlll : start.l.l.l.l.r.r.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrrrrlrllrl : start.l.l.l.l.r.r.r.r.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlrllrrl : start.l.l.l.l.r.r.r.r.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlrllrrr : start.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrlrllrr : start.l.l.l.l.r.r.r.r.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.l.l.r.r pass_llllrrrrlrllrrl pass_llllrrrrlrllrrr

theorem pass_llllrrrrlrllr : start.l.l.l.l.r.r.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.l.l.r pass_llllrrrrlrllrl pass_llllrrrrlrllrr

theorem pass_llllrrrrlrll : start.l.l.l.l.r.r.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.l.l pass_llllrrrrlrlll pass_llllrrrrlrllr

theorem pass_llllrrrrlrlr : start.l.l.l.l.r.r.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrrlrl : start.l.l.l.l.r.r.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.l pass_llllrrrrlrll pass_llllrrrrlrlr

theorem pass_llllrrrrlrrll : start.l.l.l.l.r.r.r.r.l.r.r.l.l.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrl : start.l.l.l.l.r.r.r.r.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrrlll : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrrllr : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrrll : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l pass_llllrrrrlrrlrrlll pass_llllrrrrlrrlrrllr
