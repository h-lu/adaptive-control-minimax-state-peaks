module

public import PeakReview.Proofs.GridT24.Part024

/-! Terminal root 24, tasks covering leaves 36551 through 37874 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrrlrrlrrlr : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrrl : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l pass_llllrrrrlrrlrrll pass_llllrrrrlrrlrrlr

theorem pass_llllrrrrlrrlrrr : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrlrrlrr : start.l.l.l.l.r.r.r.r.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r.l.r.r pass_llllrrrrlrrlrrl pass_llllrrrrlrrlrrr

theorem pass_llllrrrrlrrlr : start.l.l.l.l.r.r.r.r.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r.l.r pass_llllrrrrlrrlrl pass_llllrrrrlrrlrr

theorem pass_llllrrrrlrrl : start.l.l.l.l.r.r.r.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r.l pass_llllrrrrlrrll pass_llllrrrrlrrlr

theorem pass_llllrrrrlrrr : start.l.l.l.l.r.r.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrlrr : start.l.l.l.l.r.r.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r.r pass_llllrrrrlrrl pass_llllrrrrlrrr

theorem pass_llllrrrrlr : start.l.l.l.l.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.r pass_llllrrrrlrl pass_llllrrrrlrr

theorem pass_llllrrrrl : start.l.l.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l pass_llllrrrrll pass_llllrrrrlr

theorem pass_llllrrrrrl : start.l.l.l.l.r.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrrr : start.l.l.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrr : start.l.l.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.r pass_llllrrrrrl pass_llllrrrrrr

theorem pass_llllrrrr : start.l.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r pass_llllrrrrl pass_llllrrrrr

theorem pass_llllrrr : start.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r pass_llllrrrl pass_llllrrrr

theorem pass_llllrr : start.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : start.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : start.l.l.l.l.run = true :=
  Job.join start.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrllll : start.l.l.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrlllrll : start.l.l.l.r.l.l.l.r.l.l.run = true := by decide +kernel
