module

public import PeakReview.Proofs.GridT24.Part001

/-! Terminal root 24, tasks covering leaves 2754 through 4319 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrrlrrl : start.l.l.l.l.l.l.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrl : start.l.l.l.l.l.l.r.r.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrrl : start.l.l.l.l.l.l.r.r.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrl : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrrlll : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrrllrl : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrrllrr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrrllr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.r pass_llllllrrlrrrrrrllrl pass_llllllrrlrrrrrrllrr

theorem pass_llllllrrlrrrrrrll : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l pass_llllllrrlrrrrrrlll pass_llllllrrlrrrrrrllr

theorem pass_llllllrrlrrrrrrlr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrrl : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l pass_llllllrrlrrrrrrll pass_llllllrrlrrrrrrlr

theorem pass_llllllrrlrrrrrrr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllllrrlrrrrrr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r pass_llllllrrlrrrrrrl pass_llllllrrlrrrrrrr

theorem pass_llllllrrlrrrrr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r.r pass_llllllrrlrrrrrl pass_llllllrrlrrrrrr

theorem pass_llllllrrlrrrr : start.l.l.l.l.l.l.r.r.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r.r pass_llllllrrlrrrrl pass_llllllrrlrrrrr

theorem pass_llllllrrlrrr : start.l.l.l.l.l.l.r.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r.r pass_llllllrrlrrrl pass_llllllrrlrrrr

theorem pass_llllllrrlrr : start.l.l.l.l.l.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.r pass_llllllrrlrrl pass_llllllrrlrrr

theorem pass_llllllrrlr : start.l.l.l.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r pass_llllllrrlrl pass_llllllrrlrr

theorem pass_llllllrrl : start.l.l.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l pass_llllllrrll pass_llllllrrlr
