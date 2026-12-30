module

public import PeakReview.Proofs.GridT24.Part000

/-! Terminal root 24, tasks covering leaves 1288 through 2753 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrrlll : start.l.l.l.l.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llllllrrllr : start.l.l.l.l.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llllllrrll : start.l.l.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.l pass_llllllrrlll pass_llllllrrllr

theorem pass_llllllrrlrll : start.l.l.l.l.l.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_llllllrrlrlrl : start.l.l.l.l.l.l.r.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrlrrl : start.l.l.l.l.l.l.r.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrlrrrll : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllllrrlrlrrrlrl : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llllllrrlrlrrrlrr : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llllllrrlrlrrrlr : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.r pass_llllllrrlrlrrrlrl pass_llllllrrlrlrrrlrr

theorem pass_llllllrrlrlrrrl : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.l pass_llllllrrlrlrrrll pass_llllllrrlrlrrrlr

theorem pass_llllllrrlrlrrrr : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llllllrrlrlrrr : start.l.l.l.l.l.l.r.r.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l.r.r.r pass_llllllrrlrlrrrl pass_llllllrrlrlrrrr

theorem pass_llllllrrlrlrr : start.l.l.l.l.l.l.r.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l.r.r pass_llllllrrlrlrrl pass_llllllrrlrlrrr

theorem pass_llllllrrlrlr : start.l.l.l.l.l.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l.r pass_llllllrrlrlrl pass_llllllrrlrlrr

theorem pass_llllllrrlrl : start.l.l.l.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.l.r.l pass_llllllrrlrll pass_llllllrrlrlr
