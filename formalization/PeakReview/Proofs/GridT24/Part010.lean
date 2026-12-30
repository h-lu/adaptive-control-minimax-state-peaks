module

public import PeakReview.Proofs.GridT24.Part009

/-! Terminal root 24, tasks covering leaves 14408 through 15768 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrlrrrrlllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l pass_lllllrrrlrlrrrrllll pass_lllllrrrlrlrrrrlllr

theorem pass_lllllrrrlrlrrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l pass_lllllrrrlrlrrrrlll pass_lllllrrrlrlrrrrllr

theorem pass_lllllrrrlrlrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l pass_lllllrrrlrlrrrrll pass_lllllrrrlrlrrrrlr

theorem pass_lllllrrrlrlrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrllrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrllrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrllrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrllrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrllrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r pass_lllllrrrlrlrrrrrllrrrl pass_lllllrrrlrlrrrrrllrrrr

theorem pass_lllllrrrlrlrrrrrllrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r pass_lllllrrrlrlrrrrrllrrl pass_lllllrrrlrlrrrrrllrrr

theorem pass_lllllrrrlrlrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r pass_lllllrrrlrlrrrrrllrl pass_lllllrrrlrlrrrrrllrr

theorem pass_lllllrrrlrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l pass_lllllrrrlrlrrrrrlll pass_lllllrrrlrlrrrrrllr

theorem pass_lllllrrrlrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l pass_lllllrrrlrlrrrrrll pass_lllllrrrlrlrrrrrlr

theorem pass_lllllrrrlrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r pass_lllllrrrlrlrrrrrl pass_lllllrrrlrlrrrrrr

theorem pass_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r pass_lllllrrrlrlrrrrl pass_lllllrrrlrlrrrrr

theorem pass_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r pass_lllllrrrlrlrrrl pass_lllllrrrlrlrrrr

theorem pass_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r pass_lllllrrrlrlrrl pass_lllllrrrlrlrrr

theorem pass_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r pass_lllllrrrlrlrl pass_lllllrrrlrlrr

theorem pass_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l pass_lllllrrrlrll pass_lllllrrrlrlr
