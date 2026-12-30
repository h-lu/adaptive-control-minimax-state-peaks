module

public import PeakReview.Proofs.GridT24.Part006

/-! Terminal root 24, tasks covering leaves 9873 through 11436 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlllrrrrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrrrlr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.r pass_lllllrrrlllrrrrrlrl pass_lllllrrrlllrrrrrlrr

theorem pass_lllllrrrlllrrrrrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.l pass_lllllrrrlllrrrrrll pass_lllllrrrlllrrrrrlr

theorem pass_lllllrrrlllrrrrrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlllrrrrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r pass_lllllrrrlllrrrrrl pass_lllllrrrlllrrrrrr

theorem pass_lllllrrrlllrrrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r pass_lllllrrrlllrrrrl pass_lllllrrrlllrrrrr

theorem pass_lllllrrrlllrrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r.r pass_lllllrrrlllrrrl pass_lllllrrrlllrrrr

theorem pass_lllllrrrlllrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r.r pass_lllllrrrlllrrl pass_lllllrrrlllrrr

theorem pass_lllllrrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l.r pass_lllllrrrlllrl pass_lllllrrrlllrr

theorem pass_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.l pass_lllllrrrllll pass_lllllrrrlllr

theorem pass_lllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrllrrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrllrrrrll : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrllrrrrlrl : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrllrrrrlrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllrrrllrrrrlr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.r pass_lllllrrrllrrrrlrl pass_lllllrrrllrrrrlrr

theorem pass_lllllrrrllrrrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l pass_lllllrrrllrrrrll pass_lllllrrrllrrrrlr

theorem pass_lllllrrrllrrrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrllrrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r.r.r.r pass_lllllrrrllrrrrl pass_lllllrrrllrrrrr

theorem pass_lllllrrrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r.r.r pass_lllllrrrllrrrl pass_lllllrrrllrrrr

theorem pass_lllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r.r pass_lllllrrrllrrl pass_lllllrrrllrrr

theorem pass_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l.r pass_lllllrrrllrl pass_lllllrrrllrr

theorem pass_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.l pass_lllllrrrlll pass_lllllrrrllr

theorem pass_lllllrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.l.run = true := by decide +kernel
