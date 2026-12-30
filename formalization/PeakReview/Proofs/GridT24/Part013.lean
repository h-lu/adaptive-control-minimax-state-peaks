module

public import PeakReview.Proofs.GridT24.Part012

/-! Terminal root 24, tasks covering leaves 18388 through 19979 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l pass_lllllrrrlrrrrrrrll pass_lllllrrrlrrrrrrrlr

theorem pass_lllllrrrlrrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r pass_lllllrrrlrrrrrrrl pass_lllllrrrlrrrrrrrr

theorem pass_lllllrrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r pass_lllllrrrlrrrrrrl pass_lllllrrrlrrrrrrr

theorem pass_lllllrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r pass_lllllrrrlrrrrrl pass_lllllrrrlrrrrrr

theorem pass_lllllrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r pass_lllllrrrlrrrrl pass_lllllrrrlrrrrr

theorem pass_lllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r pass_lllllrrrlrrrl pass_lllllrrrlrrrr

theorem pass_lllllrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r pass_lllllrrrlrrl pass_lllllrrrlrrr

theorem pass_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r pass_lllllrrrlrl pass_lllllrrrlrr

theorem pass_lllllrrrl : start.l.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l pass_lllllrrrll pass_lllllrrrlr

theorem pass_lllllrrrrlll : start.l.l.l.l.l.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllrrrrllrl : start.l.l.l.l.l.r.r.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrrllrrl : start.l.l.l.l.l.r.r.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrrllrrrl : start.l.l.l.l.l.r.r.r.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrrllrrrr : start.l.l.l.l.l.r.r.r.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrrllrrr : start.l.l.l.l.l.r.r.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.l.l.r.r.r pass_lllllrrrrllrrrl pass_lllllrrrrllrrrr

theorem pass_lllllrrrrllrr : start.l.l.l.l.l.r.r.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.l.l.r.r pass_lllllrrrrllrrl pass_lllllrrrrllrrr

theorem pass_lllllrrrrllr : start.l.l.l.l.l.r.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.l.l.r pass_lllllrrrrllrl pass_lllllrrrrllrr

theorem pass_lllllrrrrll : start.l.l.l.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.l.l pass_lllllrrrrlll pass_lllllrrrrllr

theorem pass_lllllrrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrrl : start.l.l.l.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.l pass_lllllrrrrll pass_lllllrrrrlr
