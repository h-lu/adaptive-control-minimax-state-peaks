module

public import PeakReview.Proofs.GridT24.Part008

/-! Terminal root 24, tasks covering leaves 12827 through 14407 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrlrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.r pass_lllllrrrlrlrrlrlrl pass_lllllrrrlrlrrlrlrr

theorem pass_lllllrrrlrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l pass_lllllrrrlrlrrlrll pass_lllllrrrlrlrrlrlr

theorem pass_lllllrrrlrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l pass_lllllrrrlrlrrlrrrll pass_lllllrrrlrlrrlrrrlr

theorem pass_lllllrrrlrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r pass_lllllrrrlrlrrlrrrl pass_lllllrrrlrlrrlrrrr

theorem pass_lllllrrrlrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r pass_lllllrrrlrlrrlrrl pass_lllllrrrlrlrrlrrr

theorem pass_lllllrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r pass_lllllrrrlrlrrlrl pass_lllllrrrlrlrrlrr

theorem pass_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l pass_lllllrrrlrlrrll pass_lllllrrrlrlrrlr

theorem pass_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrlrrrrllll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.run = true := by decide +kernel
