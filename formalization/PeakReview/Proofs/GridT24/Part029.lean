module

public import PeakReview.Proofs.GridT24.Part028

/-! Terminal root 24, tasks covering leaves 42499 through 44048 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrlrlr : start.l.l.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrrlrl : start.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l pass_lllrrlrll pass_lllrrlrlr

theorem pass_lllrrlrr : start.l.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrrlr : start.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.r.r.l.r pass_lllrrlrl pass_lllrrlrr

theorem pass_lllrrl : start.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.l pass_lllrrll pass_lllrrlr

theorem pass_lllrrrlllll : start.l.l.l.r.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrrrllllrl : start.l.l.l.r.r.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrrllllrr : start.l.l.l.r.r.r.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrrrllllr : start.l.l.l.r.r.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.l.l.l.l.r pass_lllrrrllllrl pass_lllrrrllllrr

theorem pass_lllrrrllll : start.l.l.l.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.l.l.l.l pass_lllrrrlllll pass_lllrrrllllr

theorem pass_lllrrrlllr : start.l.l.l.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrlll : start.l.l.l.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.l.l.l pass_lllrrrllll pass_lllrrrlllr

theorem pass_lllrrrllr : start.l.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrll : start.l.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.l.l pass_lllrrrlll pass_lllrrrllr

theorem pass_lllrrrlr : start.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrrl : start.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.l pass_lllrrrll pass_lllrrrlr

theorem pass_lllrrrrllllll : start.l.l.l.r.r.r.r.l.l.l.l.l.l.run = true := by decide +kernel
