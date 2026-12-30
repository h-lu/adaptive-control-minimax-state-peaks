module

public import PeakReview.Proofs.GridT24.Part013

/-! Terminal root 24, tasks covering leaves 19980 through 21497 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrrrll : start.l.l.l.l.l.r.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrrrlrl : start.l.l.l.l.l.r.r.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllrrrrrlrrl : start.l.l.l.l.l.r.r.r.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrrrlrrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrrrlrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.r.l.r.r pass_lllllrrrrrlrrl pass_lllllrrrrrlrrr

theorem pass_lllllrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.r.l.r pass_lllllrrrrrlrl pass_lllllrrrrrlrr

theorem pass_lllllrrrrrl : start.l.l.l.l.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.r.l pass_lllllrrrrrll pass_lllllrrrrrlr

theorem pass_lllllrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllrrrrr : start.l.l.l.l.l.r.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r.r pass_lllllrrrrrl pass_lllllrrrrrr

theorem pass_lllllrrrr : start.l.l.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.r pass_lllllrrrrl pass_lllllrrrrr

theorem pass_lllllrrr : start.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r.r pass_lllllrrrl pass_lllllrrrr

theorem pass_lllllrr : start.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.r.r pass_lllllrrl pass_lllllrrr

theorem pass_lllllr : start.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.r pass_lllllrl pass_lllllrr

theorem pass_lllll : start.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllrlll : start.l.l.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrllrll : start.l.l.l.l.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllrllrlrl : start.l.l.l.l.r.l.l.r.l.r.l.run = true := by decide +kernel
