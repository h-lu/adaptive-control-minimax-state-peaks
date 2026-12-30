module

public import PeakReview.Proofs.GridT24.Part030

/-! Terminal root 24, tasks covering leaves 45602 through 47092 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrrrllr : start.l.l.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrrll : start.l.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l pass_lllrrrrlll pass_lllrrrrllr

theorem pass_lllrrrrlrl : start.l.l.l.r.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrrrrlrr : start.l.l.l.r.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrrrrlr : start.l.l.l.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.r pass_lllrrrrlrl pass_lllrrrrlrr

theorem pass_lllrrrrl : start.l.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l pass_lllrrrrll pass_lllrrrrlr

theorem pass_lllrrrrr : start.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_lllrrrr : start.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.r.r.r.r pass_lllrrrrl pass_lllrrrrr

theorem pass_lllrrr : start.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.r.r.r pass_lllrrrl pass_lllrrrr

theorem pass_lllrr : start.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r pass_lllrrl pass_lllrrr

theorem pass_lllr : start.l.l.l.r.run = true :=
  Job.join start.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : start.l.l.l.run = true :=
  Job.join start.l.l.l pass_llll pass_lllr

theorem pass_llrllll : start.l.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrlllrl : start.l.l.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llrlllrrllll : start.l.l.r.l.l.l.r.r.l.l.l.l.run = true := by decide +kernel
