module

public import PeakReview.Proofs.GridT24.Part002

/-! Terminal root 24, tasks covering leaves 4320 through 5636 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllllrrrl : start.l.l.l.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrrrl : start.l.l.l.l.l.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllllrrrrr : start.l.l.l.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllllrrrr : start.l.l.l.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.r.r pass_llllllrrrrl pass_llllllrrrrr

theorem pass_llllllrrr : start.l.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r.r pass_llllllrrrl pass_llllllrrrr

theorem pass_llllllrr : start.l.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.r.r pass_llllllrrl pass_llllllrrr

theorem pass_llllllr : start.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.r pass_llllllrl pass_llllllrr

theorem pass_llllll : start.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l pass_lllllll pass_llllllr

theorem pass_lllllrll : start.l.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllrlrlll : start.l.l.l.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllrlrllrl : start.l.l.l.l.l.r.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllrlrllrrl : start.l.l.l.l.l.r.l.r.l.l.r.r.l.run = true := by decide +kernel
