module

public import PeakReview.Proofs.GridT15.Part004

/-! Terminal root 15, tasks covering leaves 7171 through 8519 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrlrlrrrr : start.l.l.l.l.l.l.l.r.l.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrlrlrrr : start.l.l.l.l.l.l.l.r.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r.l.r.r.r pass_lllllllrlrlrrrl pass_lllllllrlrlrrrr

theorem pass_lllllllrlrlrr : start.l.l.l.l.l.l.l.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r.l.r.r pass_lllllllrlrlrrl pass_lllllllrlrlrrr

theorem pass_lllllllrlrlr : start.l.l.l.l.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r.l.r pass_lllllllrlrlrl pass_lllllllrlrlrr

theorem pass_lllllllrlrl : start.l.l.l.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r.l pass_lllllllrlrll pass_lllllllrlrlr

theorem pass_lllllllrlrr : start.l.l.l.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrlr : start.l.l.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.r pass_lllllllrlrl pass_lllllllrlrr

theorem pass_lllllllrl : start.l.l.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l pass_lllllllrll pass_lllllllrlr

theorem pass_lllllllrrlll : start.l.l.l.l.l.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrrllrll : start.l.l.l.l.l.l.l.r.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrrllrlrll : start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrrllrlrlr : start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllllllrrllrlrl : start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.l pass_lllllllrrllrlrll pass_lllllllrrllrlrlr
