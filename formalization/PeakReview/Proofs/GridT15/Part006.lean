module

public import PeakReview.Proofs.GridT15.Part005

/-! Terminal root 15, tasks covering leaves 8520 through 10112 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrrllrlrr : start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrrllrlr : start.l.l.l.l.l.l.l.r.r.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.l.r.l.r pass_lllllllrrllrlrl pass_lllllllrrllrlrr

theorem pass_lllllllrrllrl : start.l.l.l.l.l.l.l.r.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.l.r.l pass_lllllllrrllrll pass_lllllllrrllrlr

theorem pass_lllllllrrllrr : start.l.l.l.l.l.l.l.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrrllr : start.l.l.l.l.l.l.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.l.r pass_lllllllrrllrl pass_lllllllrrllrr

theorem pass_lllllllrrll : start.l.l.l.l.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.l pass_lllllllrrlll pass_lllllllrrllr

theorem pass_lllllllrrlrl : start.l.l.l.l.l.l.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrrlrrl : start.l.l.l.l.l.l.l.r.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllllllrrlrrr : start.l.l.l.l.l.l.l.r.r.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrrlrr : start.l.l.l.l.l.l.l.r.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.r.r pass_lllllllrrlrrl pass_lllllllrrlrrr

theorem pass_lllllllrrlr : start.l.l.l.l.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l.r pass_lllllllrrlrl pass_lllllllrrlrr

theorem pass_lllllllrrl : start.l.l.l.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.l pass_lllllllrrll pass_lllllllrrlr

theorem pass_lllllllrrrll : start.l.l.l.l.l.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrrrlrlll : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrrrlrllrl : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.l.run = true := by decide +kernel
