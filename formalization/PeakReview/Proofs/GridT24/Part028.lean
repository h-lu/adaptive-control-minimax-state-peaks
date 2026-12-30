module

public import PeakReview.Proofs.GridT24.Part027

/-! Terminal root 24, tasks covering leaves 40963 through 42498 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrlrlllll : start.l.l.l.r.r.l.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrrlrllllrl : start.l.l.l.r.r.l.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrlrllllrrll : start.l.l.l.r.r.l.r.l.l.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrrlrllllrrlr : start.l.l.l.r.r.l.r.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrlrllllrrl : start.l.l.l.r.r.l.r.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.l.l.r.r.l pass_lllrrlrllllrrll pass_lllrrlrllllrrlr

theorem pass_lllrrlrllllrrr : start.l.l.l.r.r.l.r.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrrlrllllrr : start.l.l.l.r.r.l.r.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.l.l.r.r pass_lllrrlrllllrrl pass_lllrrlrllllrrr

theorem pass_lllrrlrllllr : start.l.l.l.r.r.l.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.l.l.r pass_lllrrlrllllrl pass_lllrrlrllllrr

theorem pass_lllrrlrllll : start.l.l.l.r.r.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.l.l pass_lllrrlrlllll pass_lllrrlrllllr

theorem pass_lllrrlrlllr : start.l.l.l.r.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrrlrlll : start.l.l.l.r.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.l pass_lllrrlrllll pass_lllrrlrlllr

theorem pass_lllrrlrllrll : start.l.l.l.r.r.l.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrrlrllrlr : start.l.l.l.r.r.l.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrrlrllrl : start.l.l.l.r.r.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.r.l pass_lllrrlrllrll pass_lllrrlrllrlr

theorem pass_lllrrlrllrr : start.l.l.l.r.r.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrrlrllr : start.l.l.l.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l.r pass_lllrrlrllrl pass_lllrrlrllrr

theorem pass_lllrrlrll : start.l.l.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.l.r.l.l pass_lllrrlrlll pass_lllrrlrllr
