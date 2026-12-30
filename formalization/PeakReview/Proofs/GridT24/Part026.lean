module

public import PeakReview.Proofs.GridT24.Part025

/-! Terminal root 24, tasks covering leaves 37875 through 39372 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrlllrlrl : start.l.l.l.r.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrlllrlrr : start.l.l.l.r.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllrlr : start.l.l.l.r.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r.l.r pass_lllrlllrlrl pass_lllrlllrlrr

theorem pass_lllrlllrl : start.l.l.l.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.r.l pass_lllrlllrll pass_lllrlllrlr

theorem pass_lllrlllrr : start.l.l.l.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllr : start.l.l.l.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.r pass_lllrlllrl pass_lllrlllrr

theorem pass_lllrlll : start.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l pass_lllrllll pass_lllrlllr

theorem pass_lllrllr : start.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrll : start.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l pass_lllrlll pass_lllrllr

theorem pass_lllrlrll : start.l.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlrlrllll : start.l.l.l.r.l.r.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrlrlrlllr : start.l.l.l.r.l.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrlrlrlll : start.l.l.l.r.l.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.l.l.l pass_lllrlrlrllll pass_lllrlrlrlllr
