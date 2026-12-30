module

public import PeakReview.Proofs.GridT24.Part026

/-! Terminal root 24, tasks covering leaves 39373 through 40962 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrlrlrllr : start.l.l.l.r.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrlrlrll : start.l.l.l.r.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.l.l pass_lllrlrlrlll pass_lllrlrlrllr

theorem pass_lllrlrlrlrl : start.l.l.l.r.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrlrlrlrr : start.l.l.l.r.l.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlrlrlr : start.l.l.l.r.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.l.r pass_lllrlrlrlrl pass_lllrlrlrlrr

theorem pass_lllrlrlrl : start.l.l.l.r.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.l pass_lllrlrlrll pass_lllrlrlrlr

theorem pass_lllrlrlrr : start.l.l.l.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlrlr : start.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r.l.r pass_lllrlrlrl pass_lllrlrlrr

theorem pass_lllrlrl : start.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l pass_lllrlrll pass_lllrlrlr

theorem pass_lllrlrr : start.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlr : start.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r pass_lllrlrl pass_lllrlrr

theorem pass_lllrl : start.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l pass_lllrll pass_lllrlr

theorem pass_lllrrll : start.l.l.l.r.r.l.l.run = true := by decide +kernel
