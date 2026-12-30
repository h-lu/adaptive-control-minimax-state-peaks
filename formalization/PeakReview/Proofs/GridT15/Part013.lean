module

public import PeakReview.Proofs.GridT15.Part012

/-! Terminal root 15, tasks covering leaves 18946 through 20502 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrllllllr : start.l.l.l.r.l.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrllllll : start.l.l.l.r.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l pass_lllrlllllll pass_lllrllllllr

theorem pass_lllrlllllrlll : start.l.l.l.r.l.l.l.l.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrlllllrllrl : start.l.l.l.r.l.l.l.l.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrlllllrllrrll : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrlllllrllrrlrl : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrlllllrllrrlrr : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllllrllrrlr : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r pass_lllrlllllrllrrlrl pass_lllrlllllrllrrlrr

theorem pass_lllrlllllrllrrl : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l pass_lllrlllllrllrrll pass_lllrlllllrllrrlr

theorem pass_lllrlllllrllrrr : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrlllllrllrr : start.l.l.l.r.l.l.l.l.l.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.l.r.r pass_lllrlllllrllrrl pass_lllrlllllrllrrr

theorem pass_lllrlllllrllr : start.l.l.l.r.l.l.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.l.r pass_lllrlllllrllrl pass_lllrlllllrllrr

theorem pass_lllrlllllrll : start.l.l.l.r.l.l.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.r.l.l pass_lllrlllllrlll pass_lllrlllllrllr

theorem pass_lllrlllllrlrl : start.l.l.l.r.l.l.l.l.l.r.l.r.l.run = true := by decide +kernel
