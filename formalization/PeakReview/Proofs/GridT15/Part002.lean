module

public import PeakReview.Proofs.GridT15.Part001

/-! Terminal root 15, tasks covering leaves 2819 through 4319 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrlllrllrr : start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrllr : start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.r pass_lllllllrlllrllrl pass_lllllllrlllrllrr

theorem pass_lllllllrlllrll : start.l.l.l.l.l.l.l.r.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.l.l pass_lllllllrlllrlll pass_lllllllrlllrllr

theorem pass_lllllllrlllrlr : start.l.l.l.l.l.l.l.r.l.l.l.r.l.r.run = true := by decide +kernel

theorem pass_lllllllrlllrl : start.l.l.l.l.l.l.l.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.l pass_lllllllrlllrll pass_lllllllrlllrlr

theorem pass_lllllllrlllrrlll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrllrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrllrrll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllllrlllrrllrrlr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrllrrl : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.l pass_lllllllrlllrrllrrll pass_lllllllrlllrrllrrlr

theorem pass_lllllllrlllrrllrrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrlllrrllrr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.r pass_lllllllrlllrrllrrl pass_lllllllrlllrrllrrr

theorem pass_lllllllrlllrrllr : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.r pass_lllllllrlllrrllrl pass_lllllllrlllrrllrr

theorem pass_lllllllrlllrrll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.l pass_lllllllrlllrrlll pass_lllllllrlllrrllr

theorem pass_lllllllrlllrrlrlll : start.l.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.l.run = true := by decide +kernel
