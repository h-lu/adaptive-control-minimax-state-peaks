module

public import PeakReview.Proofs.GridT15.Part011

/-! Terminal root 15, tasks covering leaves 17432 through 18945 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllr : start.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllll : start.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllr : start.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llll : start.l.l.l.l.run = true :=
  Job.join start.l.l.l.l pass_lllll pass_llllr

theorem pass_lllrllllllll : start.l.l.l.r.l.l.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrlllllllrll : start.l.l.l.r.l.l.l.l.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlllllllrlrll : start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrlllllllrlrlr : start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrlllllllrlrl : start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.l pass_lllrlllllllrlrll pass_lllrlllllllrlrlr

theorem pass_lllrlllllllrlrr : start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllllllrlr : start.l.l.l.r.l.l.l.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l.l.r.l.r pass_lllrlllllllrlrl pass_lllrlllllllrlrr

theorem pass_lllrlllllllrl : start.l.l.l.r.l.l.l.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l.l.r.l pass_lllrlllllllrll pass_lllrlllllllrlr

theorem pass_lllrlllllllrr : start.l.l.l.r.l.l.l.l.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrlllllllr : start.l.l.l.r.l.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l.l.r pass_lllrlllllllrl pass_lllrlllllllrr

theorem pass_lllrlllllll : start.l.l.l.r.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.l.l.l.l.l.l.l pass_lllrllllllll pass_lllrlllllllr
