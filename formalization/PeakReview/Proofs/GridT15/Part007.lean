module

public import PeakReview.Proofs.GridT15.Part006

/-! Terminal root 15, tasks covering leaves 10113 through 11484 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllllrrrlrllrr : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrrrlrllr : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r pass_lllllllrrrlrllrl pass_lllllllrrrlrllrr

theorem pass_lllllllrrrlrll : start.l.l.l.l.l.l.l.r.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r.l.r.l.l pass_lllllllrrrlrlll pass_lllllllrrrlrllr

theorem pass_lllllllrrrlrlr : start.l.l.l.l.l.l.l.r.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllllllrrrlrl : start.l.l.l.l.l.l.l.r.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r.l.r.l pass_lllllllrrrlrll pass_lllllllrrrlrlr

theorem pass_lllllllrrrlrr : start.l.l.l.l.l.l.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_lllllllrrrlr : start.l.l.l.l.l.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r.l.r pass_lllllllrrrlrl pass_lllllllrrrlrr

theorem pass_lllllllrrrl : start.l.l.l.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r.l pass_lllllllrrrll pass_lllllllrrrlr

theorem pass_lllllllrrrr : start.l.l.l.l.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllllllrrr : start.l.l.l.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r.r pass_lllllllrrrl pass_lllllllrrrr

theorem pass_lllllllrr : start.l.l.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r.r pass_lllllllrrl pass_lllllllrrr

theorem pass_lllllllr : start.l.l.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.l.l.l.r pass_lllllllrl pass_lllllllrr

theorem pass_lllllll : start.l.l.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.l pass_llllllll pass_lllllllr

theorem pass_llllllrlllll : start.l.l.l.l.l.l.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllllrllllr : start.l.l.l.l.l.l.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llllllrllll : start.l.l.l.l.l.l.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.l.l.l pass_llllllrlllll pass_llllllrllllr

theorem pass_llllllrlllr : start.l.l.l.l.l.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llllllrlll : start.l.l.l.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.l.l.r.l.l.l pass_llllllrllll pass_llllllrlllr
