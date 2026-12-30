module

public import PeakReview.Proofs.GridT24.Part029

/-! Terminal root 24, tasks covering leaves 44049 through 45601 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrrrlllllrl : start.l.l.l.r.r.r.r.l.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_lllrrrrlllllrrll : start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrrrrlllllrrlr : start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrrrlllllrrl : start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.l pass_lllrrrrlllllrrll pass_lllrrrrlllllrrlr

theorem pass_lllrrrrlllllrrr : start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lllrrrrlllllrr : start.l.l.l.r.r.r.r.l.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.l.l.r.r pass_lllrrrrlllllrrl pass_lllrrrrlllllrrr

theorem pass_lllrrrrlllllr : start.l.l.l.r.r.r.r.l.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.l.l.r pass_lllrrrrlllllrl pass_lllrrrrlllllrr

theorem pass_lllrrrrlllll : start.l.l.l.r.r.r.r.l.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.l.l pass_lllrrrrllllll pass_lllrrrrlllllr

theorem pass_lllrrrrllllr : start.l.l.l.r.r.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrrllll : start.l.l.l.r.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.l pass_lllrrrrlllll pass_lllrrrrllllr

theorem pass_lllrrrrlllrll : start.l.l.l.r.r.r.r.l.l.l.r.l.l.run = true := by decide +kernel

theorem pass_lllrrrrlllrlrl : start.l.l.l.r.r.r.r.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_lllrrrrlllrlrr : start.l.l.l.r.r.r.r.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrrrrlllrlr : start.l.l.l.r.r.r.r.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.r.l.r pass_lllrrrrlllrlrl pass_lllrrrrlllrlrr

theorem pass_lllrrrrlllrl : start.l.l.l.r.r.r.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.r.l pass_lllrrrrlllrll pass_lllrrrrlllrlr

theorem pass_lllrrrrlllrr : start.l.l.l.r.r.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_lllrrrrlllr : start.l.l.l.r.r.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l.r pass_lllrrrrlllrl pass_lllrrrrlllrr

theorem pass_lllrrrrlll : start.l.l.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l pass_lllrrrrllll pass_lllrrrrlllr
