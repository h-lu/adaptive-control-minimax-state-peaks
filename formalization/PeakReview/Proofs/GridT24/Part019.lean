module

public import PeakReview.Proofs.GridT24.Part018

/-! Terminal root 24, tasks covering leaves 27610 through 29202 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrlrlrrl : start.l.l.l.l.r.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrlrlrrr : start.l.l.l.l.r.r.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrlrlrr : start.l.l.l.l.r.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.r.r pass_llllrrlrlrrl pass_llllrrlrlrrr

theorem pass_llllrrlrlr : start.l.l.l.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l.r pass_llllrrlrlrl pass_llllrrlrlrr

theorem pass_llllrrlrl : start.l.l.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.r.l pass_llllrrlrll pass_llllrrlrlr

theorem pass_llllrrlrr : start.l.l.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llllrrlr : start.l.l.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.l.r pass_llllrrlrl pass_llllrrlrr

theorem pass_llllrrl : start.l.l.l.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.l pass_llllrrll pass_llllrrlr

theorem pass_llllrrrlllll : start.l.l.l.l.r.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllrrrllllrl : start.l.l.l.l.r.r.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrllllrrl : start.l.l.l.l.r.r.r.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrllllrrrll : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_llllrrrllllrrrlrl : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrllllrrrlrr : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llllrrrllllrrrlr : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r pass_llllrrrllllrrrlrl pass_llllrrrllllrrrlrr

theorem pass_llllrrrllllrrrl : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l pass_llllrrrllllrrrll pass_llllrrrllllrrrlr
