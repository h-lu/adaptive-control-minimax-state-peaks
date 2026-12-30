module

public import PeakReview.Proofs.GridT24.Part021

/-! Terminal root 24, tasks covering leaves 32189 through 33722 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrrlllrrrlr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrl : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrlllrrrll pass_llllrrrrlllrrrlr

theorem pass_llllrrrrlllrrrrl : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrrr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrlllrrrrl pass_llllrrrrlllrrrrr

theorem pass_llllrrrrlllrrr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r.r.r pass_llllrrrrlllrrrl pass_llllrrrrlllrrrr

theorem pass_llllrrrrlllrr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r.r pass_llllrrrrlllrrl pass_llllrrrrlllrrr

theorem pass_llllrrrrlllr : start.l.l.l.l.r.r.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r pass_llllrrrrlllrl pass_llllrrrrlllrr

theorem pass_llllrrrrlll : start.l.l.l.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l pass_llllrrrrllll pass_llllrrrrlllr

theorem pass_llllrrrrllrll : start.l.l.l.l.r.r.r.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllrrrrllrlrl : start.l.l.l.l.r.r.r.r.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllrlrrll : start.l.l.l.l.r.r.r.r.l.l.r.l.r.r.l.l.run = true := by decide +kernel
