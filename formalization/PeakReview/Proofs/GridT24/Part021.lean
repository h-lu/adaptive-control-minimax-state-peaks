module

public import PeakReview.Proofs.GridT24.Part020

/-! Terminal root 24, tasks covering leaves 30641 through 32188 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrlr : start.l.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrl : start.l.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l pass_llllrrrll pass_llllrrrlr

theorem pass_llllrrrrlllll : start.l.l.l.l.r.r.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllrrrrllllrl : start.l.l.l.l.r.r.r.r.l.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllllrrl : start.l.l.l.l.r.r.r.r.l.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrllllrrr : start.l.l.l.l.r.r.r.r.l.l.l.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrrllllrr : start.l.l.l.l.r.r.r.r.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.l.r.r pass_llllrrrrllllrrl pass_llllrrrrllllrrr

theorem pass_llllrrrrllllr : start.l.l.l.l.r.r.r.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.l.r pass_llllrrrrllllrl pass_llllrrrrllllrr

theorem pass_llllrrrrllll : start.l.l.l.l.r.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.l pass_llllrrrrlllll pass_llllrrrrllllr

theorem pass_llllrrrrlllrl : start.l.l.l.l.r.r.r.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlllrrl : start.l.l.l.l.r.r.r.r.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrlll : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrllr : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llllrrrrlllrrrll : start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrlllrrrlll pass_llllrrrrlllrrrllr
