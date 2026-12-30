module

public import PeakReview.Proofs.GridT24.Part019

/-! Terminal root 24, tasks covering leaves 29203 through 30640 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrrrllllrrrr : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrllllrrr : start.l.l.l.l.r.r.r.l.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l.r.r.r pass_llllrrrllllrrrl pass_llllrrrllllrrrr

theorem pass_llllrrrllllrr : start.l.l.l.l.r.r.r.l.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l.r.r pass_llllrrrllllrrl pass_llllrrrllllrrr

theorem pass_llllrrrllllr : start.l.l.l.l.r.r.r.l.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l.r pass_llllrrrllllrl pass_llllrrrllllrr

theorem pass_llllrrrllll : start.l.l.l.l.r.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.l pass_llllrrrlllll pass_llllrrrllllr

theorem pass_llllrrrlllrl : start.l.l.l.l.r.r.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_llllrrrlllrrl : start.l.l.l.l.r.r.r.l.l.l.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrlllrrrl : start.l.l.l.l.r.r.r.l.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrlllrrrrl : start.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.run = true := by decide +kernel

theorem pass_llllrrrlllrrrrr : start.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrrrlllrrrr : start.l.l.l.l.r.r.r.l.l.l.r.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.r.r.r.r pass_llllrrrlllrrrrl pass_llllrrrlllrrrrr

theorem pass_llllrrrlllrrr : start.l.l.l.l.r.r.r.l.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.r.r.r pass_llllrrrlllrrrl pass_llllrrrlllrrrr

theorem pass_llllrrrlllrr : start.l.l.l.l.r.r.r.l.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.r.r pass_llllrrrlllrrl pass_llllrrrlllrrr

theorem pass_llllrrrlllr : start.l.l.l.l.r.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l.r pass_llllrrrlllrl pass_llllrrrlllrr

theorem pass_llllrrrlll : start.l.l.l.l.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.l pass_llllrrrllll pass_llllrrrlllr

theorem pass_llllrrrllrll : start.l.l.l.l.r.r.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llllrrrllrlr : start.l.l.l.l.r.r.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llllrrrllrl : start.l.l.l.l.r.r.r.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.r.l pass_llllrrrllrll pass_llllrrrllrlr

theorem pass_llllrrrllrr : start.l.l.l.l.r.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_llllrrrllr : start.l.l.l.l.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l.r pass_llllrrrllrl pass_llllrrrllrr

theorem pass_llllrrrll : start.l.l.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.r.l.l pass_llllrrrlll pass_llllrrrllr
