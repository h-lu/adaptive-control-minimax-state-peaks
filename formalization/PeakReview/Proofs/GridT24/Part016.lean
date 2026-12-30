module

public import PeakReview.Proofs.GridT24.Part015

/-! Terminal root 24, tasks covering leaves 23092 through 24647 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llllrlrrllrrrlr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrlrrllrrrl : start.l.l.l.l.r.l.r.r.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l.l.r.r.r.l pass_llllrlrrllrrrll pass_llllrlrrllrrrlr

theorem pass_llllrlrrllrrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_llllrlrrllrrr : start.l.l.l.l.r.l.r.r.l.l.r.r.r.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l.l.r.r.r pass_llllrlrrllrrrl pass_llllrlrrllrrrr

theorem pass_llllrlrrllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l.l.r.r pass_llllrlrrllrrl pass_llllrlrrllrrr

theorem pass_llllrlrrllr : start.l.l.l.l.r.l.r.r.l.l.r.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l.l.r pass_llllrlrrllrl pass_llllrlrrllrr

theorem pass_llllrlrrll : start.l.l.l.l.r.l.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l.l pass_llllrlrrlll pass_llllrlrrllr

theorem pass_llllrlrrlr : start.l.l.l.l.r.l.r.r.l.r.run = true := by decide +kernel

theorem pass_llllrlrrl : start.l.l.l.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.l.l.r.l.r.r.l pass_llllrlrrll pass_llllrlrrlr

theorem pass_llllrlrrr : start.l.l.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llllrlrr : start.l.l.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.l.r.l.r.r pass_llllrlrrl pass_llllrlrrr

theorem pass_llllrlr : start.l.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.l.r.l.r pass_llllrlrl pass_llllrlrr

theorem pass_llllrl : start.l.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.l.r.l pass_llllrll pass_llllrlr

theorem pass_llllrrlllll : start.l.l.l.l.r.r.l.l.l.l.l.run = true := by decide +kernel

theorem pass_llllrrllllr : start.l.l.l.l.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_llllrrllll : start.l.l.l.l.r.r.l.l.l.l.run = true :=
  Job.join start.l.l.l.l.r.r.l.l.l.l pass_llllrrlllll pass_llllrrllllr

theorem pass_llllrrlllrl : start.l.l.l.l.r.r.l.l.l.r.l.run = true := by decide +kernel
