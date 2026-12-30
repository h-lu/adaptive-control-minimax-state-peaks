module

public import PeakReview.Proofs.GridT24.Part037

/-! Terminal root 24, tasks covering leaves 55837 through 57426 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlrr : start.l.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlr : start.l.l.r.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r pass_llrrlrl pass_llrrlrr

theorem pass_llrrl : start.l.l.r.r.l.run = true :=
  Job.join start.l.l.r.r.l pass_llrrll pass_llrrlr

theorem pass_llrrrlll : start.l.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrrrllr : start.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrll : start.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.l.l pass_llrrrlll pass_llrrrllr

theorem pass_llrrrlr : start.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_llrrrl : start.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.l pass_llrrrll pass_llrrrlr

theorem pass_llrrrrlllll : start.l.l.r.r.r.r.l.l.l.l.l.run = true := by decide +kernel
