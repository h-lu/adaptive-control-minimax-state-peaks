module

public import PeakReview.Proofs.GridT28.Part018

/-! Terminal root 28, tasks covering leaves 27694 through 29141 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrrlrllll : start.l.l.r.r.r.r.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrrrlrlllr : start.l.l.r.r.r.r.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrlrlll : start.l.l.r.r.r.r.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.r.l.l.l pass_llrrrrlrllll pass_llrrrrlrlllr

theorem pass_llrrrrlrllr : start.l.l.r.r.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrrrlrll : start.l.l.r.r.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.r.l.l pass_llrrrrlrlll pass_llrrrrlrllr

theorem pass_llrrrrlrlr : start.l.l.r.r.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrrrrlrl : start.l.l.r.r.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.l.r.l pass_llrrrrlrll pass_llrrrrlrlr

theorem pass_llrrrrlrr : start.l.l.r.r.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrrrlr : start.l.l.r.r.r.r.l.r.run = true :=
  Job.join start.l.l.r.r.r.r.l.r pass_llrrrrlrl pass_llrrrrlrr

theorem pass_llrrrrl : start.l.l.r.r.r.r.l.run = true :=
  Job.join start.l.l.r.r.r.r.l pass_llrrrrll pass_llrrrrlr

theorem pass_llrrrrrlllll : start.l.l.r.r.r.r.r.l.l.l.l.l.run = true := by decide +kernel
