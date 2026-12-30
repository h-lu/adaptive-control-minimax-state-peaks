module

public import PeakReview.Proofs.GridT28.Part016

/-! Terminal root 28, tasks covering leaves 24567 through 26106 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrrlllr : start.l.l.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrrlll : start.l.l.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.r.l.l.l pass_llrrrllll pass_llrrrlllr

theorem pass_llrrrllrll : start.l.l.r.r.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_llrrrllrlr : start.l.l.r.r.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llrrrllrl : start.l.l.r.r.r.l.l.r.l.run = true :=
  Job.join start.l.l.r.r.r.l.l.r.l pass_llrrrllrll pass_llrrrllrlr

theorem pass_llrrrllrr : start.l.l.r.r.r.l.l.r.r.run = true := by decide +kernel

theorem pass_llrrrllr : start.l.l.r.r.r.l.l.r.run = true :=
  Job.join start.l.l.r.r.r.l.l.r pass_llrrrllrl pass_llrrrllrr

theorem pass_llrrrll : start.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.r.l.l pass_llrrrlll pass_llrrrllr

theorem pass_llrrrlrll : start.l.l.r.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_llrrrlrlr : start.l.l.r.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrrrlrl : start.l.l.r.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.r.r.l.r.l pass_llrrrlrll pass_llrrrlrlr
