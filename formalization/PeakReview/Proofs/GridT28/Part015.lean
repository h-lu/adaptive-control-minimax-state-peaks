module

public import PeakReview.Proofs.GridT28.Part014

/-! Terminal root 28, tasks covering leaves 21670 through 23134 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlrlrllr : start.l.l.r.r.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrlrlrll : start.l.l.r.r.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.r.l.r.l.l pass_llrrlrlrlll pass_llrrlrlrllr

theorem pass_llrrlrlrlrl : start.l.l.r.r.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrrlrlrlrr : start.l.l.r.r.l.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlrlrlr : start.l.l.r.r.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r.l.r.l.r pass_llrrlrlrlrl pass_llrrlrlrlrr

theorem pass_llrrlrlrl : start.l.l.r.r.l.r.l.r.l.run = true :=
  Job.join start.l.l.r.r.l.r.l.r.l pass_llrrlrlrll pass_llrrlrlrlr

theorem pass_llrrlrlrr : start.l.l.r.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlrlr : start.l.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r.l.r pass_llrrlrlrl pass_llrrlrlrr

theorem pass_llrrlrl : start.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.r.l.r.l pass_llrrlrll pass_llrrlrlr

theorem pass_llrrlrrl : start.l.l.r.r.l.r.r.l.run = true := by decide +kernel
