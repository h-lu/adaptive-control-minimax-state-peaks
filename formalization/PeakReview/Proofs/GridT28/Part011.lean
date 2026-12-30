module

public import PeakReview.Proofs.GridT28.Part010

/-! Terminal root 28, tasks covering leaves 16005 through 17384 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrrlrlll : start.l.l.r.l.r.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlrrlrllr : start.l.l.r.l.r.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrlrll : start.l.l.r.l.r.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.l pass_llrlrrlrlll pass_llrlrrlrllr

theorem pass_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l pass_llrlrrlrll pass_llrlrrlrlr

theorem pass_llrlrrlrr : start.l.l.r.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlrrlr : start.l.l.r.l.r.r.l.r.run = true :=
  Job.join start.l.l.r.l.r.r.l.r pass_llrlrrlrl pass_llrlrrlrr

theorem pass_llrlrrl : start.l.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.l pass_llrlrrll pass_llrlrrlr

theorem pass_llrlrrrl : start.l.l.r.l.r.r.r.l.run = true := by decide +kernel
