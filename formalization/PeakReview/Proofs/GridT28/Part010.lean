module

public import PeakReview.Proofs.GridT28.Part009

/-! Terminal root 28, tasks covering leaves 14580 through 16004 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrllr : start.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrll : start.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.l.l pass_llrlrlll pass_llrlrllr

theorem pass_llrlrlrl : start.l.l.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrlrlrrl : start.l.l.r.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_llrlrlrrr : start.l.l.r.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llrlrlrr : start.l.l.r.l.r.l.r.r.run = true :=
  Job.join start.l.l.r.l.r.l.r.r pass_llrlrlrrl pass_llrlrlrrr

theorem pass_llrlrlr : start.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r.l.r pass_llrlrlrl pass_llrlrlrr

theorem pass_llrlrl : start.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrrlll : start.l.l.r.l.r.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlrrllr : start.l.l.r.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrll : start.l.l.r.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.l pass_llrlrrlll pass_llrlrrllr
