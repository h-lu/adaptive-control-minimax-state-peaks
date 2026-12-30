module

public import PeakReview.Proofs.GridT15.Part022

/-! Terminal root 15, tasks covering leaves 33900 through 35291 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrllrllr : start.l.l.r.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrllrll : start.l.l.r.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.l.r.l.l pass_llrllrlll pass_llrllrllr

theorem pass_llrllrlr : start.l.l.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llrllrl : start.l.l.r.l.l.r.l.run = true :=
  Job.join start.l.l.r.l.l.r.l pass_llrllrll pass_llrllrlr

theorem pass_llrllrr : start.l.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_llrllr : start.l.l.r.l.l.r.run = true :=
  Job.join start.l.l.r.l.l.r pass_llrllrl pass_llrllrr

theorem pass_llrll : start.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.l pass_llrlll pass_llrllr

theorem pass_llrlrlll : start.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlrllr : start.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrll : start.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.l.l pass_llrlrlll pass_llrlrllr

theorem pass_llrlrlr : start.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrlrl : start.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrr : start.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlr : start.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr
