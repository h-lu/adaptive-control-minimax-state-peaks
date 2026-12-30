module

public import PeakReview.Proofs.GridT15.Part023

/-! Terminal root 15, tasks covering leaves 35292 through 36815 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T15Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrr : start.l.l.r.r.run = true := by decide +kernel

theorem pass_llr : start.l.l.r.run = true :=
  Job.join start.l.l.r pass_llrl pass_llrr

theorem pass_ll : start.l.l.run = true :=
  Job.join start.l.l pass_lll pass_llr

theorem pass_lrllll : start.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lrlllr : start.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lrlll : start.l.r.l.l.l.run = true :=
  Job.join start.l.r.l.l.l pass_lrllll pass_lrlllr

theorem pass_lrllrl : start.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lrllrrl : start.l.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_lrllrrr : start.l.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_lrllrr : start.l.r.l.l.r.r.run = true :=
  Job.join start.l.r.l.l.r.r pass_lrllrrl pass_lrllrrr

theorem pass_lrllr : start.l.r.l.l.r.run = true :=
  Job.join start.l.r.l.l.r pass_lrllrl pass_lrllrr

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr
