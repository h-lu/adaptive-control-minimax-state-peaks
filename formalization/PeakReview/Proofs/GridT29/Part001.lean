module

public import PeakReview.Proofs.GridT29.Part000

/-! Terminal root 29, tasks covering leaves 1393 through 2758 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T29Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlr : start.l.l.r.l.r.run = true := by decide +kernel

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrr : start.l.l.r.r.run = true := by decide +kernel

theorem pass_llr : start.l.l.r.run = true :=
  Job.join start.l.l.r pass_llrl pass_llrr

theorem pass_ll : start.l.l.run = true :=
  Job.join start.l.l pass_lll pass_llr

theorem pass_lrlll : start.l.r.l.l.l.run = true := by decide +kernel

theorem pass_lrllrl : start.l.r.l.l.r.l.run = true := by decide +kernel

theorem pass_lrllrr : start.l.r.l.l.r.r.run = true := by decide +kernel

theorem pass_lrllr : start.l.r.l.l.r.run = true :=
  Job.join start.l.r.l.l.r pass_lrllrl pass_lrllrr

theorem pass_lrll : start.l.r.l.l.run = true :=
  Job.join start.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : start.l.r.l.r.run = true := by decide +kernel

theorem pass_lrl : start.l.r.l.run = true :=
  Job.join start.l.r.l pass_lrll pass_lrlr
