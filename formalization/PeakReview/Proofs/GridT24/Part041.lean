module

public import PeakReview.Proofs.GridT24.Part040

/-! Terminal root 24, tasks covering leaves 60308 through 61717 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rlllr : start.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr

theorem pass_rllrl : start.r.l.l.r.l.run = true := by decide +kernel

theorem pass_rllrr : start.r.l.l.r.r.run = true := by decide +kernel

theorem pass_rllr : start.r.l.l.r.run = true :=
  Job.join start.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rrlll : start.r.r.l.l.l.run = true := by decide +kernel
