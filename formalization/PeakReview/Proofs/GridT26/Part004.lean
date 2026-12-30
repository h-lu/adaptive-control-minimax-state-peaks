module

public import PeakReview.Proofs.GridT26.Part003

/-! Terminal root 26, tasks covering leaves 6038 through 7500 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rlllrl : start.r.l.l.l.r.l.run = true := by decide +kernel

theorem pass_rlllrr : start.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_rlllr : start.r.l.l.l.r.run = true :=
  Job.join start.r.l.l.l.r pass_rlllrl pass_rlllrr

theorem pass_rlll : start.r.l.l.l.run = true :=
  Job.join start.r.l.l.l pass_rllll pass_rlllr

theorem pass_rllrl : start.r.l.l.r.l.run = true := by decide +kernel

theorem pass_rllrrl : start.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_rllrrrl : start.r.l.l.r.r.r.l.run = true := by decide +kernel

theorem pass_rllrrrr : start.r.l.l.r.r.r.r.run = true := by decide +kernel

theorem pass_rllrrr : start.r.l.l.r.r.r.run = true :=
  Job.join start.r.l.l.r.r.r pass_rllrrrl pass_rllrrrr

theorem pass_rllrr : start.r.l.l.r.r.run = true :=
  Job.join start.r.l.l.r.r pass_rllrrl pass_rllrrr

theorem pass_rllr : start.r.l.l.r.run = true :=
  Job.join start.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr
