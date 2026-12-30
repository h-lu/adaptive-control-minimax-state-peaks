module

public import PeakReview.Proofs.GridT04.Part003

/-! Terminal root 4, tasks covering leaves 5943 through 7448 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T04Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rllrrl : start.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_rllrrr : start.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_rllrr : start.r.l.l.r.r.run = true :=
  Job.join start.r.l.l.r.r pass_rllrrl pass_rllrrr

theorem pass_rllr : start.r.l.l.r.run = true :=
  Job.join start.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr

theorem pass_rlrl : start.r.l.r.l.run = true := by decide +kernel

theorem pass_rlrr : start.r.l.r.r.run = true := by decide +kernel

theorem pass_rlr : start.r.l.r.run = true :=
  Job.join start.r.l.r pass_rlrl pass_rlrr

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rrllll : start.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_rrlllr : start.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rrlll : start.r.r.l.l.l.run = true :=
  Job.join start.r.r.l.l.l pass_rrllll pass_rrlllr

theorem pass_rrllrl : start.r.r.l.l.r.l.run = true := by decide +kernel
