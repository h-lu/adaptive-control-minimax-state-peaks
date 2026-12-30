module

public import PeakReview.Proofs.GridT28.Part030

/-! Terminal root 28, tasks covering leaves 45916 through 47207 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rllrrrrr : start.r.l.l.r.r.r.r.r.run = true := by decide +kernel

theorem pass_rllrrrr : start.r.l.l.r.r.r.r.run = true :=
  Job.join start.r.l.l.r.r.r.r pass_rllrrrrl pass_rllrrrrr

theorem pass_rllrrr : start.r.l.l.r.r.r.run = true :=
  Job.join start.r.l.l.r.r.r pass_rllrrrl pass_rllrrrr

theorem pass_rllrr : start.r.l.l.r.r.run = true :=
  Job.join start.r.l.l.r.r pass_rllrrl pass_rllrrr

theorem pass_rllr : start.r.l.l.r.run = true :=
  Job.join start.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : start.r.l.l.run = true :=
  Job.join start.r.l.l pass_rlll pass_rllr

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rrllllll : start.r.r.l.l.l.l.l.l.run = true := by decide +kernel

theorem pass_rrlllllr : start.r.r.l.l.l.l.l.r.run = true := by decide +kernel

theorem pass_rrlllll : start.r.r.l.l.l.l.l.run = true :=
  Job.join start.r.r.l.l.l.l.l pass_rrllllll pass_rrlllllr

theorem pass_rrllllr : start.r.r.l.l.l.l.r.run = true := by decide +kernel

theorem pass_rrllll : start.r.r.l.l.l.l.run = true :=
  Job.join start.r.r.l.l.l.l pass_rrlllll pass_rrllllr

theorem pass_rrlllr : start.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rrlll : start.r.r.l.l.l.run = true :=
  Job.join start.r.r.l.l.l pass_rrllll pass_rrlllr
