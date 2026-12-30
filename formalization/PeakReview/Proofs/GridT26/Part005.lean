module

public import PeakReview.Proofs.GridT26.Part004

/-! Terminal root 26, tasks covering leaves 7501 through 8970 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T26Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rlr : start.r.l.r.run = true := by decide +kernel

theorem pass_rl : start.r.l.run = true :=
  Job.join start.r.l pass_rll pass_rlr

theorem pass_rrlll : start.r.r.l.l.l.run = true := by decide +kernel

theorem pass_rrllrl : start.r.r.l.l.r.l.run = true := by decide +kernel

theorem pass_rrllrrl : start.r.r.l.l.r.r.l.run = true := by decide +kernel

theorem pass_rrllrrr : start.r.r.l.l.r.r.r.run = true := by decide +kernel

theorem pass_rrllrr : start.r.r.l.l.r.r.run = true :=
  Job.join start.r.r.l.l.r.r pass_rrllrrl pass_rrllrrr

theorem pass_rrllr : start.r.r.l.l.r.run = true :=
  Job.join start.r.r.l.l.r pass_rrllrl pass_rrllrr

theorem pass_rrll : start.r.r.l.l.run = true :=
  Job.join start.r.r.l.l pass_rrlll pass_rrllr

theorem pass_rrlr : start.r.r.l.r.run = true := by decide +kernel

theorem pass_rrl : start.r.r.l.run = true :=
  Job.join start.r.r.l pass_rrll pass_rrlr
