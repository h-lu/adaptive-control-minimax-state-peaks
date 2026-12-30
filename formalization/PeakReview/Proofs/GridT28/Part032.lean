module

public import PeakReview.Proofs.GridT28.Part031

/-! Terminal root 28, tasks covering leaves 47208 through 48779 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_rrllrll : start.r.r.l.l.r.l.l.run = true := by decide +kernel

theorem pass_rrllrlr : start.r.r.l.l.r.l.r.run = true := by decide +kernel

theorem pass_rrllrl : start.r.r.l.l.r.l.run = true :=
  Job.join start.r.r.l.l.r.l pass_rrllrll pass_rrllrlr

theorem pass_rrllrrllll : start.r.r.l.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_rrllrrlllr : start.r.r.l.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_rrllrrlll : start.r.r.l.l.r.r.l.l.l.run = true :=
  Job.join start.r.r.l.l.r.r.l.l.l pass_rrllrrllll pass_rrllrrlllr

theorem pass_rrllrrllr : start.r.r.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_rrllrrll : start.r.r.l.l.r.r.l.l.run = true :=
  Job.join start.r.r.l.l.r.r.l.l pass_rrllrrlll pass_rrllrrllr

theorem pass_rrllrrlr : start.r.r.l.l.r.r.l.r.run = true := by decide +kernel

theorem pass_rrllrrl : start.r.r.l.l.r.r.l.run = true :=
  Job.join start.r.r.l.l.r.r.l pass_rrllrrll pass_rrllrrlr

theorem pass_rrllrrrl : start.r.r.l.l.r.r.r.l.run = true := by decide +kernel
