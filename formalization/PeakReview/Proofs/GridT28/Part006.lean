module

public import PeakReview.Proofs.GridT28.Part005

/-! Terminal root 28, tasks covering leaves 8511 through 10103 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrrrlll : start.l.l.l.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllrrrllr : start.l.l.l.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrll : start.l.l.l.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.l.l pass_lllrrrlll pass_lllrrrllr

theorem pass_lllrrrlr : start.l.l.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrrrl : start.l.l.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.r.r.l pass_lllrrrll pass_lllrrrlr

theorem pass_lllrrrrllll : start.l.l.l.r.r.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_lllrrrrlllr : start.l.l.l.r.r.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrrlll : start.l.l.l.r.r.r.r.l.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l.l pass_lllrrrrllll pass_lllrrrrlllr

theorem pass_lllrrrrllr : start.l.l.l.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllrrrrll : start.l.l.l.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.r.r.r.r.l.l pass_lllrrrrlll pass_lllrrrrllr
