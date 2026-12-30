module

public import PeakReview.Proofs.GridT24.Part011

/-! Terminal root 24, tasks covering leaves 17042 through 18387 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l pass_lllllrrrlrrrrrll pass_lllllrrrlrrrrrlr

theorem pass_lllllrrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.run = true := by decide +kernel

theorem pass_lllllrrrlrrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l.run = true :=
  Job.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.l.l pass_lllllrrrlrrrrrrrlll pass_lllllrrrlrrrrrrrllr
