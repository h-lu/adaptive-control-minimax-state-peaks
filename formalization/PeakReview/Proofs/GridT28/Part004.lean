module

public import PeakReview.Proofs.GridT28.Part003

/-! Terminal root 28, tasks covering leaves 5686 through 6978 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T28Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_lllrlrlrlr : start.l.l.l.r.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_lllrlrlrl : start.l.l.l.r.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l.r.l pass_lllrlrlrll pass_lllrlrlrlr

theorem pass_lllrlrlrr : start.l.l.l.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_lllrlrlr : start.l.l.l.r.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r.l.r pass_lllrlrlrl pass_lllrlrlrr

theorem pass_lllrlrl : start.l.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.l pass_lllrlrll pass_lllrlrlr

theorem pass_lllrlrrl : start.l.l.l.r.l.r.r.l.run = true := by decide +kernel

theorem pass_lllrlrrrll : start.l.l.l.r.l.r.r.r.l.l.run = true := by decide +kernel

theorem pass_lllrlrrrlr : start.l.l.l.r.l.r.r.r.l.r.run = true := by decide +kernel

theorem pass_lllrlrrrl : start.l.l.l.r.l.r.r.r.l.run = true :=
  Job.join start.l.l.l.r.l.r.r.r.l pass_lllrlrrrll pass_lllrlrrrlr

theorem pass_lllrlrrrr : start.l.l.l.r.l.r.r.r.r.run = true := by decide +kernel

theorem pass_lllrlrrr : start.l.l.l.r.l.r.r.r.run = true :=
  Job.join start.l.l.l.r.l.r.r.r pass_lllrlrrrl pass_lllrlrrrr

theorem pass_lllrlrr : start.l.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.l.r.l.r.r pass_lllrlrrl pass_lllrlrrr

theorem pass_lllrlr : start.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.l.r.l.r pass_lllrlrl pass_lllrlrr

theorem pass_lllrl : start.l.l.l.r.l.run = true :=
  Job.join start.l.l.l.r.l pass_lllrll pass_lllrlr
