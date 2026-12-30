module

public import PeakReview.Proofs.GridT24.Part033

/-! Terminal root 24, tasks covering leaves 49899 through 51423 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrllr : start.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrll : start.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.l pass_llrlll pass_llrllr

theorem pass_llrlrlll : start.l.l.r.l.r.l.l.l.run = true := by decide +kernel

theorem pass_llrlrllr : start.l.l.r.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrlrll : start.l.l.r.l.r.l.l.run = true :=
  Job.join start.l.l.r.l.r.l.l pass_llrlrlll pass_llrlrllr

theorem pass_llrlrlr : start.l.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrlrl : start.l.l.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrrllll : start.l.l.r.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrlrrlllr : start.l.l.r.l.r.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrlrrlll : start.l.l.r.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.l.l pass_llrlrrllll pass_llrlrrlllr
