module

public import PeakReview.Proofs.GridT24.Part036

/-! Terminal root 24, tasks covering leaves 54372 through 55836 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrrlllrlrl : start.l.l.r.r.l.l.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrrlllrlrr : start.l.l.r.r.l.l.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlllrlr : start.l.l.r.r.l.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l.r pass_llrrlllrlrl pass_llrrlllrlrr

theorem pass_llrrlllrl : start.l.l.r.r.l.l.l.r.l.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l pass_llrrlllrll pass_llrrlllrlr

theorem pass_llrrlllrr : start.l.l.r.r.l.l.l.r.r.run = true := by decide +kernel

theorem pass_llrrlllr : start.l.l.r.r.l.l.l.r.run = true :=
  Job.join start.l.l.r.r.l.l.l.r pass_llrrlllrl pass_llrrlllrr

theorem pass_llrrlll : start.l.l.r.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.l.l.l pass_llrrllll pass_llrrlllr

theorem pass_llrrllr : start.l.l.r.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrll : start.l.l.r.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.l pass_llrrlll pass_llrrllr

theorem pass_llrrlrll : start.l.l.r.r.l.r.l.l.run = true := by decide +kernel

theorem pass_llrrlrlrl : start.l.l.r.r.l.r.l.r.l.run = true := by decide +kernel

theorem pass_llrrlrlrr : start.l.l.r.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrrlrlr : start.l.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.r.r.l.r.l.r pass_llrrlrlrl pass_llrrlrlrr

theorem pass_llrrlrl : start.l.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.r.l.r.l pass_llrrlrll pass_llrrlrlr
