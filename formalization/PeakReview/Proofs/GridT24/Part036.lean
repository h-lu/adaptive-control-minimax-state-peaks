module

public import PeakReview.Proofs.GridT24.Part035

/-! Terminal root 24, tasks covering leaves 52837 through 54371 in traversal order.
This grouping has no role in the node decisions or the absolute depth. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.GridCalc.T24Check

set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

theorem pass_llrlrrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.run = true := by decide +kernel

theorem pass_llrlrrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.r.l pass_llrlrrlrlrll pass_llrlrrlrlrlr

theorem pass_llrlrrlrlrr : start.l.l.r.l.r.r.l.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l.r pass_llrlrrlrlrl pass_llrlrrlrlrr

theorem pass_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.l.r.l pass_llrlrrlrll pass_llrlrrlrlr

theorem pass_llrlrrlrr : start.l.l.r.l.r.r.l.r.r.run = true := by decide +kernel

theorem pass_llrlrrlr : start.l.l.r.l.r.r.l.r.run = true :=
  Job.join start.l.l.r.l.r.r.l.r pass_llrlrrlrl pass_llrlrrlrr

theorem pass_llrlrrl : start.l.l.r.l.r.r.l.run = true :=
  Job.join start.l.l.r.l.r.r.l pass_llrlrrll pass_llrlrrlr

theorem pass_llrlrrr : start.l.l.r.l.r.r.r.run = true := by decide +kernel

theorem pass_llrlrr : start.l.l.r.l.r.r.run = true :=
  Job.join start.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : start.l.l.r.l.r.run = true :=
  Job.join start.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : start.l.l.r.l.run = true :=
  Job.join start.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrrllll : start.l.l.r.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrlllrllll : start.l.l.r.r.l.l.l.r.l.l.l.l.run = true := by decide +kernel

theorem pass_llrrlllrlllr : start.l.l.r.r.l.l.l.r.l.l.l.r.run = true := by decide +kernel

theorem pass_llrrlllrlll : start.l.l.r.r.l.l.l.r.l.l.l.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l.l.l pass_llrrlllrllll pass_llrrlllrlllr

theorem pass_llrrlllrllr : start.l.l.r.r.l.l.l.r.l.l.r.run = true := by decide +kernel

theorem pass_llrrlllrll : start.l.l.r.r.l.l.l.r.l.l.run = true :=
  Job.join start.l.l.r.r.l.l.l.r.l.l pass_llrrlllrlll pass_llrrlllrllr
